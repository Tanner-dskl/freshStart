
#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Capstone Grow Controller (Single-File Version)
Raspberry Pi 4 Model B + Tkinter UI

Hardware:
- Soil Moisture: DFRobot SEN0308 (analog) -> NAU7802 24-bit ADC (I2C addr 0x2A)
- Temp/Humidity: DFRobot SEN0546 (CHT832x variant) I2C (default addr 0x40)
- Water Level: 5V digital -> 4-ch level shifter -> GPIO17 (HIGH = water OK)
- Relays (Active-HIGH): GPIO18 Pump, GPIO22 Heat Mat, GPIO23 Light, GPIO27 Optional

Automation:
- Plant types (hard-coded thresholds): Flowers(20–40%), Vegetables(41–80%), Trees/Shrubs(20–60%)
- Pump: Run until upper threshold or 10 minutes max; stop if water level LOW
- Heat Mat: ON < 65°F; OFF > 72°F; 4-hour continuous-on failsafe
- Lights: Start 7:00 AM America/Chicago; Vegetables 16h ON; Flowers 14h ON

Logging:
- CSV at ~/capstone_logs/log_YYYY-MM-DD.csv every 10 minutes and on events
- Moisture calibration stored in moisture_cal.json

Notes:
- NAU7802 is optimized for bridge sensors; here used at low PGA gain for volt-range input.
- Ensure 5V water-level signal is level-shifted to 3.3V before Pi GPIO input.

Author: For Tanner Tomasek (SDSU)
"""

import os
import csv
import json
import time
import math
import threading
from datetime import datetime, timedelta
try:
    from zoneinfo import ZoneInfo  # Python 3.9+
except Exception:
    ZoneInfo = None

import tkinter as tk
from tkinter import ttk, messagebox

import smbus2  # sudo apt install python3-smbus; pip3 install smbus2
import RPi.GPIO as GPIO  # Preinstalled on Raspberry Pi OS typically

# =========================
# --- Configuration ------
# =========================

# GPIO (BCM numbering)
PIN_PUMP = 18      # Relay #1
PIN_HEAT = 22      # Relay #2
PIN_LIGHT = 23     # Relay #3
PIN_RELAY4 = 27    # Relay #4 (optional, unused)
PIN_WATER_LVL = 17 # Digital input, via level shifter (HIGH = water present)

ACTIVE_HIGH = True  # Relays are active-HIGH as per project

# I2C addresses
I2C_BUS_NUM = 1
NAU7802_ADDR = 0x2A           # Fixed by your breakout
CHT83XX_DEFAULT_ADDR = 0x40   # DFRobot example; we’ll auto-scan if not found

# Timezone
DEFAULT_TZ = "America/Chicago"  # Fallback if system tz not set correctly

# Plant moisture thresholds (hard-coded)
PLANT_PROFILES = {
    "Flowers":      {"low": 20.0, "high": 40.0, "light_on_hours": 14},
    "Vegetables":   {"low": 41.0, "high": 80.0, "light_on_hours": 16},
    "Trees/Shrubs": {"low": 20.0, "high": 60.0, "light_on_hours": 14},  # schedule same as Flowers unless changed
}

# Heat mat control (°F)
HEAT_ON_F = 65.0
HEAT_OFF_F = 72.0
HEAT_FAILSAFE_MAX_HOURS = 4.0  # continuous-on limit

# Pump limits
PUMP_MAX_SECS = 10 * 60  # 10 minutes

# UI refresh / control cadence
UI_REFRESH_SECS = 2       # update dashboard every 2 seconds
CONTROL_TICK_SECS = 60    # automation loop every 60 seconds
CSV_LOG_INTERVAL_SECS = 600  # every 10 minutes

# Storage
BASE_DIR = os.path.expanduser("~")
LOG_DIR = os.path.join(BASE_DIR, "capstone_logs")
CAL_FILE = os.path.join(BASE_DIR, "moisture_cal.json")
SETTINGS_FILE = os.path.join(BASE_DIR, "controller_settings.json")

os.makedirs(LOG_DIR, exist_ok=True)

# =========================
# --- Utilities -----------
# =========================

def tz_now(tzname=DEFAULT_TZ):
    if ZoneInfo is not None:
        try:
            return datetime.now(ZoneInfo(tzname))
        except Exception:
            return datetime.now()
    return datetime.now()

def today_log_path():
    dt = tz_now()
    return os.path.join(LOG_DIR, f"log_{dt.strftime('%Y-%m-%d')}.csv")

def append_csv_row(row):
    path = today_log_path()
    header = ["timestamp", "temp_f", "humidity", "moisture_pct", "water_ok", "light_on", "pump_on", "heat_on", "event"]
    file_exists = os.path.exists(path)
    with open(path, "a", newline="") as f:
        w = csv.writer(f)
        if not file_exists:
            w.writerow(header)
        w.writerow(row)

def bool_to_int(b): return 1 if b else 0

# =========================
# --- NAU7802 Minimal Driver
# =========================
# Based on NAU7802 datasheet (Nuvoton): 24-bit Σ-Δ ADC with PGA and I2C @ 0x2A.
# We implement only what’s needed: reset, power-up, AFE calibrate, set gain/rate, read data ready, read 24-bit sample.
# Datasheet ref & addresses: DS_NAU7802_DataSheet_EN. cite: turn5search29 turn5search30

class NAU7802:
    # Register map (partial)
    PU_CTRL   = 0x00
    CTRL1     = 0x01
    CTRL2     = 0x02
    ADCO_B2   = 0x12
    ADCO_B1   = 0x13
    ADCO_B0   = 0x14
    ADC       = 0x15  # 24-bit output read starts here on some breakouts (we'll use bytes above)
    PGA       = 0x1B  # sometimes documented in CTRL1
    LDO       = 0x1D  # in CTRL1 fields; we’ll use simplified path
    # PU_CTRL bits
    PU_CTRL_RR   = 0x01  # reset digital
    PU_CTRL_PUD  = 0x02  # power-up digital
    PU_CTRL_PUA  = 0x04  # power-up analog
    PU_CTRL_PUR  = 0x08  # AFE power-up ready
    PU_CTRL_CS   = 0x10  # cycle start
    PU_CTRL_CR   = 0x20  # conversion ready (DRDY)
    # CTRL2 bits (calibration)
    CTRL2_CALS   = 0x20  # start AFE calibration
    CTRL2_CAL_ERR= 0x40  # calibration error
    CTRL2_CAL_OK = 0x80  # calibration ready/OK

    def __init__(self, bus, addr=NAU7802_ADDR):
        self.bus = bus
        self.addr = addr
        self.gain = 1

    def _read8(self, reg):
        return self.bus.read_byte_data(self.addr, reg)

    def _write8(self, reg, val):
        self.bus.write_byte_data(self.addr, reg, val & 0xFF)

    def begin(self):
        # Reset digital
        self._write8(self.PU_CTRL, self.PU_CTRL_RR)
        time.sleep(0.05)
        # Power up digital + analog
        self._write8(self.PU_CTRL, self.PU_CTRL_PUD | self.PU_CTRL_PUA)
        # Wait for AFE ready
        t0 = time.time()
        while time.time() - t0 < 1.0:
            pu = self._read8(self.PU_CTRL)
            if pu & self.PU_CTRL_PUR:  # PUR bit indicates AFE ready
                break
            time.sleep(0.01)
        # Set gain low (1) and sample rate modest (10–40 SPS) via CTRL1/CTRL2 defaults.
        # CTRL1: bits for gain are [2:0], common values: 0=1x,1=2x,2=4x,3=8x,4=16x,5=32x,6=64x,7=128x
        # Use gain=1 (bits=000) to avoid saturating with up to ~2.4V input from SEN0308.
        self.set_gain(1)
        # Optional: set sample rate; we’ll stick with default which includes 50/60Hz notch.
        # Calibrate AFE
        if not self.calibrate_afe(timeout=1.0):
            # We won't hard-fail; UI will show warnings if readings saturate.
            pass
        return True

    def set_gain(self, gain):
        self.gain = max(1, min(128, gain))
        # Read CTRL1, mask-in gain bits (0..7)
        ctrl1 = self._read8(self.CTRL1)
        ctrl1 &= 0xF8  # clear lower 3 bits
        # map gain to code:
        code = {1:0,2:1,4:2,8:3,16:4,32:5,64:6,128:7}.get(self.gain, 0)
        ctrl1 |= code
        self._write8(self.CTRL1, ctrl1)

    def calibrate_afe(self, timeout=1.0):
        # CTRL2: set CALS bit to start calibration, then wait for CAL_OK
        ctrl2 = self._read8(self.CTRL2)
        self._write8(self.CTRL2, ctrl2 | self.CTRL2_CALS)
        t0 = time.time()
        while time.time() - t0 < timeout:
            c2 = self._read8(self.CTRL2)
            if c2 & self.CTRL2_CAL_OK:
                return True
            if c2 & self.CTRL2_CAL_ERR:
                return False
            time.sleep(0.01)
        return False

    def data_ready(self):
        pu = self._read8(self.PU_CTRL)
        return (pu & self.PU_CTRL_CR) != 0

    def read_raw(self, timeout=0.2):
        # Wait for DRDY (CR bit)
        t0 = time.time()
        while time.time() - t0 < timeout:
            if self.data_ready():
                b2 = self._read8(self.ADCO_B2)
                b1 = self._read8(self.ADCO_B1)
                b0 = self._read8(self.ADCO_B0)
                raw = (b2 << 16) | (b1 << 8) | b0
                # Convert signed 24-bit
                if raw & 0x800000:
                    raw -= 1 << 24
                return raw
            time.sleep(0.005)
        return None

    def read_average(self, samples=8):
        vals = []
        for _ in range(samples):
            v = self.read_raw()
            if v is not None:
                vals.append(v)
            time.sleep(0.01)
        if not vals:
            return None
        return sum(vals)/len(vals)

# =========================
# --- CHT83xx (SEN0546) minimal reader
# =========================
# DFRobot wiki shows CHT8305 sample at addr 0x40:
# reading 4 bytes from reg 0x00 -> temp_raw, hum_raw
# tempC = raw*165/65535 - 40; hum% = raw*100/65535. We’ll attempt this first,
# else allow the user to change address in Settings. cite: turn5search14

class CHT83xx:
    def __init__(self, bus, addr=CHT83XX_DEFAULT_ADDR):
        self.bus = bus
        self.addr = addr

    def set_address(self, addr):
        self.addr = addr

    def read(self):
        try:
            # Read 4 bytes from register 0x00
            # Some devices need a write of reg pointer first
            self.bus.write_byte(self.addr, 0x00)
            data = self.bus.read_i2c_block_data(self.addr, 0x00, 4)
            tr = (data[0] << 8) | data[1]
            hr = (data[2] << 8) | data[3]
            temp_c = (tr * 165.0 / 65535.0) - 40.0
            hum = (hr * 100.0 / 65535.0)
            # Basic sanity
            if not (-40 <= temp_c <= 125) or not (0 <= hum <= 100):
                raise ValueError("Bad range from sensor")
            return temp_c, hum
        except Exception:
            return None, None

# =========================
# --- Moisture calibration & mapping
# =========================

class MoistureCal:
    def __init__(self, path=CAL_FILE):
        self.path = path
        self.dry_raw = None
        self.wet_raw = None
        self.load()

    def load(self):
        if os.path.exists(self.path):
            try:
                with open(self.path, "r") as f:
                    d = json.load(f)
                self.dry_raw = d.get("dry_raw")
                self.wet_raw = d.get("wet_raw")
            except Exception:
                pass

    def save(self):
        d = {"dry_raw": self.dry_raw, "wet_raw": self.wet_raw}
        with open(self.path, "w") as f:
            json.dump(d, f, indent=2)

    def valid(self):
        return (self.dry_raw is not None) and (self.wet_raw is not None) and (self.dry_raw != self.wet_raw)

    def to_percent(self, raw):
        if not self.valid() or raw is None:
            return None
        # Map: dry_raw -> 0%, wet_raw -> 100% (note: sensor output decreases with more moisture)
        # raw range proportional to ADC counts. Invert accordingly.
        # If dry_raw > wet_raw (expected), then:
        pct = (self.dry_raw - raw) / (self.dry_raw - self.wet_raw) * 100.0
        return max(0.0, min(100.0, pct))

# =========================
# --- Controller core
# =========================

class ControllerState:
    def __init__(self):
        self.plant_type = "Vegetables"  # default
        self.light_on = False
        self.pump_on = False
        self.heat_on = False
        self.manual_override = {"light": False, "pump": False, "heat": False}
        self.next_light_change = None
        self.pump_started_at = None
        self.heat_on_since = None
        self.last_csv_time = 0
        self.last_control_tick = 0
        self.tz_name = DEFAULT_TZ
        self.moisture_pct = None
        self.temp_f = None
        self.humidity = None
        self.water_ok = None
        self.nau_saturation = False
        self.cht_addr = CHT83XX_DEFAULT_ADDR

class Hardware:
    def __init__(self):
        # I2C and sensors
        self.bus = smbus2.SMBus(I2C_BUS_NUM)
        self.nau = NAU7802(self.bus, NAU7802_ADDR)
        self.cht = CHT83xx(self.bus, CHT83XX_DEFAULT_ADDR)

        # GPIO
        GPIO.setmode(GPIO.BCM)
        # Outputs
        for pin in (PIN_PUMP, PIN_HEAT, PIN_LIGHT, PIN_RELAY4):
            GPIO.setup(pin, GPIO.OUT, initial=GPIO.LOW if ACTIVE_HIGH else GPIO.HIGH)
        # Inputs
        GPIO.setup(PIN_WATER_LVL, GPIO.IN, pull_up_down=GPIO.PUD_DOWN)

        # Initialize NAU7802
        self.nau.begin()
        # Leave gain at 1 to avoid saturation with ~0–2.4V input
        self.nau.set_gain(1)

    def set_output(self, pin, on):
        # Active-HIGH relays
        GPIO.output(pin, GPIO.HIGH if on else GPIO.LOW)

    def read_water_ok(self):
        # HIGH = water present (after level shifting)
        return GPIO.input(PIN_WATER_LVL) == GPIO.HIGH

    def read_moisture_raw(self):
        # Average some samples
        val = self.nau.read_average(samples=8)
        return val

    def read_temp_hum(self, cht_addr=None):
        if cht_addr is not None:
            self.cht.set_address(cht_addr)
        t_c, h = self.cht.read()
        return t_c, h

    def cleanup(self):
        GPIO.cleanup()
        try:
            self.bus.close()
        except Exception:
            pass

# =========================
# --- Main App (UI + logic)
# =========================

class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("Capstone Grow Controller")
        self.geometry("800x480")  # 5” touch fits ~800x480
        self.state = ControllerState()
        self.hw = Hardware()
        self.cal = MoistureCal()
        self._build_ui()
        self._start_threads()

    # ---------- UI ----------
    def _build_ui(self):
        style = ttk.Style(self)
        style.configure("Header.TLabel", font=("DejaVu Sans", 20, "bold"))
        style.configure("Value.TLabel", font=("DejaVu Sans", 24, "bold"))
        style.configure("Small.TLabel", font=("DejaVu Sans", 13))
        style.configure("Button.TButton", font=("DejaVu Sans", 14))

        top = ttk.Frame(self); top.pack(fill="x", pady=4)
        ttk.Label(top, text="Capstone Grow Controller", style="Header.TLabel").pack()

        # Dashboard values
        grid = ttk.Frame(self); grid.pack(fill="x", padx=10, pady=6)

        self.lbl_temp = self._kv(grid, 0, 0, "Temperature (°F)", "--")
        self.lbl_hum = self._kv(grid, 0, 1, "Humidity (%)", "--")
        self.lbl_moist = self._kv(grid, 0, 2, "Soil Moisture (%)", "--")
        self.lbl_water = self._kv(grid, 1, 0, "Water Level", "—")
        self.lbl_light = self._kv(grid, 1, 1, "Light", "OFF")
        self.lbl_pump = self._kv(grid, 1, 2, "Pump", "OFF")
        self.lbl_heat = self._kv(grid, 2, 0, "Heat Mat", "OFF")
        self.lbl_next = self._kv(grid, 2, 1, "Next Light Change", "—")
        self.lbl_profile = self._kv(grid, 2, 2, "Plant Profile", self.state.plant_type)

        # Buttons
        btns = ttk.Frame(self); btns.pack(fill="x", padx=10, pady=6)
        ttk.Button(btns, text="Manual: Toggle Light", style="Button.TButton",
                   command=self.toggle_light_manual).grid(row=0, column=0, padx=6, pady=4)
        ttk.Button(btns, text="Manual: Toggle Pump", style="Button.TButton",
                   command=self.toggle_pump_manual).grid(row=0, column=1, padx=6, pady=4)
        ttk.Button(btns, text="Manual: Toggle Heat", style="Button.TButton",
                   command=self.toggle_heat_manual).grid(row=0, column=2, padx=6, pady=4)
        ttk.Button(btns, text="Clear Overrides", style="Button.TButton",
                   command=self.clear_overrides).grid(row=0, column=3, padx=6, pady=4)

        # Settings
        box = ttk.LabelFrame(self, text="Settings"); box.pack(fill="x", padx=10, pady=8)

        ttk.Label(box, text="Plant Type:", style="Small.TLabel").grid(row=0, column=0, sticky="w", padx=5, pady=4)
        self.plant_var = tk.StringVar(value=self.state.plant_type)
        ttk.OptionMenu(box, self.plant_var, self.state.plant_type, *PLANT_PROFILES.keys(), command=self.on_change_plant).grid(row=0, column=1, sticky="w")

        ttk.Label(box, text="Timezone (fallback):", style="Small.TLabel").grid(row=0, column=2, sticky="e", padx=5)
        self.tz_var = tk.StringVar(value=self.state.tz_name)
        ttk.Entry(box, textvariable=self.tz_var, width=24).grid(row=0, column=3, sticky="w", padx=5)

        ttk.Button(box, text="I²C Scan", command=self.i2c_scan).grid(row=0, column=4, padx=5)

        # Calibration row
        calf = ttk.Frame(box); calf.grid(row=1, column=0, columnspan=5, sticky="ew", pady=6)
        ttk.Button(calf, text="Capture DRY", command=self.capture_dry).pack(side="left", padx=5)
        ttk.Button(calf, text="Capture WET", command=self.capture_wet).pack(side="left", padx=5)
        ttk.Button(calf, text="Save Calibration", command=self.save_cal).pack(side="left", padx=5)
        ttk.Button(calf, text="Show CSV (today)", command=self.show_csv_tail).pack(side="right", padx=5)

        # Status line
        self.status_var = tk.StringVar(value="Ready")
        ttk.Label(self, textvariable=self.status_var, style="Small.TLabel").pack(fill="x", padx=10, pady=4)

        self.protocol("WM_DELETE_WINDOW", self.on_close)

    def _kv(self, parent, r, c, name, val):
        frame = ttk.Frame(parent, borderwidth=0)
        frame.grid(row=r, column=c, padx=6, pady=6, sticky="nsew")
        ttk.Label(frame, text=name, style="Small.TLabel").pack(anchor="w")
        lbl = ttk.Label(frame, text=val, style="Value.TLabel")
        lbl.pack(anchor="w")
        return lbl

    # ---------- Button callbacks ----------
    def on_change_plant(self, *_):
        self.state.plant_type = self.plant_var.get()
        self.lbl_profile.config(text=self.state.plant_type)
        self._compute_next_light_change(force=True)
        self._event_log(f"Plant type set to {self.state.plant_type}")

    def toggle_light_manual(self):
        self.state.manual_override["light"] = not self.state.manual_override["light"]
        if self.state.manual_override["light"]:
            # Toggle current state
            self._set_light(not self.state.light_on)
            self._event_log("Manual override: Light toggled")
        else:
            self._event_log("Manual override: Light cleared")
        self._update_dashboard()

    def toggle_pump_manual(self):
        self.state.manual_override["pump"] = not self.state.manual_override["pump"]
        if self.state.manual_override["pump"]:
            self._set_pump(not self.state.pump_on)
            self._event_log("Manual override: Pump toggled")
        else:
            self._event_log("Manual override: Pump cleared")
        self._update_dashboard()

    def toggle_heat_manual(self):
        self.state.manual_override["heat"] = not self.state.manual_override["heat"]
        if self.state.manual_override["heat"]:
            self._set_heat(not self.state.heat_on)
            self._event_log("Manual override: Heat toggled")
        else:
            self._event_log("Manual override: Heat cleared")
        self._update_dashboard()

    def clear_overrides(self):
        self.state.manual_override = {"light": False, "pump": False, "heat": False}
        self._event_log("All manual overrides cleared")
        self._update_dashboard()

    def capture_dry(self):
        raw = self.hw.read_moisture_raw()
        if raw is None:
            messagebox.showerror("Calibration", "No moisture reading available.")
            return
        self.cal.dry_raw = raw
        self.status_var.set(f"Captured DRY = {raw:.0f}")
        self._event_log(f"Calibration DRY captured: {raw:.0f}")

    def capture_wet(self):
        raw = self.hw.read_moisture_raw()
        if raw is None:
            messagebox.showerror("Calibration", "No moisture reading available.")
            return
        self.cal.wet_raw = raw
        self.status_var.set(f"Captured WET = {raw:.0f}")
        self._event_log(f"Calibration WET captured: {raw:.0f}")

    def save_cal(self):
        if not self.cal.valid():
            messagebox.showerror("Calibration", "Please capture DRY and WET first.")
            return
        self.cal.save()
        self.status_var.set("Calibration saved.")
        self._event_log("Calibration saved")

    def show_csv_tail(self, lines=20):
        path = today_log_path()
        if not os.path.exists(path):
            messagebox.showinfo("CSV", "No log for today yet.")
            return
        with open(path, "r") as f:
            rows = f.readlines()[-lines:]
        text = "".join(rows)
        messagebox.showinfo("CSV (tail)", text)

    def i2c_scan(self):
        found = []
        for addr in range(0x03, 0x78):
            try:
                self.hw.bus.write_quick(addr)
                found.append(addr)
            except Exception:
                pass
        msg = "Found: " + ", ".join([f"0x{a:02X}" for a in found]) if found else "No I²C devices found"
        self._event_log("I2C scan: " + msg)
        messagebox.showinfo("I²C Scan", msg)

    # ---------- Threads ----------
    def _start_threads(self):
        self._running = True
        self.dashboard_thread = threading.Thread(target=self._dashboard_loop, daemon=True)
        self.control_thread = threading.Thread(target=self._control_loop, daemon=True)
        self.dashboard_thread.start()
        self.control_thread.start()

    def _dashboard_loop(self):
        while self._running:
            try:
                self._read_sensors_update_state()
                self._update_dashboard()
                self._periodic_log()
            except Exception as e:
                self.status_var.set(f"Error: {e}")
            time.sleep(UI_REFRESH_SECS)

    def _control_loop(self):
        while self._running:
            try:
                self._automation_tick()
            except Exception as e:
                self.status_var.set(f"Control error: {e}")
            time.sleep(CONTROL_TICK_SECS)

    # ---------- Sensor reading ----------
    def _read_sensors_update_state(self):
        # Water level
        self.state.water_ok = self.hw.read_water_ok()

        # Moisture raw -> %
        raw = self.hw.read_moisture_raw()
        self.state.nau_saturation = False
        if raw is not None:
            # crude saturation check: 24-bit signed near extremes
            if abs(raw) > (0.95 * (1 << 23)):
                self.state.nau_saturation = True
            self.state.moisture_pct = self.cal.to_percent(raw)

        # Temp/Humidity from CHT83xx
        t_c, h = self.hw.read_temp_hum(cht_addr=self.state.cht_addr)
        if t_c is None:
            # Try alternate common addresses quickly
            for alt in (0x44, 0x45, 0x40):  # scan a few
                if alt == self.state.cht_addr: continue
                tc2, h2 = self.hw.read_temp_hum(cht_addr=alt)
                if tc2 is not None:
                    self.state.cht_addr = alt
                    t_c, h = tc2, h2
                    break
        if t_c is not None and h is not None:
            self.state.humidity = round(h, 1)
            self.state.temp_f = round((t_c * 9/5) + 32, 1)

    # ---------- Dashboard update ----------
    def _update_dashboard(self):
        self.lbl_temp.config(text=f"{self.state.temp_f:.1f}" if self.state.temp_f is not None else "--")
        self.lbl_hum.config(text=f"{self.state.humidity:.1f}" if self.state.humidity is not None else "--")
        if self.state.moisture_pct is None:
            self.lbl_moist.config(text="--")
        else:
            self.lbl_moist.config(text=f"{self.state.moisture_pct:.1f}")
        self.lbl_water.config(text="OK" if self.state.water_ok else "LOW")
        self.lbl_light.config(text="ON" if self.state.light_on else "OFF")
        self.lbl_pump.config(text="ON" if self.state.pump_on else "OFF")
        self.lbl_heat.config(text="ON" if self.state.heat_on else "OFF")
        nxt = self.state.next_light_change.strftime("%H:%M") if self.state.next_light_change else "—"
        self.lbl_next.config(text=nxt)

        # Show saturation warning if needed
        if self.state.nau_saturation:
            self.status_var.set("Warning: NAU7802 near saturation; check wiring/gain.")
        else:
            self.status_var.set("OK")

    # ---------- Logging ----------
    def _periodic_log(self):
        now = time.time()
        if now - self.state.last_csv_time >= CSV_LOG_INTERVAL_SECS:
            self.state.last_csv_time = now
            self._write_csv(event="")

    def _write_csv(self, event=""):
        row = [
            tz_now(self.state.tz_name).isoformat(),
            self.state.temp_f if self.state.temp_f is not None else "",
            self.state.humidity if self.state.humidity is not None else "",
            self.state.moisture_pct if self.state.moisture_pct is not None else "",
            bool_to_int(self.state.water_ok),
            bool_to_int(self.state.light_on),
            bool_to_int(self.state.pump_on),
            bool_to_int(self.state.heat_on),
            event
        ]
        append_csv_row(row)

    def _event_log(self, msg):
        self._write_csv(event=msg)

    # ---------- Actuators ----------
    def _set_light(self, on):
        self.state.light_on = bool(on)
        self.hw.set_output(PIN_LIGHT, self.state.light_on)

    def _set_pump(self, on):
        # Safety: only allow ON if water_ok
        if on and not self.state.water_ok:
            self._event_log("Pump NOT started: water level LOW")
            return
        self.state.pump_on = bool(on)
        self.hw.set_output(PIN_PUMP, self.state.pump_on)
        if self.state.pump_on and self.state.pump_started_at is None:
            self.state.pump_started_at = time.time()
        if not self.state.pump_on:
            self.state.pump_started_at = None

    def _set_heat(self, on):
        self.state.heat_on = bool(on)
        self.hw.set_output(PIN_HEAT, self.state.heat_on)
        if self.state.heat_on and self.state.heat_on_since is None:
            self.state.heat_on_since = time.time()
        if not self.state.heat_on:
            self.state.heat_on_since = None

    # ---------- Automation ----------
    def _compute_next_light_change(self, force=False):
        tzname = self.tz_var.get().strip() or DEFAULT_TZ
        self.state.tz_name = tzname
        now = tz_now(tzname)
        start = now.replace(hour=7, minute=0, second=0, microsecond=0)  # 7:00 AM
        prof = PLANT_PROFILES[self.state.plant_type]
        on_hours = prof["light_on_hours"]
        on_end = start + timedelta(hours=on_hours)

        # Determine current and next change based on now
        if now < start:
            # Before 7 AM: light should be OFF; next change at 7 AM -> ON
            desired_on = False
            next_change = start
        elif start <= now < on_end:
            desired_on = True
            next_change = on_end
        else:
            desired_on = False
            # Next start is tomorrow 7 AM
            next_change = (start + timedelta(days=1))

        # Apply if not overridden
        if (not self.state.manual_override["light"]) or force:
            self._set_light(desired_on)

        self.state.next_light_change = next_change

    def _automation_tick(self):
        # Recompute light schedule and set next change
        self._compute_next_light_change()

        # Moisture -> pump logic
        if not self.state.manual_override["pump"]:
            prof = PLANT_PROFILES[self.state.plant_type]
            low = prof["low"]
            high = prof["high"]
            m = self.state.moisture_pct
            if m is not None:
                if not self.state.pump_on and (m < low) and self.state.water_ok:
                    self._set_pump(True)
                    self._event_log(f"Pump started: moisture {m:.1f}% < {low}%")
                if self.state.pump_on:
                    # Stop if threshold reached OR 10 minutes reached OR water goes LOW
                    elapsed = time.time() - (self.state.pump_started_at or time.time())
                    if (m >= high) or (elapsed >= PUMP_MAX_SECS) or (not self.state.water_ok):
                        reason = []
                        if m >= high: reason.append("threshold")
                        if elapsed >= PUMP_MAX_SECS: reason.append("10m")
                        if not self.state.water_ok: reason.append("water LOW")
                        self._set_pump(False)
                        self._event_log(f"Pump stopped: {', '.join(reason)}; moisture {m:.1f}%")

        # Heat mat logic with hysteresis + failsafe
        if not self.state.manual_override["heat"]:
            tf = self.state.temp_f
            if tf is not None:
                if (not self.state.heat_on) and (tf < HEAT_ON_F):
                    self._set_heat(True)
                    self._event_log(f"Heat ON: temp {tf:.1f}F < {HEAT_ON_F}F")
                elif self.state.heat_on and (tf > HEAT_OFF_F):
                    self._set_heat(False)
                    self._event_log(f"Heat OFF: temp {tf:.1f}F > {HEAT_OFF_F}F")

            # Failsafe: 4h continuous ON
            if self.state.heat_on and self.state.heat_on_since:
                if (time.time() - self.state.heat_on_since) >= (HEAT_FAILSAFE_MAX_HOURS * 3600):
                    self._set_heat(False)
                    self._event_log("Heat OFF: 4h failsafe")

    # ---------- Shutdown ----------
    def on_close(self):
        self._running = False
        try:
            self.hw.set_output(PIN_PUMP, False)
            self.hw.set_output(PIN_HEAT, False)
            self.hw.set_output(PIN_LIGHT, False)
        except Exception:
            pass
        self.hw.cleanup()
        self.destroy()

# ---------- main ----------
if __name__ == "__main__":
    try:
        app = App()
        app.mainloop()
    except KeyboardInterrupt:
        pass
