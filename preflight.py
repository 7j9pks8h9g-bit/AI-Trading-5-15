#!/usr/bin/env python3
"""Local preflight checks. Does not connect to Polymarket or place orders."""
import ast
import importlib.util
import os
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent
errors, warnings = [], []

if sys.version_info < (3, 12):
    errors.append(f"Python 3.12+ recommended; detected {sys.version.split()[0]}")

main_file = ROOT / "main.py"
try:
    ast.parse(main_file.read_text(encoding="utf-8"), filename=str(main_file))
    print("OK  main.py syntax")
except Exception as exc:
    errors.append(f"main.py syntax: {exc}")

for module in ("httpx", "websockets", "starlette", "uvicorn"):
    if importlib.util.find_spec(module) is None:
        errors.append(f"Missing dependency: {module}")
    else:
        print(f"OK  dependency: {module}")

keys = ("POLYMARKET_API_KEY", "POLYMARKET_API_SECRET", "POLYMARKET_API_PASSPHRASE")
missing = [k for k in keys if not os.getenv(k, "").strip()]
if missing:
    warnings.append("PolyBolt price feed credentials missing: " + ", ".join(missing))
else:
    print("OK  PolyBolt credential variables are present (values hidden)")

if os.getenv("DASHBOARD_PASSWORD", "").strip():
    print("OK  dashboard password is set")
else:
    warnings.append("DASHBOARD_PASSWORD is empty; set it before exposing the dashboard publicly")

live = os.getenv("LIVE_TRADING", "false").strip().lower() == "true"
if live:
    for key in ("POLYMARKET_PRIVATE_KEY", "POLYMARKET_WALLET_ADDRESS"):
        if not os.getenv(key, "").strip():
            errors.append(f"LIVE_TRADING=true but {key} is missing")
    if importlib.util.find_spec("polymarket") is None:
        errors.append("LIVE_TRADING=true but polymarket-client SDK is not installed")
    warnings.append("LIVE_TRADING is enabled. Keep it disarmed in the dashboard until paper tests are complete.")
else:
    print("OK  real-money trading is OFF")

for item in warnings:
    print("WARN", item)
for item in errors:
    print("ERROR", item)

if errors:
    raise SystemExit(1)
print("\nPreflight passed. This checks local configuration only; it does not verify API access or market availability.")
