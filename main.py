#!/usr/bin/env python3
"""
Polymarket 5m Signals
Open + Now = Chainlink via Polymarket RTDS (wss://ws-live-data.polymarket.com)
Signals are produced ONLY from fresh Chainlink ticks (that is what Polymarket settles on).
If the Chainlink feed goes stale the coin is paused and the websocket is reconnected automatically.
"""

import os
import re
import gzip
import hashlib
import urllib.parse
import urllib.request
import time
import math
import bisect
import json
from statistics import NormalDist
import base64
import secrets
import asyncio
import logging
from datetime import datetime, timezone
from typing import Dict, Optional, List
from collections import deque

import httpx
import websockets
from starlette.applications import Starlette
from starlette.responses import HTMLResponse, JSONResponse, Response
from starlette.middleware import Middleware
from starlette.middleware.base import BaseHTTPMiddleware
from starlette.routing import Route

SYMBOLS = [s.strip().upper() for s in os.getenv("SYMBOLS", "BTCUSDT,ETHUSDT,SOLUSDT,XRPUSDT,DOGEUSDT,BNBUSDT,HYPEUSDT").split(",")]
MIN_CONFIDENCE = float(os.getenv("MIN_CONFIDENCE", "0.78"))
WINDOW_SECONDS = 300
DASHBOARD_PASSWORD = os.getenv("DASHBOARD_PASSWORD", "").strip()
CONFIRM_AT = int(os.getenv("CONFIRM_AT", "125"))          # regular signal only after ~2 min
# Early signals (before CONFIRM_AT): only when the move is abnormally large for this coin's recent volatility.
# BOTH independent checks must agree: (1) counted reversals in the last hour, (2) random-walk model.
EARLY_ON = os.getenv("EARLY_SIGNALS", "true").strip().lower() == "true"
EARLY_FROM = int(os.getenv("EARLY_FROM", "40"))                       # seconds into the window
EARLY_MIN_LEAD_BPS = float(os.getenv("EARLY_MIN_LEAD_BPS", "5"))
EARLY_MAX_REVERSAL = float(os.getenv("EARLY_MAX_REVERSAL", "0.02"))   # max share of past intervals that reversed
EARLY_MIN_MODEL_P = float(os.getenv("EARLY_MIN_MODEL_P", "0.95"))
EARLY_MIN_SAMPLES = int(os.getenv("EARLY_MIN_SAMPLES", "300"))
EARLY_MIN_SPAN_MIN = int(os.getenv("EARLY_MIN_SPAN_MIN", "20"))       # minutes of recorded ticks required
PRICE_HISTORY_LEN = 60
# ---- 15-minute forecasts: the same analysis as for 5m, scaled to a 3x longer window ----
ENABLE_15M = os.getenv("ENABLE_15M", "true").strip().lower() == "true"
CONFIRM_AT_15 = int(os.getenv("CONFIRM_AT_15", str(CONFIRM_AT * 3)))             # 125 s -> 375 s
EARLY_FROM_15 = int(os.getenv("EARLY_FROM_15", str(EARLY_FROM * 3)))             # 40 s -> 120 s
EARLY_MIN_SPAN_MIN_15 = int(os.getenv("EARLY_MIN_SPAN_MIN_15", "40"))            # minutes of recorded ticks needed
BUILD_TAG = "2026-12-09-r26-hd-forecasts-1h-1d"
HISTORY_KEEP = int(os.getenv("HISTORY_KEEP", "200"))                             # signals kept / shown in the history
CALIB_CPS = (30, 60, 90, 120, 150, 180, 240)                                     # calibration checkpoints (5m window)
CALIB_FILE = os.getenv("CALIB_FILE", "calib.json")
CALIB_FILE_15 = os.getenv("CALIB_FILE_15", "calib15.json")
MIN_LEAD_BPS = float(os.getenv("MIN_LEAD_BPS", "10.0"))        # lead filter (was 8 in older versions)
MIN_MOM_SHORT = float(os.getenv("MIN_MOM_SHORT", "4.0"))        # short momentum confirmation
MIN_MOM_MED = float(os.getenv("MIN_MOM_MED", "2.5"))          # medium momentum confirmation

# Chainlink symbol map for RTDS
CHAINLINK_SYM = {
    "BTCUSDT": "btc/usd",
    "ETHUSDT": "eth/usd",
    "SOLUSDT": "sol/usd",
    "XRPUSDT": "xrp/usd",
    "DOGEUSDT": "doge/usd",
    "BNBUSDT": "bnb/usd",
    "HYPEUSDT": "hype/usd",
}
SYM_FROM_CL = {v: k for k, v in CHAINLINK_SYM.items()}

logging.basicConfig(level=logging.INFO, format="%(asctime)s | %(levelname)s | %(message)s")
logger = logging.getLogger(__name__)


class _RedactSecrets(logging.Filter):
    """httpx logs every request URL at INFO, and a Telegram URL contains the bot token: hide it in ALL log lines."""
    _pat = re.compile(r"(bot)\d{6,}:[A-Za-z0-9_-]{20,}")

    def filter(self, record: logging.LogRecord) -> bool:
        try:
            msg = record.getMessage()
            if "bot" in msg and self._pat.search(msg):
                record.msg = self._pat.sub(r"\1***", msg)
                record.args = ()
        except Exception:
            pass
        return True


for _h in logging.getLogger().handlers:
    _h.addFilter(_RedactSecrets())


class WindowState:
    def __init__(self, symbol: str, series_len: int = 400):
        self.symbol = symbol
        self.price_to_beat: Optional[float] = None
        self.window_start: Optional[datetime] = None
        self.prices: deque = deque(maxlen=PRICE_HISTORY_LEN)
        self.last_price: Optional[float] = None
        self.signal_sent: bool = False
        self.last_signal: Optional[dict] = None
        self.last_update: Optional[datetime] = None
        self.last_error: Optional[str] = None
        self.source: str = ""
        self.open_confirmed: bool = False  # True when open taken from Polymarket
        self.series: deque = deque(maxlen=series_len)  # (seconds_in_window, price) for chart
        self.early: Optional[dict] = None       # early (low-confidence) forecast made right at window start
        self.prev_tail: list = []                # last prices of the previous window (trend before the start)
        self.calib_done: set = set()             # calibration checkpoints already handled in this window
        self.calib_pending: list = []            # calibration samples waiting for the window result
        self.mkt_gate = None                     # (side, best ask) from the last market-price check
        self.mkt_gate_ts: float = 0.0
        self.blocked: Optional[dict] = None      # a signal was ready but the market had already priced it in
        self.fc_pending: list = []               # forecast samples of this window waiting for the real result
        self.open_final: bool = False            # the price to beat is settled (Polymarket's own number, unchanged for a few seconds)
        self.open_api: Optional[float] = None    # last value Polymarket returned for this window's open
        self.open_changed_at: Optional[float] = None
        self.open_log: list = []                 # [(seconds into the window, value)] every time Polymarket's number appeared / changed
        self.open_next_poll: float = 0.0
        self.open_est: Optional[float] = None    # our own 60 s TWAP before the start (what the rule defines), for comparison / fallback
        self.open_twap: Optional[float] = None   # Polymarket's official Chainlink 60 s TWAP stamped at the window start = the price to beat
        self.open_spot: Optional[float] = None   # the plain Chainlink price at the first tick of the window (what the bot used to use)
        self.value_sent: bool = False            # a "market is wrong" signal was already fired in this window
        self.value_entry: Optional[dict] = None
        self.val_gate = None                     # (side, best ask) from the last market-price check of the value scan
        self.val_gate_ts: float = 0.0

    def reset(self, price: float, start: datetime, source: str = ""):
        self.price_to_beat = price
        self.window_start = start
        self.prev_tail = list(self.prices)[-25:]
        self.early = None
        self.prices.clear()
        self.prices.append(price)
        self.series.clear()
        self.series.append((0.0, price))
        self.last_price = price
        self.signal_sent = False
        self.last_signal = None
        self.last_update = datetime.now(timezone.utc)
        self.last_error = None
        self.source = source
        self.open_confirmed = False
        self.calib_done = set()
        self.calib_pending = []
        self.mkt_gate = None
        self.mkt_gate_ts = 0.0
        self.blocked = None
        self.fc_pending = []
        self.value_sent = False
        self.value_entry = None
        self.val_gate = None
        self.val_gate_ts = 0.0
        self.open_final = False
        self.open_api = None
        self.open_changed_at = None
        self.open_log = []
        self.open_next_poll = 0.0
        self.open_est = None
        self.open_twap = None
        self.open_spot = None


class TF:
    """Parameters + state of one market timeframe (5m / 15m).
    The 5m profile reproduces the original behaviour exactly (lead_scale = 1, time scale = 1).
    Longer windows scale the lead thresholds with sqrt(time) and the timings linearly."""

    def __init__(self, key: str, seconds: int, variant: str, confirm_at: int, early_from: int,
                 early_min_span: int, calib_file: str):
        self.key = key
        self.seconds = seconds
        self.variant = variant                 # `variant` parameter of polymarket.com/api/crypto/crypto-price
        self.confirm_at = confirm_at
        self.early_from = early_from
        self.early_min_span = early_min_span
        k = seconds / 300.0
        self.time_scale = k
        self.lead_scale = math.sqrt(k)
        self.cps = tuple(int(round(c * k)) for c in CALIB_CPS)
        self.state: Dict[str, WindowState] = {s: WindowState(s, int(400 * k)) for s in SYMBOLS}
        self.signal_history: List[dict] = []
        self.early_history: List[dict] = []    # results of early forecasts (tracked separately from real signals)
        self.error: Optional[str] = None
        self.calib: deque = deque(maxlen=30000)   # [coin, cp, lead_bps, up(1/0), win(1/0), ask|None, mom_bps, unix_ts]
        self.calib_file = calib_file
        self.calib_saved_at = 0.0


TF5 = TF("5m", 300, "fiveminute", CONFIRM_AT, EARLY_FROM, EARLY_MIN_SPAN_MIN, CALIB_FILE)
TF15 = TF("15m", 900, os.getenv("PM_VARIANT_15", "fifteen"), CONFIRM_AT_15, EARLY_FROM_15, EARLY_MIN_SPAN_MIN_15, CALIB_FILE_15)
TFS: Dict[str, TF] = {"5m": TF5, "15m": TF15}

# the original (5m) names keep working
state = TF5.state
signal_history = TF5.signal_history
early_history = TF5.early_history


def _tf_from(request) -> TF:
    """?tf=15m selects the 15-minute profile; anything else = 5m."""
    return TFS.get((request.query_params.get("tf") or "5m").lower(), TF5)
live_chainlink: Dict[str, float] = {}  # symbol -> last chainlink price


def momentum_bps(prices: deque, lookback: int = 12) -> float:
    if len(prices) < lookback + 1:
        return 0.0
    return (prices[-1] - prices[-lookback]) / prices[-lookback] * 10000


def generate_signal(price_to_beat: float, current_price: float, seconds_passed: int, prices: deque, tf: Optional["TF"] = None,
                    min_t: Optional[int] = None) -> dict:
    """
    Multi-factor signal inspired by jury-style bots:
    - Judge 1: Lead vs priceToBeat (Chainlink open)
    - Judge 2: Short momentum (last ~12 ticks)
    - Judge 3: Medium momentum (last ~25 ticks)
    Only fire when majority agree + strong enough edge.
    """
    tf = tf or TF5
    if seconds_passed < (tf.confirm_at if min_t is None else min_t):
        return {"side": None, "confidence": 0.0, "reason": "too_early", "score": 0}

    lead_bps = ((current_price - price_to_beat) / price_to_beat) * 10000
    time_left = tf.seconds - seconds_passed
    abs_lead = abs(lead_bps)
    ls, k = tf.lead_scale, tf.time_scale          # both 1.0 for 5m
    min_lead = MIN_LEAD_BPS * ls

    if abs_lead < min_lead:
        return {"side": None, "confidence": 0.0, "reason": "too_small_lead", "score": 0, "lead_bps": round(lead_bps, 2)}

    mom_short = momentum_bps(prices, lookback=12)
    mom_med = momentum_bps(prices, lookback=25)

    side = "UP" if lead_bps > 0 else "DOWN"

    # Jury votes
    votes = 0
    # Judge 1: lead
    if abs_lead >= min_lead:
        votes += 1
    # Judge 2: short momentum same direction
    if (side == "UP" and mom_short >= MIN_MOM_SHORT) or (side == "DOWN" and mom_short <= -MIN_MOM_SHORT):
        votes += 1
    # Judge 3: medium momentum same direction
    if (side == "UP" and mom_med >= MIN_MOM_MED) or (side == "DOWN" and mom_med <= -MIN_MOM_MED):
        votes += 1

    if votes < 2:
        return {
            "side": None,
            "confidence": 0.0,
            "reason": f"jury_{votes}/3",
            "score": votes,
            "lead_bps": round(lead_bps, 2),
            "mom_short": round(mom_short, 2),
            "mom_med": round(mom_med, 2),
        }

    # Confidence curve: later + stronger lead = higher conf
    base = 0.72 + (votes - 2) * 0.06          # 2 votes → 0.72, 3 votes → 0.78
    lead_boost = min((abs_lead / ls) * 0.011, 0.14)
    time_boost = 0.0
    if time_left <= 45 * k:
        time_boost = 0.08
    elif time_left <= 70 * k:
        time_boost = 0.04

    confidence = min(base + lead_boost + time_boost, 0.96)

    return {
        "side": side,
        "confidence": round(confidence, 3),
        "lead_bps": round(lead_bps, 2),
        "time_left": time_left,
        "score": votes,
        "mom_short": round(mom_short, 2),
        "mom_med": round(mom_med, 2),
        "reason": f"jury_{votes}/3",
    }


def realized_sigma(series, max_pts: int = 80) -> Optional[float]:
    """Realized volatility per sqrt(second) from recent ticks (relative, drift-free)."""
    pts = list(series)[-max_pts:]
    if len(pts) < 8:
        return None
    s2, total = 0.0, 0.0
    for (t0, p0), (t1, p1) in zip(pts, pts[1:]):
        dt = t1 - t0
        if dt <= 0 or p0 <= 0 or p1 <= 0:
            continue
        r = math.log(p1 / p0)
        s2 += r * r
        total += dt
    if total <= 0:
        return None
    return max(math.sqrt(s2 / total), 3e-5)


def model_prob_up(open_px: Optional[float], price: float, t_now: float, series, T: Optional[float] = None) -> Optional[float]:
    """P(final 60s TWAP >= open) for a driftless random walk (idea: Black-Scholes style HFT bot, TWAP variant)."""
    ms = _model_ms(open_px, price, t_now, series, T)
    if ms is None:
        return None
    mean, std = ms
    z = (mean - open_px) / std
    return 0.5 * (1.0 + math.erf(z / math.sqrt(2.0)))


def _model_ms(open_px: Optional[float], price: float, t_now: float, series, T: Optional[float] = None):
    """(expected final TWAP, its standard deviation) under the driftless random walk, in price units."""
    if not open_px or not price:
        return None
    sig = realized_sigma(series)
    if sig is None:
        return None
    W, T = 60.0, float(T or WINDOW_SECONDS)
    sigma = sig * price
    if t_now <= T - W:
        a = (T - W) - t_now
        mean = price
        var = sigma * sigma * (a + W / 3.0)
    else:
        f = min(1.0, (t_now - (T - W)) / W)
        obs = [p for t, p in series if t >= T - W]
        m_obs = sum(obs) / len(obs) if obs else price
        r = max(T - t_now, 0.0)
        mean = f * m_obs + (1 - f) * price
        var = ((1 - f) ** 2) * sigma * sigma * (r / 3.0)
    var = max(var, (sigma * sigma) * 0.5)      # never claim certainty
    return mean, math.sqrt(var)


def fee_per_share(p: float) -> float:
    return PAPER_FEE_RATE * (p * (1 - p)) ** 2


def is_strong_signal(signal: dict) -> bool:
    if signal.get("side") is None:
        return False
    return signal.get("confidence", 0) >= MIN_CONFIDENCE and signal.get("score", 0) >= 2


def get_window_start_unix(tf: Optional[TF] = None) -> int:
    secs = tf.seconds if tf else WINDOW_SECONDS
    now = int(datetime.now(timezone.utc).timestamp())
    return now - (now % secs)


def get_current_window_start(tf: Optional[TF] = None) -> datetime:
    return datetime.fromtimestamp(get_window_start_unix(tf), tz=timezone.utc)


def twap_last_seconds(series, seconds: float = 60.0) -> Optional[float]:
    """Average of the ticks in the last `seconds` of the series (Polymarket settles on a 60s Chainlink TWAP)."""
    if not series:
        return None
    t_end = series[-1][0]
    pts = [p for t, p in series if t >= t_end - seconds]
    return sum(pts) / len(pts) if pts else None


def local_twap(symbol: str, t_end_unix: float, span: float = 60.0) -> Optional[float]:
    """Mean of the Chainlink ticks in [t_end - span, t_end): the rule Polymarket uses for the price to beat and the final price."""
    try:
        pts = [px for t, px in (cl_hist.get(symbol) or ()) if t_end_unix - span <= t < t_end_unix]
        if len(pts) < 15:
            return None
        times = [t for t, px in (cl_hist.get(symbol) or ()) if t_end_unix - span <= t < t_end_unix]
        if times[0] > t_end_unix - span + 12 or times[-1] < t_end_unix - 8:
            return None
        return sum(pts) / len(pts)
    except Exception:
        return None


def twap_final_minute(series, secs: int = WINDOW_SECONDS) -> Optional[float]:
    """Average of the ticks in the final minute of the window (t in [secs-60, secs])."""
    pts = [p for t, p in series if t >= secs - 60]
    return sum(pts) / len(pts) if len(pts) >= 5 else None


_pm_cool_until = 0.0     # monotonic time until which polymarket.com/api/crypto/crypto-price is left alone after an HTTP 429


def _pm_rate_limited(r) -> bool:
    """On HTTP 429 stop calling the endpoint for a while (it was hammered every 2 s per coin and answered 429 over and over)."""
    global _pm_cool_until
    if r.status_code != 429:
        return False
    try:
        wait = float(r.headers.get("retry-after", "10"))
    except Exception:
        wait = 10.0
    _pm_cool_until = time.monotonic() + min(max(wait, 8.0), 30.0)
    return True


async def fetch_polymarket_open(client: httpx.AsyncClient, symbol: str, start_unix: int, tf: Optional[TF] = None) -> Optional[float]:
    """Price to Beat straight from Polymarket (same endpoint the website uses)."""
    secs, variant = (tf.seconds, tf.variant) if tf else (WINDOW_SECONDS, "fiveminute")
    base = symbol.replace("USDT", "")
    start_iso = datetime.fromtimestamp(start_unix, tz=timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    end_iso = datetime.fromtimestamp(start_unix + secs, tz=timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    if time.monotonic() < _pm_cool_until:
        return None
    try:
        r = await client.get(
            "https://polymarket.com/api/crypto/crypto-price",
            params={
                "symbol": base,
                "eventStartTime": start_iso,
                "variant": variant,
                "endDate": end_iso,
            },
            timeout=3.0,
        )
        if _pm_rate_limited(r):
            return None
        if r.status_code == 200:
            val = r.json().get("openPrice")
            if val is not None:
                return float(val)
    except Exception as e:
        logger.debug(f"polymarket open fetch {symbol}: {e}")
    return None


async def fetch_polymarket_close(client: httpx.AsyncClient, symbol: str, start_unix: int, tf: Optional[TF] = None) -> Optional[float]:
    """Final price of a finished window straight from Polymarket."""
    secs, variant = (tf.seconds, tf.variant) if tf else (WINDOW_SECONDS, "fiveminute")
    base = symbol.replace("USDT", "")
    start_iso = datetime.fromtimestamp(start_unix, tz=timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    end_iso = datetime.fromtimestamp(start_unix + secs, tz=timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    if time.monotonic() < _pm_cool_until:
        return None
    try:
        r = await client.get(
            "https://polymarket.com/api/crypto/crypto-price",
            params={"symbol": base, "eventStartTime": start_iso, "variant": variant, "endDate": end_iso},
            timeout=3.0,
        )
        if _pm_rate_limited(r):
            return None
        if r.status_code == 200:
            val = r.json().get("closePrice")
            if val is not None:
                return float(val)
    except Exception as e:
        logger.debug(f"polymarket close fetch {symbol}: {e}")
    return None


# ====================== Smart entry: exchange prices, own statistics, order flow ======================
# All of this only FILTERS trades (per wallet, off by default) and is recorded next to every virtual trade so that it can be
# compared later. It never changes the signals themselves. Every check fails OPEN: no data = the trade is not blocked.
REF_ON = os.getenv("REF_FEED", "true").strip().lower() == "true"
REF_WS_URL = os.getenv("REF_WS_URL", "wss://ws-feed.exchange.coinbase.com")
REF_PRODUCTS = {"BTCUSDT": "BTC-USD", "ETHUSDT": "ETH-USD", "SOLUSDT": "SOL-USD", "XRPUSDT": "XRP-USD", "DOGEUSDT": "DOGE-USD"}
REF_TOL_BPS = float(os.getenv("REF_TOL_BPS", "1.5"))      # exchange may differ from Chainlink by this much before it counts
REF_MOM_BPS = float(os.getenv("REF_MOM_BPS", "3.0"))      # ... or move this much against the signal in the last 10 s
REF_STALE_SEC = 10.0
CALIB_FILTER_MIN_N = int(os.getenv("CALIB_FILTER_MIN_N", "60"))        # samples needed before the statistics may block a trade
CALIB_FILTER_MIN_PNL = float(os.getenv("CALIB_FILTER_MIN_PNL", "0"))   # cents per share
FLOW_WINDOW_SEC = int(os.getenv("FLOW_WINDOW_SEC", "90"))
FLOW_MIN_USD = float(os.getenv("FLOW_MIN_USD", "200"))
FLOW_MIN_SHARE = float(os.getenv("FLOW_MIN_SHARE", "0.40"))

CB_FALLBACK = os.getenv("COINBASE_FALLBACK", "true").strip().lower() == "true"
# While a fallback price feed (Coinbase) is used, its price sits a few bps away from Polymarket's Chainlink price. With BASIS_FIX the
# Polymarket open is used as the price to beat and our live price is scaled by (Polymarket open / our own mean at the window start),
# so "bps from open" stays comparable to what Polymarket will settle on.
CB_CARRY_SEC = float(os.getenv("CB_CARRY_SEC", "45"))
BASIS_FIX = os.getenv("BASIS_FIX", "true").strip().lower() == "true"
_REF_REV = {v: k for k, v in REF_PRODUCTS.items()}
ref_hist: Dict[str, deque] = {s_: deque(maxlen=3000) for s_ in SYMBOLS}      # (unix_ts, price), one tick per 0.5 s per coin
ref_diag = {"connected": False, "msgs": 0, "last_msg": 0.0, "error": None, "reconnects": 0}
_ref_last_store: Dict[str, float] = {}


def ref_handle(raw) -> bool:
    """Parse one Coinbase ticker message. Returns True if a price was stored."""
    try:
        msg = json.loads(raw)
        if not isinstance(msg, dict):
            return False
        if msg.get("type") == "match":
            # real trade: "side" is the MAKER side, so a maker sell = the taker bought
            sym_m = _REF_REV.get(msg.get("product_id"))
            if sym_m:
                vf_add(sym_m, time.time(), float(msg["size"]), float(msg["price"]), msg.get("side") == "sell", "matches")
                return True
            return False
        if msg.get("type") != "ticker":
            return False
        sym = _REF_REV.get(msg.get("product_id"))
        px = float(msg.get("price"))
        if not sym or px <= 0:
            return False
    except Exception:
        return False
    now = time.time()
    try:
        # fallback for volume: the ticker carries the last trade (taker side) when the matches channel is silent
        if msg.get("last_size") and now - vf_diag["last_match"].get(sym, 0.0) > 30.0:
            vf_add(sym, now, float(msg["last_size"]), px, msg.get("side") == "buy", "ticker")
    except Exception:
        pass
    ref_diag["msgs"] += 1
    ref_diag["last_msg"] = now
    if CB_FALLBACK and not pb_fresh(sym):
        # fallback price source (Coinbase spot) while PolyBolt is down; NOT identical to Polymarket's Chainlink price
        live_chainlink[sym] = px
        live_chainlink_ts[sym] = time.monotonic()
        h_ = cl_hist.setdefault(sym, deque(maxlen=2400))
        if not h_ or now >= h_[-1][0] + 0.3:
            h_.append((now, px))
        ref_diag["fallback_last"] = now
        # a quiet coin (e.g. DOGE) can go >15 s without a trade while the Coinbase connection is alive: its last price is still
        # current, so it is carried forward for up to CB_CARRY_SEC instead of pausing the coin
        for other in REF_PRODUCTS:
            if other != sym and not pb_fresh(other) and live_chainlink.get(other) is not None:
                if time.monotonic() - live_chainlink_ts.get(other, 0.0) < CB_CARRY_SEC:
                    live_chainlink_ts[other] = time.monotonic()
    if now - _ref_last_store.get(sym, 0.0) >= 0.5:
        _ref_last_store[sym] = now
        ref_hist[sym].append((now, px))
    return True


async def ref_session():
    async with websockets.connect(REF_WS_URL, ping_interval=20, close_timeout=5, open_timeout=10) as ws:
        await ws.send(json.dumps({"type": "subscribe", "product_ids": list(REF_PRODUCTS.values()), "channels": ["ticker", "matches"]}))
        ref_diag["connected"] = True
        ref_diag["error"] = None
        last = time.monotonic()
        while True:
            try:
                raw = await asyncio.wait_for(ws.recv(), timeout=10.0)
            except asyncio.TimeoutError:
                raw = None
            if raw is not None and ref_handle(raw):
                last = time.monotonic()
            if time.monotonic() - last > 40:
                raise RuntimeError("no exchange prices for 40s")


async def ref_loop():
    delay = 3.0
    while True:
        try:
            await ref_session()
            delay = 3.0
        except asyncio.CancelledError:
            raise
        except Exception as e:
            ref_diag["connected"] = False
            ref_diag["error"] = repr(e)[:150]
            ref_diag["reconnects"] += 1
            logger.warning(f"exchange feed reconnect in {delay:.0f}s: {e!r}")
        await asyncio.sleep(delay)
        delay = min(delay * 2, 30.0)


def ref_price_at(symbol: str, ts: float, tol: float = 15.0) -> Optional[float]:
    """Exchange price at (the last tick at or before) ts; None if we have nothing close enough."""
    for t, px in reversed(ref_hist.get(symbol) or ()):
        if t <= ts:
            return px if ts - t <= tol else None
    return None


def ref_info(symbol: str, side: Optional[str], start_unix: int) -> Optional[dict]:
    """Does the exchange price agree with the signal? lead = move since window start, mom10 = last 10 seconds."""
    try:
        h = ref_hist.get(symbol)
        if not REF_ON or not h or side not in ("UP", "DOWN"):
            return None
        now = time.time()
        t_last, p_last = h[-1]
        if now - t_last > REF_STALE_SEC:
            return None
        p_open = ref_price_at(symbol, start_unix)
        p_10 = ref_price_at(symbol, now - 10.0)
        lead = (p_last / p_open - 1.0) * 1e4 if p_open else None
        mom = (p_last / p_10 - 1.0) * 1e4 if p_10 else None
        sgn = 1.0 if side == "UP" else -1.0
        bad = []
        if lead is not None and sgn * lead < -REF_TOL_BPS:
            bad.append(f"біржа {lead:+.1f} bps від open")
        if mom is not None and sgn * mom < -REF_MOM_BPS:
            bad.append(f"біржа {mom:+.1f} bps за 10 с проти сигналу")
        return {"ok": not bad, "lead_bps": round(lead, 1) if lead is not None else None,
                "mom10_bps": round(mom, 1) if mom is not None else None, "reason": "; ".join(bad)}
    except Exception:
        return None


def calib_edge(seconds_passed: float, abs_lead: float, tf: Optional[TF] = None) -> Optional[dict]:
    """What our own recorded history says for this second of the window and this size of lead:
    average real result per share (after fee) of buying the leading side at the price it really had."""
    try:
        tf = tf or TF5
        if not tf.calib:
            return None
        cp = min(tf.cps, key=lambda c: abs(c - seconds_passed))
        thr = max([t for t in CALIB_THRS if t <= abs_lead] or [0.0])
        n = na = 0
        wins = 0
        sp = 0.0
        for coin, c, lead, up, win, ask, mom, ts in tf.calib:
            if c != cp or abs(lead) < thr:
                continue
            n += 1
            wins += win
            if ask is not None and 0 < ask < 1:
                na += 1
                sp += (1.0 if win else 0.0) - ask - fee_per_share(ask)
        if not na:
            return None
        return {"cp": cp, "thr": int(thr), "n": n, "n_ask": na, "wr": round(wins / n * 100, 1), "pnl": round(sp / na * 100, 2)}
    except Exception:
        return None


# A "stat" signal is the normal signal rules (lead + momentum + jury 2/3) applied BEFORE the usual confirmation second, and
# only when our own recorded history proves that this exact second and lead size is profitable: at least STAT_EARLY_MIN_N
# samples and a LOWER confidence bound of the average result per share (after fee) above STAT_EARLY_MIN_PNL cents.
# No proof (not enough data / not profitable) = it simply waits for the normal signal, so nothing is lost.
STAT_EARLY_ON = os.getenv("STAT_EARLY", "true").strip().lower() == "true"
STAT_EARLY_MIN_N = int(os.getenv("STAT_EARLY_MIN_N", "80"))
STAT_EARLY_Z = float(os.getenv("STAT_EARLY_Z", "1.28"))              # 1.28 = 90% one-sided confidence
STAT_EARLY_MIN_PNL = float(os.getenv("STAT_EARLY_MIN_PNL", "1.0"))   # cents per share, lower bound
STAT_BANDS = (10.0, 15.0, 20.0, 30.0)                                # lead bands in bps (scaled for longer windows)
_edge_tab: Dict[str, tuple] = {}


def _edge_table(tf: TF) -> dict:
    """{(checkpoint second, lead band): stats} built from the recorded calibration samples (cached for 20 s)."""
    now = time.time()
    c = _edge_tab.get(tf.key)
    if c and now - c[0] < 20.0:
        return c[1]
    acc: Dict[tuple, list] = {}
    for _coin, cp, lead, _up, win, ask, _mom, _ts in tf.calib:
        a = abs(lead)
        band = None
        for b in STAT_BANDS:
            if a >= b * tf.lead_scale:
                band = b
        if band is None or ask is None or not (0 < ask < 1):
            continue
        r = (1.0 if win else 0.0) - ask - fee_per_share(ask)
        e = acc.setdefault((cp, band), [0, 0.0, 0.0, 0])
        e[0] += 1
        e[1] += r
        e[2] += r * r
        e[3] += 1 if win else 0
    tab = {}
    for k, (n, sm, sq, w) in acc.items():
        mean = sm / n
        se = math.sqrt(max(sq / n - mean * mean, 0.0) / n)
        tab[k] = {"n": n, "pnl": round(mean * 100, 2), "lb": round((mean - STAT_EARLY_Z * se) * 100, 2), "wr": round(w / n * 100, 1)}
    _edge_tab[tf.key] = (now, tab)
    return tab


def stat_early_signal(symbol: str, ws: "WindowState", price: float, seconds_passed: int, tf: TF) -> Optional[dict]:
    try:
        if not STAT_EARLY_ON or not tf.calib or ws.price_to_beat is None:
            return None
        cps = [c for c in tf.cps if c <= seconds_passed]
        if not cps or seconds_passed - cps[-1] > 30 * tf.time_scale:
            return None
        cp = cps[-1]
        sig = generate_signal(ws.price_to_beat, price, seconds_passed, ws.prices, tf, min_t=0)
        if sig.get("side") is None or sig.get("score", 0) < 2:
            return None
        lead = abs(sig.get("lead_bps") or 0.0)
        band = None
        for b in STAT_BANDS:
            if lead >= b * tf.lead_scale:
                band = b
        cell = _edge_table(tf).get((cp, band)) if band is not None else None
        if not cell or cell["n"] < STAT_EARLY_MIN_N or cell["lb"] < STAT_EARLY_MIN_PNL:
            return None
        r = ref_info(symbol, sig["side"], int(ws.window_start.timestamp()))
        if r and not r.get("ok", True):
            return None
        sig["stat_edge"] = {"cp": cp, "band": band, "n": cell["n"], "wr": cell["wr"], "pnl": cell["pnl"], "lb": cell["lb"]}
        return sig
    except Exception as e:
        logger.debug(f"stat early: {e}")
        return None


# ---- Accuracy gate: a normal / early signal is released only if OUR OWN recorded history says that this exact situation
# (checkpoint second + lead band) really was right often enough. No / too little history = the signal passes unchanged.
ACC_GATE = os.getenv("ACC_GATE", "on").strip().lower() in ("on", "1", "true", "yes")
ACC_MIN_WR = float(os.getenv("ACC_MIN_WR", "85"))        # percent: recorded win rate needed for this second + lead size
ACC_MIN_N = int(os.getenv("ACC_MIN_N", "40"))            # at least this many recorded cases in the cell
ACC_MODE = os.getenv("ACC_MODE", "wr").strip().lower()   # "wr": recorded win rate >= ACC_MIN_WR; "lb": LOWER BOUND of the win rate >= ACC_MIN_WR (honest with small n); "ev": recorded profit proof
ACC_MIN_LB = float(os.getenv("ACC_MIN_LB", "0"))         # ev mode: lower bound of recorded result per share, cents, must be >= this
acc_diag = {"on": ACC_GATE, "mode": ACC_MODE, "min_wr": ACC_MIN_WR, "min_lb": ACC_MIN_LB, "min_n": ACC_MIN_N, "passed": 0, "blocked": 0, "no_data": 0, "last_block": None}


def wilson_lo_pct(wr_pct: float, n: int, z: float = 1.645) -> float:
    """Lower bound (90%, one-sided 95%) of a measured win rate, in percent: with few cases the bound is low, with many it approaches the rate."""
    if n <= 0:
        return 0.0
    p = wr_pct / 100.0
    d = 1 + z * z / n
    c = p + z * z / (2 * n)
    a = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n))
    return max(0.0, (c - a) / d) * 100.0


def acc_cell(tf: TF, seconds_passed: int, lead_abs: float) -> Optional[dict]:
    """Recorded stats {n, wr, pnl, lb} for the checkpoint at/below this second and the lead band; None if unknown."""
    try:
        cps = [c for c in tf.cps if c <= seconds_passed]
        if not cps or not tf.calib:
            return None
        band = None
        for b in STAT_BANDS:
            if lead_abs >= b * tf.lead_scale:
                band = b
        if band is None:
            return None
        return _edge_table(tf).get((cps[-1], band))
    except Exception:
        return None


def _to_ts(v) -> float:
    if v is None:
        return 0.0
    try:
        x = float(v)
    except Exception:
        try:
            return datetime.fromisoformat(str(v).replace("Z", "+00:00")).timestamp()
        except Exception:
            return 0.0
    return x / 1000.0 if x > 1e11 else x


async def flow_check(client: httpx.AsyncClient, coin: str, side: str, start_unix: int, tf: Optional[TF] = None) -> Optional[dict]:
    """Who is buying this 5m market right now: share of the last FLOW_WINDOW_SEC seconds of BUY volume that went to our side."""
    try:
        meta = await paper_market_meta(client, f"{coin.lower()}-updown-{tf.key if tf else '5m'}-{start_unix}")
        if not meta or not meta[0]:
            return None
        cid, tmap = meta
        r = await client.get("https://data-api.polymarket.com/v2/trades",
                             params={"condition": cid, "limit": 500, "taker_only": "false"}, timeout=5.0)
        if r.status_code != 200:
            return None
        body = r.json()
        rows = body.get("data") if isinstance(body, dict) else body
        if not isinstance(rows, list):
            return None
        now = time.time()
        buy = {"Up": 0.0, "Down": 0.0}
        for t in rows:
            if not isinstance(t, dict) or str(t.get("side", "")).upper() != "BUY":
                continue
            ts = _to_ts(t.get("timestamp") or t.get("created_at") or t.get("createdAt"))
            if not ts or now - ts > FLOW_WINDOW_SEC:
                continue
            outcome = t.get("outcome")
            if outcome not in ("Up", "Down"):
                outcome = tmap.get(str(t.get("token_id") or t.get("asset") or t.get("assetId") or t.get("asset_id") or ""))
            if outcome not in ("Up", "Down"):
                continue
            try:
                buy[outcome] += float(t.get("size")) * float(t.get("price"))
            except Exception:
                continue
        total = buy["Up"] + buy["Down"]
        mine = buy["Up"] if side == "UP" else buy["Down"]
        return {"usd": round(total, 0), "share": round(mine / total, 3) if total > 0 else None}
    except Exception as e:
        logger.warning(f"flow_check failed: {e}")
        return None


def build_entry_ctx(symbol: str, side: str, start_unix: int, seconds_passed: float, abs_lead: float, tf: Optional[TF] = None) -> dict:
    """Everything the wallets may want to know about this signal (no network, never raises)."""
    ctx: dict = {}
    try:
        ctx["ref"] = ref_info(symbol, side, start_unix)
        ctx["calib"] = calib_edge(seconds_passed, abs_lead, tf)
        vs = vol_state.get(symbol) or {}
        ctx["vol"] = {"active": bool(vs.get("active")), "level": int(vs.get("level") or 0), "ratio": vs.get("ratio")}
    except Exception as e:
        logger.warning(f"entry ctx failed: {e}")
    return ctx


def _smart_skip_reason(w: dict, ctx: dict) -> Optional[str]:
    """The reason this wallet should NOT take the trade according to its 'smart entry' switches (None = go ahead)."""
    if w.get("use_calib"):
        c = ctx.get("calib")
        if c and c["n_ask"] >= CALIB_FILTER_MIN_N and c["pnl"] < CALIB_FILTER_MIN_PNL:
            return (f"статистика: на {c['cp']} с при відриві ≥{c['thr']} bps історично {c['pnl']:+.1f}¢ на акцію "
                    f"(WR {c['wr']:.0f}%, {c['n_ask']} випадків)")
    if w.get("use_ref"):
        r = ctx.get("ref")
        if r and not r.get("ok", True):
            return "біржі проти: " + (r.get("reason") or "розбіжність")
    if w.get("use_flow"):
        f = ctx.get("flow")
        if f and f.get("share") is not None and f["usd"] >= FLOW_MIN_USD and f["share"] < FLOW_MIN_SHARE:
            return f"потік проти: лише {f['share']*100:.0f}% купівель за наш бік (${f['usd']:.0f} за {FLOW_WINDOW_SEC} с)"
    if w.get("vol_guard"):
        v = ctx.get("vol") or {}
        if v.get("active") and v.get("level", 0) >= 2:
            return f"висока волатильність ({VOL_LEVELS.get(v['level'], '')}, ×{(v.get('ratio') or 0):.1f})"
    return None


def _ind_summary(ctx: dict) -> dict:
    """Compact indicators stored with a virtual trade (shown in the list, used for later comparison)."""
    out = {}
    r, c, f, v = ctx.get("ref"), ctx.get("calib"), ctx.get("flow"), ctx.get("vol")
    if r and r.get("lead_bps") is not None:
        out["ref"] = r["lead_bps"]
    if c:
        out["stat"] = c["pnl"]
    if f and f.get("share") is not None:
        out["flow"] = round(f["share"] * 100)
    if v and v.get("ratio") is not None:
        out["vol"] = round(v["ratio"], 1)
    return out


# ====================== Virtual (paper) trading: 3 independent wallets ======================
PAPER_FILE = os.getenv("PAPER_FILE", "paper_state.json")
PAPER_FEE_RATE = 0.25      # approx. Polymarket crypto taker fee: fee = shares * 0.25 * (p*(1-p))**2
PAPER_COINS = ["BTC", "ETH", "SOL", "XRP", "DOGE", "BNB", "HYPE"]
PAPER_DEFAULT_ON = ("BTC", "ETH", "SOL", "XRP")
PAPER_MODEL_HAIRCUT = 0.02   # safety haircut on the model probability
PAPER_KELLY_CAP = 0.10       # never stake more than 10% of balance
PAPER_N = 3                  # number of virtual wallets (each has its own settings, balance and history)

# ====================== Crypto futures paper trading (5m / 15m DOWN signals) ======================
FUTURES_FILE = os.getenv("FUTURES_FILE", "futures_paper_state.json")
FUTURES_COINS = ["BTC", "ETH", "SOL", "XRP", "DOGE", "BNB", "HYPE"]
FUTURES_PERIODS = {"5m": 300, "15m": 900}  # period key -> seconds
futures_paper = {
    "enabled": True,
    "balance": 30.0,
    "initial_balance": 30.0,
    "margin": 30.0,
    "leverage": 100.0,
    "periods": ["5m"],          # which signal windows open a SHORT (user can enable several)
    "coins": {c: True for c in FUTURES_COINS},
    "trades": [],
    "next_id": 1,
    "opened_windows": [],
}

def futures_save():
    try:
        tmp = FUTURES_FILE + ".tmp"
        with open(tmp, "w") as f:
            json.dump(futures_paper, f)
        os.replace(tmp, FUTURES_FILE)
    except Exception as e:
        logger.warning(f"futures paper save failed: {e}")

def futures_load():
    try:
        with open(FUTURES_FILE) as f:
            d = json.load(f)
        if isinstance(d, dict):
            for k in ("enabled", "balance", "initial_balance", "margin", "leverage",
                      "trades", "next_id", "opened_windows", "periods"):
                if k in d:
                    futures_paper[k] = d[k]
            futures_paper["coins"] = {c: bool((d.get("coins") or {}).get(c, True)) for c in FUTURES_COINS}
            # normalize periods
            raw = futures_paper.get("periods") or ["5m"]
            if isinstance(raw, str):
                raw = [raw]
            futures_paper["periods"] = [p for p in raw if p in FUTURES_PERIODS] or ["5m"]
            # migrate / repair open trades so they close on the intended window
            now = time.time()
            user_periods = set(futures_paper["periods"])
            for t in futures_paper.get("trades") or []:
                if t.get("status") != "open":
                    # still fill missing fields on closed trades for display
                    if "period" not in t:
                        try:
                            dur = int(t.get("closes_at", 0)) - int(t.get("window_start", 0))
                        except Exception:
                            dur = 900
                        t["period"] = "5m" if 250 <= dur <= 350 else "15m"
                        t["period_sec"] = FUTURES_PERIODS[t["period"]]
                    continue
                # open trade: decide period
                if "period" not in t or t["period"] not in FUTURES_PERIODS:
                    # Prefer user's currently enabled periods (especially 5m if only that is on)
                    if "5m" in user_periods and "15m" not in user_periods:
                        t["period"] = "5m"
                    elif "15m" in user_periods and "5m" not in user_periods:
                        t["period"] = "15m"
                    else:
                        try:
                            dur = int(t.get("closes_at", 0)) - int(t.get("window_start", 0))
                        except Exception:
                            dur = 900
                        t["period"] = "5m" if 250 <= dur <= 350 else "15m"
                t["period_sec"] = FUTURES_PERIODS[t["period"]]
                # ALWAYS recalculate closes_at from window_start + period_sec
                # (old code hard-coded +900 even when UI said 5m)
                ws = int(t.get("window_start") or t.get("opened_at") or now)
                t["window_start"] = ws
                t["closes_at"] = ws + t["period_sec"]
                # safety: if already open longer than period + 2 min from opened_at, force close soon
                opened_at = int(t.get("opened_at") or ws)
                if now - opened_at > t["period_sec"] + 120:
                    t["closes_at"] = int(now)  # close on next settle
            futures_save()  # persist migration so next boot is clean
    except FileNotFoundError:
        pass
    except Exception as e:
        logger.warning(f"futures paper load failed: {e}")

def futures_open_short(coin: str, entry: float, start_unix: int, period: str = "15m"):
    """Open a paper SHORT on a DOWN signal for the given period (5m or 15m)."""
    p = futures_paper
    period = period if period in FUTURES_PERIODS else "15m"
    period_sec = FUTURES_PERIODS[period]
    key = f"{coin}:{start_unix}:{period}"
    if not p["enabled"] or not p["coins"].get(coin, False) or entry <= 0:
        return
    if period not in (p.get("periods") or []):
        return
    if key in p["opened_windows"]:
        return
    # one open position per coin (any period) at a time — keeps margin simple
    if any(t["status"] == "open" and t["coin"] == coin for t in p["trades"]):
        return
    margin = min(float(p["margin"]), float(p["balance"]))
    if margin <= 0:
        return
    lev = max(1.0, min(125.0, float(p["leverage"])))
    notional = margin * lev
    qty = notional / entry
    # SHORT liquidation roughly at entry * (1 + 1/lev - maintenance)
    liq = round(entry * (1.0 + max(0.001, 1.0 / lev - 0.005)), 8)
    now = int(time.time())
    # close at the end of the signal window the trade was opened in
    closes_at = int(start_unix) + period_sec
    p["balance"] = round(p["balance"] - margin, 8)
    p["trades"].insert(0, {
        "id": p["next_id"],
        "coin": coin,
        "side": "SHORT",
        "period": period,
        "period_sec": period_sec,
        "entry": entry,
        "mark": entry,
        "margin": margin,
        "leverage": lev,
        "notional": notional,
        "qty": qty,
        "liq_price": liq,
        "window_start": int(start_unix),
        "opened_at": now,
        "closes_at": closes_at,
        "status": "open",
        "pnl": 0.0,
        "unrealized_pnl": 0.0,
    })
    p["next_id"] += 1
    p["opened_windows"].append(key)
    p["opened_windows"] = p["opened_windows"][-500:]
    futures_save()
    logger.info(
        f"FUTURES PAPER SHORT {coin} {period} entry={entry} margin={margin} lev={lev}x "
        f"closes_at={closes_at} (in {max(0, closes_at - now)}s)"
    )

def futures_mark_and_settle():
    """Mark open positions to live Chainlink price and close when window ends or liquidated."""
    p = futures_paper
    now = time.time()
    changed = False
    for t in p["trades"]:
        if t["status"] != "open":
            continue
        # ensure period / period_sec / closes_at are consistent
        if t.get("period") not in FUTURES_PERIODS:
            t["period"] = "5m" if "5m" in (p.get("periods") or ["5m"]) else "15m"
        t["period_sec"] = FUTURES_PERIODS[t["period"]]
        ws = int(t.get("window_start") or t.get("opened_at") or now)
        # correct closes_at if it was left at the old hard-coded +900
        expected_close = ws + t["period_sec"]
        if abs(float(t.get("closes_at") or 0) - expected_close) > 30:
            t["closes_at"] = expected_close
            changed = True
        # hard safety: never keep a position open longer than period + 3 min from opened_at
        opened_at = int(t.get("opened_at") or ws)
        stale_limit = opened_at + t["period_sec"] + 180
        px = live_chainlink.get(t["coin"] + "USDT")
        if px and px > 0:
            t["mark"] = float(px)
        # always recompute unrealized from current mark (keep last mark if feed is briefly stale)
        mark = float(t.get("mark") or t["entry"])
        if mark <= 0:
            t["unrealized_pnl"] = 0.0
            # still allow time-based close even without a mark
            if now >= float(t["closes_at"]) or now >= stale_limit:
                t["exit"] = float(t.get("entry") or 0)
                t["pnl"] = 0.0
                t["status"] = "flat"
                t["closed_at"] = int(now)
                p["balance"] = round(p["balance"] + t["margin"], 8)
                changed = True
                logger.info(f"FUTURES PAPER CLOSE {t['coin']} {t.get('period','?')} status=flat (no mark)")
            continue
        raw = (t["entry"] - mark) / t["entry"] * t["notional"]
        liq = float(t.get("liq_price") or (t["entry"] * (1.0 + 1.0 / t["leverage"])))
        liquidated = mark >= liq
        t["unrealized_pnl"] = round(-t["margin"] if liquidated else max(-t["margin"], raw), 4)
        should_close = liquidated or now >= float(t["closes_at"]) or now >= stale_limit
        if should_close:
            pnl = -t["margin"] if liquidated else max(-t["margin"], raw)
            t["exit"] = liq if liquidated else mark
            t["pnl"] = round(pnl, 4)
            t["status"] = "liquidated" if liquidated else ("win" if pnl > 0 else ("loss" if pnl < 0 else "flat"))
            t["closed_at"] = int(now)
            p["balance"] = round(p["balance"] + t["margin"] + pnl, 8)
            changed = True
            logger.info(
                f"FUTURES PAPER CLOSE {t['coin']} {t.get('period','?')} status={t['status']} "
                f"pnl={t['pnl']} exit={t['exit']} reason={'liq' if liquidated else 'time'}"
            )
    if changed:
        futures_save()

def futures_payload():
    futures_mark_and_settle()
    p = futures_paper
    closed = [t for t in p["trades"] if t["status"] != "open"]
    opened = [t for t in p["trades"] if t["status"] == "open"]
    unreal = sum(float(t.get("unrealized_pnl", 0)) for t in opened)
    reserved = sum(float(t["margin"]) for t in opened)
    return {
        "config": {
            k: p[k] for k in ("enabled", "margin", "leverage", "coins", "balance", "initial_balance", "periods")
        },
        "account": {
            "balance": round(p["balance"], 2),
            "equity": round(p["balance"] + reserved + unreal, 2),
            "available": round(p["balance"], 2),
            "unrealized": round(unreal, 2),
            "realized": round(sum(float(t.get("pnl", 0)) for t in closed), 2),
            "open": len(opened),
            "closed": len(closed),
        },
        "trades": p["trades"][:100],
    }


# ====================== 1H / 1D forecasts (Binance closed candles + Chainlink live price) ======================
# Separate from Polymarket 5m/15m. Model: EMA crossover + RSI + candle impulse on closed klines.
# Live price shown from the same Chainlink feed as 5m when available.
HD_COINS = ["BTC", "ETH", "SOL", "XRP", "DOGE", "BNB", "HYPE"]
HD_INTERVAL = {"1h": "1h", "1d": "1d"}
_hd_cache: Dict[str, dict] = {}  # key "coin:tf" -> {ts, payload}
_hd_cache_ttl = {"1h": 60, "1d": 180}


def _ema(values: List[float], period: int) -> List[Optional[float]]:
    out: List[Optional[float]] = [None] * len(values)
    if len(values) < period or period < 1:
        return out
    k = 2.0 / (period + 1)
    s = sum(values[:period]) / period
    out[period - 1] = s
    for i in range(period, len(values)):
        s = values[i] * k + s * (1 - k)
        out[i] = s
    return out


def _rsi(closes: List[float], period: int = 14) -> Optional[float]:
    if len(closes) < period + 1:
        return None
    gains, losses = [], []
    for i in range(1, len(closes)):
        d = closes[i] - closes[i - 1]
        gains.append(max(d, 0.0))
        losses.append(max(-d, 0.0))
    if len(gains) < period:
        return None
    avg_g = sum(gains[-period:]) / period
    avg_l = sum(losses[-period:]) / period
    if avg_l <= 1e-12:
        return 100.0
    rs = avg_g / avg_l
    return 100.0 - (100.0 / (1.0 + rs))


async def _fetch_binance_klines(client: httpx.AsyncClient, symbol: str, interval: str, limit: int = 120) -> List[dict]:
    """Closed Binance Spot klines. symbol like BTCUSDT."""
    url = "https://api.binance.com/api/v3/klines"
    r = await client.get(url, params={"symbol": symbol, "interval": interval, "limit": limit}, timeout=12.0)
    r.raise_for_status()
    rows = r.json()
    out = []
    now_ms = int(time.time() * 1000)
    for row in rows:
        # skip the still-open candle
        close_time = int(row[6])
        if close_time >= now_ms:
            continue
        out.append({
            "open": float(row[1]),
            "high": float(row[2]),
            "low": float(row[3]),
            "close": float(row[4]),
            "volume": float(row[5]),
            "close_time": close_time,
        })
    return out


def _hd_signal_from_klines(klines: List[dict]) -> dict:
    """EMA(9/21) + RSI(14) + last-candle impulse → UP / DOWN / WAIT."""
    if len(klines) < 30:
        return {"side": "WAIT", "confidence": 0, "rsi": None, "reason": "мало свічок"}
    closes = [k["close"] for k in klines]
    ema_f = _ema(closes, 9)
    ema_s = _ema(closes, 21)
    rsi = _rsi(closes, 14)
    if ema_f[-1] is None or ema_s[-1] is None or rsi is None:
        return {"side": "WAIT", "confidence": 0, "rsi": rsi, "reason": "індикатори не готові"}

    last = klines[-1]
    prev = klines[-2]
    impulse_bps = (last["close"] - prev["close"]) / prev["close"] * 10000.0
    trend_up = ema_f[-1] > ema_s[-1]
    trend_dn = ema_f[-1] < ema_s[-1]
    # previous bar crossover hint
    cross_up = ema_f[-2] is not None and ema_s[-2] is not None and ema_f[-2] <= ema_s[-2] and ema_f[-1] > ema_s[-1]
    cross_dn = ema_f[-2] is not None and ema_s[-2] is not None and ema_f[-2] >= ema_s[-2] and ema_f[-1] < ema_s[-1]

    score = 0.0
    if trend_up:
        score += 1.0
    if trend_dn:
        score -= 1.0
    if cross_up:
        score += 0.8
    if cross_dn:
        score -= 0.8
    if rsi >= 55:
        score += 0.5
    elif rsi <= 45:
        score -= 0.5
    if rsi >= 70:
        score -= 0.3  # overbought caution for UP
    if rsi <= 30:
        score += 0.3  # oversold support for UP bias dampened for DOWN
    if impulse_bps > 15:
        score += 0.4
    elif impulse_bps < -15:
        score -= 0.4

    conf = min(95, int(round(abs(score) / 3.0 * 100)))
    if abs(score) < 0.9 or conf < 35:
        side = "WAIT"
        conf = 0
    elif score > 0:
        side = "UP"
    else:
        side = "DOWN"

    return {
        "side": side,
        "confidence": conf if side != "WAIT" else 0,
        "rsi": round(rsi, 1),
        "ema_fast": round(ema_f[-1], 6),
        "ema_slow": round(ema_s[-1], 6),
        "impulse_bps": round(impulse_bps, 1),
        "close": last["close"],
        "reason": "",
    }


async def hd_forecasts(tf: str = "1h") -> dict:
    """Build 1h or 1d forecast cards for all HD_COINS."""
    tf = "1d" if tf == "1d" else "1h"
    interval = HD_INTERVAL[tf]
    ttl = _hd_cache_ttl[tf]
    now = time.time()
    results = []
    async with httpx.AsyncClient(headers={"User-Agent": "Mozilla/5.0"}) as client:
        for coin in HD_COINS:
            key = f"{coin}:{tf}"
            cached = _hd_cache.get(key)
            if cached and now - cached["ts"] < ttl:
                results.append(cached["payload"])
                continue
            symbol = coin + "USDT"
            try:
                kl = await _fetch_binance_klines(client, symbol, interval, limit=120)
                sig = _hd_signal_from_klines(kl)
                # live price from same Chainlink feed as 5m when fresh
                cl = live_chainlink.get(symbol)
                cl_ts = live_chainlink_ts.get(symbol)
                cl_ok = cl is not None and cl_ts is not None and (time.monotonic() - cl_ts) < CL_FRESH_SEC
                payload = {
                    "coin": coin,
                    "tf": tf,
                    "side": sig["side"],
                    "confidence": sig["confidence"],
                    "rsi": sig.get("rsi"),
                    "impulse_bps": sig.get("impulse_bps"),
                    "close": sig.get("close"),  # last closed candle
                    "price": float(cl) if cl_ok else sig.get("close"),
                    "price_source": "chainlink" if cl_ok else "binance_close",
                    "error": None,
                }
            except Exception as e:
                payload = {
                    "coin": coin,
                    "tf": tf,
                    "side": "WAIT",
                    "confidence": 0,
                    "rsi": None,
                    "impulse_bps": None,
                    "close": None,
                    "price": None,
                    "price_source": None,
                    "error": "Дані тимчасово недоступні",
                }
                logger.warning(f"hd forecast {coin} {tf}: {e}")
            _hd_cache[key] = {"ts": now, "payload": payload}
            results.append(payload)
    return {
        "tf": tf,
        "updated": datetime.now(timezone.utc).isoformat(),
        "items": results,
        "note": "Прогноз за закритими свічками Binance Spot (EMA, RSI, імпульс). Поточна ціна — Chainlink (той самий feed, що 5/15), якщо свіжий; інакше close останньої свічки. Не Polymarket UP/DOWN.",
    }


async def api_hd_forecast(request):
    tf = (request.query_params.get("tf") or "1h").lower()
    if tf not in ("1h", "1d"):
        tf = "1h"
    return JSONResponse(await hd_forecasts(tf))


def _paper_default(name: str = "") -> dict:
    return {
        "name": name,
        "enabled": False,
        "deposit": 1000.0,
        "balance": 1000.0,
        "stake_mode": "usd",      # "usd" = fixed $ (default), "pct" = % of account, "kelly" = fractional Kelly (% of full Kelly)
        "stake_value": 10.0,
        "min_edge": 0.0,          # % ; 0 = filter off
        "min_price": 0,           # cents ; crowd-confirmation filter (0 = off)
        "max_price": 90,          # cents ; do not buy above this (at 97-99c one loss eats ~30 wins)
        "use_calib": False,       # skip when our own recorded statistics say this second/lead loses money
        "use_ref": False,         # skip when the exchange price (Coinbase) disagrees with the signal
        "use_flow": False,        # skip when most of the recent Polymarket buying goes to the other side
        "vol_guard": False,       # skip during high volatility
        "coins": {c: c in PAPER_DEFAULT_ON for c in PAPER_COINS},
        "trades": [],
        "next_id": 1,
    }


wallets: List[dict] = [_paper_default(f"Гаманець {i + 1}") for i in range(PAPER_N)]
# Wallet 1 keeps the old name `paper`: real-money (live) trading mirrors ONLY this wallet.
paper: dict = wallets[0]


def paper_save():
    try:
        tmp = PAPER_FILE + ".tmp"
        with open(tmp, "w") as f:
            json.dump({"version": 2, "wallets": wallets}, f)
        os.replace(tmp, PAPER_FILE)
    except Exception as e:
        logger.warning(f"paper save failed: {e}")


def _paper_apply(w: dict, data: dict, idx: int):
    base = _paper_default(f"Гаманець {idx + 1}")
    base.update({k: v for k, v in data.items() if k in base})
    base["coins"] = {c: bool((data.get("coins") or {}).get(c, c in PAPER_DEFAULT_ON)) for c in PAPER_COINS}
    for k in ("use_calib", "use_ref", "use_flow", "vol_guard"):
        base[k] = bool(base.get(k))
    nm = str(base.get("name") or "").strip()[:24]
    base["name"] = nm or f"Гаманець {idx + 1}"
    w.clear()
    w.update(base)


def paper_load():
    try:
        with open(PAPER_FILE) as f:
            data = json.load(f)
        if isinstance(data, dict) and isinstance(data.get("wallets"), list):
            items = data["wallets"]
        else:
            items = [data]          # old single-wallet file -> becomes wallet 1, nothing is lost
        for i, w in enumerate(wallets):
            if i < len(items) and isinstance(items[i], dict):
                _paper_apply(w, items[i], i)
        logger.info("paper state loaded: " + ", ".join(
            f"{w['name']}: balance={w['balance']:.2f}, trades={len(w['trades'])}" for w in wallets))
    except FileNotFoundError:
        pass
    except Exception as e:
        logger.warning(f"paper load failed: {e}")


def _json_list(v):
    if isinstance(v, str):
        try:
            v = json.loads(v)
        except Exception:
            return []
    return v if isinstance(v, list) else []


async def paper_market_meta(client: httpx.AsyncClient, slug: str):
    """(conditionId, {token_id: 'Up'/'Down'}) for a 5m / 15m market."""
    meta = _cid_cache.get(slug)
    if meta:
        return meta
    r = await client.get("https://gamma-api.polymarket.com/events", params={"slug": slug}, timeout=5.0)
    data = r.json()
    ev = data[0] if isinstance(data, list) and data else None
    mk = (ev or {}).get("markets") or []
    if not mk:
        return None
    m0 = mk[0]
    tokens = _json_list(m0.get("clobTokenIds"))
    outs = _json_list(m0.get("outcomes"))
    meta = (m0.get("conditionId"), {str(t): str(o) for t, o in zip(tokens, outs)})
    if meta[0]:
        _cid_cache[slug] = meta
    return meta


_bg_tasks: set = set()


def spawn(coro):
    """create_task that keeps a reference (otherwise the task can be garbage-collected mid-flight)."""
    t = asyncio.create_task(coro)
    _bg_tasks.add(t)
    t.add_done_callback(_bg_tasks.discard)
    return t


# ====================== Telegram notifications ======================
# Set TELEGRAM_BOT_TOKEN (from @BotFather) and TELEGRAM_CHAT_ID (your chat id; several ids separated by commas) in Render.
# A message is sent in the same moment a signal is added to the history (normal forecast and the 💎 "market is wrong" one).
TG_TOKEN = os.getenv("TELEGRAM_BOT_TOKEN", "").strip()
TG_CHAT_IDS = [c.strip() for c in os.getenv("TELEGRAM_CHAT_ID", "").split(",") if c.strip()]
TG_ON = bool(TG_TOKEN and TG_CHAT_IDS) and os.getenv("TELEGRAM_ENABLED", "true").strip().lower() == "true"
tg_diag = {"on": TG_ON, "token_set": bool(TG_TOKEN), "chat_ids": len(TG_CHAT_IDS), "sent": 0, "fail": 0, "error": None, "last": 0.0}


def _tg_scrub(x: str) -> str:
    return x.replace(TG_TOKEN, "***") if TG_TOKEN else x


async def tg_send(text: str) -> bool:
    """Send a plain-text message to every configured chat. Never raises: a Telegram problem must not affect trading."""
    if not TG_ON:
        return False
    ok_all = True
    try:
        async with httpx.AsyncClient(timeout=10.0) as c:
            for chat in TG_CHAT_IDS:
                try:
                    r = await c.post(f"https://api.telegram.org/bot{TG_TOKEN}/sendMessage",
                                     json={"chat_id": chat, "text": text, "disable_web_page_preview": True})
                    if r.status_code == 200:
                        tg_diag["sent"] += 1
                        tg_diag["last"] = time.time()
                        tg_diag["error"] = None
                    else:
                        ok_all = False
                        tg_diag["fail"] += 1
                        tg_diag["error"] = _tg_scrub(f"HTTP {r.status_code}: {r.text[:120]}")
                except Exception as e:
                    ok_all = False
                    tg_diag["fail"] += 1
                    tg_diag["error"] = _tg_scrub(repr(e))[:150]
    except Exception as e:
        ok_all = False
        tg_diag["error"] = _tg_scrub(repr(e))[:150]
    return ok_all


def tg_signal(entry: dict, tf_key: str) -> None:
    """Log the signal for the full history and send a Telegram message for it (fire-and-forget)."""
    try:
        full_log_add(entry, tf_key)
    except Exception as e:
        logger.debug(f"full_log_add: {e}")
    if not TG_ON:
        return
    try:
        up = entry.get("side") == "UP"
        coin = entry.get("symbol", "?")
        value = entry.get("mode") == "value"
        head = ("💎 " if value else ("🟢 " if up else "🔴 ")) + f"{coin} {'▲ UP' if up else '▼ DOWN'} · {tf_key}"
        lines = [head]
        conf = entry.get("confidence")
        if conf is not None:
            lines.append(f"Впевненість: {float(conf) * 100:.0f}%")
        if entry.get("lead_bps") is not None:
            lines.append(f"Відрив від open: {float(entry['lead_bps']):+.1f} bps")
        px, op = entry.get("price"), entry.get("open")
        if px and op:
            lines.append(f"Ціна {px:,.4f}".rstrip("0").rstrip(".") + f" · open {op:,.4f}".rstrip("0").rstrip("."))
        if entry.get("hist_wr") is not None:
            hn_ = int(entry.get("hist_n") or 0)
            ci_ = ""
            if hn_ > 0:                      # honest uncertainty: 90% Wilson interval of the measured win rate
                ph_, z_ = float(entry["hist_wr"]) / 100.0, 1.645
                d_ = 1 + z_ * z_ / hn_
                c_ = ph_ + z_ * z_ / (2 * hn_)
                a_ = z_ * math.sqrt(ph_ * (1 - ph_) / hn_ + z_ * z_ / (4 * hn_ * hn_))
                ci_ = f" · справжнє значення з імовірністю 90% між {max(0.0, (c_ - a_) / d_) * 100:.0f}% і {min(1.0, (c_ + a_) / d_) * 100:.0f}%"
            lines.append(f"Виміряно в схожих ситуаціях: {entry['hist_wr']}% (n={hn_}){ci_}")
        m_ = entry.get("math") or {}
        if m_.get("z") is not None:
            lines.append(f"Математика: відрив {m_['z']:.1f}σ · ймовірність {m_['p_t'] * 100:.0f}% (з важкими хвостами; проста модель {m_['p_norm'] * 100:.0f}%)"
                         + (f" · шанс, що ціна ще торкнеться open: {m_['touch'] * 100:.0f}%" if m_.get("touch") is not None else "")
                         + f" · лишилось {m_['left']} с")
        pc_ = entry.get("pc") or {}
        if pc_.get("avg") is not None:
            lines.append(f"Ціна входу ≈{pc_['avg'] * 100:.0f}¢ (спред {pc_.get('spread_c')}¢, комісія {pc_.get('fee_c')}¢) · очікуваний прибуток {pc_.get('ev_c')}¢"
                         + (f" · вигідна до {pc_['max_px'] * 100:.0f}¢" if pc_.get("max_px") else ""))
        ft_ = entry.get("feat") or {}
        if "vf_imb" in ft_:
            lines.append(f"Об'єм (нетто за наш бік): {ft_['vf_imb'] * 100:+.0f}%" + (f" · великі {ft_['vf_big_net'] * 100:+.0f}%" if "vf_big_net" in ft_ else ""))
        if value:
            lines.append(f"Ринок продає за {float(entry.get('mkt_price') or 0) * 100:.0f}¢ · edge {entry.get('edge')}%")
        lines.append(f"Секунда вікна: {entry.get('fired_at')}")
        spawn(tg_send("\n".join(lines)))
    except Exception as e:
        logger.debug(f"tg_signal: {e}")


async def api_tg_test(request):
    ok = await tg_send("✅ Тест: Telegram-сповіщення бота працюють.") if TG_ON else False
    return JSONResponse({"on": TG_ON, "sent_ok": ok, "diag": tg_diag})


# ====================== One-time CLOB API key creation (run on the server, result goes to the Render LOGS only) ======================
# Set MAKE_KEYS=1 and POLYMARKET_PRIVATE_KEY=<wallet private key> in Render -> the bot prints the three API values to the logs once.
# Afterwards DELETE both variables and put the three values into POLYMARKET_API_KEY / _SECRET / _PASSPHRASE.
mk_diag = {"requested": False, "private_key_set": False, "state": "idle", "error": None}


def _make_keys_blocking():
    import subprocess
    import sys
    import tempfile
    pk = os.getenv("POLYMARKET_PRIVATE_KEY", "").strip().strip('"').strip("'")
    if not pk:
        logger.warning("MAKE_KEYS: POLYMARKET_PRIVATE_KEY is not set")
        mk_diag["state"] = "failed"
        mk_diag["error"] = "POLYMARKET_PRIVATE_KEY is empty"
        return
    mk_diag["state"] = "running"
    try:
        try:
            from py_clob_client.client import ClobClient          # already installed?
        except Exception:
            target = os.path.join(tempfile.gettempdir(), "pk_clob")
            logger.warning("MAKE_KEYS: installing py-clob-client (about a minute)...")
            r = subprocess.run([sys.executable, "-m", "pip", "install", "--quiet", "--target", target, "py-clob-client"],
                               capture_output=True, text=True, timeout=900)
            if r.returncode != 0:
                logger.warning("MAKE_KEYS: pip failed: " + (r.stderr or r.stdout)[-400:].replace(pk, "***"))
                mk_diag["state"] = "failed"
                mk_diag["error"] = "pip install failed: " + (r.stderr or r.stdout)[-200:].replace(pk, "***")
                return
            sys.path.insert(0, target)
            from py_clob_client.client import ClobClient
        c = ClobClient("https://clob.polymarket.com", key=pk, chain_id=137)
        cr = c.create_or_derive_api_creds()
        logger.warning("MAKE_KEYS ===== COPY THESE THREE VALUES INTO RENDER =====")
        logger.warning("POLYMARKET_API_KEY=" + str(cr.api_key))
        logger.warning("POLYMARKET_API_SECRET=" + str(cr.api_secret))
        logger.warning("POLYMARKET_API_PASSPHRASE=" + str(cr.api_passphrase))
        logger.warning("MAKE_KEYS ===== NOW DELETE MAKE_KEYS AND POLYMARKET_PRIVATE_KEY FROM RENDER =====")
        mk_diag["state"] = "done (see Logs)"
        return (str(cr.api_key), str(cr.api_secret), str(cr.api_passphrase))
    except Exception as e:
        logger.warning("MAKE_KEYS failed: " + repr(e).replace(pk, "***")[:300])
        mk_diag["state"] = "failed"
        mk_diag["error"] = repr(e).replace(pk, "***")[:200]


async def make_keys_once():
    global PB_KEY, PB_SECRET, PB_PASS
    creds = await asyncio.to_thread(_make_keys_blocking)
    if creds and os.getenv("MAKE_KEYS_APPLY", "true").strip().lower() == "true":
        # use the freshly derived credentials right now, in memory: no copy-paste into Render (where 0/O, 1/l, spaces go wrong)
        PB_KEY, PB_SECRET, PB_PASS = (_clean_cred(c) for c in creds)
        mk_diag["state"] = "done: new keys applied in memory"
        pb_diag["error"] = None
        if pb_wake is not None:
            pb_wake.set()
        logger.warning("MAKE_KEYS: new credentials applied in memory, PolyBolt reconnecting now")


# ====================== Full signal log (longer than the dashboard list) + Telegram commands ======================
FULL_LOG_MAX = int(os.getenv("FULL_LOG_MAX", "5000"))
HISTORY_LOG_FILE = os.getenv("HISTORY_LOG_FILE", "signals_log.json")
full_log: "deque" = deque(maxlen=FULL_LOG_MAX)       # same dict objects as the dashboard history, so results update here too
_full_log_dirty = False


def full_log_add(entry: dict, tf_key: str) -> None:
    global _full_log_dirty
    entry["tf"] = tf_key
    full_log.appendleft(entry)
    _full_log_dirty = True


def history_load() -> None:
    """Restore the log after a restart (works when the file survives, e.g. on a Render Disk)."""
    try:
        if os.path.exists(HISTORY_LOG_FILE):
            with open(HISTORY_LOG_FILE, "r", encoding="utf-8") as f:
                rows = json.load(f)
            for r in reversed(rows[:FULL_LOG_MAX]):
                full_log.appendleft(r)
            logger.info(f"history: restored {len(full_log)} entries from {HISTORY_LOG_FILE}")
    except Exception as e:
        logger.warning(f"history load failed: {e!r}")


def history_write_now() -> None:
    global _full_log_dirty
    tmp = HISTORY_LOG_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(list(full_log), f, ensure_ascii=False, default=str)
    os.replace(tmp, HISTORY_LOG_FILE)
    _full_log_dirty = False


async def history_save_loop():
    while True:
        await asyncio.sleep(60)
        if not _full_log_dirty:
            continue
        try:
            history_write_now()
        except Exception as e:
            logger.debug(f"history save failed: {e!r}")


def history_csv() -> bytes:
    import csv
    import io
    cols = ["time", "tf", "symbol", "side", "mode", "confidence", "lead_bps", "fired_at", "mkt_price", "edge",
            "price", "open", "result", "actual", "move", "final"]
    buf = io.StringIO()
    w = csv.writer(buf)
    w.writerow(cols + ["f_" + k for k in LEARN_FEAT_KEYS])
    for h in full_log:
        ft = h.get("feat") if isinstance(h.get("feat"), dict) else {}
        w.writerow([h.get(c, "") for c in cols] + [ft.get(k, "") for k in LEARN_FEAT_KEYS])
    return buf.getvalue().encode("utf-8-sig")


def history_summary() -> str:
    lines = [f"📊 Історія в пам'яті бота: {len(full_log)} сигналів"]
    for tf_key in ("5m", "15m"):
        rows = [h for h in full_log if h.get("tf") == tf_key]
        for mode, label in (("stat", "основні"), ("value", "💎")):
            rs = [h for h in rows if h.get("mode") == mode]
            w = sum(1 for h in rs if h.get("result") == "win")
            l = sum(1 for h in rs if h.get("result") == "loss")
            if rs:
                wr = f"{w / (w + l) * 100:.1f}%" if (w + l) else "—"
                lines.append(f"{tf_key} {label}: {len(rs)} сигналів, win {w} / loss {l}, WR {wr}")
    return "\n".join(lines)


async def tg_send_document(chat: str, name: str, data: bytes, caption: str = "") -> bool:
    if not TG_ON:
        return False
    try:
        async with httpx.AsyncClient(timeout=30.0) as c:
            r = await c.post(f"https://api.telegram.org/bot{TG_TOKEN}/sendDocument",
                             data={"chat_id": chat, "caption": caption},
                             files={"document": (name, data, "text/csv")})
            return r.status_code == 200
    except Exception as e:
        tg_diag["error"] = _tg_scrub(repr(e))[:150]
        return False


def tg_result(h: dict, tf_key: str) -> None:
    """Message when a signal settles, so the Telegram chat itself becomes the permanent history."""
    if not TG_ON:
        return
    try:
        ok = h.get("result") == "win"
        up = h.get("side") == "UP"
        mv = h.get("move")
        text = (f"{'✅' if ok else '❌'} {h.get('symbol', '?')} {'▲' if up else '▼'} · {tf_key} · "
                f"{'виграш' if ok else 'програш'}" + (f" · рух {float(mv):+g}" if mv is not None else ""))
        fl = feat_line(h.get("feat") or {})
        if fl:
            text += "\n" + fl
        spawn(tg_send(text))
    except Exception as e:
        logger.debug(f"tg_result: {e}")


async def tg_poll_loop():
    """Telegram commands from the configured chats only: /history (CSV file), /stats, /help."""
    if not TG_ON:
        return
    offset = None
    while True:
        try:
            async with httpx.AsyncClient(timeout=40.0) as c:
                while True:
                    params = {"timeout": 25}
                    if offset is not None:
                        params["offset"] = offset
                    r = await c.get(f"https://api.telegram.org/bot{TG_TOKEN}/getUpdates", params=params)
                    if r.status_code != 200:
                        raise RuntimeError(f"getUpdates HTTP {r.status_code}")
                    for u in r.json().get("result", []):
                        offset = u["update_id"] + 1
                        msg = u.get("message") or {}
                        chat = str((msg.get("chat") or {}).get("id"))
                        text = (msg.get("text") or "").strip().lower()
                        if chat not in TG_CHAT_IDS or not text.startswith("/"):
                            continue
                        cmd = text.split()[0].split("@")[0]
                        if cmd == "/history":
                            await tg_send_document(chat, "signals_history.csv", history_csv(),
                                                   f"Уся історія в пам'яті бота: {len(full_log)} сигналів")
                        elif cmd == "/stats":
                            await tg_send(history_summary())
                        elif cmd == "/shadow":
                            await tg_send(nt_report_text())
                        elif cmd == "/verify":
                            v = verify_diag
                            await tg_send(f"🔎 Звірка з результатами Polymarket: перевірено {v['checked']}, збіглось {v['matched']}, виправлено {v['mismatch']}, ще без відповіді {v['unresolved']}."
                                          + (f"\nОстаннє виправлення: {v['last_mismatch']}" if v["last_mismatch"] else ""))
                        elif cmd == "/learn":
                            await tg_send(learn_report_text())
                        elif cmd == "/filters":
                            await tg_send(sm_report_text())
                        elif cmd == "/pause":
                            try:
                                mins = float(text.split()[1]) if len(text.split()) > 1 else 30.0
                            except Exception:
                                mins = 30.0
                            news_manual["until"] = time.time() + max(1.0, min(mins, 720.0)) * 60
                            await tg_send(f"⏸ Нові сигнали на паузі {max(1.0, min(mins, 720.0)):g} хв (новини). /resume — зняти.")
                        elif cmd == "/resume":
                            news_manual["until"] = 0.0
                            await tg_send("▶️ Пауза знята.")
                        elif cmd == "/backup":
                            flush_state()
                            ok = await state_backup_once(force=True)
                            await tg_send("🗄 Резервну копію стану збережено і закріплено." if ok else
                                          "⚠️ Не вдалося зберегти копію: " + str(backup_diag["last_error"]))
                        elif cmd in ("/help", "/start"):
                            await tg_send("Команди:\n/history — уся історія файлом (CSV)\n/stats — коротка статистика\n/backup — зберегти копію стану зараз\n/shadow — що дали б шари NO TRADE\n/filters — розумні фільтри (розворот, об'єм, новини, ціна)\n/learn — звіт самонавчання\n/verify — звірка результатів із Polymarket\n/pause [хв] — пауза на новини, /resume — зняти\n"
                                          "Сигнали й результати приходять автоматично.")
        except asyncio.CancelledError:
            raise
        except Exception as e:
            tg_diag["error"] = _tg_scrub(repr(e))[:150]
            await asyncio.sleep(10)


def paper_skip(w: dict, coin: str, side: str, start_unix: int, reason: str):
    """Record why a signal was not traded (shown in the UI, not counted in stats)."""
    logger.info(f"paper[{w['name']}]: skipped {coin} {side}: {reason}")
    w["trades"].insert(0, {
        "id": w["next_id"], "ts": int(datetime.now(timezone.utc).timestamp()),
        "symbol": coin, "side": side, "window_start": start_unix,
        "entry": 0.0, "shares": 0.0, "cost": 0.0, "fee": 0.0,
        "status": "skip", "reason": reason, "pnl": 0.0, "settled_at": None, "balance_after": None,
    })
    w["next_id"] += 1
    paper_save()


async def _paper_get_asks(client: httpx.AsyncClient, coin: str, side: str, start_unix: int, tf: Optional[TF] = None):
    """Order-book asks for the side we want. Retries a few times. Returns (asks, reason)."""
    slug = f"{coin.lower()}-updown-{tf.key if tf else '5m'}-{start_unix}"
    reason = "невідома помилка"
    for attempt in range(3):
        try:
            meta = await paper_market_meta(client, slug)
            if not meta or not meta[0]:
                reason = "ринок не знайдено на Polymarket"
            else:
                want = "up" if side == "UP" else "down"
                token = next((tok for tok, o in meta[1].items() if o.lower() == want), None)
                if not token:
                    reason = "не знайдено токен ринку"
                else:
                    r = await client.get("https://clob.polymarket.com/book", params={"token_id": token}, timeout=5.0)
                    book = r.json()
                    asks = []
                    for x in (book.get("asks") or []):
                        try:
                            p, sz = float(x["price"]), float(x["size"])
                        except Exception:
                            continue
                        if 0 < p <= 0.99 and sz > 0:
                            asks.append((p, sz))
                    asks.sort()
                    if asks:
                        return asks, None
                    reason = "немає пропозицій дешевше 99¢"
        except Exception as e:
            reason = "помилка мережі Polymarket"
            logger.warning(f"paper book attempt {attempt + 1} for {coin}: {e}")
        await asyncio.sleep(0.7)
    return None, reason


def _paper_open_w(w: dict, client: httpx.AsyncClient, coin: str, side: str, start_unix: int,
                  p_model: Optional[float], mode: str, asks, reason, ctx: Optional[dict] = None):
    """Open a virtual position for ONE wallet at the real order book (walks the asks). No awaits: atomic."""
    try:
        # state may have changed while we were waiting for the network
        if not w["enabled"] or not w["coins"].get(coin):
            return
        if any(t["status"] == "open" and t["symbol"] == coin and t["window_start"] == start_unix
               for t in w["trades"]):
            return
        if not asks:
            paper_skip(w, coin, side, start_unix, reason or "немає даних")
            return
        bal = w["balance"]
        best = asks[0][0]
        if best * 100 < w.get("min_price", 0):
            paper_skip(w, coin, side, start_unix, f"ціна сторони {best*100:.0f}¢ нижча за мін. {w['min_price']}¢")
            return
        if best * 100 > w.get("max_price", 99):
            paper_skip(w, coin, side, start_unix, f"ціна {best*100:.0f}¢ вища за макс. {w['max_price']}¢")
            return
        ctx = ctx or {}
        pcm = ctx.get("pc_max")
        if pcm is not None and best > pcm + 1e-9:
            paper_skip(w, coin, side, start_unix, f"ціна {best*100:.0f}¢ вища за вигідну {pcm*100:.0f}¢ (комісія + спред)")
            return
        why = _smart_skip_reason(w, ctx)
        if why:
            paper_skip(w, coin, side, start_unix, why)
            return
        p_eff = (p_model - PAPER_MODEL_HAIRCUT) if p_model is not None else None
        c_best = best + fee_per_share(best)
        edge_best = (p_eff - c_best) if p_eff is not None else None
        if w.get("min_edge", 0) > 0:
            if edge_best is None:
                paper_skip(w, coin, side, start_unix, "немає моделі для перевірки edge")
                return
            if edge_best * 100 < w["min_edge"]:
                paper_skip(w, coin, side, start_unix, f"edge {edge_best*100:.1f}% < мін. {w['min_edge']:.1f}%")
                return
        fixed = w["stake_mode"] not in ("pct", "kelly")
        # % and Kelly are taken from the whole account (free balance + money in open positions), so several coins in
        # the same window get the same stake instead of each next one being smaller
        base = bal + sum(t["cost"] + t["fee"] for t in w["trades"] if t["status"] == "open")
        if w["stake_mode"] == "kelly":
            if edge_best is None or edge_best <= 0:
                paper_skip(w, coin, side, start_unix, "Kelly: edge ≤ 0 або немає моделі")
                return
            f_full = (p_eff - c_best) / (1.0 - c_best)
            stake = base * min(f_full * w["stake_value"] / 100.0, PAPER_KELLY_CAP)
        elif w["stake_mode"] == "pct":
            stake = base * w["stake_value"] / 100.0
        else:
            stake = w["stake_value"]
        if not fixed:
            stake = min(stake, bal)
        if stake < 1:
            paper_skip(w, coin, side, start_unix, "ставка менша за $1 (баланс або Kelly замалі)")
            return

        remaining, shares, cost = stake, 0.0, 0.0
        for p, sz in asks:
            take = min(sz, remaining / p)
            shares += take
            cost += take * p
            remaining -= take * p
            if remaining < 0.01:
                break
        if shares <= 0 or cost < 1:
            paper_skip(w, coin, side, start_unix, "замало ліквідності")
            return
        if fixed and cost < stake * 0.995:
            # a fixed stake is always the full amount: never silently shrink it on a thin order book
            paper_skip(w, coin, side, start_unix, f"замало ліквідності для повної ставки ${stake:.2f} (можна лише ${cost:.2f})")
            return
        avg = cost / shares
        if pcm is not None and avg > pcm + 0.005:
            paper_skip(w, coin, side, start_unix, f"середня ціна входу {avg*100:.1f}¢ вища за вигідну {pcm*100:.0f}¢")
            return
        fee = shares * PAPER_FEE_RATE * (avg * (1 - avg)) ** 2
        total = cost + fee
        if fixed and total > w["balance"] + 1e-9:
            paper_skip(w, coin, side, start_unix, f"недостатньо балансу для ставки ${stake:.2f} + комісія (є ${w['balance']:.2f})")
            return
        if total > w["balance"]:
            k = w["balance"] / total
            shares, cost, fee, total = shares * k, cost * k, fee * k, total * k
        w["balance"] -= total
        trade = {
            "id": w["next_id"],
            "ts": int(datetime.now(timezone.utc).timestamp()),
            "symbol": coin,
            "side": side,
            "window_start": start_unix,
            "entry": round(avg, 4),
            "shares": round(shares, 4),
            "cost": round(cost, 2),
            "fee": round(fee, 4),
            "model_p": (round(p_model, 3) if p_model is not None else None),
            "pc_max": pcm,
            "edge": (round((p_eff - (avg + fee_per_share(avg))) * 100, 1) if p_eff is not None else None),
            "status": "open",
            "ind": _ind_summary(ctx),
            "pnl": 0.0,
            "settled_at": None,
            "balance_after": None,
        }
        w["next_id"] += 1
        w["trades"].insert(0, trade)
        if len(w["trades"]) > 400:
            keep_open = [t for t in w["trades"] if t["status"] == "open"]
            closed = [t for t in w["trades"] if t["status"] != "open"][:300]
            w["trades"] = sorted(keep_open + closed, key=lambda t: t["id"], reverse=True)
        paper_save()
        logger.info(f"PAPER[{w['name']}] BUY {coin} {side} {shares:.2f} sh @ {avg:.3f} cost ${cost:.2f} fee ${fee:.3f}")
        # real money mirrors wallet 1 only (its filters decide whether a live order is even attempted)
        if w is wallets[0] and live_rt["armed"] and (mode not in ("early", "stat", "value") or LIVE_ALLOW_EARLY):
            spawn(live_buy(client, coin, side, start_unix, trade))
    except Exception as e:
        logger.warning(f"paper_open error [{w.get('name')}]: {e}")
        try:
            paper_skip(w, coin, side, start_unix, "внутрішня помилка")
        except Exception:
            pass


async def paper_open(client: httpx.AsyncClient, symbol: str, side: str, start_unix: int, p_model: Optional[float] = None,
                     mode: str = "confirm", ctx: Optional[dict] = None):
    """A 5m signal fired: every enabled wallet decides on its own (own filters / stake). The order book is fetched once."""
    coin = symbol.replace("USDT", "")
    try:
        def wants(w):
            return bool(w["enabled"] and w["coins"].get(coin)) and not any(
                t["status"] == "open" and t["symbol"] == coin and t["window_start"] == start_unix for t in w["trades"])
        if not any(wants(w) for w in wallets):
            return
        ctx = dict(ctx or {})
        if any(wants(w) and w.get("use_flow") for w in wallets):
            ctx["flow"] = await flow_check(client, coin, side, start_unix)
        asks, reason = await _paper_get_asks(client, coin, side, start_unix)
        for w in wallets:
            _paper_open_w(w, client, coin, side, start_unix, p_model, mode, asks, reason, ctx)
    except Exception as e:
        logger.warning(f"paper_open dispatcher error: {e}")


def paper_settle(coin: str, start_unix: int, actual: str) -> bool:
    live_settle(coin, start_unix, actual)
    done = False
    for w in wallets:
        for t in w["trades"]:
            if t["status"] == "open" and t["symbol"] == coin and t["window_start"] == start_unix:
                won = t["side"] == actual
                if won:
                    w["balance"] += t["shares"]
                    t["pnl"] = round(t["shares"] - t["cost"] - t["fee"], 2)
                    t["status"] = "win"
                else:
                    t["pnl"] = round(-(t["cost"] + t["fee"]), 2)
                    t["status"] = "loss"
                t["settled_at"] = int(datetime.now(timezone.utc).timestamp())
                t["balance_after"] = round(w["balance"], 2)
                paper_save()
                logger.info(f"PAPER[{w['name']}] {t['status'].upper()} {coin} {t['side']} pnl ${t['pnl']:.2f}")
                done = True
                break
    return done


def paper_void(w: dict, t: dict):
    w["balance"] += t["cost"] + t["fee"]
    t["status"] = "void"
    t["pnl"] = 0.0
    t["settled_at"] = int(datetime.now(timezone.utc).timestamp())
    t["balance_after"] = round(w["balance"], 2)
    paper_save()


async def paper_settle_orphans(client: httpx.AsyncClient, symbol: str, start_unix: int):
    """Settle positions whose window ended but the normal close step missed them (e.g. after a restart)."""
    coin = symbol.replace("USDT", "")
    starts = sorted({t["window_start"] for w in wallets for t in w["trades"]
                     if t["status"] == "open" and t["symbol"] == coin and t["window_start"] < start_unix})
    for ws_start in starts:
        o = await fetch_polymarket_open(client, symbol, ws_start)
        c = await fetch_polymarket_close(client, symbol, ws_start)
        if o is not None and c is not None:
            paper_settle(coin, ws_start, "UP" if c >= o else "DOWN")
        elif ws_start < start_unix - 1200:
            for w in wallets:
                for t in list(w["trades"]):
                    if t["status"] == "open" and t["symbol"] == coin and t["window_start"] == ws_start:
                        paper_void(w, t)
    for t in list(live["trades"]):
        if t["status"] != "open" or t["symbol"] != coin or t["window_start"] >= start_unix:
            continue
        o = await fetch_polymarket_open(client, symbol, t["window_start"])
        c = await fetch_polymarket_close(client, symbol, t["window_start"])
        if o is not None and c is not None:
            live_settle(coin, t["window_start"], "UP" if c >= o else "DOWN")
        elif t["window_start"] < start_unix - 1200:
            t["status"] = "unresolved"
            live_save()


# ====================== State backup in Telegram (survives Render restarts without a paid disk) ======================
# Render's free plan wipes the disk on every deploy/restart, so statistics, the learned forecast model, settings and history were lost.
# Every STATE_BACKUP_SEC (and on shutdown) the state files are packed into ONE small gzip file, sent to your Telegram chat and pinned.
# On start the bot reads the pinned file, and restores the state before anything is loaded.
STATE_BACKUP_ON = TG_ON and os.getenv("STATE_BACKUP", "true").strip().lower() == "true"
STATE_BACKUP_SEC = float(os.getenv("STATE_BACKUP_SEC", "600"))
STATE_BUNDLE_NAME = "bot_state.json.gz"
backup_diag = {"on": STATE_BACKUP_ON, "restore": None, "sent": 0, "fail": 0, "last_ok": 0.0, "last_error": None, "last_mid": None,
               "last_hash": None, "size_kb": None}


def _state_file_names() -> list:
    fc = os.getenv("FORECAST_FILE", "forecast.json")
    return [os.getenv("PAPER_FILE", "paper_state.json"), os.getenv("LIVE_FILE", "live_state.json"),
            os.getenv("CALIB_FILE", "calib.json"), os.getenv("CALIB_FILE_15", "calib15.json"),
            fc.replace(".json", "_5m.json"), fc.replace(".json", "_15m.json"),
            os.getenv("SIGNAL_CFG_FILE", "signal_cfg.json"), os.getenv("HISTORY_LOG_FILE", "signals_log.json"),
            os.getenv("LEARN_FILE", "learn_state.json")]


def _tg_api_get(method: str, params: dict) -> dict:
    url = f"https://api.telegram.org/bot{TG_TOKEN}/{method}?" + urllib.parse.urlencode(params)
    with urllib.request.urlopen(url, timeout=15) as r:
        return json.loads(r.read().decode("utf-8"))


def tg_restore_state() -> None:
    """Runs once at import time, BEFORE the loaders read their files. Never raises."""
    if not STATE_BACKUP_ON or not TG_CHAT_IDS:
        return
    try:
        info = _tg_api_get("getChat", {"chat_id": TG_CHAT_IDS[0]})
        pm = (info.get("result") or {}).get("pinned_message") or {}
        doc = pm.get("document") or {}
        if doc.get("file_name") != STATE_BUNDLE_NAME:
            backup_diag["restore"] = "no backup pinned in the chat (first start?)"
            return
        backup_diag["last_mid"] = pm.get("message_id")
        f = _tg_api_get("getFile", {"file_id": doc["file_id"]})
        path = f["result"]["file_path"]
        with urllib.request.urlopen(f"https://api.telegram.org/file/bot{TG_TOKEN}/{path}", timeout=30) as r:
            raw = r.read()
        bundle = json.loads(gzip.decompress(raw).decode("utf-8"))
        allowed = set(_state_file_names())
        n = 0
        for name, text in (bundle.get("files") or {}).items():
            if name in allowed and not os.path.exists(name):          # a file that is already there is newer: keep it
                d = os.path.dirname(name)
                if d:
                    os.makedirs(d, exist_ok=True)
                with open(name, "w", encoding="utf-8") as fh:
                    fh.write(text)
                n += 1
        backup_diag["restore"] = f"restored {n} files from backup of {bundle.get('ts')}"
    except Exception as e:
        backup_diag["restore"] = _tg_scrub("failed: " + repr(e))[:200]


def _state_bundle() -> tuple:
    files = {}
    for name in _state_file_names():
        try:
            if os.path.exists(name):
                with open(name, "r", encoding="utf-8") as fh:
                    files[name] = fh.read()
        except Exception:
            pass
    body = json.dumps({"v": 1, "ts": datetime.now(timezone.utc).isoformat(timespec="seconds"), "files": files},
                      ensure_ascii=False).encode("utf-8")
    return gzip.compress(body, 6), hashlib.sha1(json.dumps(files, sort_keys=True).encode("utf-8")).hexdigest()


def flush_state() -> None:
    """Write every in-memory state to its file (used before a backup and on shutdown)."""
    for fn in (paper_save, live_save, sig_cfg_save, history_write_now, learn_save):
        try:
            fn()
        except Exception as e:
            logger.debug(f"flush {getattr(fn, '__name__', fn)}: {e!r}")
    for t in TFS.values():
        for fn in (lambda: calib_save(t, True), lambda: fc_save(t)):
            try:
                fn()
            except Exception as e:
                logger.debug(f"flush tf: {e!r}")


async def state_backup_once(force: bool = False) -> bool:
    if not STATE_BACKUP_ON:
        return False
    try:
        data, h = _state_bundle()
        if not force and h == backup_diag["last_hash"]:
            return True                                             # nothing changed since the last backup
        chat = TG_CHAT_IDS[0]
        base = f"https://api.telegram.org/bot{TG_TOKEN}"
        async with httpx.AsyncClient(timeout=60.0) as c:
            r = await c.post(f"{base}/sendDocument", data={"chat_id": chat, "disable_notification": "true",
                                                            "caption": "🗄 резервна копія стану бота (не видаляйте)"},
                             files={"document": (STATE_BUNDLE_NAME, data, "application/gzip")})
            if r.status_code != 200:
                raise RuntimeError(f"sendDocument HTTP {r.status_code}: {r.text[:120]}")
            mid = r.json()["result"]["message_id"]
            pr = await c.post(f"{base}/pinChatMessage", json={"chat_id": chat, "message_id": mid, "disable_notification": True})
            if pr.status_code != 200:
                raise RuntimeError(f"pinChatMessage HTTP {pr.status_code}: {pr.text[:120]} (in a group the bot must be admin with the pin right)")
            old = backup_diag["last_mid"]
            if old and old != mid:
                await c.post(f"{base}/deleteMessage", json={"chat_id": chat, "message_id": old})   # keep only the latest copy
            backup_diag.update(last_mid=mid, last_hash=h, last_ok=time.time(), last_error=None, size_kb=round(len(data) / 1024, 1))
            backup_diag["sent"] += 1
        return True
    except Exception as e:
        backup_diag["fail"] += 1
        backup_diag["last_error"] = _tg_scrub(repr(e))[:220]
        return False


async def state_backup_loop():
    await asyncio.sleep(120)
    while True:
        try:
            flush_state()
            await state_backup_once()
        except asyncio.CancelledError:
            raise
        except Exception as e:
            logger.debug(f"state backup loop: {e!r}")
        await asyncio.sleep(STATE_BACKUP_SEC)


async def state_shutdown_backup():
    flush_state()
    await state_backup_once(force=True)


tg_restore_state()

paper_load()

# ====================== LIVE trading (REAL MONEY) ======================
# Mirrors the virtual trades (same filters: edge / price band / coins) with a FIXED small stake.
# Safety: off by default, needs LIVE_TRADING=true in the server env AND a manual switch in the UI after every restart,
# one attempt per coin per window (never retried), daily loss limit, max open positions, circuit breaker.
# Uses Polymarket's official unified Python SDK (pip: polymarket-client). CLOB V1 / py-clob-client no longer work.
LIVE_ENV = os.getenv("LIVE_TRADING", "false").strip().lower() == "true"
LIVE_PRIVATE_KEY = os.getenv("POLYMARKET_PRIVATE_KEY", "").strip()
LIVE_WALLET = os.getenv("POLYMARKET_WALLET_ADDRESS", "").strip()


def _env_float(name: str, default: float, lo: float, hi: float) -> float:
    try:
        v = float(os.getenv(name, str(default)))
    except ValueError:
        v = default
    return max(lo, min(hi, v))


LIVE_MAX_STAKE_USD = _env_float("LIVE_MAX_STAKE_USD", 5.0, 1.0, 100.0)          # hard cap per trade
LIVE_STAKE = min(_env_float("LIVE_STAKE_USD", 1.0, 1.0, 100.0), LIVE_MAX_STAKE_USD)
LIVE_DAILY_LOSS = _env_float("LIVE_DAILY_LOSS_USD", 5.0, 1.0, 10000.0)           # stop for the day at this loss
LIVE_MAX_OPEN = int(_env_float("LIVE_MAX_OPEN", 2, 1, 4))                        # coins are correlated: limit exposure
LIVE_MAX_SLIPPAGE = _env_float("LIVE_MAX_SLIPPAGE", 0.03, 0.0, 0.2)              # max avg price above the paper entry
LIVE_FILE = os.getenv("LIVE_FILE", "live_state.json")
LIVE_ALLOW_EARLY = os.getenv("LIVE_ALLOW_EARLY", "false").strip().lower() == "true"   # real money on EARLY signals: opt-in

live: dict = {"trades": [], "next_id": 1, "day": "", "day_pnl": 0.0}
live_rt: dict = {"armed": False, "disarm_reason": "", "consec_fail": 0, "last_error": None}   # never persisted
_live_attempted: dict = {}          # (coin, window_start) -> True ; at most ONE order attempt per coin/window
_live_client = None
_live_client_lock: Optional[asyncio.Lock] = None


def _mask(x) -> str:
    s = str(x)
    return s.replace(LIVE_PRIVATE_KEY, "***") if LIVE_PRIVATE_KEY else s


def live_save():
    try:
        tmp = LIVE_FILE + ".tmp"
        with open(tmp, "w") as f:
            json.dump(live, f)
        os.replace(tmp, LIVE_FILE)
    except Exception as e:
        logger.warning(f"live save failed: {e}")


def live_load():
    try:
        with open(LIVE_FILE) as f:
            data = json.load(f)
        for k in ("trades", "next_id", "day", "day_pnl"):
            if k in data:
                live[k] = data[k]
        # anything still "open" after a restart will be settled by the orphan settler
    except FileNotFoundError:
        pass
    except Exception as e:
        logger.warning(f"live load failed: {e}")


live_load()


def _live_roll_day():
    today = datetime.now(timezone.utc).strftime("%Y-%m-%d")
    if live.get("day") != today:
        live["day"] = today
        live["day_pnl"] = 0.0


def live_disarm(reason: str):
    if live_rt["armed"]:
        logger.warning(f"LIVE DISARMED: {reason}")
    live_rt["armed"] = False
    live_rt["disarm_reason"] = reason


def live_missing() -> list:
    import importlib.util
    m = []
    if not LIVE_ENV:
        m.append("LIVE_TRADING=true")
    if not LIVE_PRIVATE_KEY:
        m.append("POLYMARKET_PRIVATE_KEY")
    if not (LIVE_WALLET.startswith("0x") and len(LIVE_WALLET) == 42):
        m.append("POLYMARKET_WALLET_ADDRESS")
    if not DASHBOARD_PASSWORD:
        m.append("DASHBOARD_PASSWORD")
    if importlib.util.find_spec("polymarket") is None:
        m.append("SDK polymarket-client (не встановлено)")
    return m


async def live_client():
    """Authenticated SDK client (created once). Raises if the key / wallet / SDK are not usable."""
    global _live_client, _live_client_lock
    if _live_client is not None:
        return _live_client
    if _live_client_lock is None:
        _live_client_lock = asyncio.Lock()
    async with _live_client_lock:
        if _live_client is None:
            from polymarket import AsyncSecureClient
            _live_client = await asyncio.wait_for(
                AsyncSecureClient.create(private_key=LIVE_PRIVATE_KEY, wallet=LIVE_WALLET), timeout=30)
    return _live_client


def _live_open_count() -> int:
    return sum(1 for t in live["trades"] if t["status"] == "open")


def _live_record(coin: str, side: str, start_unix: int, status: str, stake: float = 0.0, **extra) -> dict:
    t = {
        "id": live["next_id"], "ts": int(time.time()), "symbol": coin, "side": side, "window_start": start_unix,
        "status": status, "stake": round(stake, 2), "pnl": 0.0, "settled_at": None,
    }
    t.update(extra)
    live["next_id"] += 1
    live["trades"].insert(0, t)
    del live["trades"][300:]
    live_save()
    return t


def _live_skip(coin: str, side: str, start_unix: int, reason: str):
    logger.info(f"live: skipped {coin} {side}: {reason}")
    _live_record(coin, side, start_unix, "skip", reason=reason)


def _pick_outcome(market, side: str):
    outs = getattr(market, "outcomes", None)
    names = ("up", "yes") if side == "UP" else ("down", "no")
    for n in names:
        o = getattr(outs, n, None)
        if o is not None:
            return o
    try:
        for o in outs:
            lab = str(getattr(o, "label", getattr(o, "name", ""))).lower()
            if lab in names:
                return o
    except TypeError:
        pass
    return None


async def _live_token(client: httpx.AsyncClient, sdk, coin: str, side: str, start_unix: int):
    """Trading token for the side. Gamma gives the Up/Down -> token mapping (same as virtual trading);
    the SDK is used as a cross-check. Returns (token, reason_if_refused)."""
    slug = f"{coin.lower()}-updown-5m-{start_unix}"
    meta = await paper_market_meta(client, slug)
    if not meta or not meta[0]:
        return None, "ринок не знайдено"
    want = "up" if side == "UP" else "down"
    token = next((tok for tok, o in meta[1].items() if o.lower() == want), None)
    if not token:
        return None, "не знайдено токен ринку"
    try:
        market = await asyncio.wait_for(sdk.get_market(slug=slug), timeout=8)
        if str(getattr(market, "version", "")).lower() == "v2":
            return None, "ринок Polymarket Protocol V2: бот поки не вміє торгувати такі ринки"
        o = _pick_outcome(market, side)
        st = str(getattr(o, "token_id", "") or "") if o is not None else ""
        if st and st != str(token):
            return None, "токен ринку не збігається з SDK (захист від ставки не в той бік)"
    except Exception as e:
        logger.warning(f"live: SDK market cross-check unavailable for {slug}: {_mask(e)[:120]}")
    return str(token), None


async def live_buy(client: httpx.AsyncClient, coin: str, side: str, start_unix: int, ptrade: Optional[dict]):
    """Place ONE real market buy for the same side as the virtual trade. Never retried."""
    try:
        if not (LIVE_ENV and live_rt["armed"]):
            return
        key = (coin, start_unix)
        if key in _live_attempted:
            return
        _live_attempted[key] = True
        while len(_live_attempted) > 500:
            _live_attempted.pop(next(iter(_live_attempted)))

        _live_roll_day()
        if live["day_pnl"] <= -LIVE_DAILY_LOSS:
            live_disarm(f"денний ліміт збитку ${LIVE_DAILY_LOSS:g} досягнуто")
            return
        if _live_open_count() >= LIVE_MAX_OPEN:
            _live_skip(coin, side, start_unix, f"вже відкрито {LIVE_MAX_OPEN} реальних позицій (ліміт)")
            return
        if time.time() > start_unix + WINDOW_SECONDS - 10:
            _live_skip(coin, side, start_unix, "замало часу до кінця вікна")
            return

        asks, reason = await _paper_get_asks(client, coin, side, start_unix)
        if not asks:
            _live_skip(coin, side, start_unix, reason or "немає даних книги")
            return
        remaining, shares, cost = LIVE_STAKE, 0.0, 0.0
        for p, sz in asks:
            take = min(sz, remaining / p)
            shares += take
            cost += take * p
            remaining -= take * p
            if remaining < 0.01:
                break
        if shares <= 0 or cost < LIVE_STAKE * 0.98:
            _live_skip(coin, side, start_unix, "замало ліквідності на повну ставку")
            return
        avg = cost / shares
        limit = min(paper.get("max_price", 99) / 100.0, ((ptrade or {}).get("entry") or avg) + LIVE_MAX_SLIPPAGE, 0.97,
                    (ptrade or {}).get("pc_max") or 1.0)
        if avg > limit + 1e-9:
            _live_skip(coin, side, start_unix, f"ціна {avg*100:.0f}¢ вища за ліміт {limit*100:.0f}¢")
            return

        sdk = await live_client()
        token, why = await _live_token(client, sdk, coin, side, start_unix)
        if not token:
            _live_skip(coin, side, start_unix, why or "токен недоступний")
            return
        if not live_rt["armed"]:
            return          # switched off while we were checking

        est_fee = shares * PAPER_FEE_RATE * (avg * (1 - avg)) ** 2
        try:
            resp = await asyncio.wait_for(
                sdk.place_market_order(asset_id=token, side="BUY", amount=f"{LIVE_STAKE:.2f}"), timeout=20)
        except asyncio.TimeoutError:
            _live_record(coin, side, start_unix, "unknown", LIVE_STAKE, est_entry=round(avg, 4),
                         msg="таймаут: невідомо, чи виконано. Перевір акаунт Polymarket")
            live_disarm("таймаут ордера: стан невідомий, перевір акаунт Polymarket")
            return
        except Exception as e:
            live_rt["consec_fail"] += 1
            msg = _mask(e)[:200]
            live_rt["last_error"] = msg
            _live_record(coin, side, start_unix, "failed", LIVE_STAKE, msg=msg)
            logger.warning(f"live order error {coin} {side}: {msg}")
            if live_rt["consec_fail"] >= 3:
                live_disarm("3 помилки ордерів поспіль")
            return

        if not bool(getattr(resp, "ok", False)):
            live_rt["consec_fail"] += 1
            msg = _mask(getattr(resp, "message", "") or "ордер відхилено")[:200]
            live_rt["last_error"] = msg
            _live_record(coin, side, start_unix, "failed", LIVE_STAKE, msg=msg)
            logger.warning(f"live order rejected {coin} {side}: {msg}")
            if live_rt["consec_fail"] >= 3:
                live_disarm("3 відхилені ордери поспіль")
            return

        live_rt["consec_fail"] = 0
        live_rt["last_error"] = None
        _live_record(coin, side, start_unix, "open", LIVE_STAKE, est_entry=round(avg, 4),
                     est_shares=round(shares, 4), est_fee=round(est_fee, 4),
                     order_id=str(getattr(resp, "order_id", "") or ""))
        logger.info(f"LIVE BUY {coin} {side} ${LIVE_STAKE:.2f} @~{avg:.3f} order={getattr(resp, 'order_id', '')}")
    except asyncio.CancelledError:
        raise
    except Exception as e:
        logger.error(f"live_buy crashed: {_mask(e)[:200]}")
        live_rt["last_error"] = _mask(e)[:200]


def live_settle(coin: str, start_unix: int, actual: str) -> bool:
    """Book the result of a real position (ESTIMATE from the book price; the exact numbers are in your Polymarket account)."""
    for t in live["trades"]:
        if t["status"] == "open" and t["symbol"] == coin and t["window_start"] == start_unix:
            fee = t.get("est_fee", 0.0)
            if t["side"] == actual:
                t["pnl"] = round(t["est_shares"] - t["stake"] - fee, 2)
                t["status"] = "win"
            else:
                t["pnl"] = round(-(t["stake"] + fee), 2)
                t["status"] = "loss"
            t["settled_at"] = int(time.time())
            _live_roll_day()
            live["day_pnl"] = round(live["day_pnl"] + t["pnl"], 2)
            if live_rt["armed"] and live["day_pnl"] <= -LIVE_DAILY_LOSS:
                live_disarm(f"денний ліміт збитку ${LIVE_DAILY_LOSS:g} досягнуто")
            live_save()
            logger.info(f"LIVE {t['status'].upper()} {coin} {t['side']} est.pnl ${t['pnl']:.2f}")
            return True
    return False


def _live_payload() -> dict:
    _live_roll_day()
    w = LIVE_WALLET
    return {
        "missing": live_missing(),
        "armed": live_rt["armed"],
        "disarm_reason": live_rt["disarm_reason"],
        "last_error": live_rt["last_error"],
        "wallet_short": (w[:6] + "…" + w[-4:]) if len(w) > 12 else "",
        "stake": LIVE_STAKE,
        "daily_loss_limit": LIVE_DAILY_LOSS,
        "day_pnl": round(live["day_pnl"], 2),
        "open": _live_open_count(),
        "max_open": LIVE_MAX_OPEN,
        "paper_enabled": paper["enabled"],
        "allow_early": LIVE_ALLOW_EARLY,
        "trades": live["trades"][:30],
    }


async def api_live(request):
    return JSONResponse(_live_payload())


async def api_live_arm(request):
    # custom header: a foreign website cannot set it (CSRF protection for a real-money switch)
    if request.headers.get("x-requested-with") != "signals":
        return JSONResponse({"error": "forbidden"}, status_code=403)
    try:
        b = await request.json()
    except Exception:
        b = {}
    if not b.get("armed"):
        live_disarm("вимкнено вручну")
        return JSONResponse(_live_payload())
    miss = live_missing()
    if miss:
        live_rt["last_error"] = "Не готово: " + ", ".join(miss)
        return JSONResponse(_live_payload())
    if not paper["enabled"]:
        live_rt["last_error"] = "Спочатку увімкни «Торгувати віртуально» у Гаманці 1: live повторює його угоди та фільтри"
        return JSONResponse(_live_payload())
    try:
        await live_client()          # preflight: authenticates key + wallet, places NO order
    except Exception as e:
        live_rt["last_error"] = "Не вдалося підключитись: " + _mask(e)[:200]
        return JSONResponse(_live_payload())
    live_rt.update(armed=True, disarm_reason="", consec_fail=0, last_error=None)
    logger.warning("LIVE ARMED by user")
    return JSONResponse(_live_payload())



# ====================== Calibration: where is the REAL edge? (facts only) ======================
# At fixed seconds of every window the bot records: the current leader (side with price above/below open), the lead in bps,
# the real Polymarket best ask for that side, and later the real result. The table then shows, per moment in the window,
# how often the leader really won, what the market charged for it, and the average real result per share after fees.
CALIB_THRS = (0.0, 3.0, 6.0, 10.0)               # min |lead| in bps for the table filters


def calib_load(tf: TF):
    try:
        with open(tf.calib_file) as f:
            for row in json.load(f):
                if isinstance(row, list) and len(row) == 8:
                    tf.calib.append(row)
        logger.info(f"calibration {tf.key} loaded: {len(tf.calib)} samples")
    except FileNotFoundError:
        pass
    except Exception as e:
        logger.warning(f"calib load failed: {e}")


def calib_save(tf: TF, force: bool = False):
    if not force and time.time() - tf.calib_saved_at < 120:
        return
    tf.calib_saved_at = time.time()
    try:
        tmp = tf.calib_file + ".tmp"
        with open(tmp, "w") as f:
            json.dump(list(tf.calib), f, separators=(",", ":"))
        os.replace(tmp, tf.calib_file)
    except Exception as e:
        logger.warning(f"calib save failed: {e}")


calib_load(TF5)
calib_load(TF15)


async def calib_fill_ask(client: httpx.AsyncClient, symbol: str, start_unix: int, sample: dict, tf: Optional[TF] = None):
    """Best ask (what the market charges) for the leader side at the checkpoint. Best effort, single request."""
    tf = tf or TF5
    try:
        coin = symbol.replace("USDT", "")
        meta = await paper_market_meta(client, f"{coin.lower()}-updown-{tf.key}-{start_unix}")
        if not meta:
            return
        want = "up" if sample["side"] == "UP" else "down"
        token = next((tok for tok, o in meta[1].items() if o.lower() == want), None)
        if not token:
            return
        r = await client.get("https://clob.polymarket.com/book", params={"token_id": token}, timeout=4.0)
        prices = []
        for x in (r.json().get("asks") or []):
            try:
                p = float(x["price"])
            except Exception:
                continue
            if 0 < p < 1:
                prices.append(p)
        if prices:
            sample["ask"] = min(prices)
    except Exception as e:
        logger.debug(f"calib ask {symbol}: {e}")


def _own_final_price(symbol: str, start_unix: int, secs: int = WINDOW_SECONDS) -> Optional[float]:
    """Last recorded Chainlink tick at the end of the window (the same feed Polymarket settles on).
    Used only when Polymarket does not return the exact close price; None if our ticks do not reach the window end."""
    end = start_unix + secs
    for t, p in reversed(tick_hist.get(symbol, ())):
        if t <= end:
            return p if end - t <= 8 else None
    return None


async def calib_settle(client: httpx.AsyncClient, symbol: str, start_unix: int, pending: list, open_px: Optional[float],
                       tf: Optional[TF] = None):
    """Attach the real result to the samples of a finished window.
    1) the exact close price from Polymarket (it can appear a while after the window ends, so be patient: ~3 min);
    2) otherwise our own last Chainlink tick of the window; 3) otherwise the samples are dropped (and counted)."""
    tf = tf or TF5
    try:
        final, src_name = None, ""
        for i in range(14):
            final = await fetch_polymarket_close(client, symbol, start_unix, tf)
            if final is not None:
                src_name = "exact"
                break
            await asyncio.sleep(4 if i < 2 else 15)
        if final is None:
            final = _own_final_price(symbol, start_unix, tf.seconds)
            src_name = "own_ticks"
        if final is None or not open_px:
            diag["calib"]["dropped"] += len(pending)
            logger.info(f"calib {tf.key} {symbol}: no result for window {start_unix}, {len(pending)} samples dropped")
            return
        outcome = "UP" if final >= open_px else "DOWN"
        for s_ in pending:
            tf.calib.append([s_["coin"], s_["cp"], s_["lead"], 1 if s_["side"] == "UP" else 0,
                             1 if s_["side"] == outcome else 0, s_.get("ask"), s_["mom"], s_["ts"]])
        diag["calib"][src_name] += len(pending)
        calib_save(tf)
    except asyncio.CancelledError:
        raise
    except Exception as e:
        logger.warning(f"calib settle {symbol}: {e}")


def calib_stats(tf: Optional[TF] = None) -> dict:
    tf = tf or TF5
    acc = {thr: {cp: [0, 0, 0, 0.0, 0.0, 0] for cp in tf.cps} for thr in CALIB_THRS}   # n, wins, n_ask, sum_ask, sum_pnl, wins_ask
    for coin, cp, lead, up, win, ask, mom, ts in tf.calib:
        if cp not in acc[0.0]:
            continue
        for thr in CALIB_THRS:
            if abs(lead) >= thr:
                a = acc[thr][cp]
                a[0] += 1
                a[1] += win
                if ask is not None and 0 < ask < 1:
                    a[2] += 1
                    a[3] += ask
                    a[5] += 1 if win else 0
                    a[4] += (1.0 if win else 0.0) - ask - fee_per_share(ask)
    out = {}
    for thr in CALIB_THRS:
        rows = []
        for cp in tf.cps:
            n, w, na, sa, sp, wa = acc[thr][cp]
            # n / WR / price / PnL all describe the same cases: those where a buy price below 100c existed. (WR used to be
            # counted over ALL cases while price and PnL only over the tradable ones, so one row could contradict itself.)
            rows.append({
                "cp": cp, "n": na,
                "wr": round(wa / na * 100, 1) if na else None,
                "ask": round(sa / na * 100, 1) if na else None,
                "pnl": round(sp / na * 100, 2) if na else None,
                "n_ask": na, "n_all": n,
                "wr_all": round(w / n * 100, 1) if n else None,
            })
        out[str(int(thr))] = rows
    return out


async def api_calib(request):
    tf = _tf_from(request)
    return JSONResponse({"total": len(tf.calib), "thresholds": [int(t) for t in CALIB_THRS], "rows": calib_stats(tf)})


# ====================== Reversal reserve (facts from real ticks) ======================
TICK_HIST_MAXLEN = 3000      # ~75 min at 1.5s ticks
tick_hist: Dict[str, deque] = {s: deque(maxlen=TICK_HIST_MAXLEN) for s in SYMBOLS}   # (unix_time, chainlink_price)


def reversal_stats(symbol: str, lead_bps: float, horizon_sec: float) -> Optional[dict]:
    """
    How often did the REAL Chainlink price (as recorded by this bot) move against the current leader
    by at least |lead| bps within `horizon_sec` seconds? Pure counting over recorded ticks, no model.
    """
    if horizon_sec <= 0:
        return None
    h = list(tick_hist[symbol])
    n = len(h)
    if n < 50:
        return {"samples": 0, "hits": 0, "span_min": 0}
    times = [t for t, _ in h]
    span = times[-1] - times[0]
    cushion = abs(lead_bps)
    leader = "UP" if lead_bps >= 0 else "DOWN"
    samples = hits = 0
    j = 0
    for i in range(n):
        target = times[i] + horizon_sec
        if target > times[-1]:
            break
        j = bisect.bisect_left(times, target, max(j, i))
        if j >= n:
            break
        if times[j] - target > 3.0:      # data gap (reconnect / pause) -> do not count this interval
            continue
        d = (h[j][1] - h[i][1]) / h[i][1] * 10000
        samples += 1
        if (leader == "UP" and d <= -cushion) or (leader == "DOWN" and d >= cushion):
            hits += 1
    if span < horizon_sec + 120:
        samples = 0
    return {"samples": samples, "hits": hits, "span_min": int(span // 60)}


def early_signal(symbol: str, ws, price: float, seconds_passed: int, tf: Optional[TF] = None) -> Optional[dict]:
    """Signal BEFORE the regular confirmation time. Returns None unless the evidence is strong:
    a big lead, momentum not reversing, >= 20 min of recorded ticks, (almost) no reversals of this size in that
    history for the time left, AND the random-walk model agrees."""
    tf = tf or TF5
    if not ws.price_to_beat or ws.price_to_beat <= 0:
        return None
    lead = (price - ws.price_to_beat) / ws.price_to_beat * 10000
    if abs(lead) < EARLY_MIN_LEAD_BPS * tf.lead_scale:
        return None
    side = "UP" if lead > 0 else "DOWN"
    mom = momentum_bps(ws.prices, lookback=12)
    if (side == "UP" and mom < 0) or (side == "DOWN" and mom > 0):
        return None                                   # price is already moving back toward open
    time_left = tf.seconds - seconds_passed
    st = reversal_stats(symbol, lead, time_left)
    if not st or st["samples"] < EARLY_MIN_SAMPLES or st["span_min"] < tf.early_min_span:
        return None
    rate = st["hits"] / st["samples"]
    if rate > EARLY_MAX_REVERSAL:
        return None
    p_up = model_prob_up(ws.price_to_beat, price, seconds_passed, ws.series, tf.seconds)
    if p_up is None:
        return None
    p_side = p_up if side == "UP" else 1.0 - p_up
    if p_side < EARLY_MIN_MODEL_P:
        return None
    return {
        "side": side,
        "confidence": round(min(1.0 - rate, p_side), 3),   # the weaker of the two independent estimates
        "lead_bps": round(lead, 2),
        "time_left": time_left,
        "score": 0,
        "mom_short": round(mom, 2),
        "mom_med": round(momentum_bps(ws.prices, lookback=25), 2),
        "reason": "early",
        "rev_hits": st["hits"], "rev_samples": st["samples"], "rev_span_min": st["span_min"],
    }


async def _attach_mkt_price(client: httpx.AsyncClient, entry: dict, coin: str, side: str, start_unix: int,
                            tf: Optional[TF] = None):
    """Remember what the crowd was paying (best ask) when the signal fired."""
    try:
        asks, _ = await _paper_get_asks(client, coin, side, start_unix, tf)
        entry["mkt_price"] = round(asks[0][0], 3) if asks else None
    except Exception as e:
        logger.debug(f"mkt price: {e}")


# ====================== Combined forecast: P(up) from ALL the factors the bot can see ======================
# One probability per coin that the window closes UP, built from: the statistical price model (lead, volatility, time left),
# Chainlink momentum, the exchange price (Coinbase), the Polymarket crowd price, recent Polymarket buying, and the volatility
# regime. The weights start from a sensible prior and are then LEARNED from the bot's own recorded results (logistic
# regression pulled towards the prior, accepted only if it beats the prior on data it has not been fitted on).
# The page shows how often forecasts of each confidence really came true, so the number can be judged, not just believed.
FC_ON = os.getenv("FORECAST", "true").strip().lower() == "true"
FC_MIN_FIT = int(os.getenv("FORECAST_MIN_FIT", "300"))
FC_FEATS = ("lm", "mom", "rl", "rm", "mk", "fl", "vi")
FC_PRIOR = {"b": 0.0, "lm": 0.75, "mom": 0.04, "rl": 0.05, "rm": 0.03, "mk": 0.45, "fl": 0.15, "vi": -0.10}
fc_cache: Dict[tuple, dict] = {}


def _logit(p: float, lo: float = 0.005) -> float:
    p = min(max(p, lo), 1.0 - lo)
    return math.log(p / (1.0 - p))


def _sigm(z: float) -> float:
    z = max(-30.0, min(30.0, z))
    return 1.0 / (1.0 + math.exp(-z))


for _tf in TFS.values():
    _tf.fc_train = deque(maxlen=20000)       # [features(7), p_bot, up(1/0), market_p_up|None, checkpoint second, unix ts]
    _tf.fc_w = dict(FC_PRIOR)
    _tf.fc_info = {"mode": "prior", "n_fit": 0, "at": 0, "note": "ще мало даних"}
    _tf.fc_file = os.getenv("FORECAST_FILE", "forecast.json").replace(".json", f"_{_tf.key}.json")


def fc_load(tf: TF):
    try:
        with open(tf.fc_file) as f:
            d = json.load(f)
        for r in d.get("train", []):
            if isinstance(r, list) and len(r) == 6 and len(r[0]) == len(FC_FEATS):
                tf.fc_train.append(r)
        if isinstance(d.get("w"), dict) and all(k in d["w"] for k in FC_PRIOR):
            tf.fc_w = {k: float(d["w"][k]) for k in FC_PRIOR}
            tf.fc_info = d.get("info") or tf.fc_info
        logger.info(f"forecast[{tf.key}] loaded: {len(tf.fc_train)} samples, mode={tf.fc_info.get('mode')}")
    except FileNotFoundError:
        pass
    except Exception as e:
        logger.warning(f"forecast load failed: {e}")


def fc_save(tf: TF):
    try:
        tmp = tf.fc_file + ".tmp"
        with open(tmp, "w") as f:
            json.dump({"train": list(tf.fc_train), "w": tf.fc_w, "info": tf.fc_info}, f, separators=(",", ":"))
        os.replace(tmp, tf.fc_file)
    except Exception as e:
        logger.warning(f"forecast save failed: {e}")


for _tf in TFS.values():
    fc_load(_tf)


async def _mid_up(client: httpx.AsyncClient, coin: str, start_unix: int, tf: TF) -> Optional[float]:
    """Polymarket crowd probability of UP = the price the market page shows for Up (midpoint, or last trade if the spread is wide)."""
    try:
        q = quote_get(tf, coin + "USDT", 3.0) if QUOTES_ON else None
        if q:
            return q["up"]["price"]
        meta = await paper_market_meta(client, f"{coin.lower()}-updown-{tf.key}-{start_unix}")
        if not meta or not meta[0]:
            return None
        token = next((t for t, o in meta[1].items() if o.lower() == "up"), None)
        if not token:
            return None
        r = await client.get("https://clob.polymarket.com/book", params={"token_id": token}, timeout=3.0)
        book = r.json()
        if r.status_code != 200 or not isinstance(book, dict):
            return None

        def prices(side):
            out = []
            for x in (book.get(side) or []):
                try:
                    if float(x["size"]) > 0:
                        out.append(float(x["price"]))
                except Exception:
                    pass
            return out
        bids, asks = prices("bids"), prices("asks")
        if bids and asks:
            return (max(bids) + min(asks)) / 2.0
        if asks:
            return min(asks)
        if bids:
            return max(bids)
        return None
    except Exception:
        return None


async def _fc_refresh_mid(client, coin, key, start_unix, tf):
    c = fc_cache.get(key)
    if c is not None:
        c["mid"] = await _mid_up(client, coin, start_unix, tf)


async def _fc_refresh_flow(client, coin, key, start_unix, tf):
    c = fc_cache.get(key)
    if c is not None:
        c["flow"] = await flow_check(client, coin, "UP", start_unix, tf)


def fc_kick(client: httpx.AsyncClient, symbol: str, start_unix: int, tf: TF):
    """Refresh the Polymarket-side inputs in the background (never blocks the tick): price every 8 s, buying flow every 30 s."""
    key = (tf.key, symbol)
    c = fc_cache.get(key)
    if c is None or c.get("start") != start_unix:
        c = fc_cache[key] = {"start": start_unix, "mid": None, "mid_ts": 0.0, "flow": None, "flow_ts": 0.0}
    now = time.time()
    coin = symbol.replace("USDT", "")
    if now - c["mid_ts"] >= 8.0:
        c["mid_ts"] = now
        spawn(_fc_refresh_mid(client, coin, key, start_unix, tf))
    if now - c["flow_ts"] >= 30.0:
        c["flow_ts"] = now
        spawn(_fc_refresh_flow(client, coin, key, start_unix, tf))


MK_LO, MK_HI = 0.03, 0.97      # quotes outside this range are placeholders (empty/one-sided book): on recorded data UP really won 30% when the
                               # quote said <=2c and only 55% when it said >=98c on 5m, so they carry no information


def mk_ok(p) -> bool:
    return p is not None and MK_LO < p < MK_HI


def fc_features(symbol: str, ws, tf: TF, price: float, t_now: float, start_unix: int):
    """(feature vector, readable parts) or None when the model cannot say anything yet."""
    p_model = model_prob_up(ws.price_to_beat, price, t_now, ws.series, tf.seconds)
    if p_model is None:
        return None
    lm = _logit(p_model)
    mom = max(-5.0, min(5.0, momentum_bps(ws.prices, 25) / 10.0))
    r = ref_info(symbol, "UP", start_unix) or {}
    rl = max(-5.0, min(5.0, (r.get("lead_bps") or 0.0) / 10.0))
    rm = max(-5.0, min(5.0, (r.get("mom10_bps") or 0.0) / 10.0))
    c = fc_cache.get((tf.key, symbol)) or {}
    fresh = c.get("start") == start_unix
    qlive = quote_get(tf, symbol, 3.0) if QUOTES_ON else None
    mid = qlive["up"]["price"] if qlive else (c.get("mid") if fresh else None)     # the live market price when we have it
    mk = _logit(mid, 0.01) if mk_ok(mid) else 0.0
    fl_raw = c.get("flow") if fresh else None
    share = fl_raw.get("share") if fl_raw else None
    fl = (share - 0.5) * 2.0 if (share is not None and fl_raw["usd"] >= FLOW_MIN_USD) else 0.0
    vs = vol_state.get(symbol) or {}
    ratio = vs.get("ratio") or 1.0
    vi = max(0.0, min(ratio, 5.0) - 1.0) * lm
    x = [lm, mom, rl, rm, mk, fl, vi]
    sig = realized_sigma(ws.series)
    left = max(tf.seconds - t_now, 0.0)
    parts = {"model": round(p_model, 3), "market": round(mid, 3) if mid is not None else None,
             "ref": r.get("lead_bps"), "flow": round(share * 100) if (share is not None and fl_raw["usd"] >= FLOW_MIN_USD) else None,
             "vol": round(ratio, 1) if vs.get("ratio") else None,
             "sigma_bps": round(sig * math.sqrt(left) * 1e4, 1) if sig else None}
    return x, parts


def fc_p(tf: TF, x) -> float:
    w = tf.fc_w
    return _sigm(w["b"] + sum(w[k] * v for k, v in zip(FC_FEATS, x)))


def fc_forecast(symbol: str, ws, tf: TF, price: float, t_now: float, start_unix: int) -> Optional[dict]:
    try:
        if not FC_ON or not ws.price_to_beat or not price:
            return None
        got = fc_features(symbol, ws, tf, price, t_now, start_unix)
        if not got:
            return None
        x, parts = got
        p_up = fc_p(tf, x)
        out = {"p_up": round(p_up, 3), "mode": tf.fc_info.get("mode", "prior"), "n": len(tf.fc_train), "parts": parts}
        ms = _model_ms(ws.price_to_beat, price, t_now, ws.series, tf.seconds)
        if ms:
            # expected (final - open) implied by the combined probability: P(up) = Phi(E / std)  =>  E = std * Phi^-1(P)
            exp_move = ms[1] * NormalDist().inv_cdf(min(max(p_up, 0.001), 0.999))
            out["exp"] = round(exp_move, 6)
            out["exp_bps"] = round(exp_move / ws.price_to_beat * 1e4, 1)
        return out
    except Exception as e:
        logger.debug(f"forecast: {e}")
        return None


def fc_make_sample(symbol: str, ws, tf: TF, price: float, t_now: float, start_unix: int, cp: int) -> Optional[dict]:
    try:
        got = fc_features(symbol, ws, tf, price, t_now, start_unix)
        if not got:
            return None
        x, parts = got
        return {"x": [round(v, 4) for v in x], "p": round(fc_p(tf, x), 4), "mk": parts["market"], "cp": cp}
    except Exception:
        return None


async def fc_settle(client: httpx.AsyncClient, symbol: str, start_unix: int, pending: list, open_px: Optional[float],
                    fallback: Optional[float], tf: TF):
    """The window has ended: attach the real result to the forecast samples (Polymarket close, else our own last price)."""
    try:
        final = None
        for d in (3, 4, 8, 10, 15, 15, 15, 15, 15, 15):
            await asyncio.sleep(d)
            final = await fetch_polymarket_close(client, symbol, start_unix, tf)
            if final is not None:
                break
        if final is None:
            final = fallback
        if final is None or not open_px:
            return
        y = 1 if final >= open_px else 0
        ts = int(time.time())
        for smp in pending:
            tf.fc_train.append([smp["x"], smp["p"], y, smp["mk"], smp["cp"], ts])
    except Exception as e:
        logger.warning(f"forecast settle error: {e}")


def _fc_fit(rows: list, prior: dict) -> dict:
    keys = ["b"] + list(FC_FEATS)
    w = [prior[k] for k in keys]
    w0 = list(w)
    n = len(rows)
    for _ in range(80):
        g = [0.0] * len(w)
        for x, y in rows:
            e = _sigm(w[0] + sum(w[i + 1] * x[i] for i in range(len(FC_FEATS)))) - y
            g[0] += e
            for i in range(len(FC_FEATS)):
                g[i + 1] += e * x[i]
        for j in range(len(w)):
            w[j] = max(-3.0, min(3.0, w[j] - 0.2 * (g[j] / n + 0.1 * (w[j] - w0[j]))))
    return dict(zip(keys, w))


def _brier(w: dict, rows: list) -> float:
    return sum((_sigm(w["b"] + sum(w[k] * v for k, v in zip(FC_FEATS, x))) - y) ** 2 for x, y in rows) / len(rows)


def fc_refit(tf: TF):
    """Learn the weights from recorded results; keep them only if they beat the prior on the newest 20% (not used for fitting)."""
    data = []
    for r in list(tf.fc_train)[-4000:]:
        x = list(r[0])
        if not mk_ok(r[3]):
            x[4] = 0.0                                  # recorded placeholder quote: no market information
        data.append((x, r[2]))
    if len(data) < FC_MIN_FIT:
        tf.fc_info = {"mode": "prior", "n_fit": len(data), "at": int(time.time()), "note": f"ще мало даних ({len(data)}/{FC_MIN_FIT})"}
        return
    cut = int(len(data) * 0.8)
    train, hold = data[:cut], data[cut:]
    cand = _fc_fit(train, FC_PRIOR)
    b_new, b_old = _brier(cand, hold), _brier(FC_PRIOR, hold)
    if b_new <= b_old:
        tf.fc_w = cand
        tf.fc_info = {"mode": "learned", "n_fit": len(train), "at": int(time.time()),
                      "note": f"перевірка на нових даних: помилка {b_new:.3f} проти {b_old:.3f} у початкової моделі"}
    else:
        tf.fc_w = dict(FC_PRIOR)
        tf.fc_info = {"mode": "prior", "n_fit": len(train), "at": int(time.time()),
                      "note": f"навчена модель не краща на нових даних ({b_new:.3f} проти {b_old:.3f}), лишаю початкову"}


async def fc_fit_loop():
    await asyncio.sleep(30)
    while True:
        for tf in TFS.values():
            try:
                await asyncio.to_thread(fc_refit, tf)
                await asyncio.to_thread(fc_save, tf)
            except Exception as e:
                logger.warning(f"forecast fit error: {e}")
        await asyncio.sleep(600)


async def api_forecast_stats(request):
    tf = _tf_from(request)
    rows = list(tf.fc_train)
    out = {"n": len(rows), "mode": tf.fc_info.get("mode", "prior"), "note": tf.fc_info.get("note", ""), "rel": [], "brier": None}
    for lo in (0.5, 0.6, 0.7, 0.8, 0.9):
        hi = lo + 0.1 if lo < 0.9 else 1.01
        grp = [r for r in rows if lo <= max(r[1], 1 - r[1]) < hi]
        if grp:
            hits = sum(1 for r in grp if (r[1] >= 0.5) == (r[2] == 1))
            out["rel"].append({"lo": int(lo * 100), "hi": int(round(min(hi, 1.0) * 100)), "n": len(grp),
                               "pred": round(sum(max(r[1], 1 - r[1]) for r in grp) / len(grp) * 100, 1),
                               "hit": round(hits / len(grp) * 100, 1)})
    both = [r for r in rows if mk_ok(r[3])]      # only real quotes: placeholders of 1c/99c made the market look worse than it is
    if len(both) >= 30:
        out["brier"] = {"n": len(both), "skipped_placeholder_quotes": sum(1 for r in rows if r[3] is not None and not mk_ok(r[3])),
                        "bot": round(sum((r[1] - r[2]) ** 2 for r in both) / len(both), 4),
                        "model": round(sum((_sigm(r[0][0]) - r[2]) ** 2 for r in both) / len(both), 4),
                        "market": round(sum((r[3] - r[2]) ** 2 for r in both) / len(both), 4)}
    return JSONResponse(out)


# ====================== Live Polymarket quote board (what the market page shows) ======================
# One batched request per second for the Up and Down tokens of every current 5m/15m market.
# Polymarket shows the MIDPOINT of best bid/ask as the price, or the last trade when the spread is wider than 10c;
# the buy buttons show the best ask. The bot now shows and uses exactly these numbers (no more 3-8 s old copies).
QUOTES_ON = os.getenv("QUOTES", "true").strip().lower() == "true"
quotes: Dict[tuple, dict] = {}                 # (tf.key, symbol) -> {"start", "ts", "up": {...}, "down": {...}}
_quote_meta_cache: Dict[tuple, tuple] = {}     # (tf.key, symbol, start) -> (up_token, down_token)
_quote_meta_miss: Dict[tuple, float] = {}
quote_diag = {"ok": 0, "fail": 0, "batch": True, "last": 0.0, "error": None}


def _quote_from_book(book: dict) -> Optional[dict]:
    def lv(side):
        out = []
        for x in (book.get(side) or []):
            try:
                pr, sz = float(x["price"]), float(x["size"])
            except Exception:
                continue
            if sz > 0 and 0 < pr < 1.0001:
                out.append(pr)
        return out
    bids, asks = lv("bids"), lv("asks")
    bid = max(bids) if bids else None
    ask = min(asks) if asks else None
    ask99 = min([a for a in asks if a <= 0.99] or [None]) if asks else None
    try:
        last = float(book.get("last_trade_price")) if book.get("last_trade_price") not in (None, "") else None
    except Exception:
        last = None
    mid = (bid + ask) / 2.0 if (bid is not None and ask is not None) else None
    if mid is not None and (ask - bid) <= 0.10:
        price = mid
    elif last is not None and last > 0:
        price = last
    else:
        price = mid if mid is not None else (ask if ask is not None else bid)
    if price is None:
        return None
    return {"bid": bid, "ask": ask, "ask99": ask99, "mid": mid, "last": last, "price": price}


async def _quote_meta(client: httpx.AsyncClient, tf: TF, symbol: str, start: int):
    key = (tf.key, symbol, start)
    if key in _quote_meta_cache:
        return _quote_meta_cache[key]
    if time.time() - _quote_meta_miss.get(key, 0.0) < 3.0:
        return None
    try:
        meta = await asyncio.wait_for(paper_market_meta(client, f"{symbol.replace('USDT', '').lower()}-updown-{tf.key}-{start}"), 6.0)
        up = next((t for t, o in (meta[1] if meta else {}).items() if o.lower() == "up"), None)
        dn = next((t for t, o in (meta[1] if meta else {}).items() if o.lower() == "down"), None)
        if up and dn:
            _quote_meta_cache[key] = (up, dn)
            for k in [k for k in _quote_meta_cache if k[2] < start - 1800]:
                _quote_meta_cache.pop(k, None)
            return (up, dn)
    except Exception:
        pass
    _quote_meta_miss[key] = time.time()
    return None


async def _fetch_books(client: httpx.AsyncClient, ids: list) -> dict:
    """{token_id: book}. One batched POST; if that is not available, single requests (slower loop)."""
    if quote_diag["batch"]:
        try:
            r = await client.post("https://clob.polymarket.com/books", json=[{"token_id": t} for t in ids], timeout=4.0)
            data = r.json() if r.status_code == 200 else None
            if isinstance(data, list):
                out = {str(b.get("asset_id")): b for b in data if isinstance(b, dict) and b.get("asset_id")}
                if out:
                    return out
        except Exception as e:
            quote_diag["error"] = repr(e)[:120]
        quote_diag["batch"] = False                      # fall back to single requests and try batching again later
        quote_diag["batch_off_at"] = time.time()
    elif time.time() - quote_diag.get("batch_off_at", 0.0) > 120:
        quote_diag["batch"] = True

    sem = asyncio.Semaphore(6)

    async def one(t):
        async with sem:
            try:
                r = await client.get("https://clob.polymarket.com/book", params={"token_id": t}, timeout=3.0)
                b = r.json()
                if r.status_code == 200 and isinstance(b, dict):
                    b.setdefault("asset_id", t)
                    return t, b
            except Exception:
                pass
            return t, None
    return {t: b for t, b in await asyncio.gather(*(one(t) for t in ids)) if b}


async def quotes_loop():
    async with httpx.AsyncClient(headers={"User-Agent": "Mozilla/5.0"}) as client:
        while True:
            t0 = time.monotonic()
            try:
                jobs = []
                for tf in (TFS.values() if ENABLE_15M else [TF5]):
                    start = get_window_start_unix(tf)
                    for sym in tf.state:
                        jobs.append((tf, sym, start))
                metas = await asyncio.gather(*(_quote_meta(client, tf, sym, st) for tf, sym, st in jobs))
                live_jobs = [(tf, sym, st, m_) for (tf, sym, st), m_ in zip(jobs, metas) if m_]
                ids = sorted({t for _, _, _, m_ in live_jobs for t in m_})
                if ids:
                    books = await _fetch_books(client, ids)
                    now = time.time()
                    for tf, sym, st, (up, dn) in live_jobs:
                        qu, qd = books.get(up), books.get(dn)
                        qu = _quote_from_book(qu) if qu else None
                        qd = _quote_from_book(qd) if qd else None
                        if qu and qd:
                            quotes[(tf.key, sym)] = {"start": st, "ts": now, "up": qu, "down": qd}
                    quote_diag["ok"] += 1
                    quote_diag["last"] = now
            except asyncio.CancelledError:
                raise
            except Exception as e:
                quote_diag["fail"] += 1
                quote_diag["error"] = repr(e)[:120]
                logger.warning(f"quotes loop: {e}")
            await asyncio.sleep(max(0.2, (1.0 if quote_diag["batch"] else 3.0) - (time.monotonic() - t0)))


def quote_get(tf: TF, symbol: str, max_age: float = 4.0) -> Optional[dict]:
    q = quotes.get((tf.key, symbol))
    if q and q["start"] == get_window_start_unix(tf) and time.time() - q["ts"] <= max_age:
        return q
    return None


def _quote_view(tf: TF, symbol: str, max_age: float = 10.0) -> Optional[dict]:
    q = quote_get(tf, symbol, max_age)
    if not q:
        return None

    def c(v):
        return None if v is None else round(v * 100.0, 1)
    return {"u": c(q["up"]["price"]), "d": c(q["down"]["price"]), "ua": c(q["up"]["ask"]), "da": c(q["down"]["ask"]),
            "age": round(time.time() - q["ts"], 1)}


async def api_open_debug(request):
    """For each finished window: the open we used, what Polymarket returned (and when it changed), our own 60 s TWAP and the
    plain spot price: shows at a glance which of them equals the number on the market page."""
    return JSONResponse(list(open_debug)[:60])


async def api_ticks(request):
    """Tiny payload for the fast price refresh: live Chainlink price + live Polymarket quote of every coin."""
    tf = _tf_from(request)
    out = {}
    mono = time.monotonic()
    for sym in tf.state:
        px = live_chainlink.get(sym)
        ts = live_chainlink_ts.get(sym)
        out[sym.replace("USDT", "")] = {
            "p": round(px, 6) if px is not None else None,
            "a": round(mono - ts, 1) if ts is not None else None,
            "q": _quote_view(tf, sym),
        }
    return JSONResponse({"tf": tf.key, "t": time.time(), "c": out})


# ====================== Market-price gate: no signals when Polymarket has already decided ======================
# A signal is only useful while the market is still unsure. When the side already costs 95-99c the bet pays ~1-5c
# and one loss wipes out dozens of wins, so such a signal is held back (and released if the price comes back down).
SIGNAL_CFG_FILE = os.getenv("SIGNAL_CFG_FILE", "signal_cfg.json")
sig_cfg = {"min_mkt": int(os.getenv("SIGNAL_MIN_MKT", "70")),      # cents; 0 = no lower limit
           "max_mkt": int(os.getenv("SIGNAL_MAX_MKT", "99")),      # cents; 0 = no upper limit
           "value_only": False,                                    # (retired) normal signals are never hidden any more
           "value_on": True,                                       # also produce "market is wrong" signals next to the normal ones
           "v_max_ask": 15,                                        # cents: the side must cost at most this
           "v_min_edge": 30}                                       # percentage points: model probability - price - fee


def sig_cfg_save():
    try:
        with open(SIGNAL_CFG_FILE, "w") as f:
            json.dump(sig_cfg, f)
    except Exception as e:
        logger.warning(f"signal cfg save failed: {e}")


def sig_cfg_load():
    try:
        with open(SIGNAL_CFG_FILE) as f:
            d = json.load(f)
        for k in ("min_mkt", "max_mkt"):
            if d.get(k) is not None:
                sig_cfg[k] = max(0, min(99, int(float(d[k]))))
        if d.get("value_on") is not None:
            sig_cfg["value_on"] = bool(d["value_on"])
        if d.get("v_max_ask") is not None:
            sig_cfg["v_max_ask"] = max(1, min(50, int(float(d["v_max_ask"]))))
        if d.get("v_min_edge") is not None:
            sig_cfg["v_min_edge"] = max(5, min(95, int(float(d["v_min_edge"]))))
    except FileNotFoundError:
        pass
    except Exception as e:
        logger.warning(f"signal cfg load failed: {e}")


sig_cfg_load()


async def _mkt_ask_once(client: httpx.AsyncClient, coin: str, side: str, start_unix: int, tf: TF) -> Optional[float]:
    """Best ask (0..1) of the side right now. 1.0 = nothing left to buy below 99c (market decided).
    None = unknown (network / market not found): never blocks a signal."""
    try:
        q = quote_get(tf, coin + "USDT", 3.0) if QUOTES_ON else None
        if q:
            side_q = q["up" if side == "UP" else "down"]
            return side_q["ask99"] if side_q["ask99"] is not None else 1.0
        meta = await paper_market_meta(client, f"{coin.lower()}-updown-{tf.key}-{start_unix}")
        if not meta or not meta[0]:
            return None
        want = "up" if side == "UP" else "down"
        token = next((t for t, o in meta[1].items() if o.lower() == want), None)
        if not token:
            return None
        r = await client.get("https://clob.polymarket.com/book", params={"token_id": token}, timeout=3.0)
        book = r.json()
        if r.status_code != 200 or not isinstance(book, dict) or "asks" not in book:
            return None
        asks = []
        for x in (book.get("asks") or []):
            try:
                pr, sz = float(x["price"]), float(x["size"])
            except Exception:
                continue
            if 0 < pr <= 0.99 and sz > 0:
                asks.append(pr)
        return min(asks) if asks else 1.0
    except Exception as e:
        logger.debug(f"mkt gate price: {e}")
        return None


# ====================== "Market is wrong": cheap side that the price model says is almost certain ======================
# Example: the market sells DOWN for 4c while the model gives DOWN ~100% (the price has already moved and the exchange agrees).
# Such a ticket pays ~25x. It fires at most once per coin per window, only with the Polymarket open confirmed, only if the
# exchange price does not disagree, and its own win/loss/ROI is tracked separately so the idea can be judged by facts.
value_diag = {"checks": 0, "no_open": 0, "p_low": 0, "ref_block": 0, "no_ask": 0, "ask_high": 0, "edge_low": 0, "fired": 0,
              "best_ask_when_sure": {}, "last_reason": None}
VALUE_ON = os.getenv("VALUE_SCAN", "true").strip().lower() == "true"
VALUE_MIN_P = float(os.getenv("VALUE_MIN_P", "0.85"))
VALUE_FROM = float(os.getenv("VALUE_FROM", "45"))


async def value_scan(client: httpx.AsyncClient, symbol: str, ws: "WindowState", price: float, seconds_passed: int,
                     start_unix: int, window_start: datetime, now_utc: datetime, tf: TF):
    try:
        k = tf.time_scale
        if ws.value_sent or not ws.price_to_beat:
            return
        if seconds_passed < VALUE_FROM * k or seconds_passed > tf.seconds - 8 * k:
            return
        value_diag["checks"] += 1
        if not ws.open_confirmed:
            value_diag["no_open"] += 1
            return
        p_up = model_prob_up(ws.price_to_beat, price, seconds_passed, ws.series, tf.seconds)
        if p_up is None:
            return
        side = "UP" if p_up >= 0.5 else "DOWN"
        p_side = p_up if side == "UP" else 1.0 - p_up
        if p_side < VALUE_MIN_P:
            value_diag["p_low"] += 1
            return
        r = ref_info(symbol, side, start_unix)
        if r and not r.get("ok", True):
            value_diag["ref_block"] += 1
            value_diag["last_reason"] = f"{symbol} {tf.key}: біржа не підтверджує {side}"
            return
        coin = symbol.replace("USDT", "")
        g = ws.val_gate
        if g is None or g[0] != side or time.monotonic() - ws.val_gate_ts >= (1.0 if QUOTES_ON else 3.0):
            ask = await _mkt_ask_once(client, coin, side, start_unix, tf)
            ws.val_gate, ws.val_gate_ts = (side, ask), time.monotonic()
        else:
            ask = g[1]
        if ask is None or ask < 0.01:
            value_diag["no_ask"] += 1
            return
        # how cheap was the side the model was sure about? (shows whether the market ever sold it cheaply enough)
        bk = value_diag["best_ask_when_sure"]
        key = f"{symbol.replace('USDT', '')}/{tf.key}"
        if key not in bk or ask < bk[key]["ask"]:
            bk[key] = {"ask": round(ask, 3), "p": round(p_side, 3), "at": seconds_passed, "side": side}
        if ask > sig_cfg["v_max_ask"] / 100.0:
            value_diag["ask_high"] += 1
            return
        edge = p_side - PAPER_MODEL_HAIRCUT - ask - fee_per_share(ask)
        if edge * 100.0 < sig_cfg["v_min_edge"]:
            value_diag["edge_low"] += 1
            return
        value_diag["fired"] += 1
        ws.value_sent = True
        lead = (price - ws.price_to_beat) / ws.price_to_beat * 1e4
        entry = {
            "side": side, "confidence": round(p_side, 3), "score": None, "reason": "value",
            "lead_bps": round(lead, 2), "mode": "value", "fired_at": seconds_passed, "symbol": coin,
            "momentum_bps": 0, "price": price, "open": ws.price_to_beat, "time": now_utc.isoformat(),
            "window_start": window_start.isoformat(), "model_p": round(p_side, 3),
            "mkt_price": round(ask, 3), "edge": round(edge * 100.0, 1),
        }
        ws.value_entry = entry
        tf.signal_history.insert(0, entry)
        tg_signal(entry, tf.key)
        if len(tf.signal_history) > HISTORY_KEEP:
            del tf.signal_history[HISTORY_KEEP:]
        if tf is TF5:
            ctx = build_entry_ctx(symbol, side, start_unix, seconds_passed, abs(lead), tf)
            entry["ind"] = _ind_summary(ctx)
            spawn(paper_open(client, symbol, side, start_unix, p_side, "value", ctx))
        logger.info(f"VALUE[{tf.key}@{seconds_passed}s] {symbol} {side} ask={ask:.3f} model={p_side:.3f} edge={edge*100:.1f}")
    except Exception as e:
        logger.warning(f"value scan error: {e}")


def value_stats(history: list) -> dict:
    """wins / losses / ROI of the "market is wrong" signals: ROI = result per share relative to what a share cost (fee included)."""
    w = l = 0
    pnl = cost = 0.0
    for h in history:
        if h.get("mode") != "value" or h.get("result") not in ("win", "loss") or h.get("mkt_price") is None:
            continue
        c = h["mkt_price"] + fee_per_share(h["mkt_price"])
        cost += c
        if h["result"] == "win":
            w += 1
            pnl += 1.0 - c
        else:
            l += 1
            pnl -= c
    return {"wins": w, "losses": l, "roi": round(pnl / cost * 100.0, 1) if cost else None}


async def api_signal_cfg(request):
    if request.method == "POST":
        try:
            b = await request.json()
            for k in ("min_mkt", "max_mkt"):
                if b.get(k) is not None:
                    sig_cfg[k] = max(0, min(99, int(float(b[k]))))
            if sig_cfg["max_mkt"] and sig_cfg["min_mkt"] > sig_cfg["max_mkt"]:
                sig_cfg["min_mkt"] = sig_cfg["max_mkt"]
            if b.get("value_on") is not None:
                sig_cfg["value_on"] = bool(b["value_on"])
            if b.get("v_max_ask") is not None:
                sig_cfg["v_max_ask"] = max(1, min(50, int(float(b["v_max_ask"]))))
            if b.get("v_min_edge") is not None:
                sig_cfg["v_min_edge"] = max(5, min(95, int(float(b["v_min_edge"]))))
            sig_cfg_save()
        except Exception:
            pass
    return JSONResponse(dict(sig_cfg))


# ====================== Volatility monitor ======================
# Compares how fast the REAL Chainlink price moved over the last ~45 s with the coin's own normal level
# (median of per-minute realized volatility over the recorded history). Ratio x1.0 = normal.
# An "event" starts when the ratio stays >= VOL_ON for a few seconds and ends when it stays < VOL_OFF for ~30 s.
# This is display only: it does NOT change signals or trades.
VOL_SHORT_SEC = float(os.getenv("VOL_SHORT_SEC", "45"))
VOL_ON = float(os.getenv("VOL_ON", "2.0"))
VOL_OFF = float(os.getenv("VOL_OFF", "1.4"))
VOL_HIGH = float(os.getenv("VOL_HIGH", "3.0"))
VOL_EXTREME = float(os.getenv("VOL_EXTREME", "4.5"))
VOL_START_HOLD = 8.0       # seconds the ratio must stay above VOL_ON before an event is declared (start time = first moment above)
VOL_END_HOLD = 30.0        # seconds below VOL_OFF before the event is declared over (end time = first moment below)
VOL_MIN_HISTORY_SEC = 600  # need >= 10 min of recorded ticks to know what "normal" is
VOL_LEVELS = {0: "спокійно", 1: "помірна", 2: "висока", 3: "екстремальна"}

vol_state: Dict[str, dict] = {s: {"active": False, "first_above": None, "below_since": None, "ratio": None, "level": 0,
                                  "warm": True, "now_bps": None, "typ_bps": None, "range_bps": None, "event": None}
                              for s in SYMBOLS}
vol_events: List[dict] = []      # newest first; a running event stays in this list and is updated in place
_vol_seq = 0


def _vol_level(r: float) -> int:
    return 3 if r >= VOL_EXTREME else 2 if r >= VOL_HIGH else 1 if r >= VOL_ON else 0


def vol_measure(symbol: str) -> Optional[dict]:
    pts = list(tick_hist[symbol])
    if len(pts) < 60:
        return None
    t_end = pts[-1][0]
    if t_end - pts[0][0] < VOL_MIN_HISTORY_SEC:
        return {"warm": True}
    cut = t_end - VOL_SHORT_SEC
    s2_short = dt_short = 0.0
    buckets: Dict[int, list] = {}
    lo = hi = pts[-1][1]
    for (t0, p0), (t1, p1) in zip(pts, pts[1:]):
        dt = t1 - t0
        if dt <= 0 or dt > 5.0 or p0 <= 0 or p1 <= 0:      # skip data gaps (reconnects)
            continue
        r = math.log(p1 / p0)
        if t1 >= cut:
            s2_short += r * r
            dt_short += dt
            lo, hi = min(lo, p1), max(hi, p1)
        elif t1 < cut - 30:                                # the baseline never includes the window being judged
            b = buckets.setdefault(int(t1 // 60), [0.0, 0.0])
            b[0] += r * r
            b[1] += dt
    base_list = sorted(math.sqrt(b[0] / b[1]) for b in buckets.values() if b[1] >= 30)
    if len(base_list) < 6 or dt_short < 15:
        return {"warm": True}
    base = max(base_list[len(base_list) // 2], 5e-6)
    short = math.sqrt(s2_short / dt_short)
    k = math.sqrt(VOL_SHORT_SEC) * 10000.0                  # per-sqrt-second -> bps over VOL_SHORT_SEC
    price = pts[-1][1]
    return {"warm": False, "ratio": short / base, "now_bps": short * k, "typ_bps": base * k,
            "range_bps": (hi - lo) / price * 10000.0, "price": price}


def vol_update(symbol: str):
    global _vol_seq
    st = vol_state[symbol]
    now = time.time()
    m = vol_measure(symbol)
    if m is None or m.get("warm"):
        st.update(warm=True, ratio=None, level=0, now_bps=None, typ_bps=None, range_bps=None)
        return
    ratio, price = m["ratio"], m["price"]
    st.update(warm=False, ratio=round(ratio, 2), level=_vol_level(ratio), now_bps=round(m["now_bps"], 2),
              typ_bps=round(m["typ_bps"], 2), range_bps=round(m["range_bps"], 2))
    coin = symbol.replace("USDT", "")
    if not st["active"]:
        if ratio >= VOL_ON:
            if st["first_above"] is None:
                st["first_above"] = (now, price)
            elif now - st["first_above"][0] >= VOL_START_HOLD:
                _vol_seq += 1
                t0, p0 = st["first_above"]
                ev = {"id": _vol_seq, "symbol": coin, "start": int(t0), "end": None, "active": True,
                      "peak_ratio": round(ratio, 2), "peak_level": _vol_level(ratio),
                      "start_price": p0, "last_price": price, "hi": max(p0, price), "lo": min(p0, price)}
                st.update(active=True, event=ev, below_since=None)
                vol_events.insert(0, ev)
                del vol_events[60:]
                logger.info(f"VOLATILITY START {coin} x{ratio:.1f}")
        else:
            st["first_above"] = None
        return
    ev = st["event"]
    ev["last_price"] = price
    ev["hi"], ev["lo"] = max(ev["hi"], price), min(ev["lo"], price)
    if ratio > ev["peak_ratio"]:
        ev["peak_ratio"], ev["peak_level"] = round(ratio, 2), _vol_level(ratio)
    if ratio < VOL_OFF:
        if st["below_since"] is None:
            st["below_since"] = (now, price)
        elif now - st["below_since"][0] >= VOL_END_HOLD:
            ev["end"], ev["last_price"], ev["active"] = int(st["below_since"][0]), st["below_since"][1], False
            st.update(active=False, event=None, first_above=None, below_since=None)
            logger.info(f"VOLATILITY END {coin} peak x{ev['peak_ratio']}")
    else:
        st["below_since"] = None


def _vol_event_view(ev: dict) -> dict:
    p0 = ev["start_price"] or 1.0
    end = ev["end"] or int(time.time())
    return {"id": ev["id"], "symbol": ev["symbol"], "start": ev["start"], "end": ev["end"], "active": ev["active"],
            "dur": max(0, end - ev["start"]), "peak_ratio": ev["peak_ratio"], "peak_level": ev["peak_level"],
            "move_bps": round((ev["last_price"] - p0) / p0 * 10000.0, 1),
            "range_bps": round((ev["hi"] - ev["lo"]) / p0 * 10000.0, 1)}


def _vol_payload() -> dict:
    coins = {}
    for sym, st in vol_state.items():
        ev = st["event"] if st["active"] else None
        coins[sym.replace("USDT", "")] = {
            "warm": st["warm"], "ratio": st["ratio"], "level": st["level"], "label": VOL_LEVELS[st["level"]],
            "active": st["active"], "since": ev["start"] if ev else None,
            "peak_ratio": ev["peak_ratio"] if ev else None, "peak_label": VOL_LEVELS[ev["peak_level"]] if ev else None,
            "now_bps": st["now_bps"], "typ_bps": st["typ_bps"], "range_bps": st["range_bps"],
        }
    return {"short_sec": int(VOL_SHORT_SEC), "on": VOL_ON, "off": VOL_OFF, "high": VOL_HIGH, "extreme": VOL_EXTREME,
            "coins": coins, "events": [_vol_event_view(e) for e in vol_events[:30]]}


# ====================== RTDS Chainlink ======================
RTDS_URL = "wss://ws-live-data.polymarket.com"
cl_hist: Dict[str, deque] = {}     # symbol -> (unix ts, chainlink price), kept to rebuild the 60 s TWAP that Polymarket uses
twap_hist: Dict[str, deque] = {}   # symbol -> (unix ts, official Chainlink 60 s TWAP), one tick per second
twap_diag = {"msgs": 0, "last": 0.0, "symbols": set()}
OPEN_TWAP_SETTLE_SEC = float(os.getenv("OPEN_TWAP_SETTLE_SEC", "2"))   # the official TWAP tick is exact: use it as soon as it is there
OPEN_TWAP_WAIT = float(os.getenv("OPEN_TWAP_WAIT", "12"))              # wait this long for it before falling back to our own mean
OPEN_SETTLE_SEC = float(os.getenv("OPEN_SETTLE_SEC", "15"))        # show / use the open only this long after the window start ...
OPEN_STABLE_SEC = float(os.getenv("OPEN_STABLE_SEC", "6"))         # ... and only when Polymarket's number has not changed for this long
OPEN_FALLBACK_SEC = float(os.getenv("OPEN_FALLBACK_SEC", "40"))    # Polymarket silent for this long -> use our own 60 s TWAP (marked ≈)
OPEN_REFRESH_UNTIL = float(os.getenv("OPEN_REFRESH_UNTIL", "120")) # keep asking Polymarket (slowly) until this second, to catch corrections
open_debug: deque = deque(maxlen=300)
CL_FRESH_SEC = float(os.getenv("CL_FRESH_SEC", "15"))   # Chainlink tick older than this = stale -> coin is paused (no signals)
RTDS_DEAD_SEC = 15.0          # no Chainlink price at all for this long -> reconnect
RTDS_SYMBOL_DEAD_SEC = 30.0   # a coin that was updating and then went silent this long -> reconnect
live_chainlink_ts: Dict[str, float] = {}   # symbol -> time.monotonic() of the last tick
diag: dict = {"rtds_reconnects": 0, "last_reconnect": "", "last_reconnect_at": None,
              "calib": {"exact": 0, "own_ticks": 0, "dropped": 0}}


# ====================== PolyBolt: Polymarket's new authenticated price stream ======================
# The old public RTDS price topics are being retired. PolyBolt carries the same Chainlink prices and the official 60 s TWAP
# for all seven coins, but needs the CLOB API credentials (set them as environment variables in Render, never in the code):
#   POLYMARKET_API_KEY, POLYMARKET_API_SECRET, POLYMARKET_API_PASSPHRASE
def _clean_cred(v: str) -> str:
    """CLOB credentials never contain spaces / quotes / line breaks; a copy-paste from a wrapped log line often adds them."""
    return "".join(ch for ch in (v or "") if not ch.isspace() and ch not in "\"'")


PB_KEY = _clean_cred(os.getenv("POLYMARKET_API_KEY") or os.getenv("CLOB_API_KEY") or "")
PB_SECRET = _clean_cred(os.getenv("POLYMARKET_API_SECRET") or os.getenv("CLOB_API_SECRET") or "")
PB_PASS = _clean_cred(os.getenv("POLYMARKET_API_PASSPHRASE") or os.getenv("POLYMARKET_PASSPHRASE") or os.getenv("CLOB_API_PASSPHRASE") or "")
pb_wake = None   # asyncio.Event, created inside the running loop (see polybolt_loop)
CHAINLINK_API_KEY = (os.getenv("CHAINLINK_API_KEY") or "").strip()  # not used by PolyBolt auth; kept only for display in /health
PB_MISSING_ENV = [name for name, value in (
    ("POLYMARKET_API_KEY", PB_KEY),
    ("POLYMARKET_API_SECRET", PB_SECRET),
    ("POLYMARKET_API_PASSPHRASE", PB_PASS),
) if not value]
POLYBOLT_ON = not PB_MISSING_ENV
PB_URL = os.getenv("POLYBOLT_URL", "wss://ws-live-v2.polymarket.com/ws")
pb_diag = {"on": POLYBOLT_ON, "connected": False, "authed": False, "msgs": 0, "twap_msgs": 0, "spot_msgs": 0, "last": 0.0, "error": None, "reconnects": 0,
           "spot_last": 0.0, "acks": {}}


pb_coin_ts: Dict[str, float] = {}      # monotonic time of the last PolyBolt (Chainlink) tick per coin


def pb_fresh(sym: str) -> bool:
    """True while PolyBolt delivers fresh ticks for THIS coin; the fallback feed then stays out of the way for that coin only."""
    t = pb_coin_ts.get(sym)
    return t is not None and (time.monotonic() - t) < max(4.0, CL_FRESH_SEC - 3.0)


def polybolt_healthy(max_age: float = 20.0) -> bool:
    """True while PolyBolt is delivering live Chainlink spot prices (then the legacy RTDS fallback stays idle)."""
    return bool(pb_diag.get("authed")) and (time.time() - float(pb_diag.get("spot_last") or 0.0)) < max_age


def feed_problem() -> str:
    """Human-readable reason why there are no fresh prices (shown on the dashboard instead of a bare 'no fresh prices')."""
    if PB_MISSING_ENV:
        return "PolyBolt вимкнено: не задано " + ", ".join(PB_MISSING_ENV)
    if not pb_diag.get("connected"):
        return "PolyBolt: немає з'єднання" + (f" ({pb_diag.get('error')})" if pb_diag.get("error") else "")
    if not pb_diag.get("authed"):
        return "PolyBolt: ключі не прийняті" + (f" ({pb_diag.get('error')})" if pb_diag.get("error") else "")
    if not pb_diag.get("spot_last"):
        return "PolyBolt підключено, але ціни ще не надійшли"
    return "PolyBolt: ціни не оновлюються " + str(int(time.time() - pb_diag["spot_last"])) + " с"
PB_SPOT_COINS = {"BTC", "ETH", "SOL", "XRP", "DOGE", "BNB", "HYPE"}  # all seven supported symbols


def _pb_scrub(text: str) -> str:
    for secret in (PB_KEY, PB_SECRET, PB_PASS):
        if secret:
            text = text.replace(secret, "***")
    return text


async def polybolt_session():
    async with websockets.connect(PB_URL, open_timeout=10, close_timeout=5) as ws:
        pb_diag["connected"] = True
        pb_diag["authed"] = False
        pb_diag["error"] = None
        # Official PolyBolt auth message: only the CLOB API credentials, nested
        # under "auth". No separate chainlink_api_key field exists in the real
        # protocol (docs.polymarket.com/api-reference/live-data/overview) - an
        # earlier version of this code was sending one, which the server
        # rejected as an invalid auth payload.
        await ws.send(json.dumps({
            "op": "auth", "rid": "a1",
            "auth": {"apiKey": PB_KEY, "secret": PB_SECRET, "passphrase": PB_PASS},
        }))
        authed = False
        deadline = time.monotonic() + 15
        while not authed:
            raw = await asyncio.wait_for(ws.recv(), timeout=max(0.5, deadline - time.monotonic()))
            m_ = json.loads(raw)
            if m_.get("op") == "authed":
                authed = True
            elif m_.get("op") == "error":
                raise RuntimeError(f"PolyBolt auth refused: {m_.get('code')}")
        pb_diag["authed"] = True
        subs = []
        for usdt_ in SYMBOLS:
            coin = usdt_.replace("USDT", "").lower()
            subs.append({"channel": "price.crypto.twap", "filter": {"symbol": coin + "usd", "window_seconds": 60}})
            if coin.upper() in PB_SPOT_COINS:
                subs.append({"channel": "price.crypto", "filter": {"symbol": coin + "usd", "provider": "chainlink"}})
        await ws.send(json.dumps({"op": "subscribe", "rid": "s1", "subscriptions": subs[:64]}))
        logger.info(f"PolyBolt authenticated, {len(subs)} subscriptions (Chainlink key supplied)")
        last = time.monotonic()
        while True:
            try:
                raw = await asyncio.wait_for(ws.recv(), timeout=10.0)
            except asyncio.TimeoutError:
                if time.monotonic() - last > 45:
                    raise RuntimeError("PolyBolt silent for 45s")
                continue
            last = time.monotonic()
            pb_diag["msgs"] += 1
            pb_diag["last"] = time.time()
            m_ = json.loads(raw)
            op = m_.get("op")
            if op:
                if op == "error":
                    pb_diag["error"] = _pb_scrub(str(m_.get("code") or m_)[:120])
                    logger.warning(f"PolyBolt error: {pb_diag['error']}")
                elif op == "subscribed":
                    pb_diag["acks"][str(m_.get("channel"))] = str(m_.get("provider") or "")
                    logger.info("PolyBolt subscription accepted: channel=%s provider=%s rid=%s",
                                m_.get("channel"), m_.get("provider"), m_.get("rid"))
                elif op == "authed":
                    logger.info("PolyBolt authentication accepted")
                continue
            ch = m_.get("channel")
            payload = m_.get("payload") or {}
            if ch == "price.crypto.twap":
                handle_twap({"payload": payload})
                pb_diag["twap_msgs"] += 1
            elif ch == "price.crypto":
                sym = str(payload.get("symbol") or "").lower()
                usdt_ = (sym[:-3].upper() + "USDT") if sym.endswith("usd") else None
                if usdt_ not in SYMBOLS:
                    continue
                rows = payload.get("data") if isinstance(payload.get("data"), list) else [payload]
                h_ = cl_hist.setdefault(usdt_, deque(maxlen=2400))
                for r in rows:
                    v = _num(r.get("full_accuracy_value") if r.get("full_accuracy_value") not in (None, "") else r.get("value")) if isinstance(r, dict) else None
                    t = _ts_sec(r.get("timestamp")) if isinstance(r, dict) else None
                    if v is None or t is None:
                        continue
                    if not h_ or t >= h_[-1][0] + 0.3:
                        h_.append((t, v))
                    if not m_.get("snapshot"):
                        live_chainlink[usdt_] = v
                        live_chainlink_ts[usdt_] = time.monotonic()
                        pb_coin_ts[usdt_] = time.monotonic()
                        pb_diag["spot_last"] = time.time()
                # the snapshot holds the last ~2 minutes: use its newest point right away (otherwise a coin has no price
                # after every (re)connect until the first live tick arrives), but only if that point is itself still fresh
                if m_.get("snapshot") and h_:
                    t_last, v_last = h_[-1]
                    age = time.time() - t_last
                    if 0 <= age <= CL_FRESH_SEC - 1.0 and time.monotonic() - live_chainlink_ts.get(usdt_, 0.0) > age:
                        live_chainlink[usdt_] = v_last
                        live_chainlink_ts[usdt_] = time.monotonic() - age
                        pb_coin_ts[usdt_] = time.monotonic() - age
                        pb_diag["spot_last"] = max(float(pb_diag.get("spot_last") or 0.0), t_last)
                pb_diag["spot_msgs"] += 1


async def polybolt_loop():
    global pb_wake
    pb_wake = asyncio.Event()
    delay = 3.0
    while True:
        try:
            await polybolt_session()
            delay = 3.0
        except asyncio.CancelledError:
            raise
        except Exception as e:
            pb_diag["connected"] = pb_diag["authed"] = False
            pb_diag["error"] = _pb_scrub(repr(e))[:150]
            pb_diag["reconnects"] += 1
            if "auth refused" in pb_diag["error"]:
                delay = max(delay, 300.0)      # wrong keys: retrying every minute does not help (and spams Polymarket)
            logger.warning(f"PolyBolt reconnect in {delay:.0f}s: {pb_diag['error']}")
        try:
            await asyncio.wait_for(pb_wake.wait(), timeout=delay)     # new credentials applied -> retry right away
            pb_wake.clear()
            delay = 3.0
            continue
        except asyncio.TimeoutError:
            pass
        delay = min(delay * 2, 300.0 if delay >= 300.0 else 60.0)


def _num(v) -> Optional[float]:
    """Price from a string / number; legacy TWAP frames carry an E18 fixed-point integer, the new ones a plain decimal."""
    try:
        x = float(v)
    except Exception:
        return None
    if x > 1e12 and "." not in str(v):
        x /= 1e18
    return x if x > 0 else None


def _ts_sec(v) -> Optional[float]:
    try:
        x = float(v)
    except Exception:
        return None
    return x / 1000.0 if x > 1e11 else x


def handle_twap(msg: dict):
    try:
        payload = msg.get("payload") or {}
        sym = str(payload.get("symbol") or "").lower().replace("/", "")
        coin = sym[:-4] if sym.endswith("usdt") else (sym[:-3] if sym.endswith("usd") else sym)
        usdt = coin.upper() + "USDT"
        if usdt not in SYMBOLS:
            return
        rows = payload.get("data") if isinstance(payload.get("data"), list) else [payload]
        h = twap_hist.setdefault(usdt, deque(maxlen=1800))
        for r in rows:
            if not isinstance(r, dict):
                continue
            v = _num(r.get("full_accuracy_value") if r.get("full_accuracy_value") not in (None, "") else r.get("value"))
            t = _ts_sec(r.get("timestamp"))
            if v is None or t is None:
                continue
            if not h or t > h[-1][0] + 1e-6:
                h.append((t, v))
        twap_diag["msgs"] += 1
        twap_diag["last"] = time.time()
        twap_diag["symbols"].add(usdt)
    except Exception as e:
        logger.debug(f"twap parse: {e}")


def twap_at(symbol: str, t_unix: float, tol: float = 2.0) -> Optional[float]:
    """The official 60 s TWAP tick closest to t_unix (within tol seconds)."""
    best, best_d = None, tol + 1e-9
    for t, v in reversed(twap_hist.get(symbol) or ()):
        d = abs(t - t_unix)
        if d < best_d:
            best, best_d = v, d
        if t < t_unix - tol:
            break
    return best


def twap_last(symbol: str, max_age: float = 6.0) -> Optional[float]:
    h = twap_hist.get(symbol)
    if h and time.time() - h[-1][0] <= max_age:
        return h[-1][1]
    return None



# ====================== Pyth (Hermes) fallback feed ======================
# Used ONLY while PolyBolt is not delivering (no / invalid API keys). Free and public, but it is a different oracle than the
# Chainlink prices Polymarket settles on, so numbers can differ slightly. The "price to beat" still comes from Polymarket itself.
PYTH_ON = os.getenv("PYTH_FALLBACK", "false").strip().lower() == "true"
PYTH_WS = os.getenv("PYTH_WS_URL", "wss://hermes.pyth.network/ws")
PYTH_REST = os.getenv("PYTH_REST_URL", "https://hermes.pyth.network")
PYTH_IDS_DEFAULT = {   # fallback ids, used only if the lookup by name fails
    "BTCUSDT": "e62df6c8b4a85fe1a67db44dc12de5db330f7ac66b72dc658afedf0f4a415b43",
    "ETHUSDT": "ff61491a931112ddf1bd8147cd1b641375f79f5825126d665480874634fd0ace",
    "SOLUSDT": "ef0d8b6fda2ceba41da15d4095d1da392a0d2f8ed0c6c7bc0f4cfac8c280b56d",
    "XRPUSDT": "ec5d399846a9209f3fe5881d70aae9268c94339ff9817e8d18ff19fa05eea1c8",
    "DOGEUSDT": "dcef50dd0a4cd2dcc17e45df1676dcb336a11a61c69df7a0299b0150c672d25c",
    "BNBUSDT": "2f95862b045670cd22bee3114c39763a4a08beeb663b145d283c31d7d1101c4f",
}
pyth_diag = {"on": PYTH_ON, "connected": False, "msgs": 0, "last": 0.0, "error": None, "coins": [], "active": False}


async def pyth_resolve_ids() -> Dict[str, str]:
    """Look the feed ids up by name (Crypto.BTC/USD ...) so a wrong hard-coded id cannot break a coin."""
    ids = {k: v for k, v in PYTH_IDS_DEFAULT.items() if k in SYMBOLS}
    try:
        async with httpx.AsyncClient(timeout=10.0) as c:
            for usdt_ in SYMBOLS:
                coin = usdt_.replace("USDT", "")
                r = await c.get(PYTH_REST + "/v2/price_feeds", params={"query": coin, "asset_type": "crypto"})
                if r.status_code != 200:
                    continue
                for f in r.json():
                    a = f.get("attributes") or {}
                    if a.get("base") == coin and a.get("quote_currency") == "USD" and not a.get("schedule", "").startswith("X"):
                        ids[usdt_] = str(f.get("id")).lower().replace("0x", "")
                        break
    except Exception as e:
        logger.warning(f"Pyth id lookup failed, using built-in ids: {e!r}")
    return ids


def pyth_handle(msg: dict, id_to_sym: Dict[str, str]) -> None:
    if msg.get("type") != "price_update":
        return
    pf = msg.get("price_feed") or {}
    usdt_ = id_to_sym.get(str(pf.get("id") or "").lower().replace("0x", ""))
    p = pf.get("price") or {}
    if not usdt_ or not p:
        return
    try:
        v = int(p["price"]) * (10 ** int(p["expo"]))
        t = float(p.get("publish_time") or time.time())
    except Exception:
        return
    if v <= 0 or time.time() - t > 10:
        return                                   # a stale Pyth value must not look fresh
    live_chainlink[usdt_] = v
    live_chainlink_ts[usdt_] = time.monotonic() - max(0.0, time.time() - t)
    h_ = cl_hist.setdefault(usdt_, deque(maxlen=2400))
    if not h_ or t >= h_[-1][0] + 0.3:
        h_.append((t, v))
    pyth_diag["msgs"] += 1
    pyth_diag["last"] = time.time()


async def pyth_session():
    ids = await pyth_resolve_ids()
    id_to_sym = {v: k for k, v in ids.items()}
    pyth_diag["coins"] = sorted(k.replace("USDT", "") for k in ids)
    if not ids:
        raise RuntimeError("no Pyth feed ids")
    async with websockets.connect(PYTH_WS, open_timeout=10, close_timeout=5) as ws:
        pyth_diag["connected"] = True
        await ws.send(json.dumps({"type": "subscribe", "ids": list(ids.values())}))
        logger.info(f"Pyth fallback subscribed: {pyth_diag['coins']}")
        last = time.monotonic()
        while True:
            if polybolt_healthy():
                return                           # PolyBolt works: Pyth is not needed
            try:
                raw = await asyncio.wait_for(ws.recv(), timeout=5.0)
            except asyncio.TimeoutError:
                if time.monotonic() - last > 20:
                    raise RuntimeError("Pyth silent for 20s")
                continue
            last = time.monotonic()
            try:
                pyth_handle(json.loads(raw), id_to_sym)
            except Exception as e:
                logger.debug(f"pyth parse: {e}")
            pyth_diag["active"] = True


async def pyth_loop():
    delay = 2.0
    while True:
        if polybolt_healthy() or not PYTH_ON:
            pyth_diag["active"] = pyth_diag["connected"] = False
            await asyncio.sleep(3)
            continue
        try:
            await pyth_session()
            delay = 2.0
        except asyncio.CancelledError:
            raise
        except Exception as e:
            pyth_diag["error"] = repr(e)[:150]
            logger.warning(f"Pyth reconnect in {delay:.0f}s: {pyth_diag['error']}")
            delay = min(delay * 2, 30.0)
        pyth_diag["connected"] = pyth_diag["active"] = False
        await asyncio.sleep(delay)


async def rtds_session():
    """One websocket session. Raises (-> reconnect) when the connection is dead OR silently stopped sending prices."""
    async with websockets.connect(RTDS_URL, ping_interval=None, close_timeout=5, open_timeout=10) as ws:
        diag["fallback_connected"] = True
        # one subscription for ALL chainlink symbols (no filters) - most reliable
        subs = [{"topic": "crypto_prices_chainlink", "type": "*", "filters": ""}]
        await ws.send(json.dumps({"action": "subscribe", "subscriptions": subs}))
        logger.info("RTDS subscribed to Chainlink prices")
        # the official 60 s Chainlink TWAP (what Polymarket uses for the price to beat). Separate messages, so that if this
        # topic is ever refused it cannot break the price subscription above.
        try:
            await ws.send(json.dumps({"action": "subscribe", "subscriptions": [{"topic": "crypto_prices_twap_sixty", "type": "*", "filters": ""}]}))
            per_sym = [{"topic": "crypto_prices_twap_sixty", "type": "*", "filters": json.dumps({"symbol": cl})}
                       for usdt_, cl in CHAINLINK_SYM.items() if usdt_ in SYMBOLS]
            if per_sym:
                await ws.send(json.dumps({"action": "subscribe", "subscriptions": per_sym}))
            logger.info("RTDS subscribed to the 60 s Chainlink TWAP")
        except Exception as e:
            logger.warning(f"RTDS twap subscribe failed: {e}")

        t_conn = time.monotonic()
        last_ping = t_conn
        last_data = t_conn          # last time a real Chainlink PRICE arrived (PONG does not count)
        while True:
            if polybolt_healthy():
                return          # PolyBolt works again: the legacy feed is not needed (and must not overwrite its prices)
            try:
                raw = await asyncio.wait_for(ws.recv(), timeout=2.0)
            except asyncio.TimeoutError:
                raw = None
            now = time.monotonic()

            if now - last_ping >= 5.0:
                await asyncio.wait_for(ws.send("PING"), timeout=5.0)
                last_ping = now

            # watchdogs: a socket can stay "open" while the data stream is dead
            if now - last_data > RTDS_DEAD_SEC:
                raise RuntimeError(f"no Chainlink prices for {now - last_data:.0f}s")
            for sym, ts in list(live_chainlink_ts.items()):
                if now - max(ts, t_conn) > RTDS_SYMBOL_DEAD_SEC:
                    raise RuntimeError(f"{sym} silent for {now - max(ts, t_conn):.0f}s")

            if raw is None or raw == "PONG":
                continue
            try:
                msg = json.loads(raw)
            except Exception:
                continue
            if not isinstance(msg, dict):
                continue
            topic = msg.get("topic") or ""
            if "twap" in topic:
                handle_twap(msg)
                continue
            if "chainlink" not in topic:
                continue
            payload = msg.get("payload") or {}
            sym = (payload.get("symbol") or "").lower()
            val = payload.get("value")
            if val is None and isinstance(payload.get("data"), list) and payload["data"]:
                val = payload["data"][-1].get("value")  # initial snapshot
            if val is None:
                continue
            usdt = SYM_FROM_CL.get(sym)
            if not usdt:
                continue
            try:
                price = float(val)
            except Exception:
                continue
            if price <= 0:
                continue
            if usdt not in live_chainlink:
                logger.info(f"RTDS first chainlink price {usdt}={price}")
            live_chainlink[usdt] = price
            live_chainlink_ts[usdt] = now
            last_data = now
            try:
                tsv = payload.get("timestamp")
                tsv = float(tsv) / 1000.0 if tsv is not None and float(tsv) > 1e11 else (float(tsv) if tsv is not None else None)
            except Exception:
                tsv = None
            t_wall = time.time()
            if tsv is None or abs(tsv - t_wall) > 120:
                tsv = t_wall
            h_ = cl_hist.setdefault(usdt, deque(maxlen=2400))
            if not h_ or tsv - h_[-1][0] >= 0.3:
                h_.append((tsv, price))


async def rtds_loop():
    """Legacy public feed, used ONLY as a fallback while PolyBolt is down / not configured. Polymarket is retiring it,
    so it may deliver nothing: then it just retries slowly and the dashboard shows the PolyBolt problem."""
    delay = 2.0
    while True:
        if polybolt_healthy():
            diag["fallback_connected"] = False
            delay = 2.0
            await asyncio.sleep(3)
            continue
        try:
            await rtds_session()
            delay = 2.0
        except asyncio.CancelledError:
            raise
        except Exception as e:
            diag["fallback_connected"] = False
            diag["rtds_reconnects"] += 1
            diag["last_reconnect"] = repr(e)[:150]
            diag["last_reconnect_at"] = datetime.now(timezone.utc).isoformat()
            delay = min(delay * 2, 30.0)
            logger.debug(f"RTDS fallback reconnect in {delay:.0f}s: {e!r}")
        await asyncio.sleep(delay)



# ====================== NO TRADE engine: regime, session, order book, portfolio, dynamic confidence ======================
# Ideas taken from another bot version, built on THIS bot's own data. Every layer is evaluated for every confirm/early signal and
# written into the signal (entry["nt"]). By default it only RECORDS what it would have blocked ("shadow"): the first test on our own
# data showed e.g. that blocking the "dead" hours 21-24 UTC would have removed the best hours. A layer really blocks only when its
# name is listed in NT_ENFORCE (e.g. NT_ENFORCE=regime,ob). /shadow in Telegram (and /health -> no_trade) shows, per layer, how the
# signals it WOULD have blocked actually ended, so each layer is enabled only when the facts support it.
NT_ENFORCE = {x.strip() for x in os.getenv("NT_ENFORCE", "").split(",") if x.strip()}
NT_SESSION_BLOCK = {x.strip().upper() for x in os.getenv("NT_SESSION_BLOCK", "ASIA,DEAD").split(",") if x.strip()}
NT_CONF = {"TREND": float(os.getenv("NT_CONF_TREND", "0.75")), "RANGE": float(os.getenv("NT_CONF_RANGE", "0.88")),
           "HIGH_VOL": float(os.getenv("NT_CONF_HIGHVOL", "0.92")), "LOW_VOL": float(os.getenv("NT_CONF_LOWVOL", "0.78"))}
NT_MIN_EDGE_C = float(os.getenv("NT_MIN_EDGE_C", "2.0"))             # model probability minus price paid, in cents (+0.3 x spread)
NT_MAX_PER_WINDOW = int(os.getenv("NT_MAX_PER_WINDOW", "4"))         # signals per timeframe window (coins move together)
NT_MAX_SAME_DIR = int(os.getenv("NT_MAX_SAME_DIR", "3"))
NT_DAILY_LOSS = float(os.getenv("NT_DAILY_LOSS", "6"))               # stop after losing this many "shares" in 24h (a lost 80c share = 0.8)
NT_MAX_SPREAD_C = float(os.getenv("NT_MAX_SPREAD_C", "4"))
NT_MIN_OBI = float(os.getenv("NT_MIN_OBI", "-0.6"))
NT_MIN_LIQ_USD = float(os.getenv("NT_MIN_LIQ_USD", "20"))
NT_OB_ON = os.getenv("NT_OB", "true").strip().lower() == "true"
NT_LAYERS = ("regime", "session", "confidence", "edge", "portfolio", "ob")
nt_diag = {"enforce": sorted(NT_ENFORCE), "evaluated": 0, "would_block": {k: 0 for k in NT_LAYERS}, "blocked": {k: 0 for k in NT_LAYERS},
           "ob_fetch": 0, "ob_fail": 0, "last_block": None}
_reg: Dict[str, dict] = {}
nt_window: Dict[tuple, list] = {}
_ob_cache: Dict[tuple, tuple] = {}


def nt_session(now_utc: datetime) -> str:
    h = now_utc.hour
    return "ASIA" if h < 8 else ("EU" if h < 16 else ("US" if h < 21 else "DEAD"))


def _rv_returns(symbol: str, span: float = 180.0, step: float = 5.0):
    h = cl_hist.get(symbol)
    if not h or len(h) < 20:
        return None
    last_t = h[-1][0]
    buckets: Dict[int, float] = {}
    for t, p in reversed(h):
        if last_t - t > span:
            break
        buckets.setdefault(int((last_t - t) // step), p)        # reversed walk: the first price seen in a bucket is its latest
    if len(buckets) < 20:
        return None
    prices = [buckets[k] for k in sorted(buckets, reverse=True)]
    return [math.log(b / a) * 1e4 for a, b in zip(prices, prices[1:]) if a > 0 and b > 0]


def regime_update(symbol: str) -> None:
    """Every 30 s: realised volatility of the last 3 min (bps), its percentile in the last ~2 h of this coin, and path efficiency."""
    r = _reg.setdefault(symbol, {"hist": deque(maxlen=240), "t": 0.0, "cur": None})
    now = time.monotonic()
    if now - r["t"] < 30.0:
        return
    r["t"] = now
    rets = _rv_returns(symbol)
    if not rets:
        return
    rv = math.sqrt(sum(x * x for x in rets))
    net, path = sum(rets), sum(abs(x) for x in rets)
    eff = abs(net) / path if path > 0 else 0.0
    r["hist"].append(rv)
    hist = list(r["hist"])
    pct = (sum(1 for x in hist if x <= rv) / len(hist)) if len(hist) >= 30 else None
    if pct is None:
        name = "UNKNOWN"
    elif pct >= 0.85:
        name = "HIGH_VOL"
    elif pct <= 0.15:
        name = "LOW_VOL"
    elif eff >= 0.45:
        name = "TREND"
    else:
        name = "RANGE"
    r["cur"] = {"name": name, "pct": None if pct is None else round(pct, 2), "eff": round(eff, 2), "rv_bps": round(rv, 1),
                "dir": "UP" if net > 0 else "DOWN"}


def book_features(book: dict) -> Optional[dict]:
    """Order-book microstructure of ONE outcome token: spread, imbalance, executable liquidity, concentration."""
    def lv(side):
        out = []
        for x in (book.get(side) or []):
            try:
                p, sz = float(x["price"]), float(x["size"])
            except Exception:
                continue
            if 0 < p < 1 and sz > 0:
                out.append((p, sz))
        return out
    bids, asks = sorted(lv("bids"), reverse=True), sorted(lv("asks"))
    if not bids or not asks:
        return None
    nb = sum(p * sz for p, sz in bids[:10])
    na = sum(p * sz for p, sz in asks[:10])
    best_ask = asks[0][0]
    liq = sum(p * sz for p, sz in asks if p <= best_ask + 0.02)
    return {"spread_c": round((best_ask - bids[0][0]) * 100, 1), "obi": round((nb - na) / (nb + na), 2) if nb + na > 0 else 0.0,
            "liq_usd": round(liq, 1), "whale": round(max(p * sz for p, sz in asks[:10]) / na, 2) if na > 0 else 0.0}


async def nt_book(client: httpx.AsyncClient, coin: str, side: str, start_unix: int, tf: TF) -> Optional[dict]:
    key = (tf.key, coin, side, start_unix)
    c = _ob_cache.get(key)
    if c and time.monotonic() - c[0] < 5.0:
        return c[1]
    feats = None
    try:
        nt_diag["ob_fetch"] += 1
        meta = await paper_market_meta(client, f"{coin.lower()}-updown-{tf.key}-{start_unix}")
        if meta and meta[0]:
            want = "up" if side == "UP" else "down"
            token = next((t for t, o in meta[1].items() if o.lower() == want), None)
            if token:
                r = await client.get("https://clob.polymarket.com/book", params={"token_id": token}, timeout=3.0)
                if r.status_code == 200:
                    feats = book_features(r.json())
    except Exception as e:
        logger.debug(f"nt book: {e}")
    if feats is None:
        nt_diag["ob_fail"] += 1
    _ob_cache[key] = (time.monotonic(), feats)
    if len(_ob_cache) > 200:
        for k in sorted(_ob_cache, key=lambda k: _ob_cache[k][0])[:100]:
            _ob_cache.pop(k, None)
    return feats


def nt_daily_units() -> float:
    """Result of the signals of the last 24h in 'shares' (win = 1-price-fee, loss = -(price+fee))."""
    cut = time.time() - 86400
    tot = 0.0
    for h in full_log:
        try:
            if h.get("result") not in ("win", "loss"):
                continue
            px = h.get("gate_price") or h.get("mkt_price")
            if px is None:
                continue
            ts = datetime.fromisoformat(str(h["time"])).timestamp()
            if ts < cut:
                continue
            tot += (1.0 if h["result"] == "win" else 0.0) - px - fee_per_share(px)
        except Exception:
            continue
    return tot


async def nt_eval(client: httpx.AsyncClient, symbol: str, signal: dict, mode: str, tf: TF, start_unix: int, now_utc: datetime,
                  px: Optional[float], p_side: Optional[float]) -> dict:
    """All layers. Returns {'wb': [layers that would block], 'why': {...}, 'regime': ..., 'session': ..., 'ob': ...}."""
    coin = symbol.replace("USDT", "")
    wb: Dict[str, str] = {}
    reg = (_reg.get(symbol) or {}).get("cur") or {"name": "UNKNOWN"}
    sess = nt_session(now_utc)
    conf = float(signal.get("confidence") or 0.0)
    need = NT_CONF.get(reg["name"])
    if reg["name"] == "HIGH_VOL":
        wb["regime"] = f"висока волатильність (перцентиль {reg.get('pct')})"
    if sess in NT_SESSION_BLOCK:
        wb["session"] = f"сесія {sess}"
    if need is not None and conf < need:
        wb["confidence"] = f"режим {reg['name']}: потрібно {need:.2f}, є {conf:.2f}"
    ob = await nt_book(client, coin, signal["side"], start_unix, tf) if NT_OB_ON else None
    if ob:
        if ob["spread_c"] > NT_MAX_SPREAD_C:
            wb["ob"] = f"спред {ob['spread_c']}¢"
        elif ob["obi"] < NT_MIN_OBI:
            wb["ob"] = f"дисбаланс стакана {ob['obi']}"
        elif ob["liq_usd"] < NT_MIN_LIQ_USD:
            wb["ob"] = f"ліквідність ${ob['liq_usd']}"
    if px is not None and p_side is not None:
        spread = ob["spread_c"] if ob else 0.0
        edge_c = (p_side - px) * 100.0
        if edge_c < NT_MIN_EDGE_C + 0.3 * spread:
            wb["edge"] = f"edge {edge_c:.1f}¢ < {NT_MIN_EDGE_C + 0.3 * spread:.1f}¢"
    sigs = nt_window.get((tf.key, start_unix), [])
    same = sum(1 for c, sd in sigs if sd == signal["side"])
    if len(sigs) >= NT_MAX_PER_WINDOW or same >= NT_MAX_SAME_DIR:
        wb["portfolio"] = f"у вікні вже {len(sigs)} сигналів ({same} в цей бік)"
    elif nt_daily_units() <= -NT_DAILY_LOSS:
        wb["portfolio"] = f"денний збиток ≤ -{NT_DAILY_LOSS:g}"
    nt_diag["evaluated"] += 1
    for k in wb:
        nt_diag["would_block"][k] += 1
    return {"wb": sorted(wb), "why": wb, "regime": reg["name"], "reg_pct": reg.get("pct"), "session": sess, "ob": ob}


def nt_report() -> dict:
    """Per layer: how the signals it WOULD have blocked really ended, versus the ones it would have let through."""
    rows = [h for h in full_log if h.get("result") in ("win", "loss") and isinstance(h.get("nt"), dict)]

    def stat(sub):
        if not sub:
            return {"n": 0}
        pn = []
        for h in sub:
            px = h.get("gate_price") or h.get("mkt_price")
            if px is not None:
                pn.append((1.0 if h["result"] == "win" else 0.0) - px - fee_per_share(px))
        return {"n": len(sub), "wr": round(sum(1 for h in sub if h["result"] == "win") / len(sub) * 100, 1),
                "pnl_c": round(sum(pn) / len(pn) * 100, 1) if pn else None}
    out = {"signals_with_nt": len(rows), "all": stat(rows)}
    for k in NT_LAYERS:
        out[k] = {"would_block": stat([h for h in rows if k in h["nt"].get("wb", [])]),
                  "allowed": stat([h for h in rows if k not in h["nt"].get("wb", [])])}
    return out


def nt_report_text() -> str:
    r = nt_report()
    if not r["signals_with_nt"]:
        return "🧪 Shadow-звіт: ще немає закритих сигналів із даними шарів NO TRADE."
    lines = [f"🧪 Shadow-звіт NO TRADE ({r['signals_with_nt']} сигналів; блокує справді: {', '.join(sorted(NT_ENFORCE)) or 'нічого, лише запис'})",
             f"Усі: WR {r['all'].get('wr')}%, результат {r['all'].get('pnl_c')}¢/акцію"]
    for k in NT_LAYERS:
        w, a = r[k]["would_block"], r[k]["allowed"]
        if w["n"]:
            lines.append(f"{k}: заблокував би {w['n']} (WR {w['wr']}%, {w['pnl_c']}¢) | пропустив би {a['n']} (WR {a.get('wr')}%, {a.get('pnl_c')}¢)")
        else:
            lines.append(f"{k}: нічого б не заблокував")
    lines.append("Шар варто вмикати (NT_ENFORCE), лише якщо 'заблокував би' стабільно гірше за 'пропустив би' на сотнях випадків.")
    return "\n".join(lines)


# ---- optional: LightGBM in SHADOW only (never used for live forecasts). Needs `pip install lightgbm` and FC_LGB=true.
FC_LGB_ON = os.getenv("FC_LGB", "false").strip().lower() == "true"
lgb_diag = {"on": FC_LGB_ON, "available": None, "last": {}, "error": None}


def lgb_shadow_once() -> None:
    try:
        import lightgbm as lgb
        lgb_diag["available"] = True
    except Exception:
        lgb_diag["available"] = False
        return
    for key, tf in TFS.items():
        try:
            rows = list(tf.fc_train)
            if len(rows) < 600:
                lgb_diag["last"][key] = {"note": f"ще мало даних ({len(rows)}/600)"}
                continue
            rows.sort(key=lambda r: r[-1])
            h = int(len(rows) * 0.7)
            tr, te = rows[:h], rows[h:]
            Xtr, ytr = [r[0] for r in tr], [r[2] for r in tr]
            Xte, yte = [r[0] for r in te], [r[2] for r in te]
            clf = lgb.LGBMClassifier(n_estimators=120, max_depth=3, learning_rate=0.05, min_child_samples=60, verbose=-1)
            clf.fit(Xtr, ytr)
            p_lgb = [float(x[1]) for x in clf.predict_proba(Xte)]
            p_log = [fc_p(tf, x) for x in Xte]
            p_bot = [r[1] for r in te]
            br = lambda ps: round(sum((p - y) ** 2 for p, y in zip(ps, yte)) / len(yte), 4)
            lgb_diag["last"][key] = {"n_train": len(tr), "n_test": len(te), "brier_lgb": br(p_lgb), "brier_logistic": br(p_log), "brier_bot": br(p_bot)}
        except Exception as e:
            lgb_diag["error"] = repr(e)[:160]


async def lgb_shadow_loop():
    while True:
        await asyncio.sleep(1800)
        await asyncio.to_thread(lgb_shadow_once)


# ====================== SMART LAYER (r22): reversal, volume, news, self-learning, entry price ======================
# Five checks that run for every confirm / early / stat signal right before it is released (after the NO TRADE engine):
#   rev   - did the price already start moving against the forecast just before the entry?
#   vol   - real buy/sell volume (Coinbase trades + Polymarket trades) and the pressure of the large participants
#   news  - strong news / sharp volatility jump (statistical detector + optional calendar + manual /pause)
#   price - is the contract price worth it after fee, spread and slippage? (max acceptable price is computed)
#   learn - indicators before every trade are recorded; rules found on old data are re-checked on NEW data
# Every check fails OPEN (no data = no block). Which layers really block: SM_ENFORCE (default rev,vol,news,price).
# The self-learning layer only RECORDS and REPORTS by default; it blocks only with LEARN_ENFORCE=true and only rules that
# were confirmed on new data in consecutive checks.
SM_ENFORCE = {x.strip() for x in os.getenv("SM_ENFORCE", "rev,vol").split(",") if x.strip()}
LEARN_ENFORCE = os.getenv("LEARN_ENFORCE", "false").strip().lower() == "true"
if LEARN_ENFORCE:
    SM_ENFORCE.add("learn")
SM_LAYERS = ("rev", "vol", "news", "price", "learn")
sm_diag = {"enforce": sorted(SM_ENFORCE), "evaluated": 0, "would_block": {k: 0 for k in SM_LAYERS},
           "blocked": {k: 0 for k in SM_LAYERS}, "last_block": None}


_sm_seen: set = set()


def sm_count(kind: str, layer: str, tf_key: str, symbol: str, start_unix: int) -> None:
    """Count every (layer, coin, window) once: a waiting signal is re-checked every second and used to be counted every time."""
    k = (kind, layer, tf_key, symbol, start_unix)
    if k in _sm_seen:
        return
    _sm_seen.add(k)
    if len(_sm_seen) > 5000:
        _sm_seen.clear()
    sm_diag[kind][layer] += 1


def _fnum(x, nd: int = 3):
    try:
        v = float(x)
        return round(v, nd) if math.isfinite(v) else None
    except Exception:
        return None


# ---------- 0. Math panel: how far is the price from the open in units of its own noise, and how likely is a reversal ----------
def _phi(z: float) -> float:
    return 0.5 * (1.0 + math.erf(z / math.sqrt(2.0)))


def _t4_cdf(x: float) -> float:
    """CDF of Student-t with 4 degrees of freedom (fat tails: crypto jumps more than a normal curve admits)."""
    return 0.5 + 0.375 * (x / math.sqrt(1.0 + x * x / 4.0)) * (1.0 - (x * x / (1.0 + x * x / 4.0)) / 12.0)


def math_panel(ws, price: float, seconds_passed: float, tf: TF, side: str) -> Optional[dict]:
    """z = distance to the open in standard deviations of the final 60 s TWAP; p_norm = normal model (as the bot always had),
    p_t = the same with fat tails (more honest), touch = chance that the price still touches the open before the window ends
    (barrier crossing, about twice the chance of finishing on the other side)."""
    try:
        if not ws.price_to_beat or not price:
            return None
        ms = _model_ms(ws.price_to_beat, price, seconds_passed, ws.series, tf.seconds)
        sig = realized_sigma(ws.series)
        if ms is None or sig is None:
            return None
        sgn = 1.0 if side == "UP" else -1.0
        mean, std = ms
        z = sgn * (mean - ws.price_to_beat) / std
        left = max(tf.seconds - seconds_passed, 1.0)
        sd_rem = sig * price * math.sqrt(left)
        cur = sgn * (price - ws.price_to_beat)
        touch = 1.0 if cur <= 0 else min(1.0, 2.0 * (1.0 - _phi(cur / sd_rem))) if sd_rem > 0 else None
        return {"z": round(z, 2), "p_norm": round(_phi(z), 4), "p_t": round(_t4_cdf(z * math.sqrt(2.0)), 4),
                "touch": None if touch is None else round(touch, 3), "left": int(left),
                "std_bps": round(std / ws.price_to_beat * 1e4, 1)}
    except Exception as e:
        logger.debug(f"math_panel: {e!r}")
        return None


# ---------- 1. Reversal filter ----------
REV_ON = os.getenv("REV_FILTER", "true").strip().lower() == "true"
REV_LOOKBACK_SEC = float(os.getenv("REV_LOOKBACK_SEC", "8"))     # look this far back for a move against the forecast
REV_MOM_BPS = float(os.getenv("REV_MOM_BPS", "1.5"))             # minimum move against the side (bps); raised for volatile coins
REV_RETRACE = float(os.getenv("REV_RETRACE", "0.35"))            # share of the recent best lead that may be given back
REV_MIN_PEAK_BPS = float(os.getenv("REV_MIN_PEAK_BPS", "4"))     # (5m scale) the recent peak must be at least this to judge a pullback
REV_PEAK_AGE_SEC = float(os.getenv("REV_PEAK_AGE_SEC", "45"))    # (5m scale) only peaks this recent count
REV_REF_BPS = float(os.getenv("REV_REF_BPS", "2.0"))             # exchange (Coinbase) move against the side over 10 s


def rev_check(symbol: str, ws, side: str, price: float, seconds_passed: float, start_unix: int, tf: TF) -> dict:
    out = {"block": False, "why": "", "mom": None, "retrace": None, "ref_mom": None, "lead": None}
    try:
        if not REV_ON or not ws.price_to_beat:
            return out
        sgn = 1.0 if side == "UP" else -1.0
        open_px = ws.price_to_beat
        cur = sgn * (price - open_px) / open_px * 1e4
        out["lead"] = round(cur, 2)
        why = []
        if cur <= 0:
            why.append("ціна вже по інший бік open")
        h = cl_hist.get(symbol)
        if h and len(h) > 3 and time.time() - h[-1][0] <= 6.0:
            target = h[-1][0] - REV_LOOKBACK_SEC
            p0 = next((p for t, p in reversed(h) if t <= target), None)
            if p0 and p0 > 0:
                mom = sgn * (h[-1][1] / p0 - 1.0) * 1e4
                out["mom"] = round(mom, 2)
                thr = REV_MOM_BPS
                typ = (vol_state.get(symbol) or {}).get("typ_bps")
                if typ:
                    thr = max(thr, 0.6 * typ * math.sqrt(REV_LOOKBACK_SEC / VOL_SHORT_SEC))
                if mom < -thr:
                    why.append(f"рух проти прогнозу {mom:+.1f} bps за {REV_LOOKBACK_SEC:g} с (поріг {thr:.1f})")
        age = REV_PEAK_AGE_SEC * tf.time_scale
        peak = cur
        for t, p in ws.series:
            if t >= seconds_passed - age:
                peak = max(peak, sgn * (p - open_px) / open_px * 1e4)
        if peak >= REV_MIN_PEAK_BPS * tf.lead_scale and cur < peak:
            ret = (peak - cur) / peak
            out["retrace"] = round(ret, 2)
            if ret >= REV_RETRACE:
                why.append(f"відкат {ret * 100:.0f}% від піку {peak:.1f} bps")
        r = ref_info(symbol, side, start_unix)
        if r and r.get("mom10_bps") is not None:
            rm = sgn * r["mom10_bps"]
            out["ref_mom"] = round(rm, 2)
            if rm < -REV_REF_BPS:
                why.append(f"біржа {rm:+.1f} bps за 10 с проти сигналу")
        if why:
            out["block"], out["why"] = True, "розворот: " + "; ".join(why)
    except Exception as e:
        logger.debug(f"rev_check: {e!r}")
    return out


# ---------- 2. Volume analysis ----------
VF_ON = os.getenv("VOLUME_FILTER", "true").strip().lower() == "true"
VF_WINDOW_SEC = float(os.getenv("VF_WINDOW_SEC", "60"))
VF_MIN_TRADES = int(os.getenv("VF_MIN_TRADES", "8"))             # fewer trades in the window = no conclusion
VF_MAX_AGAINST = float(os.getenv("VF_MAX_AGAINST", "0.25"))      # block if (buy-sell)/(buy+sell) in OUR direction is below -this
VF_WHALE_AGAINST = float(os.getenv("VF_WHALE_AGAINST", "0.5"))   # block if large trades are this one-sided against us
VF_BIG_PCTL = float(os.getenv("VF_BIG_PCTL", "0.95"))            # a trade is "large" above this percentile of the coin's own recent trades
VF_BIG_MIN_SAMPLES = int(os.getenv("VF_BIG_MIN_SAMPLES", "200"))
VF_MIN_BIG_N = int(os.getenv("VF_MIN_BIG_N", "2"))
PM_FLOW_ON = os.getenv("PM_FLOW", "true").strip().lower() == "true"
VF_PM_MIN_USD = float(os.getenv("VF_PM_MIN_USD", "150"))
VF_PM_MIN_SHARE = float(os.getenv("VF_PM_MIN_SHARE", "0.30"))
VF_PM_BIG_USD = float(os.getenv("VF_PM_BIG_USD", "100"))
vf_trades: Dict[str, deque] = {s_: deque(maxlen=8000) for s_ in SYMBOLS}      # (ts, usd, taker_buy)
vf_sizes: Dict[str, deque] = {s_: deque(maxlen=3000) for s_ in SYMBOLS}       # trade sizes in USD (for the "large" threshold)
_vf_thr_cache: Dict[str, tuple] = {}
vf_diag = {"trades": 0, "from_matches": 0, "from_ticker": 0, "last": 0.0, "last_match": {}, "pm_fetch": 0, "pm_fail": 0}
_pmf_cache: Dict[tuple, tuple] = {}


def vf_add(sym: str, ts: float, size: float, px: float, taker_buy: bool, src: str) -> None:
    if sym not in vf_trades or size <= 0 or px <= 0:
        return
    usd = size * px
    vf_trades[sym].append((ts, usd, taker_buy))
    vf_sizes[sym].append(usd)
    vf_diag["trades"] += 1
    vf_diag["last"] = ts
    vf_diag["from_" + src] += 1
    if src == "matches":
        vf_diag["last_match"][sym] = ts


def vf_big_thr(sym: str) -> Optional[float]:
    c = _vf_thr_cache.get(sym)
    if c and time.time() - c[0] < 60.0:
        return c[1]
    sz = sorted(vf_sizes.get(sym) or ())
    thr = sz[min(len(sz) - 1, int(len(sz) * VF_BIG_PCTL))] if len(sz) >= VF_BIG_MIN_SAMPLES else None
    _vf_thr_cache[sym] = (time.time(), thr)
    return thr


def vf_stats(sym: str, window: Optional[float] = None) -> Optional[dict]:
    dq = vf_trades.get(sym)
    if not dq or time.time() - dq[-1][0] > 20.0:
        return None
    cut = time.time() - (window or VF_WINDOW_SEC)
    thr = vf_big_thr(sym)
    buy = sell = bb = bs = 0.0
    n = nb = 0
    for ts, usd, tb in reversed(dq):
        if ts < cut:
            break
        n += 1
        if tb:
            buy += usd
        else:
            sell += usd
        if thr and usd >= thr:
            nb += 1
            if tb:
                bb += usd
            else:
                bs += usd
    tot = buy + sell
    if n == 0 or tot <= 0:
        return None
    return {"n": n, "usd": round(tot), "buy": round(buy), "sell": round(sell), "imb": (buy - sell) / tot,
            "big_n": nb, "big_buy": round(bb), "big_sell": round(bs),
            "big_net": ((bb - bs) / (bb + bs)) if (bb + bs) > 0 else None, "big_thr": None if thr is None else round(thr)}


async def pm_flow_full(client: httpx.AsyncClient, coin: str, side: str, start_unix: int, tf: TF) -> Optional[dict]:
    """Polymarket trades of this market: BUY and SELL, both outcomes. Pressure towards our side =
    (buy our token + sell the other token) against (buy the other + sell ours); the same for trades >= VF_PM_BIG_USD."""
    key = (tf.key, coin, start_unix)
    c = _pmf_cache.get(key)
    if c and time.monotonic() - c[0] < 5.0:
        tal = c[1]
    else:
        tal = None
        try:
            vf_diag["pm_fetch"] += 1
            meta = await paper_market_meta(client, f"{coin.lower()}-updown-{tf.key}-{start_unix}")
            if meta and meta[0]:
                cid, tmap = meta
                r = await client.get("https://data-api.polymarket.com/v2/trades",
                                     params={"condition": cid, "limit": 500, "taker_only": "false"}, timeout=5.0)
                if r.status_code == 200:
                    body = r.json()
                    rows = body.get("data") if isinstance(body, dict) else body
                    if isinstance(rows, list):
                        now = time.time()
                        tal = {k: 0.0 for k in ("bu", "su", "bd", "sd", "Bu", "Su", "Bd", "Sd")}
                        dg = {"rows": len(rows), "side_ok": 0, "in_window": 0, "counted": 0,
                              "keys": sorted(rows[0].keys())[:14] if rows and isinstance(rows[0], dict) else None}
                        for t in rows:
                            if not isinstance(t, dict):
                                continue
                            sd_ = str(t.get("side", "")).upper()
                            if sd_ not in ("BUY", "SELL"):
                                continue
                            dg["side_ok"] += 1
                            ts = _to_ts(t.get("timestamp") or t.get("created_at") or t.get("createdAt"))
                            if not ts or now - ts > FLOW_WINDOW_SEC:
                                continue
                            dg["in_window"] += 1
                            oc = t.get("outcome")
                            if oc not in ("Up", "Down"):
                                oc = tmap.get(str(t.get("token_id") or t.get("asset") or t.get("assetId") or t.get("asset_id") or ""))
                            if oc not in ("Up", "Down"):
                                continue
                            try:
                                usd = float(t.get("size")) * float(t.get("price"))
                            except Exception:
                                continue
                            k = ("b" if sd_ == "BUY" else "s") + ("u" if oc == "Up" else "d")
                            dg["counted"] += 1
                            tal[k] += usd
                            if usd >= VF_PM_BIG_USD:
                                tal[k.upper()] += usd
                        dg["usd"] = round(sum(tal[x] for x in ("bu", "su", "bd", "sd")))
                        vf_diag["pm_last"] = dg          # why pm_share is empty: see /health -> smart -> volume_feed -> pm_last
        except Exception as e:
            logger.debug(f"pm_flow_full: {e!r}")
        if tal is None:
            vf_diag["pm_fail"] += 1
        _pmf_cache[key] = (time.monotonic(), tal)
        if len(_pmf_cache) > 120:
            for k_ in sorted(_pmf_cache, key=lambda k_: _pmf_cache[k_][0])[:60]:
                _pmf_cache.pop(k_, None)
    if not tal:
        return None
    if side == "UP":
        ours, other = tal["bu"] + tal["sd"], tal["bd"] + tal["su"]
        bo, bt = tal["Bu"] + tal["Sd"], tal["Bd"] + tal["Su"]
    else:
        ours, other = tal["bd"] + tal["su"], tal["bu"] + tal["sd"]
        bo, bt = tal["Bd"] + tal["Su"], tal["Bu"] + tal["Sd"]
    tot, btot = ours + other, bo + bt
    return {"usd": round(tot), "share": round(ours / tot, 3) if tot > 0 else None,
            "big_usd": round(btot), "big_share": round(bo / btot, 3) if btot > 0 else None}


async def vf_eval(client: httpx.AsyncClient, symbol: str, coin: str, side: str, start_unix: int, tf: TF) -> dict:
    out = {"block": False, "why": "", "imb": None, "big_net": None, "big_n": None, "n": None, "usd": None,
           "pm_share": None, "pm_big_share": None}
    if not VF_ON:
        return out
    sgn = 1.0 if side == "UP" else -1.0
    why = []
    try:
        st = vf_stats(symbol)
        if st and st["n"] >= VF_MIN_TRADES:
            imb = sgn * st["imb"]
            out.update(imb=round(imb, 3), n=st["n"], usd=st["usd"], big_n=st["big_n"])
            if imb <= -VF_MAX_AGAINST:
                why.append(f"біржовий об'єм проти: нетто {imb * 100:+.0f}% (${st['usd']:,} за {VF_WINDOW_SEC:g} с)")
            if st["big_net"] is not None and st["big_n"] >= VF_MIN_BIG_N:
                bn = sgn * st["big_net"]
                out["big_net"] = round(bn, 3)
                if bn <= -VF_WHALE_AGAINST:
                    why.append(f"великі учасники проти: нетто {bn * 100:+.0f}% ({st['big_n']} угод ≥ ${st['big_thr']:,})")
        if PM_FLOW_ON:
            pf = await pm_flow_full(client, coin, side, start_unix, tf)
            if pf and pf["share"] is not None and pf["usd"] >= VF_PM_MIN_USD:
                out["pm_share"] = pf["share"]
                out["pm_big_share"] = pf["big_share"]
                if pf["share"] < VF_PM_MIN_SHARE:
                    why.append(f"потік Polymarket проти: лише {pf['share'] * 100:.0f}% тиску за наш бік (${pf['usd']:,})")
    except Exception as e:
        logger.debug(f"vf_eval: {e!r}")
    if why:
        out["block"], out["why"] = True, "об'єм: " + "; ".join(why)
    return out


# ---------- 3. News / volatility jump filter ----------
NEWS_ON = os.getenv("NEWS_FILTER", "true").strip().lower() == "true"
NEWS_JUMP_SEC = float(os.getenv("NEWS_JUMP_SEC", "10"))
NEWS_JUMP_Z = float(os.getenv("NEWS_JUMP_Z", "6"))               # a move this many times larger than a normal move of the same length = jump
NEWS_JUMP_MIN_BPS = float(os.getenv("NEWS_JUMP_MIN_BPS", "3"))
NEWS_COOLDOWN_SEC = float(os.getenv("NEWS_COOLDOWN_SEC", "120"))
NEWS_VOL_LEVEL = int(os.getenv("NEWS_VOL_LEVEL", "3"))           # volatility monitor level (2 = high) that also counts as "news"
NEWS_MARKET_COINS = int(os.getenv("NEWS_MARKET_COINS", "3"))     # this many coins jumped within the cooldown = market-wide shock
NEWS_BEFORE_MIN = float(os.getenv("NEWS_BEFORE_MIN", "5"))
NEWS_AFTER_MIN = float(os.getenv("NEWS_AFTER_MIN", "10"))
news_state: Dict[str, dict] = {s_: {"last_jump": 0.0, "z": None, "move": None, "jump_move": None, "n": 0} for s_ in SYMBOLS}
news_manual = {"until": 0.0}


def _parse_news_events() -> list:
    """NEWS_EVENTS="2026-12-10T13:30:00Z|US CPI;2026-12-16T19:00:00Z|FOMC" (UTC). Dates are NOT built in: enter the ones you care about."""
    out = []
    for part in os.getenv("NEWS_EVENTS", "").split(";"):
        part = part.strip()
        if not part:
            continue
        ts_s, _, label = part.partition("|")
        try:
            out.append((datetime.fromisoformat(ts_s.strip().replace("Z", "+00:00")).timestamp(), label.strip() or "новина"))
        except Exception:
            logger.warning(f"NEWS_EVENTS: cannot read '{part}'")
    return out


NEWS_EVENTS = _parse_news_events()


def news_update(symbol: str) -> None:
    """Called on every 5m tick: size of the last NEWS_JUMP_SEC move against what is normal for this coin."""
    try:
        st = news_state[symbol]
        pts = tick_hist[symbol]
        if len(pts) < 30:
            return
        t_end, p_end = pts[-1]
        target = t_end - NEWS_JUMP_SEC
        t0 = p0 = None
        for t, p in reversed(pts):
            if t <= target:
                t0, p0 = t, p
                break
        typ = (vol_state.get(symbol) or {}).get("typ_bps")
        if not p0 or not typ or t_end - t0 > NEWS_JUMP_SEC * 2:
            return
        mv = (p_end / p0 - 1.0) * 1e4
        z = abs(mv) / max(typ * math.sqrt(NEWS_JUMP_SEC / VOL_SHORT_SEC), 0.2)
        st["z"], st["move"] = round(z, 1), round(mv, 2)
        if z >= NEWS_JUMP_Z and abs(mv) >= NEWS_JUMP_MIN_BPS:
            if time.time() - st["last_jump"] > NEWS_COOLDOWN_SEC:
                logger.info(f"NEWS JUMP {symbol} {mv:+.1f} bps in {NEWS_JUMP_SEC:g}s (x{z:.1f} of normal)")
            st["last_jump"], st["jump_move"] = time.time(), round(mv, 2)
            st["n"] += 1
    except Exception as e:
        logger.debug(f"news_update: {e!r}")


def news_check(symbol: str) -> dict:
    out = {"block": False, "why": "", "z": (news_state.get(symbol) or {}).get("z")}
    if not NEWS_ON:
        return out
    now = time.time()
    why = []
    if now < news_manual["until"]:
        why.append(f"ручна пауза ще {int((news_manual['until'] - now) / 60) + 1} хв")
    for ts, label in NEWS_EVENTS:
        if ts - NEWS_BEFORE_MIN * 60 <= now <= ts + NEWS_AFTER_MIN * 60:
            why.append(f"календар: {label}")
    st = news_state.get(symbol) or {}
    if st.get("last_jump") and now - st["last_jump"] <= NEWS_COOLDOWN_SEC:
        why.append(f"різкий стрибок {st['jump_move']:+.1f} bps {int(now - st['last_jump'])} с тому")
    recent = sum(1 for s in news_state.values() if s["last_jump"] and now - s["last_jump"] <= NEWS_COOLDOWN_SEC)
    if recent >= NEWS_MARKET_COINS:
        why.append(f"ринковий шок: {recent} монет стрибнули разом")
    vs = vol_state.get(symbol) or {}
    if vs.get("active") and int(vs.get("level") or 0) >= NEWS_VOL_LEVEL:
        why.append(f"волатильність ×{(vs.get('ratio') or 0):.1f}")
    if why:
        out["block"], out["why"] = True, "новини/волатильність: " + "; ".join(why)
    return out


# ---------- 5. Entry price control ----------
PC_ON = os.getenv("PRICE_CONTROL", "true").strip().lower() == "true"
PC_MIN_EV_C = float(os.getenv("PC_MIN_EV_C", "1.5"))             # required expected profit per share after fee, cents
PC_MAX_SPREAD_C = float(os.getenv("PC_MAX_SPREAD_C", "6"))
PC_MAX_SLIP_C = float(os.getenv("PC_MAX_SLIP_C", "3"))           # average fill vs best ask for the reference stake
PC_MAX_OVERPAY_C = float(os.getenv("PC_MAX_OVERPAY_C", "4"))     # average fill vs the mid price of the book
PC_STAKE_USD = float(os.getenv("PC_STAKE_USD", "10"))
PC_HAIRCUT = float(os.getenv("PC_HAIRCUT", "0.02"))
PC_MAX_PRICE_C = float(os.getenv("PC_MAX_PRICE_C", "95"))
_pcb_cache: Dict[tuple, tuple] = {}


async def _pc_book(client: httpx.AsyncClient, coin: str, side: str, start_unix: int, tf: TF) -> Optional[dict]:
    key = (tf.key, coin, side, start_unix)
    c = _pcb_cache.get(key)
    if c and time.monotonic() - c[0] < 2.0:
        return c[1]
    res = None
    try:
        meta = await paper_market_meta(client, f"{coin.lower()}-updown-{tf.key}-{start_unix}")
        if meta and meta[0]:
            want = "up" if side == "UP" else "down"
            token = next((t for t, o in meta[1].items() if o.lower() == want), None)
            if token:
                r = await client.get("https://clob.polymarket.com/book", params={"token_id": token}, timeout=3.0)
                if r.status_code == 200 and isinstance(r.json(), dict):
                    bk = r.json()

                    def lv(name, cap):
                        o = []
                        for x in (bk.get(name) or []):
                            try:
                                p, sz = float(x["price"]), float(x["size"])
                            except Exception:
                                continue
                            if 0 < p <= cap and sz > 0:
                                o.append((p, sz))
                        return o
                    res = {"asks": sorted(lv("asks", 0.99)), "bids": sorted(lv("bids", 1.0), reverse=True)}
    except Exception as e:
        logger.debug(f"pc book: {e!r}")
    _pcb_cache[key] = (time.monotonic(), res)
    if len(_pcb_cache) > 200:
        for k_ in sorted(_pcb_cache, key=lambda k_: _pcb_cache[k_][0])[:100]:
            _pcb_cache.pop(k_, None)
    return res


def pc_max_price(p_est: float, min_ev_c: float) -> float:
    """Highest price x with p_est - x - fee(x) >= min_ev (cents -> 0..1)."""
    target = min_ev_c / 100.0
    lo, hi = 0.01, 0.99
    if p_est - lo - fee_per_share(lo) - target < 0:
        return 0.0
    for _ in range(30):
        m = (lo + hi) / 2
        if p_est - m - fee_per_share(m) - target >= 0:
            lo = m
        else:
            hi = m
    return lo


async def pc_eval(client: httpx.AsyncClient, coin: str, side: str, tf: TF, start_unix: int,
                  p_side: Optional[float], acc_info: Optional[dict]) -> dict:
    out = {"block": False, "why": "", "data": False}
    if not PC_ON:
        return out
    try:
        bk = await _pc_book(client, coin, side, start_unix, tf)
        if not bk or not bk["asks"]:
            return out                                           # no book = no judgement (fails open)
        asks, bids = bk["asks"], bk["bids"]
        ask = asks[0][0]
        bid = bids[0][0] if bids else None
        remaining, shares, cost = PC_STAKE_USD, 0.0, 0.0
        for p, sz in asks:
            take = min(sz, remaining / p)
            shares += take
            cost += take * p
            remaining -= take * p
            if remaining < 0.01:
                break
        avg = cost / shares if shares > 0 else ask
        fee = fee_per_share(avg)
        slip_c = (avg - ask) * 100
        spread_c = (ask - bid) * 100 if bid is not None else None
        overpay_c = (avg - (ask + bid) / 2) * 100 if bid is not None else None
        p_est = (p_side - PC_HAIRCUT) if p_side is not None else None
        if acc_info and acc_info.get("wr") is not None and acc_info.get("n", 0) >= ACC_MIN_N:
            wr = acc_info["wr"] / 100.0                          # what really happened in this situation before
            p_est = wr if p_est is None else min(p_est, wr)
        ev_c = None if p_est is None else (p_est - avg - fee) * 100
        max_px = None if p_est is None else min(pc_max_price(p_est, PC_MIN_EV_C), PC_MAX_PRICE_C / 100.0)
        out.update(data=True, ask=round(ask, 3), bid=None if bid is None else round(bid, 3), avg=round(avg, 4),
                   fee_c=round(fee * 100, 2), slip_c=round(slip_c, 2),
                   spread_c=None if spread_c is None else round(spread_c, 1),
                   overpay_c=None if overpay_c is None else round(overpay_c, 2),
                   p_est=None if p_est is None else round(p_est, 3), ev_c=None if ev_c is None else round(ev_c, 2),
                   max_px=None if max_px is None else round(max_px, 3))
        why = []
        if ask > PC_MAX_PRICE_C / 100.0:
            why.append(f"ціна {ask * 100:.0f}¢ вища за {PC_MAX_PRICE_C:g}¢")
        if ev_c is not None and ev_c < PC_MIN_EV_C:
            tail = f", вигідна ціна до {max_px * 100:.0f}¢" if max_px else ""
            why.append(f"ціна {avg * 100:.0f}¢ (+комісія {fee * 100:.1f}¢): очікуваний прибуток {ev_c:+.1f}¢ < {PC_MIN_EV_C:g}¢{tail}")
        if spread_c is not None and spread_c > PC_MAX_SPREAD_C:
            why.append(f"спред {spread_c:.1f}¢ > {PC_MAX_SPREAD_C:g}¢")
        if slip_c > PC_MAX_SLIP_C:
            why.append(f"проковзування {slip_c:.1f}¢ > {PC_MAX_SLIP_C:g}¢")
        if overpay_c is not None and overpay_c > PC_MAX_OVERPAY_C:
            why.append(f"переплата проти середини книги {overpay_c:.1f}¢ > {PC_MAX_OVERPAY_C:g}¢")
        if why:
            out["block"], out["why"] = True, "ціна входу: " + "; ".join(why)
    except Exception as e:
        logger.debug(f"pc_eval: {e!r}")
    return out


# ---------- 4. Self-learning ----------
LEARN_FILE = os.getenv("LEARN_FILE", "learn_state.json")
LEARN_MIN_ROWS = int(os.getenv("LEARN_MIN_ROWS", "80"))          # closed signals with indicators needed before any rule is judged
LEARN_TRAIN_FRAC = float(os.getenv("LEARN_TRAIN_FRAC", "0.6"))   # older part = rule is searched here, newer part = rule is tested here
LEARN_MIN_LIFT = float(os.getenv("LEARN_MIN_LIFT", "0.08"))      # win-rate gap between kept and dropped signals on the old part
LEARN_MIN_TEST_LIFT = float(os.getenv("LEARN_MIN_TEST_LIFT", "0.04"))
LEARN_MIN_Z = float(os.getenv("LEARN_MIN_Z", "1.5"))
LEARN_MIN_TEST_DROP = int(os.getenv("LEARN_MIN_TEST_DROP", "10"))
LEARN_REVAL_EVERY = int(os.getenv("LEARN_REVAL_EVERY", "10"))    # re-check after this many new closed signals
LEARN_CONFIRM_RUNS = int(os.getenv("LEARN_CONFIRM_RUNS", "2"))   # a rule may block only after this many consecutive confirmations
LEARN_MAX_RULES = int(os.getenv("LEARN_MAX_RULES", "3"))
LEARN_FEAT_KEYS = ("m_z", "m_pt", "m_touch", "lead", "conf", "sec", "model_p", "hist_wr", "mom", "tf15", "reg_pct", "eff", "rv_bps", "vol_ratio",
                   "rev_mom", "rev_retrace", "ref_mom", "vf_imb", "vf_big_net", "pm_share", "pm_big_share", "news_z",
                   "spread_c", "obi", "liq_usd", "ask", "ev_c", "slip_c")
learn_state: dict = {"rules": [], "streak": {}, "runs": 0, "n_rows": 0, "last_run": None, "closed_seen": 0, "since_run": 0,
                     "last_t": 0.0, "prev": {}, "note": "ще немає даних"}


def learn_build_feat(symbol: str, signal: dict, mode: str, tf: TF, seconds_passed: float, p_side: Optional[float],
                     acc_info: Optional[dict], nt_ctx: Optional[dict], rv: dict, vf: dict, nw: dict, pc: Optional[dict]) -> dict:
    sgn = 1.0 if signal.get("side") == "UP" else -1.0
    reg = (_reg.get(symbol) or {}).get("cur") or {}
    vs = vol_state.get(symbol) or {}
    ob = (nt_ctx or {}).get("ob") or {}
    r = ref_info(symbol, signal.get("side"), get_window_start_unix(tf))
    f = {
        "lead": abs(signal.get("lead_bps") or 0.0), "conf": signal.get("confidence"), "sec": seconds_passed / tf.seconds,
        "model_p": p_side, "hist_wr": (acc_info or {}).get("wr"), "mom": sgn * float(signal.get("mom_short") or 0.0),
        "tf15": 1.0 if tf.key == "15m" else 0.0, "reg_pct": reg.get("pct"), "eff": reg.get("eff"), "rv_bps": reg.get("rv_bps"),
        "vol_ratio": vs.get("ratio"), "rev_mom": rv.get("mom"), "rev_retrace": rv.get("retrace") or 0.0,
        "ref_mom": rv.get("ref_mom"), "vf_imb": vf.get("imb"), "vf_big_net": vf.get("big_net"), "pm_share": vf.get("pm_share"),
        "pm_big_share": vf.get("pm_big_share"), "news_z": nw.get("z"),
        "spread_c": (pc or {}).get("spread_c") if (pc or {}).get("spread_c") is not None else ob.get("spread_c"),
        "obi": ob.get("obi"), "liq_usd": ob.get("liq_usd"), "ask": (pc or {}).get("ask"),
        "ev_c": (pc or {}).get("ev_c"), "slip_c": (pc or {}).get("slip_c"),
    }
    if r and r.get("lead_bps") is not None and f.get("ref_mom") is None and r.get("mom10_bps") is not None:
        f["ref_mom"] = sgn * r["mom10_bps"]
    return {k: _fnum(v) for k, v in f.items() if v is not None and _fnum(v) is not None}


def feat_line(feat: dict) -> str:
    if not feat:
        return ""
    names = (("vf_imb", "об'єм"), ("vf_big_net", "великі"), ("rev_retrace", "відкат"), ("ask", "ціна"), ("ev_c", "EV¢"), ("news_z", "новини z"))
    return "Перед входом: " + ", ".join(f"{lb} {feat[k]:g}" for k, lb in names if k in feat)


def _learn_rows() -> list:
    rows = []
    for h in full_log:
        try:
            if h.get("result") not in ("win", "loss") or not isinstance(h.get("feat"), dict) or h.get("mode") == "value":
                continue
            t = datetime.fromisoformat(str(h["time"])).timestamp()
            px = h.get("gate_price") or h.get("mkt_price") or h["feat"].get("ask")
            rows.append({"t": t, "y": 1 if h["result"] == "win" else 0, "f": h["feat"], "px": px})
        except Exception:
            continue
    rows.sort(key=lambda r: r["t"])
    return rows


def _grp(rows: list) -> dict:
    n = len(rows)
    w = sum(r["y"] for r in rows)
    pn = [(r["y"] - r["px"] - fee_per_share(r["px"])) * 100 for r in rows if r.get("px")]
    return {"n": n, "w": w, "wr": round(w / n, 3) if n else None, "pnl_c": round(sum(pn) / len(pn), 2) if pn else None}


def _z2(a: dict, b: dict) -> Optional[float]:
    if not a["n"] or not b["n"]:
        return None
    p = (a["w"] + b["w"]) / (a["n"] + b["n"])
    se = math.sqrt(max(p * (1 - p) * (1 / a["n"] + 1 / b["n"]), 1e-9))
    return (a["w"] / a["n"] - b["w"] / b["n"]) / se


def _keeps(v: float, op: str, thr: float) -> bool:
    return v >= thr if op == ">=" else v <= thr


def _split(rows: list, feat: str, op: str, thr: float):
    keep = [r for r in rows if feat in r["f"] and _keeps(r["f"][feat], op, thr)]
    drop = [r for r in rows if feat in r["f"] and not _keeps(r["f"][feat], op, thr)]
    return keep, drop


def learn_validate() -> None:
    """Rule search on the OLDER part of the history, test on the NEWER part, and a forward check of last run's rules on the
    signals that closed since. A rule 'x must be >= / <= thr' is useful when signals that violate it really win less."""
    rows = _learn_rows()
    st = learn_state
    st["runs"] += 1
    st["last_run"] = datetime.now(timezone.utc).isoformat(timespec="seconds")
    st["n_rows"] = len(rows)
    if len(rows) < LEARN_MIN_ROWS:
        st["note"] = f"ще мало даних: {len(rows)}/{LEARN_MIN_ROWS} закритих сигналів із показниками"
        st["rules"] = []
        return
    cut = int(len(rows) * LEARN_TRAIN_FRAC)
    train, test = rows[:cut], rows[cut:]
    prev = st.get("prev") or {}
    out = []
    for feat in LEARN_FEAT_KEYS:
        tr = [r for r in train if feat in r["f"]]
        te = [r for r in test if feat in r["f"]]
        if len(tr) < 40:
            continue
        m = max(12, int(0.12 * len(tr)))
        vals = sorted(r["f"][feat] for r in tr)
        best = None
        for q in (0.2, 0.35, 0.5, 0.65, 0.8):
            thr = vals[min(len(vals) - 1, int(len(vals) * q))]
            for op in (">=", "<="):
                keep, drop = _split(tr, feat, op, thr)
                if len(keep) < m or len(drop) < m:
                    continue
                a, b = _grp(keep), _grp(drop)
                lift = a["wr"] - b["wr"]
                if lift > 0 and (best is None or lift > best["lift"]):
                    best = {"op": op, "thr": thr, "lift": lift, "train_keep": a, "train_drop": b}
        if not best:
            continue
        k2, d2 = _split(te, feat, best["op"], best["thr"])
        a2, b2 = _grp(k2), _grp(d2)
        tlift = (a2["wr"] - b2["wr"]) if (a2["n"] and b2["n"]) else None
        z = _z2(a2, b2)
        if (best["lift"] >= LEARN_MIN_LIFT and tlift is not None and tlift >= LEARN_MIN_TEST_LIFT
                and b2["n"] >= LEARN_MIN_TEST_DROP and z is not None and z >= LEARN_MIN_Z):
            status = "validated"
        elif tlift is not None and tlift > 0:
            status = "weak"
        else:
            status = "rejected"
        key = f"{feat}{best['op']}"
        fwd = None
        pr = prev.get(key)
        if pr and pr.get("thr") is not None:                      # last run's rule on signals that closed AFTER that run
            newer = [r for r in rows if r["t"] > float(pr.get("t_last") or 0)]
            fk, fd = _split(newer, feat, pr["op"], pr["thr"])
            fa, fb = _grp(fk), _grp(fd)
            fwd = {"n_new": len(newer), "keep": fa, "drop": fb,
                   "lift": (round(fa["wr"] - fb["wr"], 3) if (fa["n"] and fb["n"]) else None)}
        streak = int(st["streak"].get(key, 0))
        if status == "validated":
            if fwd and fwd["drop"]["n"] >= 5 and fwd["lift"] is not None and fwd["lift"] < 0:
                streak = 0                                        # did not hold on NEW data
                fwd["verdict"] = "не підтвердилось на нових даних"
            else:
                streak += 1
                if fwd and fwd["lift"] is not None:
                    fwd["verdict"] = "підтвердилось на нових даних"
        else:
            streak = 0
        st["streak"][key] = streak
        out.append({"feat": feat, "op": best["op"], "thr": _fnum(best["thr"], 4), "status": status, "streak": streak,
                    "active": status == "validated" and streak >= LEARN_CONFIRM_RUNS,
                    "train_lift": round(best["lift"], 3), "test_lift": None if tlift is None else round(tlift, 3),
                    "z": None if z is None else round(z, 2), "train": {"keep": best["train_keep"], "drop": best["train_drop"]},
                    "test": {"keep": a2, "drop": b2}, "forward": fwd})
    order = {"validated": 0, "weak": 1, "rejected": 2}
    out.sort(key=lambda r: (order[r["status"]], -(r["z"] or -9)))
    st["rules"] = out
    st["prev"] = {f"{r['feat']}{r['op']}": {"op": r["op"], "thr": r["thr"], "t_last": rows[-1]["t"]} for r in out if r["status"] == "validated"}
    st["streak"] = {k: v for k, v in st["streak"].items() if v > 0}
    act = [r for r in out if r["active"]]
    st["note"] = (f"{len(act)} активних правил, {sum(1 for r in out if r['status'] == 'validated')} підтверджених на тестових даних"
                  if out else "корисних показників поки не знайдено")


def learn_save() -> None:
    try:
        tmp = LEARN_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(learn_state, f, ensure_ascii=False)
        os.replace(tmp, LEARN_FILE)
    except Exception as e:
        logger.debug(f"learn_save: {e!r}")


def learn_load() -> None:
    try:
        if os.path.exists(LEARN_FILE):
            with open(LEARN_FILE, "r", encoding="utf-8") as f:
                d = json.load(f)
            if isinstance(d, dict):
                learn_state.update({k: d[k] for k in learn_state if k in d})
                logger.info(f"learn: restored state ({len(learn_state['rules'])} rules, run {learn_state['runs']})")
    except Exception as e:
        logger.warning(f"learn load failed: {e!r}")


def learn_on_result(h: dict, tf_key: str) -> None:
    """A signal just closed: its indicators (h['feat'], saved before the entry) are now paired with win/loss in the log.
    Every LEARN_REVAL_EVERY closed signals the rules are searched again and checked on the newer data."""
    try:
        if not isinstance(h.get("feat"), dict) or h.get("mode") == "value":
            return
        learn_state["closed_seen"] += 1
        learn_state["since_run"] += 1
        if learn_state["since_run"] >= LEARN_REVAL_EVERY:
            learn_state["since_run"] = 0
            learn_validate()
            learn_save()
    except Exception as e:
        logger.debug(f"learn_on_result: {e!r}")


def learn_gate(feat: dict) -> dict:
    out = {"block": False, "why": ""}
    why = []
    act = [r for r in learn_state.get("rules", []) if r.get("active")][:LEARN_MAX_RULES]
    for r in act:
        v = feat.get(r["feat"])
        if v is None or r["thr"] is None or _keeps(v, r["op"], r["thr"]):
            continue
        d = r["test"]["drop"]
        why.append(f"{r['feat']}={v:g} (треба {r['op']} {r['thr']:g}; такі сигнали вигравали {d['wr'] * 100:.0f}%, n={d['n']})")
    if why:
        out["block"], out["why"] = True, "самонавчання: " + "; ".join(why)
    return out


def learn_report_text() -> str:
    st = learn_state
    lines = [f"🧠 Самонавчання: {st['note']}", f"Закритих сигналів із показниками: {st['n_rows']} · перевірок: {st['runs']} · "
             f"блокування правилами: {'УВІМК.' if LEARN_ENFORCE else 'вимкнено (лише запис)'}"]
    for r in st["rules"][:8]:
        t = r["test"]
        lines.append(f"{'✅' if r['status'] == 'validated' else '➖' if r['status'] == 'weak' else '✖️'} {r['feat']} {r['op']} {r['thr']:g}: "
                     f"тест WR {('%.0f' % (t['keep']['wr'] * 100)) if t['keep']['wr'] is not None else '—'}% проти "
                     f"{('%.0f' % (t['drop']['wr'] * 100)) if t['drop']['wr'] is not None else '—'}% (n={t['keep']['n']}/{t['drop']['n']}), "
                     f"z={r['z']}, підтверджень {r['streak']}" + (" · АКТИВНЕ" if r["active"] else ""))
    if not st["rules"]:
        lines.append("Правил поки немає: потрібно більше закритих сигналів.")
    lines.append("Правило діє, лише якщо підтвердилось на тестових даних і на нових сигналах кілька перевірок поспіль.")
    return "\n".join(lines)


# ---------- the whole layer ----------
async def sm_eval(client: httpx.AsyncClient, symbol: str, ws, signal: dict, mode: str, tf: TF, start_unix: int,
                  seconds_passed: int, price: float, nt_ctx: Optional[dict], acc_info: Optional[dict]) -> dict:
    coin = symbol.replace("USDT", "")
    side = signal["side"]
    wb: Dict[str, str] = {}
    pu = model_prob_up(ws.price_to_beat, price, seconds_passed, ws.series, tf.seconds)
    p_side = None if pu is None else (pu if side == "UP" else 1.0 - pu)
    rv = rev_check(symbol, ws, side, price, seconds_passed, start_unix, tf)
    if rv["block"]:
        wb["rev"] = rv["why"]
    nw = news_check(symbol)
    if nw["block"]:
        wb["news"] = nw["why"]
    vf: dict = {}
    pc: Optional[dict] = None
    if not [k for k in wb if k in SM_ENFORCE]:                    # network checks only when the cheap local ones passed
        vf = await vf_eval(client, symbol, coin, side, start_unix, tf)
        if vf["block"]:
            wb["vol"] = vf["why"]
        if not ("vol" in wb and "vol" in SM_ENFORCE):
            pc = await pc_eval(client, coin, side, tf, start_unix, p_side, acc_info)
            if pc.get("block"):
                wb["price"] = pc["why"]
    mp = math_panel(ws, price, seconds_passed, tf, side)
    feat = learn_build_feat(symbol, signal, mode, tf, seconds_passed, p_side, acc_info, nt_ctx, rv, vf, nw, pc)
    if mp:
        for k_, v_ in (("m_z", mp["z"]), ("m_pt", mp["p_t"]), ("m_touch", mp["touch"])):
            if v_ is not None:
                feat[k_] = v_
    lg = learn_gate(feat)
    if lg["block"]:
        wb["learn"] = lg["why"]
    sm_diag["evaluated"] += 1
    for k in wb:
        sm_count("would_block", k, tf.key, symbol, start_unix)
    return {"wb": sorted(wb), "why": wb, "feat": feat, "math": mp, "pc": pc if (pc and pc.get("data")) else None,
            "rev": rv, "vf": vf, "news": nw}


def sm_payload() -> dict:
    now = time.time()
    return {"enforce": sorted(SM_ENFORCE), "diag": sm_diag, "manual_pause_left_min": max(0, round((news_manual["until"] - now) / 60, 1)),
            "news": {k.replace("USDT", ""): {"z": v["z"], "move": v["move"], "jumps": v["n"],
                                              "since_jump_s": int(now - v["last_jump"]) if v["last_jump"] else None}
                     for k, v in news_state.items()},
            "volume": {"diag": {k: v for k, v in vf_diag.items()},
                       "coins": {s.replace("USDT", ""): vf_stats(s) for s in SYMBOLS}},
            "learn": {k: learn_state[k] for k in ("runs", "n_rows", "last_run", "note", "closed_seen")} | {"enforce": LEARN_ENFORCE,
                      "rules": learn_state["rules"]},
            "config": {"rev": REV_ON, "volume": VF_ON, "pm_flow": PM_FLOW_ON, "news": NEWS_ON, "price": PC_ON,
                       "news_events": [{"ts": ts, "label": lb} for ts, lb in NEWS_EVENTS]}}


def sm_report_text() -> str:
    lines = [f"🛡 Розумні фільтри (блокують: {', '.join(sorted(SM_ENFORCE)) or 'нічого'})", f"Перевірено сигналів: {sm_diag['evaluated']}"]
    names = {"rev": "розворот", "vol": "об'єм", "news": "новини", "price": "ціна входу", "learn": "самонавчання"}
    for k in SM_LAYERS:
        lines.append(f"{names[k]}: заблокував би {sm_diag['would_block'][k]}, реально заблокував {sm_diag['blocked'][k]}")
    if sm_diag["last_block"]:
        lines.append("Останнє блокування: " + sm_diag["last_block"])
    return "\n".join(lines)


learn_load()


async def process_symbol(client: httpx.AsyncClient, symbol: str, start_unix: int, window_start: datetime,
                         tf: Optional[TF] = None) -> bool:
    """One tick for one coin. Returns False if there is no fresh Chainlink price (coin paused).
    tf = timeframe profile (5m by default). Only the 5m profile feeds virtual / live trading and the tick history."""
    tf = tf or TF5
    is5 = tf is TF5
    signal_history = tf.signal_history
    early_history = tf.early_history
    ws = tf.state[symbol]
    price = live_chainlink.get(symbol)
    tick = live_chainlink_ts.get(symbol)
    if price is None or tick is None or time.monotonic() - tick > CL_FRESH_SEC:
        ws.last_error = "chainlink stale"
        return False
    ws.last_error = None

    # close previous window: mark history outcomes ONLY when the window has ended
    if (ws.window_start is not None and ws.window_start != window_start
            and (ws.last_signal or ws.value_entry) and ws.price_to_beat and ws.last_price):
        prev_start_unix = int(ws.window_start.timestamp())
        final = twap_at(symbol, prev_start_unix + tf.seconds, 2.0)            # the official 60 s TWAP at the window end
        if final is None:
            final = await fetch_polymarket_close(client, symbol, prev_start_unix, tf)
        if final is None:
            final = local_twap(symbol, prev_start_unix + tf.seconds) or twap_final_minute(ws.series, tf.seconds) or ws.last_price
        open_p = ws.price_to_beat
        if ws.source != "twap60":
            official_open = await fetch_polymarket_open(client, symbol, prev_start_unix, tf)
            if official_open is not None:
                open_p = official_open
        actual = "UP" if final >= open_p else "DOWN"
        if is5:
            paper_settle(symbol.replace("USDT", ""), prev_start_unix, actual)
        for h in signal_history:
            if h.get("window_start") == ws.window_start.isoformat() and h.get("symbol") == symbol.replace("USDT", "") \
                    and h.get("result") is None:
                h["result"] = "win" if h.get("side") == actual else "loss"
                h["final"] = final
                h["actual"] = actual
                h["move"] = round(final - open_p, 6)
                tg_result(h, tf.key)
                learn_on_result(h, tf.key)

    if (ws.window_start is not None and ws.window_start != window_start
            and ws.early and ws.early.get("side") and ws.price_to_beat and ws.last_price):
        try:
            fin = await fetch_polymarket_close(client, symbol, int(ws.window_start.timestamp()), tf)
            if fin is None:
                fin = twap_final_minute(ws.series, tf.seconds) or ws.last_price
            act = "UP" if fin >= ws.price_to_beat else "DOWN"
            early_history.insert(0, {
                "symbol": symbol.replace("USDT", ""), "side": ws.early["side"], "actual": act,
                "result": "win" if ws.early["side"] == act else "loss",
                "time": ws.early["time"], "move": round(fin - ws.price_to_beat, 6),
            })
            del early_history[300:]
        except Exception as e:
            logger.warning(f"early eval error: {e}")

    if ws.window_start is not None and ws.window_start != window_start and ws.price_to_beat:
        open_debug.appendleft({
            "coin": symbol.replace("USDT", ""), "tf": tf.key, "window": ws.window_start.isoformat(),
            "used": ws.price_to_beat, "source": ws.source, "polymarket": ws.open_api, "final": ws.open_final,
            "changes": ws.open_log[:6], "official_twap": ws.open_twap, "own_mean_before_start": ws.open_est, "spot_first_tick": ws.open_spot,
            "api_vs_used_bps": (round((ws.open_api / ws.price_to_beat - 1) * 1e4, 2) if (ws.open_api and ws.price_to_beat) else None),
            "own_mean_vs_used_bps": (round((ws.open_est / ws.price_to_beat - 1) * 1e4, 2) if (ws.open_est and ws.price_to_beat) else None),
            "spot_vs_used_bps": (round((ws.open_spot / ws.price_to_beat - 1) * 1e4, 2) if (ws.open_spot and ws.price_to_beat) else None),
        })

    # calibration: samples of the finished window get their real result in the background
    if ws.window_start is not None and ws.window_start != window_start and ws.calib_pending:
        pending, ws.calib_pending = ws.calib_pending, []
        spawn(calib_settle(client, symbol, int(ws.window_start.timestamp()), pending, ws.price_to_beat, tf))
    if ws.window_start is not None and ws.window_start != window_start and ws.fc_pending:
        fpend, ws.fc_pending = ws.fc_pending, []
        spawn(fc_settle(client, symbol, int(ws.window_start.timestamp()), fpend, ws.price_to_beat,
                        twap_final_minute(ws.series, tf.seconds) or ws.last_price, tf))

    # new window
    if ws.window_start is None or ws.window_start != window_start:
        if is5:
            await paper_settle_orphans(client, symbol, start_unix)
        pm_open = await fetch_polymarket_open(client, symbol, start_unix, tf)
        if pm_open is not None:
            open_px, open_src = pm_open, "polymarket"
        else:
            open_px, open_src = live_chainlink.get(symbol, price), "chainlink"
        ws.reset(open_px, window_start, source=open_src)
        ws.open_confirmed = pm_open is not None
        ws.open_final = False                      # nothing is shown or traded until the number is settled
        ws.open_api = pm_open
        ws.open_spot = live_chainlink.get(symbol, price)
        ws.open_est = local_twap(symbol, start_unix)
        if pm_open is not None:
            ws.open_log.append((0.0, pm_open))
            ws.open_changed_at = 0.0
        logger.info(f"[{symbol}/{tf.key}] New window open={open_px:.6f} ({open_src}), settling")
        return True

    # The price to beat = the official Chainlink 60 s TWAP stamped at the window start (Polymarket's rule). Priority:
    #   1) twap60  : the official TWAP tick itself (exact, as on the market page), taken as soon as it is there;
    #   2) twap≈   : our own mean of the Chainlink ticks in [start-60, start) if the official tick did not arrive in OPEN_TWAP_WAIT s
    #                (not treated as exact), upgraded to 1) when the official tick shows up;
    #   3) polymarket : the value of the crypto-price endpoint, only if neither of the above exists (it is NOT used when a TWAP is known:
    #                it has been seen to differ from the page).
    # Nothing is shown or traded before a number is chosen; Polymarket's endpoint is still polled to be compared in /api/open_debug.
    since = (datetime.now(timezone.utc) - window_start).total_seconds()
    mono_ = time.monotonic()
    need_api = ws.source != "twap60" or (ws.open_api is None and since >= 20)
    if need_api and since < OPEN_REFRESH_UNTIL and mono_ >= ws.open_next_poll:
        ws.open_next_poll = mono_ + (3.0 if since < 45 else 10.0)
        v_ = await fetch_polymarket_open(client, symbol, start_unix, tf)
        if v_ is not None:
            if ws.open_api is None or v_ != ws.open_api:
                ws.open_log.append((round(since, 1), v_))
                ws.open_changed_at = since
            ws.open_api = v_
    if since < OPEN_REFRESH_UNTIL:
        pick = None
        tw_ = twap_at(symbol, start_unix, 2.0)
        if tw_ is not None:
            ws.open_twap = tw_
            pick = (tw_, "twap60", True, since >= OPEN_TWAP_SETTLE_SEC)
        elif ws.source != "twap60" and since >= OPEN_TWAP_WAIT:
            est_ = ws.open_est or local_twap(symbol, start_unix)
            if BASIS_FIX and est_ and ws.open_api is not None and not pb_fresh(symbol):
                ws.open_est = est_
                pick = (ws.open_api, "polymarket", True,
                        since >= OPEN_SETTLE_SEC and since - (ws.open_changed_at or 0.0) >= OPEN_STABLE_SEC)
            elif est_:
                pick = (est_, "twap≈", False, True)
            elif ws.open_api is not None:
                pick = (ws.open_api, "polymarket", True,
                        since >= OPEN_SETTLE_SEC and since - (ws.open_changed_at or 0.0) >= OPEN_STABLE_SEC)
        if pick is not None:
            val_, src_, exact_, final_ = pick
            if ws.source != src_ or ws.price_to_beat != val_:
                if ws.open_final and ws.price_to_beat != val_:
                    logger.info(f"[{symbol}/{tf.key}] open {ws.source} {ws.price_to_beat} -> {src_} {val_} at {since:.0f}s")
                ws.price_to_beat, ws.source = val_, src_
            ws.open_confirmed = exact_
            ws.open_final = ws.open_final or final_

    # network calls above may have taken a while: re-read time and price
    now_utc = datetime.now(timezone.utc)
    seconds_passed = int((now_utc - window_start).total_seconds())
    if seconds_passed >= tf.seconds:
        return True        # window just ended; the next tick will open the new one
    price = live_chainlink.get(symbol, price)
    if BASIS_FIX and ws.source == "polymarket" and ws.open_est and ws.open_api and not pb_fresh(symbol):
        basis_ = ws.open_api / ws.open_est
        if 0.995 < basis_ < 1.005:                 # sanity: a real basis is a few bps, anything bigger is bad data
            price = price * basis_

    # update live
    ws.prices.append(price)
    ws.last_price = price
    if is5:            # one shared tick history: only the 5m loop writes it (otherwise ticks would be doubled)
        tick_hist[symbol].append((time.time(), price))
        vol_update(symbol)
        news_update(symbol)

    if not ws.open_final:
        ws.series.append((round((now_utc - ws.window_start).total_seconds(), 1), price))
        return True

    if FC_ON and ws.open_confirmed:
        fc_kick(client, symbol, start_unix, tf)       # background refresh of Polymarket price / buying flow

    # calibration checkpoints (only with the confirmed Polymarket open, only the first tick right after the checkpoint)
    if ws.open_confirmed and ws.price_to_beat:
        for cp in tf.cps:
            if cp in ws.calib_done or seconds_passed < cp:
                continue
            ws.calib_done.add(cp)
            if seconds_passed - cp > 5:
                continue
            lead_c = (price - ws.price_to_beat) / ws.price_to_beat * 10000
            if lead_c == 0:
                continue
            sample = {"coin": symbol.replace("USDT", ""), "cp": cp, "lead": round(lead_c, 2),
                      "side": "UP" if lead_c > 0 else "DOWN", "mom": round(momentum_bps(ws.prices, 12), 2),
                      "ts": int(time.time()), "ask": None}
            ws.calib_pending.append(sample)
            spawn(calib_fill_ask(client, symbol, start_unix, sample, tf))
            if FC_ON:
                fs = fc_make_sample(symbol, ws, tf, price, seconds_passed, start_unix, cp)
                if fs:
                    ws.fc_pending.append(fs)

    # early forecast: trend of the last ~25 ticks (incl. the end of the previous window)
    if ws.early is None and seconds_passed >= 3:
        seq = list(ws.prev_tail) + list(ws.prices)
        side_e, mom_e = None, 0.0
        if len(seq) >= 12:
            ref = seq[-min(len(seq), 25)]
            mom_e = (seq[-1] - ref) / ref * 10000
            if abs(mom_e) >= 0.5:
                side_e = "UP" if mom_e > 0 else "DOWN"
        ws.early = {"side": side_e, "mom_bps": round(mom_e, 2), "time": now_utc.isoformat()}
    ws.series.append((round((now_utc - ws.window_start).total_seconds(), 1), price))
    ws.last_update = now_utc

    if VALUE_ON and sig_cfg.get("value_on", True):
        await value_scan(client, symbol, ws, price, seconds_passed, start_unix, window_start, now_utc, tf)
    if ws.signal_sent:
        return True
    regime_update(symbol)
    signal, mode = None, "confirm"
    if seconds_passed >= tf.confirm_at:
        signal = generate_signal(ws.price_to_beat, price, seconds_passed, ws.prices, tf)
        if not is_strong_signal(signal):
            signal = None
    else:
        if STAT_EARLY_ON:
            signal = stat_early_signal(symbol, ws, price, seconds_passed, tf)
            if signal:
                mode = "stat"
        if signal is None and EARLY_ON and seconds_passed >= tf.early_from:
            signal, mode = early_signal(symbol, ws, price, seconds_passed, tf), "early"
    acc_info = None
    if signal and mode != "stat":
        acc_info = acc_cell(tf, seconds_passed, abs(signal.get("lead_bps") or 0.0))
        if ACC_GATE:
            if acc_info is None or acc_info["n"] < ACC_MIN_N:
                acc_diag["no_data"] += 1
            elif ((acc_info["lb"] < ACC_MIN_LB) if ACC_MODE == "ev" else
                  (wilson_lo_pct(acc_info["wr"], acc_info["n"]) < ACC_MIN_WR) if ACC_MODE == "lb" else (acc_info["wr"] < ACC_MIN_WR)):
                acc_diag["blocked"] += 1
                if ACC_MODE == "ev":
                    why = f"запис. результат {acc_info['pnl']:+g}¢ (нижня межа {acc_info['lb']:+g}¢, n={acc_info['n']}) < {ACC_MIN_LB:g}¢"
                    ui = {"wr": acc_info["lb"], "need": ACC_MIN_LB, "unit": "¢"}
                elif ACC_MODE == "lb":
                    lo_ = wilson_lo_pct(acc_info["wr"], acc_info["n"])
                    why = f"історично {acc_info['wr']}% (n={acc_info['n']}), нижня межа {lo_:.0f}% < {ACC_MIN_WR:g}%"
                    ui = {"wr": round(lo_, 1), "need": ACC_MIN_WR, "unit": "%"}
                else:
                    why = f"історично {acc_info['wr']}% (n={acc_info['n']}) < {ACC_MIN_WR:g}%"
                    ui = {"wr": acc_info["wr"], "need": ACC_MIN_WR, "unit": "%"}
                acc_diag["last_block"] = f"{symbol.replace('USDT', '')} {tf.key}@{seconds_passed}s: {why}"
                ws.blocked = {"side": signal["side"], "price": 0, "kind": "acc", "lo": sig_cfg["min_mkt"], "hi": sig_cfg["max_mkt"],
                              "n": acc_info["n"], "mode": ACC_MODE, **ui}
                return True        # keep watching: a later second / a bigger lead may pass
            else:
                acc_diag["passed"] += 1
    if signal and (sig_cfg.get("max_mkt", 0) > 0 or sig_cfg.get("min_mkt", 0) > 0):
        side_g = signal["side"]
        g = ws.mkt_gate
        if g is None or g[0] != side_g or time.monotonic() - ws.mkt_gate_ts >= (1.0 if QUOTES_ON else 3.0):
            px_g = await _mkt_ask_once(client, symbol.replace("USDT", ""), side_g, start_unix, tf)
            ws.mkt_gate, ws.mkt_gate_ts = (side_g, px_g), time.monotonic()
        else:
            px_g = g[1]
        if px_g is None:
            # price of the side unknown: with a range set the signal must NOT slip through unchecked (it used to: fail-open)
            ws.blocked = {"side": side_g, "price": 0, "kind": "none", "lo": sig_cfg["min_mkt"], "hi": sig_cfg["max_mkt"]}
            return True
        if px_g is not None:
            c_g = px_g * 100
            if sig_cfg["max_mkt"] > 0 and c_g > sig_cfg["max_mkt"]:
                ws.blocked = {"side": side_g, "price": int(round(c_g)), "kind": "high", "lo": sig_cfg["min_mkt"], "hi": sig_cfg["max_mkt"]}
                return True        # keep watching: released if the price comes back into the range before the window ends
            if sig_cfg["min_mkt"] > 0 and c_g < sig_cfg["min_mkt"]:
                ws.blocked = {"side": side_g, "price": int(round(c_g)), "kind": "low", "lo": sig_cfg["min_mkt"], "hi": sig_cfg["max_mkt"]}
                return True
    nt_ctx = None
    if signal and mode != "stat":
        px_n = ws.mkt_gate[1] if (ws.mkt_gate is not None and ws.mkt_gate[0] == signal["side"]) else None
        _pu = model_prob_up(ws.price_to_beat, price, seconds_passed, ws.series, tf.seconds)
        _ps = None if _pu is None else (_pu if signal["side"] == "UP" else 1.0 - _pu)
        try:
            nt_ctx = await nt_eval(client, symbol, signal, mode, tf, start_unix, now_utc, px_n, _ps)
        except Exception as e:
            logger.debug(f"nt_eval: {e!r}")
        if nt_ctx:
            hit = [k for k in nt_ctx["wb"] if k in NT_ENFORCE]
            if hit:
                for k in hit:
                    nt_diag["blocked"][k] += 1
                why = "; ".join(nt_ctx["why"][k] for k in hit)
                nt_diag["last_block"] = f"{symbol.replace('USDT', '')} {tf.key}@{seconds_passed}s: {why}"
                ws.blocked = {"side": signal["side"], "price": 0, "kind": "nt", "why": why, "lo": sig_cfg["min_mkt"], "hi": sig_cfg["max_mkt"]}
                return True        # keep watching: the situation may change before the window ends
    sm_ctx = None
    if signal:
        try:
            sm_ctx = await sm_eval(client, symbol, ws, signal, mode, tf, start_unix, seconds_passed, price, nt_ctx, acc_info)
        except Exception as e:
            logger.warning(f"sm_eval: {e!r}")
        if sm_ctx:
            hit = [k for k in sm_ctx["wb"] if k in SM_ENFORCE]
            if hit:
                for k in hit:
                    sm_count("blocked", k, tf.key, symbol, start_unix)
                why = "; ".join(sm_ctx["why"][k] for k in hit)
                sm_diag["last_block"] = f"{symbol.replace('USDT', '')} {tf.key}@{seconds_passed}s: {why}"
                ws.blocked = {"side": signal["side"], "price": 0, "kind": "sm", "why": why, "lo": sig_cfg["min_mkt"], "hi": sig_cfg["max_mkt"]}
                return True        # keep watching: a reversal fades, the news calms down, the price may come back to a fair level
    ws.blocked = None
    if signal:
        gate_px = None
        if ws.mkt_gate is not None and ws.mkt_gate[0] == signal["side"] and ws.mkt_gate[1] is not None:
            gate_px = ws.mkt_gate[1]
        ws.signal_sent = True
        entry = {
            **signal,
            "mode": mode,
            "fired_at": seconds_passed,
            "symbol": symbol.replace("USDT", ""),
            "momentum_bps": signal.get("mom_short", 0),
            "price": price,
            "open": ws.price_to_beat,
            "time": now_utc.isoformat(),
            "window_start": window_start.isoformat(),
        }
        p_up = model_prob_up(ws.price_to_beat, price, seconds_passed, ws.series, tf.seconds)
        p_side = None if p_up is None else (p_up if signal["side"] == "UP" else 1.0 - p_up)
        entry["model_p"] = round(p_side, 3) if p_side is not None else None
        fcx = fc_forecast(symbol, ws, tf, price, seconds_passed, start_unix)
        if fcx and fcx.get("exp") is not None:
            entry["exp_move"], entry["exp_bps"], entry["p_up"] = fcx["exp"], fcx["exp_bps"], fcx["p_up"]
        if gate_px is not None:
            entry["gate_price"] = round(gate_px, 3)       # the ask that the range filter actually saw at the decision
        if acc_info:
            entry["hist_wr"], entry["hist_n"] = acc_info["wr"], acc_info["n"]     # how often this exact situation was right before
        if nt_ctx:
            entry["nt"] = {"wb": nt_ctx["wb"], "regime": nt_ctx["regime"], "reg_pct": nt_ctx["reg_pct"], "session": nt_ctx["session"],
                           "ob": nt_ctx["ob"]}
        if sm_ctx:
            entry["sm"] = {"wb": sm_ctx["wb"]}
            entry["math"] = sm_ctx.get("math")
            entry["feat"] = sm_ctx["feat"]                 # indicators BEFORE the entry: paired with win/loss when the signal closes
            if sm_ctx.get("pc"):
                entry["pc"] = sm_ctx["pc"]
        nt_window.setdefault((tf.key, start_unix), []).append((symbol.replace("USDT", ""), signal["side"]))
        if len(nt_window) > 60:
            for _k in sorted(nt_window)[:30]:
                nt_window.pop(_k, None)
        ws.last_signal = entry
        signal_history.insert(0, entry)
        tg_signal(entry, tf.key)
        # Futures paper: open SHORT on DOWN for any enabled period that matches this TF
        if signal.get("side") == "DOWN" and tf is not None:
            futures_open_short(symbol.replace("USDT", ""), float(price), start_unix, period=tf.key)
        if is5:            # virtual wallets (and live, via wallet 1) trade only 5m signals
            ctx = build_entry_ctx(symbol, signal["side"], start_unix, seconds_passed, abs(signal.get("lead_bps") or 0.0), tf)
            if sm_ctx and sm_ctx.get("pc") and sm_ctx["pc"].get("max_px") is not None and PC_ON and "price" in SM_ENFORCE:
                ctx["pc_max"] = sm_ctx["pc"]["max_px"]       # never pay above the price where the trade still has an edge after fee
            entry["ind"] = _ind_summary(ctx)
            spawn(paper_open(client, symbol, signal["side"], start_unix, p_side, mode, ctx))
        spawn(_attach_mkt_price(client, entry, symbol.replace("USDT", ""), signal["side"], start_unix, tf))
        if len(signal_history) > HISTORY_KEEP:
            del signal_history[HISTORY_KEEP:]
        logger.info(
            f"SIGNAL[{tf.key}/{mode}@{seconds_passed}s] {symbol} {signal['side']} conf={signal['confidence']} "
            f"score={signal.get('score')} lead={signal.get('lead_bps')} "
            f"mom={signal.get('mom_short')}"
        )
    return True


async def price_loop(tf: Optional[TF] = None):
    """One loop per timeframe, each with its own HTTP client: a problem in the 15m loop cannot slow down the 5m one."""
    tf = tf or TF5
    async with httpx.AsyncClient(headers={"User-Agent": "Mozilla/5.0"}) as client:
        while True:
            try:
                start_unix = get_window_start_unix(tf)
                window_start = get_current_window_start(tf)
                # all coins in parallel: a slow Polymarket call for one coin must not delay the others
                results = await asyncio.wait_for(
                    asyncio.gather(*(process_symbol(client, s, start_unix, window_start, tf) for s in SYMBOLS),
                                   return_exceptions=True),
                    timeout=20.0,
                )
                any_ok = False
                for s, r in zip(SYMBOLS, results):
                    if isinstance(r, BaseException):
                        logger.error(f"process {s}: {r!r}")
                    elif r:
                        any_ok = True
                tf.error = None if any_ok else ("Chainlink: немає свіжих цін — " + feed_problem())
                # settle futures on every tick of every TF loop so 5m positions close on time
                futures_mark_and_settle()
                await asyncio.sleep(1.5)      # keep 1.5s: momentum thresholds are tuned for this tick spacing
            except asyncio.CancelledError:
                raise
            except Exception as e:
                tf.error = str(e) or type(e).__name__
                logger.error(f"Loop[{tf.key}]: {tf.error}")
                await asyncio.sleep(5)


async def supervise(name: str, fn):
    """Restart a background loop if it ever dies."""
    while True:
        try:
            await fn()
            return
        except asyncio.CancelledError:
            raise
        except Exception as e:
            logger.error(f"{name} crashed, restarting in 2s: {e!r}")
            await asyncio.sleep(2)


async def keepalive_loop():
    """Render free sleeps after 15 min without inbound HTTP. Ping our own public URL so it never sleeps."""
    base = os.getenv("RENDER_EXTERNAL_URL", "").strip().rstrip("/")
    if not base:
        return
    logger.info(f"keepalive -> {base}/health every 4 min")
    async with httpx.AsyncClient(timeout=10.0) as c:
        while True:
            await asyncio.sleep(240)
            try:
                await c.get(base + "/health")
            except Exception as e:
                logger.debug(f"keepalive: {e}")


def _flip_info(symbol: str, ws, current: float, lead_bps: float, time_left: int) -> Optional[dict]:
    if not ws.signal_sent or not ws.last_signal or time_left <= 0:
        return None
    st = reversal_stats(symbol, lead_bps, time_left)
    if st is None:
        return None
    return {
        "leader": "UP" if lead_bps >= 0 else "DOWN",
        "signal_side": ws.last_signal.get("side"),
        "cushion_bps": round(abs(lead_bps), 2),
        "cushion_usd": round(abs(current - ws.price_to_beat), 6),
        "horizon": time_left,
        **st,
    }


async def api_status(request):
    tf = _tf_from(request)                     # ?tf=15m -> 15-minute forecasts, default 5m
    signal_history = tf.signal_history
    early_history = tf.early_history
    window_start = get_current_window_start(tf)
    seconds_passed = int((datetime.now(timezone.utc) - window_start).total_seconds())
    time_left = max(0, tf.seconds - seconds_passed)

    markets = {}
    for symbol, ws in tf.state.items():
        name = symbol.replace("USDT", "")
        if ws.price_to_beat is None or not ws.open_final:
            markets[name] = {"status": "waiting", "error": ws.last_error or "очікую open від Polymarket"}
            continue
        lc, lts = live_chainlink.get(symbol), live_chainlink_ts.get(symbol)
        if lc is not None and lts is not None and time.monotonic() - lts <= CL_FRESH_SEC:
            current = lc                      # the price as it is right now, not the one from the last 1.5 s loop tick
        else:
            current = ws.last_price or ws.price_to_beat
        lead = ((current - ws.price_to_beat) / ws.price_to_beat) * 10000
        live = generate_signal(ws.price_to_beat, current, max(seconds_passed, tf.confirm_at), ws.prices, tf)
        markets[name] = {
            "open": round(ws.price_to_beat, 6),
            "current": round(current, 6),
            "quote": _quote_view(tf, symbol),
            "lead_bps": round(lead, 2),
            "signal_sent": ws.signal_sent,
            "signal": ws.last_signal,
            "live_side": live.get("side"),
            "live_confidence": live.get("confidence", 0),
            "live_score": live.get("score", 0),
            "live_reason": live.get("reason"),
            "early": ws.early,
            "model_p_up": (lambda p: round(p, 3) if p is not None else None)(model_prob_up(ws.price_to_beat, current, seconds_passed, ws.series, tf.seconds)),
            "source": ws.source,
            "flip": _flip_info(symbol, ws, current, lead, time_left),
            "blocked": (ws.blocked if not ws.signal_sent else None),
            "value": ({k: ws.value_entry[k] for k in ("side", "mkt_price", "model_p", "edge", "fired_at")} if ws.value_entry else None),
            "forecast": fc_forecast(symbol, ws, tf, current, seconds_passed, int(window_start.timestamp())),
            "ref": ref_info(symbol, (ws.last_signal or {}).get("side") if ws.signal_sent else live.get("side"),
                            int(window_start.timestamp())),
            "stale": bool(ws.last_error),
            "series": [[t, round(p, 4)] for t, p in ws.series],
            "twap60": (twap_last(symbol) if twap_last(symbol) is not None else (round(twap_last_seconds(ws.series), 4) if ws.series else None)),
            "updated": ws.last_update.isoformat() if ws.last_update else None,
        }

    # simple win-rate from resolved history
    resolved = [h for h in signal_history if h.get("result") in ("win", "loss")]
    wins = sum(1 for h in resolved if h["result"] == "win")
    losses = sum(1 for h in resolved if h["result"] == "loss")
    total_r = wins + losses
    win_rate = round(wins / total_r * 100, 1) if total_r else None

    timing = []
    mid = int(round(tf.seconds * 2 / 3))      # 200 s for 5m (as before), 600 s for 15m
    for label, lo, hi in (("ранні (до %d с)" % tf.confirm_at, 0, tf.confirm_at), ("%d–%d с" % (tf.confirm_at, mid), tf.confirm_at, mid), ("після %d с" % mid, mid, 10**6)):
        grp = [h for h in resolved if lo <= h.get("fired_at", tf.confirm_at) < hi]
        px = [h["mkt_price"] for h in signal_history if h.get("mkt_price") is not None and lo <= h.get("fired_at", tf.confirm_at) < hi]
        if grp or px:
            timing.append({"label": label, "n": len(grp), "wins": sum(1 for h in grp if h["result"] == "win"),
                           "avg_mkt": round(sum(px) / len(px), 3) if px else None})

    return JSONResponse({
        "server_time": datetime.now(timezone.utc).isoformat(),
        "timing": timing,
        "window_start": window_start.isoformat(),
        "seconds_passed": seconds_passed,
        "time_left": time_left,
        "confirm_at": tf.confirm_at,
        "tf": tf.key,
        "window": tf.seconds,
        "error": tf.error,
        "vol": _vol_payload(),
        "sig_cfg": dict(sig_cfg),
        "chainlink_live": {k.replace("USDT",""): v for k,v in live_chainlink.items()},
        "markets": markets,
        "history": signal_history[:HISTORY_KEEP],
        "value_stats": value_stats(signal_history),
        "stat_stats": {
            "wins": sum(1 for h in signal_history if h.get("mode") == "stat" and h.get("result") == "win"),
            "losses": sum(1 for h in signal_history if h.get("mode") == "stat" and h.get("result") == "loss"),
        },
        "early_stats": {
            "wins": sum(1 for e in early_history if e["result"] == "win"),
            "losses": sum(1 for e in early_history if e["result"] == "loss"),
        },
        "stats": {
            "signals": len(signal_history),
            "resolved": total_r,
            "wins": wins,
            "losses": losses,
            "win_rate": win_rate,
        },
    })


async def health(request):
    now = time.monotonic()
    return JSONResponse({"ok": True, "chainlink": list(live_chainlink.keys()),
                         "paused": [s.replace("USDT", "") for s, w in state.items() if w.last_error],
                         "rtds": diag,
                         "build": BUILD_TAG, "forecast": {k: {"mode": t.fc_info.get("mode", "prior"), "n": len(t.fc_train), "w": {a: round(b, 3) for a, b in t.fc_w.items()}} for k, t in TFS.items()}, "make_keys": mk_diag, "value_diag": value_diag, "acc_gate": acc_diag, "pyth": pyth_diag, "telegram": tg_diag, "no_trade": {**nt_diag, "regimes": {k.replace("USDT", ""): (v.get("cur") or {}).get("name") for k, v in _reg.items()}}, "lgb_shadow": lgb_diag, "verify": verify_diag, "smart": {"enforce": sorted(SM_ENFORCE), **sm_diag, "learn": learn_state["note"], "volume_feed": {k: v for k, v in vf_diag.items() if k != "last_match"}}, "state_backup": {k: v for k, v in backup_diag.items() if k != "last_hash"}, "feed_ok": (polybolt_healthy() or bool(pyth_diag["active"]) or (time.time() - float(ref_diag.get("fallback_last") or 0.0) < 15)),
                         "feed_source": ("polybolt" if polybolt_healthy() else ("pyth" if pyth_diag["active"] else ("coinbase" if time.time() - float(ref_diag.get("fallback_last") or 0.0) < 15 else "none"))), "feed_problem": (None if polybolt_healthy() else feed_problem()),
                         "twap": {"msgs": twap_diag["msgs"], "age": (round(time.time() - twap_diag["last"], 1) if twap_diag["last"] else None),
                                  "coins": sorted(c.replace("USDT", "") for c in twap_diag["symbols"])},
                         "polybolt": {**{k: (round(time.time() - v, 1) if k == "last" and v else v) for k, v in pb_diag.items()},
                                      "credentials_present": {"api_key": bool(PB_KEY), "api_secret": bool(PB_SECRET),
                                                              "api_passphrase": bool(PB_PASS), "chainlink_api_key": bool(CHAINLINK_API_KEY)},
                                      "missing_env": PB_MISSING_ENV},
                         "quotes": {"on": QUOTES_ON, **{k: (round(time.time() - v, 1) if k == "last" and v else v) for k, v in quote_diag.items() if k != "batch_off_at"}},
                         "ref": {"on": REF_ON, **{k: (round(time.time() - v, 1) if k == "last_msg" and v else v) for k, v in ref_diag.items()}},
                         "tf15": {"on": ENABLE_15M, "confirm_at": CONFIRM_AT_15, "early_from": EARLY_FROM_15,
                                  "error": TF15.error, "paused": [s.replace("USDT", "") for s, w in TF15.state.items() if w.last_error]},
                         "thresholds": {"min_lead_bps": MIN_LEAD_BPS, "min_mom_short": MIN_MOM_SHORT,
                                        "min_mom_med": MIN_MOM_MED, "confirm_at": CONFIRM_AT, "min_confidence": MIN_CONFIDENCE,
                                        "early": {"on": EARLY_ON, "from": EARLY_FROM, "min_lead_bps": EARLY_MIN_LEAD_BPS,
                                                  "max_reversal": EARLY_MAX_REVERSAL, "min_model_p": EARLY_MIN_MODEL_P}},
                         "tick_age_sec": {k.replace("USDT", ""): round(now - v, 1) for k, v in live_chainlink_ts.items()}})


# HTML — same dashboard (compact)
HTML_PAGE = """<!DOCTYPE html>
<html lang="uk">
<head>
<meta charset="UTF-8"/>
<meta name="viewport" content="width=device-width, initial-scale=1, maximum-scale=1, viewport-fit=cover"/>
<meta name="apple-mobile-web-app-capable" content="yes"/>
<title>5m Signals</title>
<style>
:root{--bg:#0b0b0c;--card:#141415;--border:#232326;--text:#ececee;--muted:#8a8a93;--up:#22c55e;--down:#ef4444;--accent:#8b8bff}
*{box-sizing:border-box;margin:0;padding:0}
body{font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,sans-serif;background:var(--bg);color:var(--text);min-height:100vh;padding:14px;padding-bottom:40px}
header{display:flex;justify-content:space-between;align-items:center;margin-bottom:14px}
h1{font-size:1.15rem;font-weight:700}
.badge{font-size:.72rem;background:#1c1c1f;color:var(--muted);padding:4px 10px;border-radius:999px;border:1px solid var(--border)}
.badge.ok{color:var(--up);border-color:rgba(34,197,94,.3)}
.top{display:grid;grid-template-columns:repeat(auto-fit,minmax(104px,1fr));gap:10px;margin-bottom:14px}
.ac{background:var(--card);border:1px solid var(--border);border-radius:14px;padding:12px 14px}
.an{font-size:.72rem;color:var(--muted)}.ap{font-size:1.05rem;font-weight:700;font-variant-numeric:tabular-nums}
.ach{font-size:.78rem;font-weight:600}.pos{color:var(--up)}.neg{color:var(--down)}
.panel{background:var(--card);border:1px solid var(--border);border-radius:16px;padding:14px;margin-bottom:12px}
.pt{font-size:.8rem;color:var(--muted);margin-bottom:10px;display:flex;justify-content:space-between}
.mrow{display:grid;grid-template-columns:50px 1fr 1fr 90px;gap:6px;padding:9px 0;border-bottom:1px solid var(--border);font-size:.88rem;align-items:center}
.mrow.h{color:var(--muted);font-size:.7rem;text-transform:uppercase;border:none}
.bs{padding:3px 8px;border-radius:6px;font-size:.72rem;font-weight:700}
.bu{background:rgba(34,197,94,.15);color:var(--up)}.bd{background:rgba(239,68,68,.15);color:var(--down)}.bw{background:#1c1c1f;color:var(--muted)}
.timer{font-size:2rem;font-weight:700;font-variant-numeric:tabular-nums;margin:6px 0 12px}
.btns{display:grid;grid-template-columns:1fr 1fr;gap:10px;margin-bottom:10px}
.bup,.bdn{padding:13px;border-radius:12px;border:none;font-weight:700;font-size:.9rem;text-align:center;opacity:.45;transition:.2s}
.bup{background:rgba(34,197,94,.18);color:var(--up)}.bdn{background:rgba(239,68,68,.18);color:var(--down)}
.bup.on,.bdn.on{opacity:1;box-shadow:0 0 0 2px currentColor}
.conf{height:6px;background:#1c1c1f;border-radius:4px;overflow:hidden;margin-top:6px}
.conf i{display:block;height:100%;background:var(--accent);width:0;transition:width .4s}
.ct{font-size:.85rem;color:var(--muted);margin-top:4px}
.lr{display:flex;justify-content:space-between;padding:5px 0;font-size:.85rem;border-bottom:1px solid var(--border)}
.hrow{display:grid;grid-template-columns:60px 40px 30px 40px 1fr;gap:4px;padding:7px 0;border-bottom:1px solid var(--border);font-size:.78rem;align-items:center}
.stats{display:flex;gap:12px;font-size:.78rem;color:var(--muted);margin-bottom:8px;flex-wrap:wrap}
.stats b{color:var(--text)}
.ctabs{display:flex;gap:6px;margin-bottom:10px;flex-wrap:wrap}
.ctabs button{flex:1 1 44px;background:#1c1c1f;color:var(--muted);border:1px solid var(--border);border-radius:8px;padding:7px 0;font-size:.78rem;font-weight:600}
.ctabs button.on{color:var(--text);border-color:var(--accent)}
.cnums{display:flex;gap:18px;margin-bottom:8px}
.cnums small{display:block;font-size:.68rem;color:var(--muted)}
.cnums b{font-size:1.05rem;font-variant-numeric:tabular-nums}
.bnav{position:fixed;left:0;right:0;bottom:0;display:flex;background:#101012;border-top:1px solid var(--border);padding-bottom:env(safe-area-inset-bottom);z-index:40}
.bnav button{flex:1;background:none;border:0;color:var(--muted);padding:9px 0 8px;font-size:1.25rem;display:flex;flex-direction:column;align-items:center;gap:2px}
.bnav button span{font-size:.68rem;font-weight:600;letter-spacing:.04em}
.bnav button.on{color:var(--text)}
.sheet{position:fixed;left:0;right:0;top:0;bottom:calc(58px + env(safe-area-inset-bottom));background:var(--bg);display:none;z-index:30;flex-direction:column;padding:14px 16px 0}
.sheet.open{display:flex}
header{padding-right:52px}
.vfab{position:fixed;top:calc(10px + env(safe-area-inset-top));right:14px;z-index:55;width:40px;height:40px;border-radius:50%;background:#1c1c1f;border:1px solid var(--border);color:var(--muted);font-size:1.15rem;display:flex;align-items:center;justify-content:center;padding:0}
.vfab .vn{position:absolute;top:-5px;right:-5px;min-width:17px;height:17px;border-radius:9px;background:var(--down);color:#fff;font-size:.65rem;font-weight:700;display:none;align-items:center;justify-content:center;padding:0 4px}
.vfab.l1{color:#eab308;border-color:#eab308}.vfab.l2{color:#f97316;border-color:#f97316}.vfab.l3{color:var(--down);border-color:var(--down)}
.vfab.act{animation:vpulse 1.3s infinite}
@keyframes vpulse{0%,100%{box-shadow:0 0 0 0 rgba(249,115,22,.55)}50%{box-shadow:0 0 0 8px rgba(249,115,22,0)}}
.vpop{position:fixed;left:0;right:0;top:0;bottom:0;background:rgba(0,0,0,.6);z-index:60;display:none;align-items:flex-end}
.vpop.open{display:flex}
.vbox{width:100%;max-height:82vh;overflow-y:auto;background:var(--bg);border-top:1px solid var(--border);border-radius:16px 16px 0 0;padding:16px 16px calc(16px + env(safe-area-inset-bottom))}
.vclose{width:100%;margin-top:14px;padding:11px;border-radius:10px;border:1px solid var(--border);background:#1c1c1f;color:var(--text);font-size:.9rem}
.sheet h3{margin:0 0 10px;font-size:1rem}
.sheet .scroll{flex:1;overflow-y:auto;-webkit-overflow-scrolling:touch;padding-bottom:12px}
.wrow{padding:9px 0;border-bottom:1px solid var(--border);font-size:.82rem}
.wrow a{color:var(--text);text-decoration:none;font-family:ui-monospace,Menlo,monospace}
.wrow .sub{color:var(--muted);font-size:.74rem;margin-top:2px}
.sec{font-size:.7rem;letter-spacing:.12em;color:var(--muted);margin:14px 0 4px;text-transform:uppercase}
.pbtn{background:#1c1c1f;color:var(--muted);border:1px solid var(--border);border-radius:999px;padding:7px 16px;font-size:.8rem;font-weight:700}
.pbtn.on{color:#0b0b0c;background:var(--up);border-color:var(--up)}
.inp{background:#1c1c1f;border:1px solid var(--border);color:var(--text);border-radius:10px;padding:10px;font-size:1rem;width:100%;box-sizing:border-box}
.prow{display:flex;gap:8px;align-items:center;margin:10px 0}
.prow label{font-size:.78rem;color:var(--muted);min-width:78px}
.pgrid{display:grid;grid-template-columns:1fr 1fr;gap:12px}
.pgrid small{display:block;font-size:.68rem;color:var(--muted)}
.pgrid b{font-size:1.05rem;font-variant-numeric:tabular-nums}
.pgo{background:var(--accent);color:#0b0b0c;border:0;border-radius:10px;padding:10px 16px;font-weight:700;font-size:.85rem;white-space:nowrap}
.pgh{background:#1c1c1f;color:var(--text);border:1px solid var(--border);border-radius:10px;padding:10px 14px;font-size:.8rem;font-weight:600;white-space:nowrap}
</style>
</head>
<body>
<header>
  <h1>⚡ 5m Signals</h1>
  <div id="badge" class="badge">…</div>
</header>
<!--P5-->
<div style="height:90px"></div>
<button id="vfab" class="vfab" aria-label="Волатильність">⚡<span id="vfn" class="vn"></span></button>
<div id="vpop" class="vpop"><div class="vbox">
  <div class="pt"><span>⚡ Волатильність</span><span id="volt"></span></div>
  <div id="vol"></div>
  <div class="sec" style="margin:12px 0 2px">Останні періоди</div>
  <div id="volh" style="font-size:.78rem"></div>
  <div id="volnote" style="font-size:.68rem;color:var(--muted);line-height:1.45;margin-top:8px"></div>
  <button id="vclose" class="vclose">Закрити</button>
</div></div>
<div class="sheet" id="v15">
  <h3>Прогнози на 15 хв</h3>
  <div class="scroll"><!--P15-->
<div style="height:30px"></div></div>
</div>
<div class="sheet" id="vpap">
  <h3>Віртуальні гаманці та live</h3>
  <div class="scroll">
    <div class="ctabs" id="pwtabs"></div>
    <div class="panel" id="lpan" style="border:1px solid #7f1d1d"></div>
    <div class="panel">
      <div class="prow"><label>Назва</label><input class="inp" id="pname" maxlength="24" type="text"></div>
      <div class="prow" style="justify-content:space-between"><span>Торгувати віртуально</span><button class="pbtn" id="pen">ВИМК</button></div>
      <div style="font-size:.72rem;color:var(--muted);margin-bottom:6px">Монети, якими торгувати:</div>
      <div class="ctabs" id="pcoins"><button data-c="BTC">BTC</button><button data-c="ETH">ETH</button><button data-c="SOL">SOL</button><button data-c="XRP">XRP</button><button data-c="DOGE">DOGE</button><button data-c="BNB">BNB</button><button data-c="HYPE">HYPE</button></div>
      <div class="prow"><label>Ставка</label><select class="inp" id="pmode" style="flex:1.2"><option value="usd">$ фіксована (завжди та сама)</option><option value="pct">% від рахунку</option><option value="kelly">Kelly (% від повного)</option></select><input class="inp" id="pval" type="number" inputmode="decimal" style="flex:1"></div>
      <div style="font-size:.72rem;color:var(--muted);margin:10px 0 2px">Фільтри входу (0 = вимкнено):</div>
      <div class="prow"><label>Мін. edge %</label><input class="inp" id="pedge" type="number" inputmode="decimal"></div>
      <div class="prow"><label>Ціна ¢ від</label><input class="inp" id="pminp" type="number" inputmode="numeric" style="flex:1"><label style="min-width:30px;text-align:center">до</label><input class="inp" id="pmaxp" type="number" inputmode="numeric" style="flex:1"></div>
      <div style="font-size:.72rem;color:var(--muted);margin:10px 0 4px">Розумний вхід: пропускати угоду, якщо…</div>
      <div class="ctabs" id="pflags" style="flex-wrap:wrap"><button data-f="use_calib" style="flex:1 1 46%">статистика проти</button><button data-f="use_ref" style="flex:1 1 46%">біржі проти</button><button data-f="use_flow" style="flex:1 1 46%">потік проти</button><button data-f="vol_guard" style="flex:1 1 46%">висока волатильність</button></div>
      <div style="font-size:.68rem;color:var(--muted);line-height:1.45;margin-top:4px"><b>Статистика</b>: за твоїми записами в цій секунді й при такому відриві купівля стабільно у мінусі (від 60 випадків). <b>Біржі</b>: ціна на Coinbase іде проти сигналу. <b>Потік</b>: за останні 90 с більшість купівель на Polymarket за іншу сторону. Усе вимкнено за замовчуванням. Перевіряй на окремому гаманці.</div>
      <div class="prow"><button class="pgo" id="psave">Зберегти</button><span id="pmsg" style="font-size:.78rem;color:var(--up)"></span></div>
      <div class="prow" style="margin-top:14px"><label>Депозит $</label><input class="inp" id="pdep" type="number" inputmode="decimal" style="flex:1"><button class="pgh" id="preset">Скинути рахунок</button></div>
      <div style="font-size:.7rem;color:var(--muted)">Зміни депозит і натисни «Зберегти» (або «Скинути рахунок»): баланс стане рівним депозиту, історія віртуальних угод буде стерта.</div>
    </div>
    <div class="panel"><div id="pacc"></div><div id="pspark" style="margin-top:10px"></div></div>
    <div class="panel"><div class="pt"><span>Віртуальні угоди</span></div><div id="plist"></div></div>
  </div>
</div>
<div class="sheet" id="vfut">
  <h3>Ф'ючерси · Paper Trading</h3>
  <div class="scroll">
    <div class="panel">
      <div class="pt"><span>Баланс і результат</span><span id="futstatus">авто увімкнено</span></div>
      <div class="top">
        <div class="ac"><div class="an">Баланс</div><div class="ap" id="futbal">—</div></div>
        <div class="ac"><div class="an">Equity</div><div class="ap" id="futeq">—</div></div>
        <div class="ac"><div class="an">PnL закритий</div><div class="ap" id="futpnl">—</div></div>
        <div class="ac"><div class="an">Відкриті</div><div class="ap" id="futopen">—</div></div>
      </div>
      <div class="prow"><label>Автоматичний Paper Trading</label><button class="pbtn" id="futen">УВІМК</button></div>
      <div class="prow"><label>Час угоди — можна вибрати кілька періодів:</label></div>
      <div class="ctabs" id="futperiods" style="margin-bottom:8px">
        <button data-p="5m">5 хв</button><button data-p="15m">15 хв</button>
      </div>
      <div class="prow"><label>Маржа на угоду ($)</label><input class="inp" id="futmargin" type="number" min="1" step="1"></div>
      <div class="prow"><label>Плече</label><input class="inp" id="futlev" type="number" min="1" max="125" step="1"></div>
      <div class="prow"><label>Початковий баланс ($)</label><input class="inp" id="futdeposit" type="number" min="1" step="10"></div>
      <div class="ctabs" id="futcoins">
        <button data-c="BTC">BTC</button><button data-c="ETH">ETH</button><button data-c="SOL">SOL</button><button data-c="XRP">XRP</button><button data-c="DOGE">DOGE</button><button data-c="BNB">BNB</button><button data-c="HYPE">HYPE</button>
      </div>
      <button class="pbtn" id="futsave" style="width:100%;margin-top:8px">Зберегти налаштування</button>
      <button class="pbtn" id="futclose" style="width:100%;margin-top:6px;background:#7f1d1d;border-color:#991b1b">Закрити всі відкриті угоди</button>
      <div style="font-size:.68rem;color:var(--muted);line-height:1.5;margin-top:8px">Паперова симуляція, не реальні ордери. Для 5/15 хв сигнал DOWN надходить із відповідної Polymarket-моделі. Ціна входу, поточна ціна та PnL використовують той самий live feed, що й 5/15 хв (Chainlink). Угода закривається наприкінці вибраного вікна. Ліквідація приблизна; комісії та funding не враховані.</div>
    </div>
    <div class="panel"><div class="pt"><span>Відкриті та завершені угоди</span></div><div id="futtrades"></div></div>
  </div>
</div>
<div class="sheet" id="vhd">
  <h3>Прогнози · 1 година / 1 день</h3>
  <div class="scroll">
    <div class="ctabs" id="hdtabs" style="margin-bottom:10px">
      <button data-t="1h" class="on">1 година</button><button data-t="1d">1 день</button>
    </div>
    <div style="font-size:.72rem;color:var(--muted);margin-bottom:10px" id="hdmeta">Оновлення…</div>
    <div id="hdlist"></div>
    <div style="font-size:.68rem;color:var(--muted);line-height:1.5;margin-top:12px">Прогноз розраховується за закритими свічками Binance Spot: EMA, RSI та імпульс ціни. Це окрема модель для 1H/1D, не Polymarket-модель 5/15 хв. Поточна ціна — Chainlink (той самий live feed, що й 5/15), якщо свіжий. UP/DOWN — оцінка напрямку наступного періоду, WAIT означає недостатньо чіткий сигнал. Не є гарантією руху ціни.</div>
  </div>
</div>
<div class="sheet" id="vchart">
  <div class="ctabs" id="ktabs"><button data-s="BTC">BTC</button><button data-s="ETH">ETH</button><button data-s="SOL">SOL</button><button data-s="XRP">XRP</button><button data-s="DOGE">DOGE</button><button data-s="BNB">BNB</button><button data-s="HYPE">HYPE</button></div>
  <div id="tvbox" style="flex:1;min-height:0;margin-bottom:8px;border-radius:12px;overflow:hidden;background:#0b0b0c"></div>
  <div style="font-size:.68rem;color:var(--muted);margin-bottom:8px">TradingView · Bitstamp, 5 хв. Це не Chainlink: ціна може відрізнятись на кілька bps від тієї, за якою рахується Polymarket.</div>
</div>
<nav class="bnav"><button id="nv1" class="on">📈<span>Сигнали</span></button><button id="nv6">⏱️<span>15 хв</span></button><button id="nv4">💰<span>Віртуал</span></button><button id="nv7">📉<span>Трейдинг</span></button><button id="nv8">🕐<span>1Г / 1Д</span></button><button id="nv5">📊<span>Графік</span></button></nav>
<script>
const S=["BTC","ETH","SOL","XRP","DOGE","BNB","HYPE"];
const dp=n=>({XRP:4,DOGE:6,BNB:4,HYPE:4})[n]||2;      // the same decimals the market page shows
const fp=(n,x)=>x==null?"—":Number(x).toLocaleString("en-US",{minimumFractionDigits:dp(n),maximumFractionDigits:dp(n)});
const fcent=v=>v==null?"—":(v<10?Number(v).toFixed(1):String(Math.round(v)));
function f(n,d=2){return n==null?"—":Number(n).toFixed(d)}
// two views share the same code: "" = 5m (main page), "15" = 15m sheet. Element ids carry the suffix.
const VS={"":{cs:"BTC",cm:"c",d:null,thr:"6",tf:"5m"},"15":{cs:"BTC",cm:"c",d:null,thr:"6",tf:"15m"}};
const E=(id,sx)=>document.getElementById(id+sx);
const escH=x=>String(x).replace(/[&<>]/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;"}[c]));
const hms=ts=>new Date(ts*1000).toLocaleTimeString([],{hour:"2-digit",minute:"2-digit",second:"2-digit"});
const fdur=s=>{s=Math.max(0,Math.round(s));const m=Math.floor(s/60);return m?m+"хв "+(s%60)+"с":s+"с"};
const VCOL=["var(--up)","#eab308","#f97316","var(--down)"];
function drawChart(d,sx){
  const V=VS[sx];V.d=d;
  const n=V.cs,mode=V.cm;
  document.querySelectorAll("#ctabs"+sx+" button").forEach(b=>{b.className=b.dataset.s===n?"on":""});
  document.querySelectorAll("#cmode"+sx+" button").forEach(b=>{b.className=b.dataset.m===mode?"on":""});
  const box=E("chart",sx);
  const m=d.markets[n];
  if(!m||!m.series||m.series.length<2){box.innerHTML="<div style='color:var(--muted);font-size:.85rem'>Збираю дані…</div>";return}
  const WS=d.window||300,NC=Math.round(WS/60);
  const dec=dp(n),ser=m.series,open=m.open,last=ser[ser.length-1][1];
  E("cpb",sx).textContent="$"+f(open,dec);
  const pn=E("cpn",sx);pn.textContent="$"+f(last,dec);pn.style.color=last>=open?"var(--up)":"var(--down)";
  const tw=E("ctw",sx);if(m.twap60!=null){tw.textContent="$"+f(m.twap60,dec);tw.style.color=m.twap60>=open?"var(--up)":"var(--down)"}else{tw.textContent="—"}
  E("cwin",sx).textContent=(d.time_left||0)+"s left";
  // 1-minute candles
  const cd=[];
  for(const p of ser){
    const k=Math.min(NC-1,Math.floor(p[0]/60));
    if(!cd[k])cd[k]={o:p[1],h:p[1],l:p[1],c:p[1]};
    else{const c=cd[k];c.h=Math.max(c.h,p[1]);c.l=Math.min(c.l,p[1]);c.c=p[1]}
  }
  const vals=mode==="c"?cd.filter(Boolean).flatMap(c=>[c.h,c.l]):ser.map(p=>p[1]);
  let lo=Math.min(open,...vals),hi=Math.max(open,...vals);
  let pad=(hi-lo)*0.2;if(!pad)pad=hi*0.0005;lo-=pad;hi+=pad;
  const W=340,H=200,L=4,R=60,T=10,B=20,PW=W-L-R;
  const X=t=>L+Math.min(t,WS)/WS*PW,Y=p=>T+(hi-p)/(hi-lo)*(H-T-B);
  let g="";
  for(let i=0;i<4;i++){
    const p=hi-(hi-lo)*i/3,y=Y(p);
    g+="<line x1='"+L+"' x2='"+(W-R)+"' y1='"+y+"' y2='"+y+"' stroke='#232326' stroke-width='1'/><text x='"+(W-R+4)+"' y='"+(y+3)+"' fill='#8a8a93' font-size='9'>"+f(p,dec)+"</text>";
  }
  for(let i=1;i<NC;i++){const xx=L+PW*i/NC;g+="<line x1='"+xx+"' x2='"+xx+"' y1='"+T+"' y2='"+(H-B)+"' stroke='#1a1a1d' stroke-width='1'/>"}
  const yo=Y(open),xc=X(d.confirm_at||0);
  g+="<line x1='"+L+"' x2='"+(W-R)+"' y1='"+yo+"' y2='"+yo+"' stroke='#8a8a93' stroke-width='1' stroke-dasharray='4 3'/>";
  g+="<text x='"+(W-R+4)+"' y='"+(yo-4)+"' fill='#e8e8ea' font-size='9'>open</text>";
  g+="<line x1='"+xc+"' x2='"+xc+"' y1='"+T+"' y2='"+(H-B)+"' stroke='#8b8bff' stroke-width='1' stroke-dasharray='2 3'/>";
  g+="<text x='"+(xc+3)+"' y='"+(H-B-4)+"' fill='#8b8bff' font-size='9'>conf</text>";
  if(mode==="c"){
    const cw=PW/NC*0.6;
    cd.forEach((c,i)=>{
      if(!c)return;
      const col=c.c>=c.o?"#22c55e":"#ef4444",xx=L+PW*(i+0.5)/NC;
      const yt=Math.min(Y(c.o),Y(c.c)),hh=Math.max(1.5,Math.abs(Y(c.o)-Y(c.c)));
      g+="<line x1='"+xx+"' x2='"+xx+"' y1='"+Y(c.h)+"' y2='"+Y(c.l)+"' stroke='"+col+"' stroke-width='1.5'/>";
      g+="<rect x='"+(xx-cw/2)+"' y='"+yt+"' width='"+cw+"' height='"+hh+"' fill='"+col+"' rx='1'/>";
    });
  }else{
    const col=last>=open?"#22c55e":"#ef4444";
    let path="";
    ser.forEach((p,i)=>{path+=(i?"L":"M")+X(p[0]).toFixed(1)+" "+Y(p[1]).toFixed(1)+" "});
    g+="<path d='"+path+"' fill='none' stroke='"+col+"' stroke-width='2' stroke-linejoin='round'/>";
    g+="<circle cx='"+X(ser[ser.length-1][0])+"' cy='"+Y(last)+"' r='3.5' fill='"+col+"'/>";
  }
  const step=NC>5?3:1;
  for(let i=0;i<=NC;i+=step){const xx=L+PW*i/NC;g+="<text x='"+(xx-(i?8:0))+"' y='"+(H-4)+"' fill='#8a8a93' font-size='9'>"+i+":00</text>"}
  box.innerHTML="<svg viewBox='0 0 "+W+" "+H+"' width='100%' style='display:block'>"+g+"</svg>";
}
function drawVol(d){
  const v=d.vol;if(!v)return;
  const now=Math.floor(new Date(d.server_time).getTime()/1000);
  let h="",nAct=0,maxL=0,warm=0;
  for(const n of S){
    const c=v.coins[n];if(!c)continue;
    let st,sub="";
    if(c.warm){
      warm++;
      st="<span class='bs bw'>збираю дані</span>";
      sub="потрібно ~10 хв історії тіків, щоб знати, що для цієї монети «норма»";
    }else{
      const col=VCOL[c.level];
      st="<span class='bs' style='background:rgba(255,255,255,.06);color:"+col+"'>"+(c.level?"⚡ ":"")+escH(c.label)+" ×"+f(c.ratio,1)+"</span>";
      sub="зараз "+f(c.now_bps,1)+" bps за "+v.short_sec+" с · норма "+f(c.typ_bps,1)+" · розмах "+f(c.range_bps,1);
      if(c.active&&c.since){
        nAct++;maxL=Math.max(maxL,c.level,1);
        sub="<b style='color:"+VCOL[Math.max(1,c.level)]+"'>Триває з "+hms(c.since)+" ("+fdur(now-c.since)+"), пік ×"+f(c.peak_ratio,1)+" ("+escH(c.peak_label)+")</b><br>"+sub;
      }
    }
    h+="<div class='wrow'><div style='display:flex;justify-content:space-between;align-items:center'><b>"+n+"</b>"+st+"</div><div class='sub'>"+sub+"</div></div>";
  }
  document.getElementById("vol").innerHTML=h;
  document.getElementById("volt").textContent=nAct?("⚡ зараз: "+nAct):(warm===S.length?"збираю дані":"спокійно");
  let eh="";
  for(const e of (v.events||[]).slice(0,10)){
    const col=VCOL[Math.max(1,e.peak_level)];
    eh+="<div class='wrow' style='padding:6px 0'><b>"+escH(e.symbol)+"</b> · "+hms(e.start)+" → "+(e.active?"<b style='color:"+col+"'>триває</b>":hms(e.end))+" ("+fdur(e.dur)+") · <span style='color:"+col+"'>пік ×"+f(e.peak_ratio,1)+"</span><div class='sub'>розмах "+f(e.range_bps,1)+" bps · рух від старту "+(e.move_bps>=0?"+":"")+f(e.move_bps,1)+" bps</div></div>";
  }
  document.getElementById("volh").innerHTML=eh||"<div style='color:var(--muted)'>Поки не було</div>";
  document.getElementById("volnote").innerHTML="<b>×N</b> = наскільки різкіше ціна рухається за останні "+v.short_sec+" с порівняно зі звичайним рівнем цієї монети (медіана за останню годину; ×1 = норма). Період починається, коли ≥×"+v.on+" тримається кілька секунд, і закінчується, коли &lt;×"+v.off+" тримається ~30 с. Рівні: помірна ≥×"+v.on+", висока ≥×"+v.high+", екстремальна ≥×"+v.extreme+". Під час такої волатильності ціна ринку може швидко йти до крайніх значень і розвертатись. Це лише індикація: на сигнали та угоди вона не впливає.";
  // the single icon: colour = strongest level among the coins, badge = how many coins are volatile right now
  const fab=document.getElementById("vfab"),vn=document.getElementById("vfn");
  fab.className="vfab"+(nAct?" l"+maxL+" act":"");
  vn.style.display=nAct?"flex":"none";vn.textContent=nAct;
}
function render(d,sx){
  drawChart(d,sx);
  if(sx===""){
    drawVol(d);
    const badge=document.getElementById("badge");
    if(d.error){badge.textContent=d.error;badge.className="badge"}
    else{badge.textContent="live · "+(d.seconds_passed||0)+"s";badge.className="badge ok"}
  }
  const vb=E("vonly",sx),va=E("vask",sx),ve=E("vedge",sx);
  if(vb&&d.sig_cfg){
    vb.textContent="💎 «Ринок помиляється» разом з основними: "+(d.sig_cfg.value_on!==false?"УВІМК":"ВИМК");
    vb.className="pbtn"+(d.sig_cfg.value_on!==false?" on":"");
    if(va&&document.activeElement!==va)va.value=d.sig_cfg.v_max_ask;
    if(ve&&document.activeElement!==ve)ve.value=d.sig_cfg.v_min_edge;
  }
  const smx=E("smax",sx),smn=E("smin",sx);
  if(smx&&d.sig_cfg&&document.activeElement!==smx)smx.value=d.sig_cfg.max_mkt;
  if(smn&&d.sig_cfg&&document.activeElement!==smn)smn.value=d.sig_cfg.min_mkt;
  E("tmr",sx).textContent=(d.time_left||0)+"s left · conf@"+d.confirm_at+"s"+(sx&&d.error?" · "+d.error:"");
  let top="";
  for(const n of S){
    const m=d.markets[n];
    if(!m)continue;
    if(m.status==="waiting"){top+=`<div class="ac"><div class="an">${n}</div><div class="ap">—</div></div>`;continue}
    const c=m.lead_bps>=0?"pos":"neg";
    top+=`<div class="ac"><div class="an">${n} · ${m.source||""}</div><div class="ap">$<span data-pc="${n}">${fp(n,m.current)}</span></div><div class="ach ${c}">${m.lead_bps>=0?"+":""}${m.lead_bps} bps</div></div>`;
  }
  E("top",sx).innerHTML=top;
  let body="",anyFlip=false;
  const now=Math.floor(new Date(d.server_time).getTime()/1000);
  for(const n of S){
    const m=d.markets[n];
    if(!m)continue;
    if(m.status==="waiting"){body+=`<div class="mrow"><div>${n}</div><div>—</div><div>—</div><div class="bs bw">…</div></div>`;continue}
    let sh=`<span class="bs bw">очікування</span>`;
    if(m.value){
      sh=`<span class="bs ${m.value.side==="UP"?"bu":"bd"}">💎 ${m.value.side==="UP"?"ВГОРУ":"ВНИЗ"} ${Math.round(m.value.mkt_price*100)}¢</span>`;
    }else if(m.stale){
      sh=`<span class="bs bw" title="Chainlink не оновлюється, чекаю на перепідключення">нема даних</span>`;
    }else if(m.signal_sent&&m.signal){
      const s=m.signal.side;
      const sc=m.signal.score?` ${m.signal.score}/3`:"";
      const cf=m.signal.mode==="early"?"ранній":(m.signal.mode==="stat"?"⏱ ":"")+(m.signal.confidence*100).toFixed(0)+"%";
      sh=`<span class="bs ${s==="UP"?"bu":"bd"}">${s==="UP"?"ВГОРУ":"ВНИЗ"} ${cf}${sc}${m.signal.model_p!=null?` · P${Math.round(m.signal.model_p*100)}`:""}</span>`;
    }else if(m.blocked){
      sh=`<span class="bs bw" title="Сигнал готовий, але ціна ${m.blocked.price}¢ поза діапазоном ${m.blocked.lo}–${m.blocked.hi}¢">${m.blocked.kind==="nt"?("NO TRADE: "+m.blocked.why+" · чекаю"):m.blocked.kind==="sm"?("ФІЛЬТР: "+m.blocked.why+" · чекаю"):m.blocked.kind==="acc"?((m.blocked.mode==="ev"?"немає доказу прибутку ":"історично ")+m.blocked.wr+(m.blocked.unit||"%")+" < "+m.blocked.need+(m.blocked.unit||"%")+" · чекаю"):m.blocked.kind==="none"?"ціна ринку невідома · чекаю":(m.blocked.price+"¢ "+(m.blocked.kind==="low"?"< "+m.blocked.lo:"> "+m.blocked.hi)+"¢ · пропуск")}</span>`;
    }else if(d.seconds_passed>=d.confirm_at&&m.live_side){
      sh=`<span class="bs bw">${m.live_side} ~${(m.live_confidence*100).toFixed(0)}%${m.model_p_up!=null?` · P${Math.round((m.live_side==="UP"?m.model_p_up:1-m.model_p_up)*100)}`:""}</span>`;
    }else if(d.seconds_passed>=d.confirm_at&&m.live_reason){
      const rs=m.live_reason,rt=rs==="too_small_lead"?"малий відрив":rs.startsWith("jury_")?"журі "+rs.slice(5):rs;
      sh=`<span class="bs bw" title="чому немає сигналу">${rt}</span>`;
    }else if(m.early&&m.early.side){
      sh=`<span class="bs bw" title="ранній прогноз, низька впевненість">ранній ${m.early.side==="UP"?"↑":"↓"}</span>`;
    }
    body+=`<div class="mrow"><div style="font-weight:600">${n}</div><div>${fp(n,m.open)}</div><div data-nw="${n}">${fp(n,m.current)}</div><div>${sh}</div></div>`;
    if(m.ref&&!m.ref.ok&&!m.stale){
      body+=`<div style="font-size:.74rem;line-height:1.4;margin:-2px 0 8px;padding:0 4px;color:#f97316">⚠ ${n}: ${escH(m.ref.reason)} (Coinbase). Ціна на біржі іде проти прогнозу.</div>`;
    }
    if(m.quote&&!m.stale){
      body+=`<div style="font-size:.74rem;padding:0 4px;margin:-2px 0 6px;color:var(--muted)">Polymarket ${n}: <b style="color:var(--up)">▲ <span data-qu="${n}">${fcent(m.quote.u)}</span>¢</b> <b style="color:var(--down)">▼ <span data-qd="${n}">${fcent(m.quote.d)}</span>¢</b> · купити ▲ <span data-qua="${n}">${fcent(m.quote.ua)}</span>¢ ▼ <span data-qda="${n}">${fcent(m.quote.da)}</span>¢</div>`;
    }
    if(m.value){
      body+=`<div style="font-size:.78rem;line-height:1.4;margin:-2px 0 8px;padding:0 4px;color:var(--up)">💎 <b>${n}: ринок помиляється.</b> ${m.value.side==="UP"?"ВГОРУ":"ВНИЗ"} за ${Math.round(m.value.mkt_price*100)}¢, модель ${Math.round(m.value.model_p*100)}%, edge +${m.value.edge}% (сигнал на ${m.value.fired_at} с).</div>`;
    }
    const fc=m.forecast;
    if(fc&&!m.stale){
      const up=Math.round(fc.p_up*100),dn=100-up,pt=fc.parts||{};
      const bits=[];
      if(pt.model!=null)bits.push("модель "+Math.round(pt.model*100)+"%");
      if(pt.market!=null)bits.push("ринок "+Math.round(pt.market*100)+"%");
      if(pt.ref!=null)bits.push("біржа "+(pt.ref>=0?"+":"")+pt.ref+" bps");
      if(pt.flow!=null)bits.push("потік "+pt.flow+"% ▲");
      if(pt.vol!=null)bits.push("волат. ×"+pt.vol);
      if(pt.sigma_bps!=null)bits.push("до кінця ±"+pt.sigma_bps+" bps");
      body+=`<div style="margin:-2px 0 8px;padding:0 4px"><div style="display:flex;justify-content:space-between;font-size:.78rem"><span><b>${n}</b> прогноз: <b style="color:var(--up)">▲ ${up}%</b> / <b style="color:var(--down)">▼ ${dn}%</b></span><span style="color:var(--muted);font-size:.68rem">${fc.mode==="learned"?"навчений":"попередній"}</span></div><div style="display:flex;height:5px;border-radius:3px;overflow:hidden;margin:3px 0"><div style="width:${up}%;background:var(--up)"></div><div style="width:${dn}%;background:var(--down)"></div></div>${fc.exp!=null?`<div style="font-size:.78rem;margin:2px 0;color:${fc.exp>=0?"var(--up)":"var(--down)"}"><b>${fc.exp>=0?"підніметься":"опуститься"} на ~${f(Math.abs(fc.exp),dp(n))}</b> <span style="font-weight:400">(${fc.exp_bps>=0?"+":""}${fc.exp_bps} bps від open)</span></div>`:""}<div style="font-size:.68rem;color:var(--muted);line-height:1.4">${bits.join(" · ")}</div></div>`;
    }
    const fl=m.flip;
    if(fl&&!m.stale){
      const dir=fl.leader==="UP"?"ВНИЗ":"ВГОРУ",dec=dp(n);
      let t="";
      if(fl.signal_side&&fl.signal_side!==fl.leader)t+=`<b class="neg">Ціна вже по інший бік від open — прогноз зараз програє.</b> `;
      if(fl.samples){
        const none=fl.hits===0;
        t+=`Щоб вікно закрилось ${dir}, ціні треба пройти ${fl.cushion_bps} bps ($${f(fl.cushion_usd,dec)}) за ${fl.horizon} с. За останні ${fl.span_min} хв такий хід за такий час був у <b class="${none?"pos":"neg"}">${fl.hits} з ${fl.samples}</b> інтервалів${none?" — не траплялось":""}.`;
      }else{
        t+=`Щоб вікно закрилось ${dir}, ціні треба пройти ${fl.cushion_bps} bps ($${f(fl.cushion_usd,dec)}) за ${fl.horizon} с. Історії тіків ще замало для підрахунку (бот працює ~${fl.span_min} хв).`;
      }
      body+=`<div style="font-size:.74rem;color:var(--muted);line-height:1.4;margin:-2px 0 8px;padding:0 4px">${n}: ${t}</div>`;
      anyFlip=true;
    }
  }
  if(anyFlip)body+=`<div style="font-size:.68rem;color:var(--muted);margin-top:4px">Це підрахунок фактичних тіків Chainlink, які записав бот, а не прогноз: розворот можливий, поки вікно не закрилось.</div>`;
  const vs=d.value_stats||{wins:0,losses:0,roi:null},vst=vs.wins+vs.losses;
  body+=`<div style="font-size:.74rem;color:var(--muted);margin-top:10px;line-height:1.4">💎 «Ринок помиляється»: <b>${vs.wins}</b> виграло / <b>${vs.losses}</b> програло${vst?` · ROI <b style="color:${vs.roi>=0?"var(--up)":"var(--down)"}">${vs.roi>=0?"+":""}${vs.roi}%</b>`:" · поки не було"}</div>`;
  const ss=d.stat_stats||{wins:0,losses:0},stt=ss.wins+ss.losses;
  body+=`<div style="font-size:.74rem;color:var(--muted);margin-top:10px;line-height:1.4">⏱ Сигнали раніше за звичайні (лише коли твоя статистика доводить прибутковість цієї секунди й відриву): <b>${ss.wins}</b> / <b>${ss.losses}</b>${stt?` · ${(ss.wins/stt*100).toFixed(0)}%`:" · поки не було"}</div>`;
  const es=d.early_stats||{wins:0,losses:0},et=es.wins+es.losses;
  body+=`<div style="font-size:.74rem;color:var(--muted);margin-top:10px;line-height:1.4">Ранній прогноз (одразу на старті вікна, низька впевненість, окрема статистика): <b>${es.wins}</b> / <b>${es.losses}</b>${et?` · ${(es.wins/et*100).toFixed(0)}%`:""}</div>`;
  E("mkt",sx).innerHTML=body;
  const st=d.stats||{};
  if(st.win_rate!=null){
    E("stats",sx).innerHTML=`<span>Сигналів: <b>${st.signals||0}</b></span><span>Вирішено: <b>${st.resolved||0}</b></span><span>Win: <b class="pos">${st.wins||0}</b></span><span>Loss: <b class="neg">${st.losses||0}</b></span><span>WR: <b>${st.win_rate}%</b></span>`;
  }
  const tm=d.timing||[];
  const tel=E("timing",sx);
  if(tel)tel.innerHTML=tm.length?("<b>Коли видано сигнал</b> (останні сигнали): "+tm.map(x=>x.label+": "+(x.n?`<b>${x.wins}/${x.n}</b>`:"—")+(x.avg_mkt!=null?` · ринок ~${Math.round(x.avg_mkt*100)}¢`:"")).join(" · ")):"";
  const h=d.history||[];
  if(h.length){
    let x="";
    for(const e of h){
      const t=e.time?new Date(e.time).toLocaleTimeString():"—";
      const res=e.result==="win"?"✓":e.result==="loss"?"✗":"";
      const rc=e.result==="win"?"pos":e.result==="loss"?"neg":"";
      const sc=e.score?` ${e.score}/3`:"";
      const mv=e.move==null?null:e.move;
      x+=`<div class="hrow"><div>${t}</div><div>${e.symbol||"—"}</div><div style="color:${e.side==="UP"?"var(--up)":"var(--down)"}">${e.side==="UP"?"↑":"↓"}</div><div>${e.mode==="early"?"ранній":(e.mode==="stat"?"⏱ ":(e.mode==="value"?"💎 ":""))+(e.confidence*100).toFixed(0)+"%"+sc}${e.mkt_price!=null?` <span style="color:var(--muted)">${Math.round(e.mkt_price*100)}¢</span>`:""}</div><div class="${mv==null?"":mv>=0?"pos":"neg"}">${mv==null?"…":(mv>=0?"+":"-")+Math.abs(mv).toFixed(dp(e.symbol))} <span class="${rc}">${res}</span>${e.exp_move!=null?`<div style="color:var(--muted);font-size:.64rem">очік. ${e.exp_move>=0?"+":"-"}${Math.abs(e.exp_move).toFixed(dp(e.symbol))}</div>`:""}</div></div>`;
    }
    E("hist",sx).innerHTML=x;
  }
}
async function loadFc(sx){
  try{
    const d=await(await fetch("/api/forecast_stats?tf="+VS[sx].tf)).json();
    E("fcn",sx).textContent=d.n+" записів · "+(d.mode==="learned"?"модель навчена":"початкова модель");
    let h="<div style='display:grid;grid-template-columns:1fr .9fr 1fr 1fr;gap:4px;color:var(--muted);font-size:.68rem;margin:6px 0 2px'><div>Впевненість</div><div>Прогнозів</div><div>Очікувано</div><div>Справдилось</div></div>";
    for(const r of d.rel){
      const few=r.n<30,gap=r.hit-r.pred;
      const col=few?"var(--muted)":(gap<-5?"var(--down)":"inherit");
      h+="<div style='display:grid;grid-template-columns:1fr .9fr 1fr 1fr;gap:4px;padding:3px 0;border-top:1px solid #1f1f22;color:"+col+"'><div>"+r.lo+"–"+r.hi+"%</div><div>"+r.n+"</div><div>"+r.pred.toFixed(0)+"%</div><div>"+r.hit.toFixed(0)+"%</div></div>";
    }
    if(!d.rel.length)h+="<div style='color:var(--muted);margin-top:6px'>Збираю дані: перші результати через кілька вікон, надійно після доби роботи.</div>";
    if(d.brier)h+="<div style='color:var(--muted);font-size:.72rem;margin-top:8px'>Помилка (менше = краще), "+d.brier.n+" прогнозів: бот <b>"+d.brier.bot+"</b> · лише модель ціни "+d.brier.model+" · ринок "+d.brier.market+"</div>";
    if(d.note)h+="<div style='color:var(--muted);font-size:.68rem;margin-top:4px'>"+escH(d.note)+"</div>";
    E("fcrel",sx).innerHTML=h;
  }catch(e){}
}
async function loadCal(sx){
  sx=sx||"";const V=VS[sx];
  loadFc(sx);
  try{
    const d=await(await fetch("/api/calib?tf="+V.tf)).json();
    document.querySelectorAll("#calThr"+sx+" button").forEach(b=>{b.className=b.dataset.t===V.thr?"on":""});
    E("calN",sx).textContent="записано "+d.total;
    const rows=(d.rows&&d.rows[V.thr])||[];
    let h="<div style='display:grid;grid-template-columns:.9fr .8fr .9fr .9fr 1fr;gap:4px;color:var(--muted);font-size:.68rem;margin:6px 0 2px'><div>Секунда</div><div>Випадків</div><div>WR</div><div>Ціна</div><div>PnL/акцію</div></div>";
    for(const r of rows){
      const few=r.n<30,col=few?"var(--muted)":"inherit";
      const pc=r.pnl==null?"var(--muted)":(few?"var(--muted)":(r.pnl>0?"var(--up)":"var(--down)"));
      h+="<div style='display:grid;grid-template-columns:.9fr .8fr .9fr .9fr 1fr;gap:4px;padding:3px 0;border-top:1px solid #1f1f22;color:"+col+"'><div>"+r.cp+"с</div><div>"+r.n+"</div><div>"+(r.wr==null?"—":r.wr.toFixed(0)+"%")+"</div><div>"+(r.ask==null?"—":r.ask.toFixed(0)+"¢")+"</div><div style='color:"+pc+"'>"+(r.pnl==null?"—":(r.pnl>0?"+":"")+r.pnl.toFixed(1)+"¢")+"</div></div>";
    }
    if(!d.total)h+="<div style='color:var(--muted);margin-top:6px'>Збираю дані: перші результати через одне вікно, надійні висновки після доби роботи.</div>";
    E("calBody",sx).innerHTML=h;
  }catch(e){}
}
function applyTicks(d,sx){
  const top=E("top",sx),mk=E("mkt",sx);
  const setT=(root,sel,txt)=>{if(!root)return;root.querySelectorAll(sel).forEach(el=>{if(el.textContent!==txt)el.textContent=txt})};
  for(const n of Object.keys(d.c||{})){
    const c=d.c[n];if(!c||c.p==null)continue;
    setT(top,'[data-pc="'+n+'"]',fp(n,c.p));
    setT(mk,'[data-nw="'+n+'"]',fp(n,c.p));
    if(c.q){
      setT(mk,'[data-qu="'+n+'"]',fcent(c.q.u));setT(mk,'[data-qd="'+n+'"]',fcent(c.q.d));
      setT(mk,'[data-qua="'+n+'"]',fcent(c.q.ua));setT(mk,'[data-qda="'+n+'"]',fcent(c.q.da));
    }
  }
}
let tickBusy=false;
async function tick(){
  if(tickBusy||document.hidden)return;
  const open=id=>{const e=document.getElementById(id);return e&&e.classList.contains("open")};
  if(open("vpap")||open("vchart"))return;
  const sx=open("v15")?"15":"";
  tickBusy=true;
  try{applyTicks(await(await fetch("/api/ticks?tf="+VS[sx].tf)).json(),sx)}catch(e){}
  finally{tickBusy=false}
}
async function refresh(sx){
  sx=(typeof sx==="string")?sx:"";
  try{render(await(await fetch("/api/status?tf="+VS[sx].tf)).json(),sx)}
  catch(e){if(sx==="")document.getElementById("badge").textContent="offline"}
}
document.getElementById("vfab").onclick=()=>document.getElementById("vpop").classList.add("open");
document.getElementById("vclose").onclick=()=>document.getElementById("vpop").classList.remove("open");
document.getElementById("vpop").onclick=e=>{if(e.target.id==="vpop")e.target.classList.remove("open")};
for(const sx of ["","15"]){
  const post=o=>fetch("/api/signal_cfg",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify(o)});
  E("vonly",sx).onclick=function(){post({value_on:!(VS[sx].d&&VS[sx].d.sig_cfg&&VS[sx].d.sig_cfg.value_on!==false)}).then(()=>refresh(sx))};
  E("vask",sx).onchange=function(){const v=Math.max(1,Math.min(50,parseInt(this.value,10)||15));this.value=v;post({v_max_ask:v})};
  E("vedge",sx).onchange=function(){const v=Math.max(5,Math.min(95,parseInt(this.value,10)||30));this.value=v;post({v_min_edge:v})};
  for(const k of ["min","max"]){
    E("s"+k,sx).onchange=function(){
      const v=Math.max(0,Math.min(99,parseInt(this.value,10)||0));this.value=v;
      fetch("/api/signal_cfg",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify(k==="min"?{min_mkt:v}:{max_mkt:v})});
    };
  }
  E("ctabs",sx).onclick=function(e){const s=e.target.dataset&&e.target.dataset.s;if(s){VS[sx].cs=s;if(VS[sx].d)drawChart(VS[sx].d,sx)}};
  E("cmode",sx).onclick=function(e){const s=e.target.dataset&&e.target.dataset.m;if(s){VS[sx].cm=s;if(VS[sx].d)drawChart(VS[sx].d,sx)}};
  E("calThr",sx).onclick=function(e){const t=e.target.dataset&&e.target.dataset.t;if(t!==undefined&&t!==""){VS[sx].thr=t;loadCal(sx)}};
}
(function(){
  let timer=null;
  const esc=x=>String(x).replace(/[&<>]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;'}[c]));
  let pinit=false,pen=false,pcoins={},pdepSrv=0,pw=0,ctimer=null,pflags={};
  const money=x=>(x<0?'-':'')+'$'+Math.abs(x).toLocaleString('en-US',{minimumFractionDigits:2,maximumFractionDigits:2});
  function drawCfg(){
    const e=document.getElementById('pen');e.textContent=pen?'УВІМК':'ВИМК';e.className='pbtn'+(pen?' on':'');
    document.querySelectorAll('#pcoins button').forEach(b=>{b.className=pcoins[b.dataset.c]?'on':''});
    document.querySelectorAll('#pflags button').forEach(b=>{b.className=pflags[b.dataset.f]?'on':''});
  }
  function fillCfg(c){
    pen=c.enabled;pcoins=Object.assign({},c.coins);pdepSrv=c.deposit;
    pflags={use_calib:c.use_calib,use_ref:c.use_ref,use_flow:c.use_flow,vol_guard:c.vol_guard};
    document.getElementById('pname').value=c.name||'';
    document.getElementById('pmode').value=c.stake_mode;
    document.getElementById('pval').value=c.stake_value;
    document.getElementById('pdep').value=c.deposit;
    document.getElementById('pedge').value=c.min_edge;
    document.getElementById('pminp').value=c.min_price;
    document.getElementById('pmaxp').value=c.max_price;
    drawCfg();
  }
  function drawAcc(d){
    const a=d.account,c=a.pnl>=0?'var(--up)':'var(--down)';
    document.getElementById('pacc').innerHTML="<div class='pgrid'><div><small>Баланс (вільний)</small><b>"+money(a.balance)+"</b></div><div><small>Разом з відкритими</small><b>"+money(a.equity)+"</b></div><div><small>Прибуток</small><b style='color:"+c+"'>"+(a.pnl>=0?'+':'')+money(a.pnl)+" ("+a.pnl_pct.toFixed(1)+"%)</b></div><div><small>Win rate</small><b>"+a.winrate.toFixed(0)+"% ("+a.wins+"/"+(a.wins+a.losses)+")</b></div></div>";
    const cv=d.curve;
    if(cv.length>1){
      const lo=Math.min(...cv),hi=Math.max(...cv),W=320,H=64,sp=(hi-lo)||1;
      const pts=cv.map((v,i)=>(i/(cv.length-1)*W).toFixed(1)+','+(H-4-(v-lo)/sp*(H-8)).toFixed(1)).join(' ');
      const col=cv[cv.length-1]>=cv[0]?'#22c55e':'#ef4444';
      document.getElementById('pspark').innerHTML="<svg viewBox='0 0 "+W+" "+H+"' width='100%' style='display:block'><polyline points='"+pts+"' fill='none' stroke='"+col+"' stroke-width='2'/></svg>";
    }else document.getElementById('pspark').innerHTML="<div style='font-size:.78rem;color:var(--muted)'>Графік з'явиться після перших закритих угод</div>";
    let x='';
    for(const t of d.trades){
      const sc=t.side==='UP'?'var(--up)':'var(--down)';
      let st;
      if(t.status==='open')st="<span style='color:var(--muted)'>очікує…</span>";
      else if(t.status==='void')st="<span style='color:var(--muted)'>скасовано</span>";
      else if(t.status==='skip')st="<span style='color:var(--muted)'>пропущено</span>";
      else st="<b style='color:"+(t.pnl>=0?'var(--up)':'var(--down)')+"'>"+(t.status==='win'?'✓ ':'✕ ')+(t.pnl>=0?'+':'')+money(t.pnl)+"</b>";
      const tmm=new Date(t.ts*1000).toLocaleTimeString([],{hour:'2-digit',minute:'2-digit'});
      if(t.status==='skip'){
        x+="<div class='wrow'><div style='display:flex;justify-content:space-between'><span>"+t.symbol+" <span style='color:"+sc+"'>"+t.side+"</span></span>"+st+"</div><div class='sub'>"+new Date(t.ts*1000).toLocaleTimeString([],{hour:'2-digit',minute:'2-digit'})+" · "+(t.reason||'')+"</div></div>";
        continue;
      }
      x+="<div class='wrow'><div style='display:flex;justify-content:space-between'><span>"+t.symbol+" <span style='color:"+sc+"'>"+t.side+"</span></span>"+st+"</div><div class='sub'>"+tmm+" · вхід "+Math.round(t.entry*100)+"¢ · ставка "+money(t.cost)+" · комісія "+money(t.fee)+(t.model_p!=null?" · модель "+Math.round(t.model_p*100)+"%":"")+(t.edge!=null?" · edge "+(t.edge>=0?'+':'')+t.edge+"%":"")+(t.ind&&Object.keys(t.ind).length?"<br>"+(t.ind.ref!=null?"біржа "+(t.ind.ref>=0?'+':'')+t.ind.ref+" bps · ":"")+(t.ind.flow!=null?"потік "+t.ind.flow+"% · ":"")+(t.ind.vol!=null?"волат. ×"+t.ind.vol+" · ":"")+(t.ind.stat!=null?"стат. "+(t.ind.stat>=0?'+':'')+t.ind.stat+"¢":""):"")+"</div></div>";
    }
    document.getElementById('plist').innerHTML=x||"<div style='color:var(--muted);font-size:.85rem'>Ще немає угод. Бот відкриє віртуальну угоду на наступному сигналі.</div>";
  }
  function drawL(d){
    const el=document.getElementById('lpan');
    let h="<div class='pt'><span>⚠️ Реальна торгівля (live)</span></div>";
    if(d.missing&&d.missing.length){
      h+="<div style='font-size:.78rem;color:var(--muted);line-height:1.5'>Вимкнено на сервері. Щоб підключити, додай у Render → Environment: <b>"+d.missing.map(esc).join(', ')+"</b></div>";
    }else{
      h+="<div class='prow' style='justify-content:space-between'><span>Реальні ставки</span><button class='pbtn"+(d.armed?" on":"")+"' id='larm'>"+(d.armed?"УВІМК":"ВИМК")+"</button></div>";
      h+="<div style='font-size:.75rem;color:var(--muted);line-height:1.5'>Акаунт "+esc(d.wallet_short)+" · ставка $"+d.stake+" · ліміт збитку за день $"+d.daily_loss_limit+" · сьогодні "+(d.day_pnl>=0?'+':'')+"$"+d.day_pnl+" (оцінка) · відкрито "+d.open+"/"+d.max_open+"<br>Повторює угоди Гаманця 1 (його фільтри теж діють)"+(d.allow_early?", у тому числі за ранніми сигналами":", крім ранніх сигналів")+". Після кожного перезапуску сервера треба вмикати знову.</div>";
    }
    if(d.disarm_reason&&!d.armed)h+="<div style='font-size:.78rem;color:var(--down);margin-top:6px'>Вимкнено: "+esc(d.disarm_reason)+"</div>";
    if(d.last_error)h+="<div style='font-size:.78rem;color:var(--down);margin-top:6px'>"+esc(d.last_error)+"</div>";
    let x='';
    for(const t of d.trades||[]){
      const sc=t.side==='UP'?'var(--up)':'var(--down)';
      const tm=new Date(t.ts*1000).toLocaleTimeString([],{hour:'2-digit',minute:'2-digit'});
      let st;
      if(t.status==='open')st="<span style='color:var(--muted)'>очікує…</span>";
      else if(t.status==='win'||t.status==='loss')st="<b style='color:"+(t.pnl>=0?'var(--up)':'var(--down)')+"'>"+(t.status==='win'?'✓ ':'✕ ')+(t.pnl>=0?'+':'')+"$"+t.pnl.toFixed(2)+"</b>";
      else if(t.status==='failed')st="<b style='color:var(--down)'>помилка</b>";
      else if(t.status==='unknown')st="<b style='color:var(--down)'>перевір акаунт!</b>";
      else st="<span style='color:var(--muted)'>"+(t.status==='skip'?'пропущено':t.status)+"</span>";
      const sub=t.reason||t.msg||(t.stake?("ставка $"+t.stake.toFixed(2)+(t.est_entry?" · ~"+Math.round(t.est_entry*100)+"¢":"")):"");
      x+="<div class='wrow'><div style='display:flex;justify-content:space-between'><span>"+esc(t.symbol)+" <span style='color:"+sc+"'>"+t.side+"</span></span>"+st+"</div><div class='sub'>"+tm+" · "+esc(sub)+"</div></div>";
    }
    if(x)h+="<div style='margin-top:10px'>"+x+"</div>";
    el.innerHTML=h;
    const b=document.getElementById('larm');
    if(b)b.onclick=()=>armL(!d.armed);
  }
  async function armL(on){
    if(on&&!confirm('Увімкнути РЕАЛЬНІ ставки? Бот сам купуватиме на гроші з твого акаунта Polymarket. Максимальний збиток обмежений лімітом за день, але ринок може піти проти тебе.'))return;
    try{
      const r=await fetch('/api/live/arm',{method:'POST',headers:{'Content-Type':'application/json','X-Requested-With':'signals'},body:JSON.stringify({armed:on})});
      drawL(await r.json());
    }catch(e){}
  }
  async function loadL(){
    try{drawL(await (await fetch('/api/live')).json())}catch(e){}
  }
  function drawWT(ws){
    if(!ws)return;
    let h='';
    ws.forEach((w,i)=>{
      const c=w.pnl>=0?'var(--up)':'var(--down)';
      h+="<button data-w='"+i+"' class='"+(i===pw?'on':'')+"'><span style='color:"+(w.enabled?'var(--up)':'var(--muted)')+"'>●</span> "+esc(w.name)+"<br><small style='color:"+c+"'>"+(w.pnl>=0?'+':'-')+'$'+Math.abs(w.pnl).toFixed(2)+(w.open?' · '+w.open+' відкр.':'')+"</small></button>";
    });
    document.getElementById('pwtabs').innerHTML=h;
  }
  async function loadP(){
    document.getElementById('lpan').style.display=pw===0?'':'none';   // real money mirrors wallet 1 only
    if(pw===0)loadL();
    try{
      const d=await (await fetch('/api/paper?w='+pw)).json();
      if(d.w!==pw)return;
      drawWT(d.wallets);
      if(!pinit){fillCfg(d.config);pinit=true}
      drawAcc(d);
    }catch(e){}
  }
  async function postP(url,body){
    body.w=pw;
    const r=await fetch(url,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(body)});
    return r.json();
  }
  document.getElementById('pwtabs').onclick=e=>{
    const b=e.target.closest&&e.target.closest('button');
    if(b&&b.dataset.w!==undefined){pw=+b.dataset.w;pinit=false;document.getElementById('plist').innerHTML='';document.getElementById('pacc').innerHTML='';loadP()}
  };
  async function saveCfg(explicit){
    const body=Object.assign({enabled:pen,coins:pcoins},pflags);
    body.stake_mode=document.getElementById('pmode').value;
    body.stake_value=parseFloat(document.getElementById('pval').value);
    body.min_edge=parseFloat(document.getElementById('pedge').value)||0;
    body.min_price=parseFloat(document.getElementById('pminp').value)||0;
    body.max_price=parseFloat(document.getElementById('pmaxp').value)||99;
    if(explicit){
      body.name=document.getElementById('pname').value;
      const dep=parseFloat(document.getElementById('pdep').value);
      if(dep>0&&Math.abs(dep-pdepSrv)>1e-9){
        if(!confirm('Депозит змінено на '+money(dep)+'. Скинути рахунок і стерти історію віртуальних угод?')){document.getElementById('pdep').value=pdepSrv;return}
        body.deposit=dep;
      }
    }
    const d=await postP('/api/paper/config',body);
    if(d.w!==pw)return;
    if(explicit)fillCfg(d.config);else{pdepSrv=d.config.deposit;drawCfg()}
    drawWT(d.wallets);
    drawAcc(d);
    if(explicit){const m=document.getElementById('pmsg');m.textContent='Збережено ✓';setTimeout(()=>{m.textContent=''},1800)}
  }
  document.getElementById('pen').onclick=()=>{pen=!pen;drawCfg();saveCfg(false)};
  document.getElementById('pcoins').onclick=e=>{const c=e.target.dataset&&e.target.dataset.c;if(c){pcoins[c]=!pcoins[c];drawCfg();saveCfg(false)}};
  document.getElementById('pflags').onclick=e=>{const f=e.target.dataset&&e.target.dataset.f;if(f){pflags[f]=!pflags[f];drawCfg();saveCfg(false)}};
  document.getElementById('psave').onclick=()=>saveCfg(true);
  document.getElementById('preset').onclick=async()=>{
    if(!confirm('Скинути віртуальний рахунок і стерти історію угод?'))return;
    const d=await postP('/api/paper/reset',{deposit:parseFloat(document.getElementById('pdep').value)});
    if(d.w!==pw)return;
    fillCfg(d.config);drawWT(d.wallets);drawAcc(d);
  };
  let csym='BTC',cbuilt='';
  const TVS={BTC:'BITSTAMP:BTCUSD',ETH:'BITSTAMP:ETHUSD',SOL:'BITSTAMP:SOLUSD',XRP:'BITSTAMP:XRPUSD',DOGE:'COINBASE:DOGEUSD',BNB:'BINANCE:BNBUSDT',HYPE:'BYBIT:HYPEUSDT'};
  function loadChart(){
    document.querySelectorAll('#ktabs button').forEach(x=>{x.className=x.dataset.s===csym?'on':''});
    if(cbuilt===csym)return;
    cbuilt=csym;
    const box=document.getElementById('tvbox');
    box.innerHTML='<div class="tradingview-widget-container" style="height:100%;width:100%"><div class="tradingview-widget-container__widget" style="height:100%;width:100%"></div></div>';
    const s=document.createElement('script');
    s.src='https://s3.tradingview.com/external-embedding/embed-widget-advanced-chart.js';
    s.async=true;
    let tz='Etc/UTC';try{tz=Intl.DateTimeFormat().resolvedOptions().timeZone||tz}catch(e){}
    s.text=JSON.stringify({autosize:true,symbol:TVS[csym],interval:'5',timezone:tz,theme:'dark',style:'1',locale:'uk',
      backgroundColor:'#0b0b0c',gridColor:'rgba(255,255,255,0.06)',hide_side_toolbar:true,allow_symbol_change:false,
      save_image:false,calendar:false,details:false,hotlist:false,withdateranges:false,support_host:'https://www.tradingview.com'});
    box.firstChild.appendChild(s);
  }
  let hdtf='1h';
  async function loadHD(){
    try{
      const d=await (await fetch('/api/hd_forecast?tf='+hdtf)).json();
      const meta=document.getElementById('hdmeta');
      const t=d.updated?new Date(d.updated).toLocaleTimeString([],{hour:'2-digit',minute:'2-digit',second:'2-digit'}):'—';
      meta.textContent='Оновлено: '+t+' · напрямок: Binance Spot; ціна: live feed 5/15 (Chainlink)';
      document.querySelectorAll('#hdtabs button').forEach(b=>b.classList.toggle('on',b.dataset.t===hdtf));
      const list=document.getElementById('hdlist');
      list.innerHTML=(d.items||[]).map(it=>{
        const side=it.side||'WAIT';
        const col=side==='UP'?'var(--up)':(side==='DOWN'?'var(--down)':'var(--muted)');
        const conf=it.confidence!=null?it.confidence:0;
        const rsi=it.rsi!=null?it.rsi:'—';
        const err=it.error?'<div style="color:var(--muted);margin-top:4px">'+esc(it.error)+'</div>':'';
        const px=it.price!=null?f(it.price,dp(it.coin)):'—';
        const src=it.price_source==='chainlink'?'Chainlink':'—';
        return `<div class="panel" style="margin-bottom:8px;padding:12px 14px">
          <div style="display:flex;justify-content:space-between;align-items:center">
            <b style="font-size:1rem">${esc(it.coin)}</b>
            <b style="color:${col}">— ${side}</b>
          </div>
          <div style="color:var(--muted);font-size:.78rem;margin-top:6px">Впевненість ${conf}% · ${src} · RSI ${rsi}</div>
          <div style="color:var(--muted);font-size:.78rem;margin-top:2px">Ціна ${px}${it.impulse_bps!=null?' · імп. '+it.impulse_bps+' bps':''}</div>
          ${err}
        </div>`;
      }).join('')||'<div style="color:var(--muted)">Немає даних</div>';
    }catch(e){
      document.getElementById('hdlist').innerHTML='<div style="color:var(--muted)">Помилка завантаження</div>';
    }
  }
  function show(v){
    document.getElementById('vpap').classList.toggle('open',v==='pap');
    document.getElementById('vchart').classList.toggle('open',v==='chart');
    document.getElementById('v15').classList.toggle('open',v==='t15');
    document.getElementById('vfut').classList.toggle('open',v==='fut');
    document.getElementById('vhd').classList.toggle('open',v==='hd');
    document.getElementById('nv6').className=v==='t15'?'on':'';
    document.getElementById('nv1').className=v==='main'?'on':'';
    document.getElementById('nv4').className=v==='pap'?'on':'';
    document.getElementById('nv5').className=v==='chart'?'on':'';
    document.getElementById('nv7').className=v==='fut'?'on':'';
    document.getElementById('nv8').className=v==='hd'?'on':'';
    clearInterval(timer);clearInterval(ctimer);
    if(v==='pap'){loadP();timer=setInterval(loadP,4000)}
    else if(v==='fut'){loadFutures();timer=setInterval(loadFutures,2000)}
    else if(v==='chart'){loadChart()}
    else if(v==='t15'){refresh('15');loadCal('15');timer=setInterval(()=>refresh('15'),2000);ctimer=setInterval(()=>loadCal('15'),30000)}
    else if(v==='hd'){loadHD();timer=setInterval(loadHD,30000)}
    else window.scrollTo(0,0);
  }
  document.getElementById('nv1').onclick=()=>show('main');
  document.getElementById('nv4').onclick=()=>show('pap');
  document.getElementById('nv5').onclick=()=>show('chart');
  document.getElementById('nv7').onclick=()=>show('fut');
  document.getElementById('nv6').onclick=()=>show('t15');
  document.getElementById('nv8').onclick=()=>show('hd');
  document.getElementById('hdtabs').onclick=e=>{const t=e.target.dataset&&e.target.dataset.t;if(t){hdtf=t;loadHD()}};
  const FE=id=>document.getElementById(id);
  let fcoins={}, fcfg=null, fperiods=['5m'];
  async function loadFutures(){
    try{
      const d=await (await fetch('/api/futures')).json();
      fcfg=d.config; fcoins=Object.assign({},fcfg.coins||{});
      fperiods=Array.isArray(fcfg.periods)?fcfg.periods.slice():['5m'];
      FE('futbal').textContent=money(d.account.balance);
      FE('futeq').textContent=money(d.account.equity);
      FE('futpnl').textContent=(d.account.realized>=0?'+':'')+money(d.account.realized);
      FE('futopen').textContent=d.account.open;
      FE('futstatus').textContent=fcfg.enabled?'авто увімкнено':'авто вимкнено';
      FE('futen').textContent=fcfg.enabled?'УВІМК':'ВИМК';
      FE('futen').className=fcfg.enabled?'pbtn on':'pbtn';
      FE('futmargin').value=fcfg.margin; FE('futlev').value=fcfg.leverage;
      FE('futdeposit').value=fcfg.initial_balance;
      document.querySelectorAll('#futcoins button').forEach(b=>b.classList.toggle('on',!!fcoins[b.dataset.c]));
      document.querySelectorAll('#futperiods button').forEach(b=>b.classList.toggle('on',fperiods.indexOf(b.dataset.p)>=0));
      const perLabel={ '5m':'5m', '15m':'15m' };
      FE('futtrades').innerHTML=d.trades.length?d.trades.map(t=>{
        const open=t.status==='open', pnl=open?(t.unrealized_pnl||0):(t.pnl||0);
        const color=pnl>=0?'var(--up)':'var(--down)';
        const per=perLabel[t.period]||t.period||'?';
        return `<div style="padding:9px 0;border-bottom:1px solid var(--border);font-size:.8rem">
          <div style="display:flex;justify-content:space-between"><b>${esc(t.coin)} SHORT · ${per} · ${t.leverage}x</b><b style="color:${color}">${pnl>=0?'+':''}${money(pnl)}</b></div>
          <div style="color:var(--muted);margin-top:3px">Вхід ${f(t.entry,dp(t.coin))} · ${open?'Зараз '+f(t.mark,dp(t.coin)):'Вихід '+f(t.exit,dp(t.coin))} · маржа ${money(t.margin)} · лікв. ${f(t.liq_price,dp(t.coin))} · ${open?'ВІДКРИТО':t.status.toUpperCase()}</div>
        </div>`;
      }).join(''):'<div style="color:var(--muted);font-size:.8rem">Поки немає угод. SHORT автоматично відкриється, коли вибраний період видасть сигнал DOWN.</div>';
    }catch(e){}
  }
  async function saveFutures(){
    const body={enabled:fcfg.enabled,coins:fcoins,periods:fperiods,margin:parseFloat(FE('futmargin').value)||30,
      leverage:parseFloat(FE('futlev').value)||100,balance:parseFloat(FE('futdeposit').value)||30};
    await fetch('/api/futures/config',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(body)});
    loadFutures();
  }
  FE('futen').onclick=async()=>{if(!fcfg)return;fcfg.enabled=!fcfg.enabled;await saveFutures()};
  FE('futcoins').onclick=e=>{const c=e.target.dataset&&e.target.dataset.c;if(c){fcoins[c]=!fcoins[c];document.querySelectorAll('#futcoins button').forEach(b=>b.classList.toggle('on',!!fcoins[b.dataset.c]))}};
  FE('futperiods').onclick=e=>{
    const p=e.target.dataset&&e.target.dataset.p;
    if(!p)return;
    const i=fperiods.indexOf(p);
    if(i>=0){if(fperiods.length>1)fperiods.splice(i,1)}else fperiods.push(p);
    document.querySelectorAll('#futperiods button').forEach(b=>b.classList.toggle('on',fperiods.indexOf(b.dataset.p)>=0));
  };
  FE('futsave').onclick=saveFutures;
  FE('futclose').onclick=async()=>{
    if(!confirm("Закрити всі відкриті угоди за ціною Polymarket/Chainlink (як 5 хв)?"))return;
    await fetch('/api/futures/config',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({force_close:true})});
    loadFutures();
  };
  document.getElementById('ktabs').onclick=e=>{const s=e.target.dataset&&e.target.dataset.s;if(s){csym=s;loadChart()}};
})();
refresh();setInterval(refresh,2000);setInterval(tick,700);
loadCal();setInterval(loadCal,30000);
</script>
</body>
</html>"""


_PANELS = r"""<div class="top" id="top@@"></div>
<div class="panel">
  <div class="pt"><span>Ринки</span><span id="tmr@@"></span></div>
  <div class="prow" style="margin:2px 0 4px"><label style="flex:1">Сигнал лише якщо ринок від</label><input class="inp" id="smin@@" type="number" inputmode="numeric" style="max-width:56px;flex:none"><label style="min-width:26px;text-align:center">до</label><input class="inp" id="smax@@" type="number" inputmode="numeric" style="max-width:56px;flex:none"><span style="color:var(--muted);font-size:.8rem;margin-left:6px">¢</span></div>
  <div style="font-size:.68rem;color:var(--muted);line-height:1.45;margin-bottom:8px">Ціна потрібної сторони на Polymarket має бути в цьому діапазоні, інакше сигнал тримається. Якщо ціна до кінця вікна потрапить у діапазон, сигнал з'явиться. 0 = без обмеження з того боку.</div>
  <div style="margin:8px 0 4px"><button id="vonly@@" class="pbtn" style="width:100%;padding:9px;border-radius:10px">💎 «Ринок помиляється» разом з основними: УВІМК</button></div>
  <div class="prow" style="margin:2px 0 4px"><label style="flex:1">Сторона коштує до</label><input class="inp" id="vask@@" type="number" inputmode="numeric" style="max-width:56px;flex:none"><span style="color:var(--muted);font-size:.8rem;margin:0 8px 0 6px">¢</span><label style="flex:1">edge від</label><input class="inp" id="vedge@@" type="number" inputmode="numeric" style="max-width:56px;flex:none"><span style="color:var(--muted);font-size:.8rem;margin-left:6px">%</span></div>
  <div style="font-size:.68rem;color:var(--muted);line-height:1.45;margin-bottom:8px">💎 = ринок продає сторону дешево (наприклад, 4¢), а модель ціни вважає її майже певною (від 85%), біржа не заперечує. Такий квиток платить у десятки разів. Сигнал з'являється один раз на вікно. 💎 показуються в історії разом зі звичайними прогнозами; ціну і edge можна міняти тут. Нижче видно, скільки таких виграло і який ROI: дешеві квитки часто програють, тому дивись на факти, а не на окремий приклад.</div>
  <div class="mrow h"><div>Актив</div><div>Open</div><div>Now</div><div>Сигнал</div></div>
  <div id="mkt@@"></div>
</div>
<div class="panel">
  <div class="pt"><span>Графік @T@ (Chainlink / Polymarket)</span><span id="cwin@@"></span></div>
  <div class="ctabs" id="ctabs@@"><button data-s="BTC">BTC</button><button data-s="ETH">ETH</button><button data-s="SOL">SOL</button><button data-s="XRP">XRP</button><button data-s="DOGE">DOGE</button><button data-s="BNB">BNB</button><button data-s="HYPE">HYPE</button></div>
  <div class="ctabs" id="cmode@@"><button data-m="c">Свічки 1хв</button><button data-m="l">Лінія</button></div>
  <div class="cnums"><div><small>Price to beat</small><b id="cpb@@">—</b></div><div><small>Поточна ціна</small><b id="cpn@@">—</b></div><div><small>TWAP 60с</small><b id="ctw@@">—</b></div></div>
  <div id="chart@@"></div>
</div>
<div class="panel">
  <div class="pt"><span>Історія</span><span id="st@@"></span></div>
  <div class="stats" id="stats@@"></div>
  <div class="hrow" style="color:var(--muted);font-size:.65rem"><div>Час</div><div>Акт</div><div>Стор</div><div>Conf</div><div>Lead</div></div>
  <div id="timing@@" style="font-size:.74rem;color:var(--muted);line-height:1.5;margin:6px 0 8px"></div>
  <div id="hist@@"></div>
</div>
<div class="panel">
  <div class="pt"><span>Чи можна вірити прогнозу</span><span id="fcn@@"></span></div>
  <div id="fcrel@@" style="font-size:.78rem"></div>
  <div style="font-size:.68rem;color:var(--muted);line-height:1.45;margin-top:8px">«Підніметься/опуститься на ~X» це очікуване закриття вікна відносно open, яке випливає з прогнозу; реальний хід може бути й більшим, і меншим, у історії поруч видно «очік.» і фактичний хід. Єдиний прогноз ▲/▼ поєднує модель ціни, імпульс, біржу, ціну й потік на Polymarket та волатильність. Таблиця показує, як часто прогнози кожної впевненості справді справджувались. Якщо «справдилось» помітно нижче за «очікувано», прогноз завищений. Помилка (Brier): менше = краще; якщо в ринку менше, ніж у бота, ринок точніший.</div>
</div>
<div class="panel">
  <div class="pt"><span>Де є реальна перевага</span><span id="calN@@"></span></div>
  <div class="ctabs" id="calThr@@"><button data-t="0">всі</button><button data-t="3">≥3 bps</button><button data-t="6">≥6 bps</button><button data-t="10">≥10 bps</button></div>
  <div id="calBody@@" style="font-size:.78rem"></div>
  <div style="font-size:.68rem;color:var(--muted);line-height:1.45;margin-top:8px">Рядок = секунда вікна. <b>WR</b> = як часто сторона, що вела на той момент, справді виграла вікно. <b>Ціна</b> = середня ціна покупки цієї сторони на Polymarket. <b>PnL</b> = середній реальний результат однієї акції після комісії (у центах). Усі колонки рахуються по тих самих випадках, де була ціна покупки нижче 100¢. Це підрахунок записаних фактів, не прогноз. Надійно, коли в рядку ≥30 випадків.</div>
</div>
"""
HTML_PAGE = (HTML_PAGE.replace("<!--P5-->", _PANELS.replace("@@", "").replace("@T@", "5m"))
             .replace("<!--P15-->", _PANELS.replace("@@", "15").replace("@T@", "15m")))


async def api_smart(request):
    return JSONResponse(sm_payload())


async def api_learn(request):
    return JSONResponse({"enforce": LEARN_ENFORCE, "state": learn_state, "report": learn_report_text()})


async def dashboard(request):
    return HTMLResponse(HTML_PAGE)


# ====================== Official outcome check (r22.6) ======================
# The bot decides win/loss itself from its own 60 s TWAP of the Chainlink feed. When the window ends almost flat (a fraction of a bp)
# that can differ from what Polymarket really paid. This loop asks Polymarket for the resolved outcome of every finished window and
# corrects the record (and tells you in Telegram) when the bot was wrong.
VERIFY_ON = os.getenv("VERIFY_OUTCOMES", "true").strip().lower() == "true"
VERIFY_MAX_TRIES = int(os.getenv("VERIFY_MAX_TRIES", "40"))
verify_diag = {"on": VERIFY_ON, "checked": 0, "matched": 0, "mismatch": 0, "unresolved": 0, "errors": 0, "last_mismatch": None}


async def fetch_official_outcome(client: httpx.AsyncClient, coin: str, start_unix: int, tf: TF) -> Optional[str]:
    """'UP' / 'DOWN' as resolved by Polymarket, None while the market is not closed or the answer is unclear."""
    r = await client.get("https://gamma-api.polymarket.com/events", params={"slug": f"{coin.lower()}-updown-{tf.key}-{start_unix}"}, timeout=5.0)
    if r.status_code != 200:
        return None
    data = r.json()
    ev = data[0] if isinstance(data, list) and data else None
    mk = (ev or {}).get("markets") or []
    if not mk:
        return None
    m0 = mk[0]
    if m0.get("closed") is not True:                         # a market trading at 99c is not a resolved market
        return None
    outs, prs = _json_list(m0.get("outcomes")), _json_list(m0.get("outcomePrices"))
    if not outs or len(outs) != len(prs):
        return None
    vals = [float(x) for x in prs]
    best = max(range(len(vals)), key=lambda i: vals[i])
    if vals[best] < 0.99:
        return None
    name = str(outs[best]).strip().lower()
    return "UP" if name == "up" else "DOWN" if name == "down" else None


async def verify_cycle(client: httpx.AsyncClient, max_requests: int = 15) -> int:
    global _full_log_dirty
    now, done, cache = time.time(), 0, {}
    for tf in (TF5, TF15):
        for h in list(tf.signal_history):
            if done >= max_requests:
                return done
            if h.get("result") not in ("win", "loss") or h.get("official") is not None or int(h.get("verify_tries") or 0) >= VERIFY_MAX_TRIES:
                continue
            try:
                su = int(datetime.fromisoformat(str(h["window_start"])).timestamp())
            except Exception:
                continue
            end = su + tf.seconds
            if now < end + 60 or now > end + 3 * 3600:
                continue
            key = (h.get("symbol"), tf.key, su)
            if key not in cache:
                h["verify_tries"] = int(h.get("verify_tries") or 0) + 1
                done += 1
                try:
                    cache[key] = await fetch_official_outcome(client, str(h.get("symbol")), su, tf)
                except Exception as e:
                    verify_diag["errors"] += 1
                    logger.debug(f"verify fetch: {e!r}")
                    cache[key] = None
            off = cache[key]
            if off is None:
                verify_diag["unresolved"] += 1
                continue
            h["official"] = off
            verify_diag["checked"] += 1
            if off == h.get("actual"):
                verify_diag["matched"] += 1
            else:
                old = h.get("result")
                h["bot_actual"], h["actual"] = h.get("actual"), off
                h["result"] = "win" if h.get("side") == off else "loss"
                h["corrected"] = True
                verify_diag["mismatch"] += 1
                verify_diag["last_mismatch"] = f"{h.get('symbol')} {tf.key} {h.get('side')}: бот {old}, Polymarket {off}"
                logger.warning(f"OUTCOME CORRECTED {verify_diag['last_mismatch']}")
                if TG_ON:
                    spawn(tg_send(f"⚠️ Виправлення результату: {h.get('symbol')} {h.get('side')} · {tf.key}. Бот порахував "
                                  f"{'виграш' if old == 'win' else 'програш'}, а Polymarket закрив {off}. Тепер: "
                                  f"{'виграш ✅' if h['result'] == 'win' else 'програш ❌'}."))
            _full_log_dirty = True
    return done


async def verify_loop():
    async with httpx.AsyncClient(timeout=10.0) as c:
        while True:
            await asyncio.sleep(45)
            try:
                await verify_cycle(c)
            except Exception as e:
                logger.debug(f"verify_loop: {e!r}")


async def on_startup():
    history_load()
    futures_load()
    if VERIFY_ON:
        spawn(supervise("verify", verify_loop))
    spawn(supervise("history_save", history_save_loop))
    if TG_ON:
        spawn(supervise("tg_poll", tg_poll_loop))
    if STATE_BACKUP_ON:
        spawn(supervise("state_backup", state_backup_loop))
    if FC_LGB_ON:
        spawn(supervise("lgb_shadow", lgb_shadow_loop))
    mk_diag["requested"] = os.getenv("MAKE_KEYS", "").strip().lower() in ("1", "true", "yes")
    mk_diag["private_key_set"] = bool(os.getenv("POLYMARKET_PRIVATE_KEY", "").strip())
    logger.warning(f"MAKE_KEYS startup check: requested={mk_diag['requested']} private_key_set={mk_diag['private_key_set']}")
    if mk_diag["requested"] and mk_diag["private_key_set"]:
        spawn(make_keys_once())
    # PolyBolt is the main price feed; the legacy RTDS feed runs only as a fallback while PolyBolt is not delivering.
    spawn(supervise("pyth_fallback", pyth_loop))
    if QUOTES_ON:
        spawn(supervise("quotes", quotes_loop))
    if POLYBOLT_ON:
        spawn(supervise("polybolt", polybolt_loop))
    else:
        logger.error("PolyBolt disabled; missing environment variables: " + ", ".join(PB_MISSING_ENV))
    if REF_ON:
        spawn(supervise("ref", ref_loop))
    if FC_ON:
        spawn(supervise("fcfit", fc_fit_loop))
    spawn(supervise("price", lambda: price_loop(TF5)))
    if ENABLE_15M:
        spawn(supervise("price15", lambda: price_loop(TF15)))
    spawn(keepalive_loop())
    logger.info("PolyBolt + price loops started")


_cid_cache: Dict[str, tuple] = {}
def _wallet_idx(v) -> int:
    try:
        return max(0, min(PAPER_N - 1, int(v)))
    except (TypeError, ValueError):
        return 0


def _wallet_summary(w: dict) -> dict:
    closed = [t for t in w["trades"] if t["status"] in ("win", "loss")]
    return {"name": w["name"], "enabled": w["enabled"], "pnl": round(sum(t["pnl"] for t in closed), 2),
            "open": sum(1 for t in w["trades"] if t["status"] == "open")}


async def _paper_payload(idx: int = 0):
    w = wallets[idx]
    trades = w["trades"]
    closed = [t for t in trades if t["status"] in ("win", "loss")]
    wins = sum(1 for t in closed if t["status"] == "win")
    losses = len(closed) - wins
    open_trades = [t for t in trades if t["status"] == "open"]
    open_cost = sum(t["cost"] + t["fee"] for t in open_trades)
    pnl = sum(t["pnl"] for t in closed)
    curve = [round(w["deposit"], 2)]
    run = w["deposit"]
    for t in sorted([t for t in trades if t["status"] in ("win", "loss", "void") and t["settled_at"]],
                    key=lambda t: (t["settled_at"], t["id"])):
        run += t["pnl"]
        curve.append(round(run, 2))
    return {
        "w": idx,
        "wallets": [_wallet_summary(x) for x in wallets],
        "config": {
            "name": w["name"],
            "enabled": w["enabled"],
            "coins": w["coins"],
            "stake_mode": w["stake_mode"],
            "stake_value": w["stake_value"],
            "min_edge": w["min_edge"],
            "min_price": w["min_price"],
            "max_price": w["max_price"],
            "use_calib": w["use_calib"], "use_ref": w["use_ref"], "use_flow": w["use_flow"], "vol_guard": w["vol_guard"],
            "deposit": w["deposit"],
        },
        "account": {
            "balance": round(w["balance"], 2),
            "equity": round(w["balance"] + open_cost, 2),
            "pnl": round(pnl, 2),
            "pnl_pct": round(pnl / w["deposit"] * 100, 2) if w["deposit"] else 0.0,
            "wins": wins,
            "losses": losses,
            "open": len(open_trades),
            "winrate": round(wins / len(closed) * 100, 1) if closed else 0.0,
        },
        "curve": curve[-200:],
        "trades": trades[:150],
    }


async def api_paper(request):
    return JSONResponse(await _paper_payload(_wallet_idx(request.query_params.get("w"))))


async def api_paper_config(request):
    try:
        b = await request.json()
    except Exception:
        b = {}
    idx = _wallet_idx(b.get("w"))
    w = wallets[idx]
    if "name" in b:
        nm = str(b["name"] or "").strip()[:24]
        if nm:
            w["name"] = nm
    if "enabled" in b:
        w["enabled"] = bool(b["enabled"])
    coins = b.get("coins")
    if isinstance(coins, dict):
        for c in PAPER_COINS:
            if c in coins:
                w["coins"][c] = bool(coins[c])
    for k in ("use_calib", "use_ref", "use_flow", "vol_guard"):
        if k in b:
            w[k] = bool(b[k])
    mode = b.get("stake_mode")
    if mode in ("pct", "usd", "kelly"):
        w["stake_mode"] = mode
    try:
        v = float(b.get("stake_value"))
        if w["stake_mode"] in ("pct", "kelly"):
            v = max(0.1, min(100.0, v))
        else:
            v = max(1.0, min(1e7, v))
        w["stake_value"] = round(v, 2)
    except (TypeError, ValueError):
        pass
    for key, lo, hi, cast in (("min_edge", 0.0, 50.0, float), ("min_price", 0, 99, int), ("max_price", 1, 99, int)):
        if key in b:
            try:
                w[key] = cast(max(lo, min(hi, float(b[key]))))
            except (TypeError, ValueError):
                pass
    if w["min_price"] > w["max_price"]:
        w["min_price"] = 0
    if "deposit" in b:
        try:
            dep = float(b["deposit"])
            if abs(dep - w["deposit"]) > 1e-9:
                _paper_reset(w, dep)
        except (TypeError, ValueError):
            pass
    paper_save()
    return JSONResponse(await _paper_payload(idx))


def _paper_reset(w: dict, dep: float):
    dep = max(1.0, min(1e9, dep))
    w["deposit"] = round(dep, 2)
    w["balance"] = round(dep, 2)
    w["trades"] = []
    paper_save()


async def api_paper_reset(request):
    idx = 0
    try:
        b = await request.json()
        idx = _wallet_idx(b.get("w"))
        dep = float(b.get("deposit"))
    except Exception:
        return JSONResponse(await _paper_payload(idx))
    _paper_reset(wallets[idx], dep)
    return JSONResponse(await _paper_payload(idx))


async def api_futures(request):
    return JSONResponse(futures_payload())

async def api_futures_config(request):
    try:
        b = await request.json()
    except Exception:
        b = {}
    p = futures_paper
    # force close all open positions at current Chainlink mark (same feed as 5m signals)
    if b.get("force_close"):
        now = time.time()
        for t in p["trades"]:
            if t.get("status") != "open":
                continue
            # prefer live Chainlink (Polymarket RTDS) — same source as 5m/15m signals
            cl = live_chainlink.get(str(t.get("coin", "")) + "USDT")
            mark = float(cl) if cl and cl > 0 else float(t.get("mark") or t.get("entry") or 0)
            if mark <= 0:
                mark = float(t.get("entry") or 0)
            raw = 0.0
            if mark > 0 and t.get("entry"):
                raw = (t["entry"] - mark) / t["entry"] * float(t.get("notional") or 0)
            pnl = max(-float(t["margin"]), raw)
            t["mark"] = mark
            t["exit"] = mark
            t["pnl"] = round(pnl, 4)
            t["status"] = "win" if pnl > 0 else ("loss" if pnl < 0 else "flat")
            t["closed_at"] = int(now)
            p["balance"] = round(p["balance"] + float(t["margin"]) + pnl, 8)
            logger.info(f"FUTURES PAPER FORCE CLOSE {t.get('coin')} exit={mark} pnl={t['pnl']} (Chainlink)")
        futures_save()
        return JSONResponse(futures_payload())
    if "enabled" in b:
        p["enabled"] = bool(b["enabled"])
    if isinstance(b.get("coins"), dict):
        for c in FUTURES_COINS:
            if c in b["coins"]:
                p["coins"][c] = bool(b["coins"][c])
    # periods: list of "5m" / "15m"
    if "periods" in b:
        raw = b["periods"]
        if isinstance(raw, str):
            raw = [raw]
        if isinstance(raw, list):
            cleaned = [x for x in raw if x in FUTURES_PERIODS]
            if cleaned:
                p["periods"] = cleaned
    try:
        if "margin" in b:
            p["margin"] = round(max(1.0, min(1e7, float(b["margin"]))), 2)
        if "leverage" in b:
            p["leverage"] = round(max(1.0, min(125.0, float(b["leverage"]))), 1)
    except (TypeError, ValueError):
        pass
    if "balance" in b:
        try:
            bal = round(max(1.0, min(1e9, float(b["balance"]))), 2)
            # allow reset even with open trades if explicit reset flag
            if bal != p["initial_balance"] and (
                not any(t["status"] == "open" for t in p["trades"]) or b.get("reset")
            ):
                p["balance"] = bal
                p["initial_balance"] = bal
                p["trades"] = []
                p["opened_windows"] = []
                p["next_id"] = 1
        except (TypeError, ValueError):
            pass
    futures_save()
    return JSONResponse(futures_payload())

class PasswordMiddleware(BaseHTTPMiddleware):
    """Password for the dashboard (browser login window). Off if DASHBOARD_PASSWORD is not set."""
    async def dispatch(self, request, call_next):
        if not DASHBOARD_PASSWORD or request.url.path == "/health":
            return await call_next(request)
        auth = request.headers.get("authorization", "")
        if auth.startswith("Basic "):
            try:
                decoded = base64.b64decode(auth[6:]).decode("utf-8")
                pwd = decoded.split(":", 1)[1] if ":" in decoded else ""
                if secrets.compare_digest(pwd.encode(), DASHBOARD_PASSWORD.encode()):
                    return await call_next(request)
            except Exception:
                pass
        return Response("Unauthorized", status_code=401,
                        headers={"WWW-Authenticate": 'Basic realm="Signals"'})


from contextlib import asynccontextmanager


@asynccontextmanager
async def _lifespan(_app):
    await on_startup()
    yield
    try:                                       # on a redeploy Render sends SIGTERM: save the freshest state to Telegram first
        await asyncio.wait_for(state_shutdown_backup(), timeout=20)
    except Exception:
        pass


app = Starlette(
    routes=[
        Route("/", dashboard),
        Route("/api/status", api_status),
        Route("/api/ticks", api_ticks),
        Route("/api/open_debug", api_open_debug),
        Route("/api/tg_test", api_tg_test),
        Route("/api/paper", api_paper),
        Route("/api/paper/config", api_paper_config, methods=["POST"]),
        Route("/api/paper/reset", api_paper_reset, methods=["POST"]),
        Route("/api/futures", api_futures),
        Route("/api/futures/config", api_futures_config, methods=["POST"]),
        Route("/api/hd_forecast", api_hd_forecast),
        Route("/api/live", api_live),
        Route("/api/calib", api_calib),
        Route("/api/forecast_stats", api_forecast_stats),
        Route("/api/signal_cfg", api_signal_cfg, methods=["GET", "POST"]),
        Route("/api/live/arm", api_live_arm, methods=["POST"]),
        Route("/api/smart", api_smart),
        Route("/api/learn", api_learn),
        Route("/health", health),
    ],
    lifespan=_lifespan,
    middleware=[Middleware(PasswordMiddleware)],
)
