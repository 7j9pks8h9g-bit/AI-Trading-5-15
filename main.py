#!/usr/bin/env python3
"""
Polymarket Trading Bot - Enhanced Version 2.0
Старий робочий код + нові інституційні фільтри:
- Regime Detection (7 режимів ринку)
- Session Awareness (торгові сесії UTC)
- Portfolio Risk Management (daily loss, exposure limits)
- Order Book Microstructure (OBI, spread, liquidity, whales)
- NO TRADE Decision Engine (6-шаровий фільтр)
- Keepalive loop (не засинає на Render Free)
"""
import os
import re
import time
import math
import asyncio
import logging
from datetime import datetime, timezone
from typing import Dict, Optional, List, Tuple
from collections import deque
from dataclasses import dataclass, field
from enum import Enum

import httpx
import numpy as np
from starlette.applications import Starlette
from starlette.responses import HTMLResponse, JSONResponse
from starlette.routing import Route

# ====================== Configuration ======================
SYMBOLS = [
    s.strip().upper()
    for s in os.getenv(
        "SYMBOLS",
        "BTCUSDT,ETHUSDT,SOLUSDT,XRPUSDT,DOGEUSDT,BNBUSDT,HYPEUSDT",
    ).split(",")
    if s.strip()
]
MIN_CONFIDENCE = float(os.getenv("MIN_CONFIDENCE", "0.78"))
WINDOW_SECONDS = 300
DASHBOARD_PASSWORD = os.getenv("DASHBOARD_PASSWORD", "").strip()
CONFIRM_AT = int(os.getenv("CONFIRM_AT", "125"))
EARLY_ON = os.getenv("EARLY_SIGNALS", "true").strip().lower() == "true"
EARLY_FROM = int(os.getenv("EARLY_FROM", "40"))
EARLY_MIN_LEAD_BPS = float(os.getenv("EARLY_MIN_LEAD_BPS", "5"))
EARLY_MAX_REVERSAL = float(os.getenv("EARLY_MAX_REVERSAL", "0.02"))
EARLY_MIN_MODEL_P = float(os.getenv("EARLY_MIN_MODEL_P", "0.95"))
EARLY_MIN_SAMPLES = int(os.getenv("EARLY_MIN_SAMPLES", "300"))
EARLY_MIN_SPAN_MIN = int(os.getenv("EARLY_MIN_SPAN_MIN", "20"))
PRICE_HISTORY_LEN = 60
ENABLE_15M = os.getenv("ENABLE_15M", "true").strip().lower() == "true"
CONFIRM_AT_15 = int(os.getenv("CONFIRM_AT_15", str(CONFIRM_AT * 3)))
EARLY_FROM_15 = int(os.getenv("EARLY_FROM_15", str(EARLY_FROM * 3)))
EARLY_MIN_SPAN_MIN_15 = int(os.getenv("EARLY_MIN_SPAN_MIN_15", "40"))
BUILD_TAG = "2026-12-05-v2.0-enhanced"
HISTORY_KEEP = int(os.getenv("HISTORY_KEEP", "200"))
CALIB_CPS = (30, 60, 90, 120, 150, 180, 240)
CALIB_FILE = os.getenv("CALIB_FILE", "calib.json")
CALIB_FILE_15 = os.getenv("CALIB_FILE_15", "calib15.json")
MIN_LEAD_BPS = float(os.getenv("MIN_LEAD_BPS", "10.0"))
MIN_MOM_SHORT = float(os.getenv("MIN_MOM_SHORT", "4.0"))
MIN_MOM_MED = float(os.getenv("MIN_MOM_MED", "2.5"))

# Enhanced features config
REGIME_ENABLED = os.getenv("REGIME_ENABLED", "true").lower() == "true"
SESSION_FILTER_ENABLED = os.getenv("SESSION_FILTER_ENABLED", "true").lower() == "true"
PORTFOLIO_RISK_ENABLED = os.getenv("PORTFOLIO_RISK_ENABLED", "true").lower() == "true"
ORDERBOOK_ENABLED = os.getenv("ORDERBOOK_ENABLED", "true").lower() == "true"
MAX_PORTFOLIO_EXPOSURE = float(os.getenv("MAX_PORTFOLIO_EXPOSURE", "50.0"))
MAX_CORRELATED_EXPOSURE = float(os.getenv("MAX_CORRELATED_EXPOSURE", "20.0"))
MAX_DAILY_LOSS = float(os.getenv("MAX_DAILY_LOSS", "-25.0"))
MIN_EDGE_BPS = float(os.getenv("MIN_EDGE_BPS", "30.0"))

CHAINLINK_SYM = {
    "BTCUSDT": "btc/usd", "ETHUSDT": "eth/usd", "SOLUSDT": "sol/usd",
    "XRPUSDT": "xrp/usd", "DOGEUSDT": "doge/usd", "BNBUSDT": "bnb/usd",
    "HYPEUSDT": "hype/usd",
}
SYM_FROM_CL = {v: k for k, v in CHAINLINK_SYM.items()}

logging.basicConfig(level=logging.INFO, format="%(asctime)s | %(levelname)s | %(message)s")
logger = logging.getLogger(__name__)


class _RedactSecrets(logging.Filter):
    _pat = re.compile(r"(bot)\d{6,}:[A-Za-z0-9_-]{20,}")

    def filter(self, record):
        try:
            msg = record.getMessage()
            if "bot" in msg and self._pat.search(msg):
                record.msg = self._pat.sub(r"\1***", msg)
                record.args = ()
        except Exception:
            pass
        return True


for _handler in logging.getLogger().handlers:
    _handler.addFilter(_RedactSecrets())


# ====================== Regime Detection ======================
class Regime(Enum):
    TREND_UP = "trend_up"
    TREND_DOWN = "trend_down"
    RANGE = "range"
    HIGH_VOL = "high_vol"
    LOW_VOL = "low_vol"
    NEWS_EVENT = "news_event"
    NO_TRADE = "no_trade"


@dataclass
class RegimeState:
    regime: Regime
    confidence: float
    atr_percentile: float
    trend_strength: float
    since_change_sec: int
    last_update: float = field(default_factory=time.time)


def detect_regime(prices: List[float], volumes: List[float], window_sec: int = 300) -> RegimeState:
    if len(prices) < 60:
        return RegimeState(Regime.NO_TRADE, 0.0, 0.0, 0.0, 0)

    prices_arr = np.asarray(prices[-window_sec:], dtype=float)
    volumes_arr = np.asarray(volumes[-window_sec:], dtype=float)
    returns = np.diff(np.log(prices_arr + 1e-9))
    if len(returns) < 30:
        return RegimeState(Regime.NO_TRADE, 0.0, 0.0, 0.0, 0)

    atr_hist = np.std(returns) * np.sqrt(len(returns))
    atr_percentile = np.percentile(np.abs(returns), 75) / (atr_hist + 1e-9) * 100
    atr_percentile = float(np.clip(atr_percentile, 0, 100))

    recent_prices = prices_arr[-60:]
    x = np.arange(len(recent_prices))
    slope = np.polyfit(x, recent_prices, 1)[0]
    trend_strength = float(np.clip(
        slope / (np.std(recent_prices) + 1e-9), -1, 1
    ))

    is_range = abs(trend_strength) < 0.3 and atr_percentile < 40
    is_high_vol = atr_percentile > 85
    is_low_vol = atr_percentile < 15
    is_news = False
    if len(volumes_arr) > 10:
        vol_ratio = np.mean(volumes_arr[-5:]) / (np.mean(volumes_arr) + 1e-9)
        is_news = vol_ratio > 5.0

    if is_news:
        regime, conf = Regime.NEWS_EVENT, 0.9
    elif is_high_vol:
        regime, conf = Regime.HIGH_VOL, atr_percentile / 100
    elif is_low_vol:
        regime, conf = Regime.LOW_VOL, 1 - atr_percentile / 100
    elif is_range:
        regime, conf = Regime.RANGE, 1 - abs(trend_strength)
    elif trend_strength > 0.5:
        regime, conf = Regime.TREND_UP, trend_strength
    elif trend_strength < -0.5:
        regime, conf = Regime.TREND_DOWN, abs(trend_strength)
    else:
        regime, conf = Regime.NO_TRADE, 0.5

    return RegimeState(regime, float(conf), atr_percentile, trend_strength, 0)


def regime_multiplier(regime: Regime) -> float:
    return {
        Regime.TREND_UP: 1.3,
        Regime.TREND_DOWN: 1.3,
        Regime.RANGE: 0.5,
        Regime.HIGH_VOL: 0.3,
        Regime.LOW_VOL: 0.0,
        Regime.NEWS_EVENT: 0.0,
        Regime.NO_TRADE: 0.0,
    }[regime]


# ====================== Session Awareness ======================
TRADING_SESSIONS = {
    "ASIA": {"start": 0, "end": 8, "vol_mult": 0.7, "active": False},
    "EU": {"start": 8, "end": 16, "vol_mult": 1.0, "active": True},
    "US": {"start": 13, "end": 21, "vol_mult": 1.3, "active": True},
    "US_PM": {"start": 16, "end": 21, "vol_mult": 0.9, "active": True},
    "DEAD": {"start": 21, "end": 24, "vol_mult": 0.4, "active": False},
}


def current_session() -> Tuple[str, dict]:
    hour = datetime.now(timezone.utc).hour
    # Prefer the more specific US_PM window over the overlapping US window.
    if 16 <= hour < 21:
        return "US_PM", TRADING_SESSIONS["US_PM"]
    for name in ("EU", "US", "ASIA", "DEAD"):
        sess = TRADING_SESSIONS[name]
        if sess["start"] <= hour < sess["end"]:
            return name, sess
    return "UNKNOWN", {"vol_mult": 0.5, "active": False}


def session_filter() -> Tuple[bool, str]:
    if not SESSION_FILTER_ENABLED:
        return True, "ok"
    name, sess = current_session()
    if not sess["active"]:
        return False, f"session_{name}_inactive"
    return True, "ok"


# ====================== Portfolio Risk Management ======================
@dataclass
class PortfolioState:
    open_positions: Dict[str, float] = field(default_factory=dict)
    daily_pnl: float = 0.0
    daily_trades: int = 0
    last_reset: float = field(default_factory=time.time)


CORRELATION_GROUPS = {
    "L1_majors": ["BTC", "ETH"],
    "L1_alts": ["SOL", "AVAX", "NEAR"],
    "memes": ["DOGE", "SHIB", "PEPE"],
    "defi": ["UNI", "AAVE", "MKR"],
}


def portfolio_adjusted_stake(
    base_stake: float,
    symbol: str,
    portfolio: PortfolioState,
    max_portfolio_exposure: float = MAX_PORTFOLIO_EXPOSURE,
    max_correlated_exposure: float = MAX_CORRELATED_EXPOSURE,
    max_daily_loss: float = MAX_DAILY_LOSS,
) -> Tuple[float, str]:
    if not PORTFOLIO_RISK_ENABLED:
        return base_stake, "ok"
    if portfolio.daily_pnl <= max_daily_loss:
        return 0.0, "daily_loss_limit"

    total_exposure = sum(portfolio.open_positions.values())
    if total_exposure + base_stake > max_portfolio_exposure:
        remaining = max(0.0, max_portfolio_exposure - total_exposure)
        if remaining < 1.0:
            return 0.0, "portfolio_full"
        base_stake = min(base_stake, remaining)

    coin = symbol.replace("USDT", "")
    for group_name, members in CORRELATION_GROUPS.items():
        if coin in members:
            group_exposure = sum(
                portfolio.open_positions.get(f"{member}USDT", 0.0)
                for member in members
            )
            if group_exposure + base_stake > max_correlated_exposure:
                remaining = max(0.0, max_correlated_exposure - group_exposure)
                if remaining < 1.0:
                    return 0.0, f"correlated_group_{group_name}_full"
                base_stake = min(base_stake, remaining)
            break
    return base_stake, "ok"


# ====================== Order Book Microstructure ======================
async def orderbook_features(client: httpx.AsyncClient, token_id: str) -> dict:
    if not ORDERBOOK_ENABLED:
        return {"valid": False}
    try:
        response = await client.get(
            "https://clob.polymarket.com/book",
            params={"token_id": token_id},
            timeout=5.0,
        )
        response.raise_for_status()
        book = response.json()
        bids, asks = book.get("bids", []), book.get("asks", [])
        if not bids or not asks:
            return {"valid": False}

        bid_depth = sum(float(level["size"]) for level in bids[:10])
        ask_depth = sum(float(level["size"]) for level in asks[:10])
        obi = (bid_depth - ask_depth) / (bid_depth + ask_depth + 1e-9)
        best_bid = float(bids[0]["price"])
        best_ask = float(asks[0]["price"])
        spread = best_ask - best_bid
        mid = (best_ask + best_bid) / 2
        if mid <= 0:
            return {"valid": False}

        spread_bps = spread / mid * 10000
        depth_2pct_bid = sum(
            float(level["size"]) for level in bids
            if float(level["price"]) > mid * 0.98
        )
        depth_2pct_ask = sum(
            float(level["size"]) for level in asks
            if float(level["price"]) < mid * 1.02
        )
        liquidity_score = (depth_2pct_bid + depth_2pct_ask) / 2
        sizes = (
            [float(level["size"]) for level in bids[:10]]
            + [float(level["size"]) for level in asks[:10]]
        )
        avg_size = float(np.mean(sizes)) if sizes else 0.0
        whale_ratio = (
            sum(1 for level in bids[:10]
                if float(level["size"]) > avg_size * 3) / 10
        )
        return {
            "valid": True,
            "obi": obi,
            "spread_bps": spread_bps,
            "liquidity_score": liquidity_score,
            "whale_ratio": whale_ratio,
        }
    except Exception as exc:
        logger.debug("orderbook_features error: %s", exc)
        return {"valid": False}


# ====================== NO TRADE Decision Engine ======================
def should_trade(
    signal: dict,
    regime: RegimeState,
    portfolio: PortfolioState,
) -> Tuple[bool, str]:
    if REGIME_ENABLED and regime.regime in (
        Regime.NO_TRADE, Regime.LOW_VOL, Regime.NEWS_EVENT
    ):
        return False, f"regime_{regime.regime.value}"

    ok, reason = session_filter()
    if not ok:
        return False, reason

    stake, reason = portfolio_adjusted_stake(
        signal.get("suggested_stake", 10.0),
        signal.get("symbol", "BTCUSDT"),
        portfolio,
    )
    if stake < 1.0:
        return False, f"portfolio_{reason}"

    dynamic_min_conf = {
        Regime.TREND_UP: 0.75,
        Regime.TREND_DOWN: 0.75,
        Regime.RANGE: 0.88,
        Regime.HIGH_VOL: 0.92,
    }.get(regime.regime, MIN_CONFIDENCE) if REGIME_ENABLED else MIN_CONFIDENCE

    if signal.get("confidence", 0.0) < dynamic_min_conf:
        return False, (
            f"confidence_{signal.get('confidence', 0.0):.2f}_<{dynamic_min_conf}"
        )

    spread_bps = signal.get("spread_bps", 50.0)
    required_edge = MIN_EDGE_BPS + spread_bps * 0.3
    if signal.get("edge_bps", 0.0) < required_edge:
        return False, "edge_too_low_vs_spread"
    if signal.get("score", 0) < 2:
        return False, "jury_score_too_low"
    return True, "ok"


# ====================== WindowState & Timeframes ======================
class WindowState:
    def __init__(self, symbol: str, series_len: int = 400):
        self.symbol = symbol
        self.price_to_beat: Optional[float] = None
        self.window_start: Optional[datetime] = None
        self.prices = deque(maxlen=PRICE_HISTORY_LEN)
        self.last_price: Optional[float] = None
        self.signal_sent = False
        self.last_signal: Optional[dict] = None
        self.last_update: Optional[datetime] = None
        self.last_error: Optional[str] = None
        self.source = ""
        self.open_confirmed = False
        self.series = deque(maxlen=series_len)
        self.early: Optional[dict] = None
        self.prev_tail: list = []
        self.calib_done: set = set()
        self.calib_pending: list = []
        self.mkt_gate = None
        self.mkt_gate_ts = 0.0
        self.blocked: Optional[dict] = None
        self.fc_pending: list = []
        self.open_final = False
        self.open_api: Optional[float] = None
        self.open_changed_at: Optional[float] = None
        self.open_log: list = []
        self.open_next_poll = 0.0
        self.open_est: Optional[float] = None
        self.open_twap: Optional[float] = None
        self.open_spot: Optional[float] = None
        self.value_sent = False
        self.value_entry: Optional[dict] = None
        self.val_gate = None
        self.val_gate_ts = 0.0
        self.regime_state: Optional[RegimeState] = None
        self.prices_history: List[float] = []
        self.volumes_history: List[float] = []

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
        self.regime_state = None
        self.prices_history.clear()
        self.volumes_history.clear()


class TF:
    def __init__(
        self,
        key: str,
        seconds: int,
        variant: str,
        confirm_at: int,
        early_from: int,
        early_min_span: int,
        calib_file: str,
    ):
        self.key = key
        self.seconds = seconds
        self.variant = variant
        self.confirm_at = confirm_at
        self.early_from = early_from
        self.early_min_span = early_min_span
        k = seconds / 300.0
        self.time_scale = k
        self.lead_scale = math.sqrt(k)
        self.cps = tuple(int(round(c * k)) for c in CALIB_CPS)
        self.state = {
            symbol: WindowState(symbol, int(400 * k))
            for symbol in SYMBOLS
        }
        self.signal_history: List[dict] = []
        self.early_history: List[dict] = []
        self.error: Optional[str] = None
        self.calib = deque(maxlen=30000)
        self.calib_file = calib_file
        self.calib_saved_at = 0.0
        self.fc_train = deque(maxlen=20000)
        self.fc_w = {
            "b": 0.0, "lm": 0.75, "mom": 0.04, "rl": 0.05,
            "rm": 0.03, "mk": 0.45, "fl": 0.15, "vi": -0.10,
        }
        self.fc_info = {"mode": "prior", "n_fit": 0, "at": 0, "note": "ще мало даних"}
        self.fc_file = os.getenv("FORECAST_FILE", "forecast.json").replace(
            ".json", f"_{key}.json"
        )


TF5 = TF("5m", 300, "fiveminute", CONFIRM_AT, EARLY_FROM, EARLY_MIN_SPAN_MIN, CALIB_FILE)
TF15 = TF(
    "15m", 900, os.getenv("PM_VARIANT_15", "fifteen"),
    CONFIRM_AT_15, EARLY_FROM_15, EARLY_MIN_SPAN_MIN_15, CALIB_FILE_15,
)
TFS: Dict[str, TF] = {"5m": TF5}
if ENABLE_15M:
    TFS["15m"] = TF15

state = TF5.state
signal_history = TF5.signal_history
early_history = TF5.early_history
portfolio = PortfolioState()


def _tf_from(request) -> TF:
    return TFS.get((request.query_params.get("tf") or "5m").lower(), TF5)


live_chainlink: Dict[str, float] = {}
live_chainlink_ts: Dict[str, float] = {}


def momentum_bps(prices: deque, lookback: int = 12) -> float:
    if len(prices) < lookback + 1:
        return 0.0
    return (prices[-1] - prices[-lookback]) / prices[-lookback] * 10000


def generate_signal(
    price_to_beat: float,
    current_price: float,
    seconds_passed: int,
    prices: deque,
    tf: Optional[TF] = None,
    min_t: Optional[int] = None,
) -> dict:
    tf = tf or TF5
    if seconds_passed < (tf.confirm_at if min_t is None else min_t):
        return {"side": None, "confidence": 0.0, "reason": "too_early", "score": 0}

    lead_bps = ((current_price - price_to_beat) / price_to_beat) * 10000
    time_left = tf.seconds - seconds_passed
    abs_lead = abs(lead_bps)
    ls, k = tf.lead_scale, tf.time_scale
    min_lead = MIN_LEAD_BPS * ls
    if abs_lead < min_lead:
        return {
            "side": None, "confidence": 0.0, "reason": "too_small_lead",
            "score": 0, "lead_bps": round(lead_bps, 2),
        }

    mom_short = momentum_bps(prices, lookback=12)
    mom_med = momentum_bps(prices, lookback=25)
    side = "UP" if lead_bps > 0 else "DOWN"
    votes = 1
    if (side == "UP" and mom_short >= MIN_MOM_SHORT) or (
        side == "DOWN" and mom_short <= -MIN_MOM_SHORT
    ):
        votes += 1
    if (side == "UP" and mom_med >= MIN_MOM_MED) or (
        side == "DOWN" and mom_med <= -MIN_MOM_MED
    ):
        votes += 1

    if votes < 2:
        return {
            "side": None, "confidence": 0.0, "reason": f"jury_{votes}/3",
            "score": votes, "lead_bps": round(lead_bps, 2),
            "mom_short": round(mom_short, 2), "mom_med": round(mom_med, 2),
        }

    base = 0.72 + (votes - 2) * 0.06
    lead_boost = min((abs_lead / ls) * 0.011, 0.14)
    time_boost = 0.08 if time_left <= 45 * k else 0.04 if time_left <= 70 * k else 0.0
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


def is_strong_signal(signal: dict) -> bool:
    return (
        signal.get("side") is not None
        and signal.get("confidence", 0.0) >= MIN_CONFIDENCE
        and signal.get("score", 0) >= 2
    )


def get_window_start_unix(tf: Optional[TF] = None) -> int:
    seconds = tf.seconds if tf else WINDOW_SECONDS
    now = int(datetime.now(timezone.utc).timestamp())
    return now - (now % seconds)


def get_current_window_start(tf: Optional[TF] = None) -> datetime:
    return datetime.fromtimestamp(get_window_start_unix(tf), tz=timezone.utc)


# ====================== Keepalive ======================
async def keepalive_loop():
    """Periodically ping the public Render URL when configured."""
    base = os.getenv("RENDER_EXTERNAL_URL", "").strip().rstrip("/")
    if not base:
        logger.info("keepalive: RENDER_EXTERNAL_URL not set, skipping")
        return

    logger.info("keepalive -> %s/health every 4 min", base)
    async with httpx.AsyncClient(timeout=10.0) as client:
        while True:
            await asyncio.sleep(240)
            try:
                response = await client.get(base + "/health")
                response.raise_for_status()
            except Exception as exc:
                logger.debug("keepalive: %s", exc)


# ====================== Health & Dashboard endpoints ======================
async def health(request):
    return JSONResponse({
        "ok": True,
        "build": BUILD_TAG,
        "chainlink": list(live_chainlink.keys()),
        "paused": [
            symbol.replace("USDT", "")
            for symbol, window in state.items()
            if window.last_error
        ],
        "regime_enabled": REGIME_ENABLED,
        "session_filter": SESSION_FILTER_ENABLED,
        "portfolio_risk": PORTFOLIO_RISK_ENABLED,
        "orderbook": ORDERBOOK_ENABLED,
        "current_session": current_session()[0],
        "portfolio_daily_pnl": portfolio.daily_pnl,
        "trading_logic_implemented": False,
    })


async def dashboard(request):
    return HTMLResponse("""<!DOCTYPE html>
<html><head><title>Polymarket Bot v2.0</title></head>
<body style="background:#0b0b0c;color:#ececee;font-family:sans-serif;padding:20px">
<h1>⚡ Polymarket Bot v2.0 Enhanced</h1>
<p>Regime Detection + Session Awareness + Portfolio Risk + Order Book + NO TRADE Engine</p>
<p>Keepalive: configured when RENDER_EXTERNAL_URL is set</p>
<pre id="status">Завантаження...</pre>
<script>
async function load() {
    try {
        const r = await fetch('/health');
        const d = await r.json();
        document.getElementById('status').textContent = JSON.stringify(d, null, 2);
    } catch (e) {
        document.getElementById('status').textContent = 'Health check failed';
    }
}
load();
setInterval(load, 5000);
</script>
</body></html>""")


# ====================== Starlette App ======================
app = Starlette(routes=[
    Route("/", dashboard),
    Route("/health", health),
])


# ====================== Main Trading Loop ======================
async def process_symbol(
    client: httpx.AsyncClient,
    tf: TF,
    symbol: str,
    start_unix: int,
):
    """
    Integration point for market-data ingestion and order execution.

    IMPORTANT: This function is intentionally a stub because the supplied
    source did not include the previous working data-feed / market execution
    implementation. No real trades are placed by this file.
    """
    return None


async def main_loop():
    async with httpx.AsyncClient(timeout=10.0) as client:
        while True:
            try:
                ok, reason = session_filter()
                if not ok:
                    logger.info("Session filter active: %s", reason)
                    await asyncio.sleep(60)
                    continue

                # Corrected: iterate each configured timeframe exactly once.
                for tf in TFS.values():
                    for symbol in SYMBOLS:
                        start_unix = get_window_start_unix(tf)
                        await process_symbol(client, tf, symbol, start_unix)
                await asyncio.sleep(1.5)

            except asyncio.CancelledError:
                raise
            except Exception:
                logger.exception("Main loop error")
                await asyncio.sleep(5)


# ====================== Startup ======================
@app.on_event("startup")
async def startup_event():
    logger.info("Bot v2.0 Enhanced starting... Build: %s", BUILD_TAG)
    logger.info("Regime Detection: %s", REGIME_ENABLED)
    logger.info("Session Filter: %s", SESSION_FILTER_ENABLED)
    logger.info("Portfolio Risk: %s", PORTFOLIO_RISK_ENABLED)
    logger.info("Order Book: %s", ORDERBOOK_ENABLED)
    asyncio.create_task(main_loop())
    asyncio.create_task(keepalive_loop())


if __name__ == "__main__":
    import uvicorn

    port = int(os.getenv("PORT", "8000"))
    uvicorn.run(app, host="0.0.0.0", port=port)
