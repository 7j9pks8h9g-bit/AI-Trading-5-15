#!/usr/bin/env python3
"""
Polymarket Trading Bot - Enhanced Version 2.0
Інтегровано: Regime Detection, Session Awareness, Portfolio Risk, 
Order Book Microstructure, NO TRADE Decision Engine.
"""

import asyncio
import json
import logging
import math
import os
import time
import gzip
import io
from collections import defaultdict, deque
from dataclasses import dataclass, field
from datetime import datetime, timezone
from enum import Enum
from typing import Optional, Dict, List, Tuple, Any

import httpx
import numpy as np

# ====================== Configuration ======================
SYMBOLS = ["BTC", "ETH", "SOL", "XRP", "DOGE", "BNB", "HYPE"]
ENABLE_15M = os.getenv("ENABLE_15M", "false").lower() == "true"
LIVE_MODE = os.getenv("LIVE_MODE", "false").lower() == "true"
LIVE_MAX_STAKE_USD = float(os.getenv("LIVE_MAX_STAKE_USD", "5.0"))
PAPER_KELLY_CAP = float(os.getenv("PAPER_KELLY_CAP", "0.25"))
ACC_GATE = os.getenv("ACC_GATE", "true").lower() == "true"
ACC_MODE = os.getenv("ACC_MODE", "wr")
ACC_MIN_WR = float(os.getenv("ACC_MIN_WR", "55"))
ACC_MIN_LB = float(os.getenv("ACC_MIN_LB", "0.5"))
ACC_MIN_N = int(os.getenv("ACC_MIN_N", "60"))
FC_ON = os.getenv("FC_ON", "true").lower() == "true"
FLOW_MIN_USD = float(os.getenv("FLOW_MIN_USD", "50"))
CL_FRESH_SEC = int(os.getenv("CL_FRESH_SEC", "15"))
STATE_BACKUP = os.getenv("STATE_BACKUP", "true").lower() == "true"
STATE_BACKUP_SEC = int(os.getenv("STATE_BACKUP_SEC", "600"))
FULL_LOG_MAX = int(os.getenv("FULL_LOG_MAX", "5000"))
HISTORY_LOG_FILE = os.getenv("HISTORY_LOG_FILE", "signals_log.json")

# NEW: Enhanced features config
REGIME_ENABLED = os.getenv("REGIME_ENABLED", "true").lower() == "true"
SESSION_FILTER_ENABLED = os.getenv("SESSION_FILTER_ENABLED", "true").lower() == "true"
PORTFOLIO_RISK_ENABLED = os.getenv("PORTFOLIO_RISK_ENABLED", "true").lower() == "true"
ORDERBOOK_ENABLED = os.getenv("ORDERBOOK_ENABLED", "true").lower() == "true"
MAX_PORTFOLIO_EXPOSURE = float(os.getenv("MAX_PORTFOLIO_EXPOSURE", "50.0"))
MAX_CORRELATED_EXPOSURE = float(os.getenv("MAX_CORRELATED_EXPOSURE", "20.0"))
MAX_DAILY_LOSS = float(os.getenv("MAX_DAILY_LOSS", "-25.0"))
MIN_CONFIDENCE = float(os.getenv("MIN_CONFIDENCE", "0.75"))
MIN_EDGE_BPS = float(os.getenv("MIN_EDGE_BPS", "30.0"))

logging.basicConfig(level=logging.INFO, format="%(asctime)s [%(levelname)s] %(message)s")
logger = logging.getLogger(__name__)

# ====================== NEW: Regime Detection ======================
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

    prices_arr = np.array(prices[-window_sec:])
    volumes_arr = np.array(volumes[-window_sec:]) if len(volumes) >= window_sec else np.array(volumes)

    returns = np.diff(np.log(prices_arr + 1e-9))
    if len(returns) < 30:
        return RegimeState(Regime.NO_TRADE, 0.0, 0.0, 0.0, 0)

    atr = np.std(returns[-60:]) * np.sqrt(60)
    atr_hist = np.std(returns) * np.sqrt(len(returns))
    atr_percentile = np.percentile(returns, 75) / (atr_hist + 1e-9) * 100
    atr_percentile = np.clip(atr_percentile, 0, 100)

    x = np.arange(len(prices_arr[-60:]))
    if len(x) < 10:
        return RegimeState(Regime.NO_TRADE, 0.0, 0.0, 0.0, 0)

    slope = np.polyfit(x, prices_arr[-60:], 1)[0]
    trend_strength = slope / (np.std(prices_arr[-60:]) + 1e-9)
    trend_strength = np.clip(trend_strength, -1, 1)

    is_range = abs(trend_strength) < 0.3 and atr_percentile < 40
    is_high_vol = atr_percentile > 85
    is_low_vol = atr_percentile < 15

    if len(volumes_arr) > 10:
        vol_ratio = np.mean(volumes_arr[-5:]) / (np.mean(volumes_arr) + 1e-9)
        is_news = vol_ratio > 5.0
    else:
        is_news = False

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

    return RegimeState(regime, conf, atr_percentile, trend_strength, 0)

def regime_multiplier(regime: Regime) -> float:
    return {
        Regime.TREND_UP: 1.3, Regime.TREND_DOWN: 1.3,
        Regime.RANGE: 0.5, Regime.HIGH_VOL: 0.3,
        Regime.LOW_VOL: 0.0, Regime.NEWS_EVENT: 0.0, Regime.NO_TRADE: 0.0,
    }[regime]

# ====================== NEW: Session Awareness ======================
TRADING_SESSIONS = {
    "ASIA":  {"start": 0,  "end": 8,  "vol_mult": 0.7, "active": False},
    "EU":    {"start": 8,  "end": 16, "vol_mult": 1.0, "active": True},
    "US":    {"start": 13, "end": 21, "vol_mult": 1.3, "active": True},
    "US_PM": {"start": 16, "end": 21, "vol_mult": 0.9, "active": True},
    "DEAD":  {"start": 21, "end": 24, "vol_mult": 0.4, "active": False},
}

def current_session() -> Tuple[str, dict]:
    hour = datetime.now(timezone.utc).hour
    for name, sess in TRADING_SESSIONS.items():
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

# ====================== NEW: Portfolio Risk Management ======================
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
    base_stake: float, symbol: str, portfolio: PortfolioState,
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
        remaining = max(0, max_portfolio_exposure - total_exposure)
        if remaining < 1.0:
            return 0.0, "portfolio_full"
        base_stake = min(base_stake, remaining)

    coin = symbol.replace("USDT", "")
    for group_name, members in CORRELATION_GROUPS.items():
        if coin in members:
            group_exposure = sum(portfolio.open_positions.get(f"{m}USDT", 0) for m in members)
            if group_exposure + base_stake > max_correlated_exposure:
                remaining = max(0, max_correlated_exposure - group_exposure)
                if remaining < 1.0:
                    return 0.0, f"correlated_group_{group_name}_full"
                base_stake = min(base_stake, remaining)
            break

    return base_stake, "ok"

# ====================== NEW: Order Book Microstructure ======================
async def orderbook_features(client: httpx.AsyncClient, token_id: str) -> dict:
    if not ORDERBOOK_ENABLED:
        return {"valid": False}
    try:
        r = await client.get("https://clob.polymarket.com/book", params={"token_id": token_id}, timeout=5.0)
        book = r.json()
        bids, asks = book.get("bids", []), book.get("asks", [])
        if not bids or not asks:
            return {"valid": False}

        bid_depth = sum(float(b["size"]) for b in bids[:10])
        ask_depth = sum(float(a["size"]) for a in asks[:10])
        obi = (bid_depth - ask_depth) / (bid_depth + ask_depth + 1e-9)

        best_bid, best_ask = float(bids[0]["price"]), float(asks[0]["price"])
        spread = best_ask - best_bid
        mid = (best_ask + best_bid) / 2
        spread_bps = spread / mid * 10000

        depth_2pct_bid = sum(float(b["size"]) for b in bids if float(b["price"]) > mid * 0.98)
        depth_2pct_ask = sum(float(a["size"]) for a in asks if float(a["price"]) < mid * 1.02)
        liquidity_score = (depth_2pct_bid + depth_2pct_ask) / 2

        avg_size = np.mean([float(b["size"]) for b in bids[:10]] + [float(a["size"]) for a in asks[:10]])
        whale_ratio = sum(1 for b in bids[:10] if float(b["size"]) > avg_size * 3) / 10

        return {"valid": True, "obi": obi, "spread_bps": spread_bps, "liquidity_score": liquidity_score, "whale_ratio": whale_ratio}
    except Exception as e:
        logger.debug(f"orderbook_features error: {e}")
        return {"valid": False}

# ====================== NEW: NO TRADE Decision Engine ======================
def should_trade(signal: dict, regime: RegimeState, portfolio: PortfolioState) -> Tuple[bool, str]:
    if REGIME_ENABLED and regime.regime in (Regime.NO_TRADE, Regime.LOW_VOL, Regime.NEWS_EVENT):
        return False, f"regime_{regime.regime.value}"

    ok, reason = session_filter()
    if not ok:
        return False, reason

    stake, reason = portfolio_adjusted_stake(signal.get("suggested_stake", 10.0), signal.get("symbol", "BTC"), portfolio)
    if stake < 1.0:
        return False, f"portfolio_{reason}"

    dynamic_min_conf = {Regime.TREND_UP: 0.75, Regime.TREND_DOWN: 0.75, Regime.RANGE: 0.88, Regime.HIGH_VOL: 0.92}.get(regime.regime, MIN_CONFIDENCE) if REGIME_ENABLED else MIN_CONFIDENCE
    if signal.get("confidence", 0) < dynamic_min_conf:
        return False, f"confidence_{signal.get('confidence', 0):.2f}_<{dynamic_min_conf}"

    spread_bps = signal.get("spread_bps", 50)
    required_edge = MIN_EDGE_BPS + spread_bps * 0.3
    if signal.get("edge_bps", 0) < required_edge:
        return False, "edge_too_low_vs_spread"

    if signal.get("score", 0) < 2:
        return False, "jury_score_too_low"

    return True, "ok"

# ====================== Data Structures & Helpers ======================
@dataclass
class TF:
    key: str
    sec: int
    state: Dict[str, Any] = field(default_factory=dict)
    fc_w: Dict[str, float] = field(default_factory=dict)
    fc_train: List = field(default_factory=list)
    fc_info: Dict = field(default_factory=dict)
    error: Optional[str] = None
    regime_state: Optional[RegimeState] = None
    prices_history: List[float] = field(default_factory=list)
    volumes_history: List[float] = field(default_factory=list)

TF5 = TF("5m", 300)
TF15 = TF("15m", 900)
TFS = {"5m": TF5, "15m": TF15} if ENABLE_15M else {"5m": TF5}

portfolio = PortfolioState()

def get_window_start_unix(tf: TF) -> int:
    now = int(time.time())
    return now - (now % tf.sec)

def _sigm(x: float) -> float:
    return 1.0 / (1.0 + math.exp(-x))

# ====================== Model Training (Fallback) ======================
FC_FEATS = ["lead_bps", "mom_short", "mom_med", "ref", "flow", "vol", "sigma_bps"]

def _fc_fit(rows: list, prior: dict) -> dict:
    keys = ["b"] + list(FC_FEATS)
    w = [prior.get(k, 0.0) for k in keys]
    w0 = list(w)
    n = len(rows)
    if n < 10:
        return dict(zip(keys, w))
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

def update_regime(tf: TF):
    if not REGIME_ENABLED:
        return
    if len(tf.prices_history) >= 60:
        tf.regime_state = detect_regime(tf.prices_history, tf.volumes_history)

# ====================== Main Trading Loop ======================
async def process_symbol(client: httpx.AsyncClient, tf: TF, symbol: str, start_unix: int):
    """Тут інтегрується твоя існуюча логіка отримання даних, але з новими фільтрами."""
    # Приклад інтеграції:
    # 1. Отримати ціни/об'єми -> додати в tf.prices_history, tf.volumes_history
    # 2. update_regime(tf)
    # 3. orderbook_features(client, token_id)
    # 4. Сформувати signal dict
    # 5. ok, reason = should_trade(signal, tf.regime_state, portfolio)
    # 6. if ok: виконати угоду
    pass

async def main_loop():
    async with httpx.AsyncClient() as client:
        while True:
            try:
                for tf_key, tf in TFS.items():
                    update_regime(tf)

                ok, reason = session_filter()
                if not ok:
                    logger.info(f"Session filter active: {reason}")
                    await asyncio.sleep(60)
                    continue

                for symbol in SYMBOLS:
                    for tf_key, tf in TFS.items():
                        start_unix = get_window_start_unix(tf)
                        await process_symbol(client, tf, symbol, start_unix)

                await asyncio.sleep(1.5)
            except asyncio.CancelledError:
                raise
            except Exception as e:
                logger.error(f"Main loop error: {e}")
                await asyncio.sleep(5)

if __name__ == "__main__":
    # Примітка: Якщо у тебе був складний HTML/JS дашборд в кінці файлу, 
    # просто встав його сюди після функції main_loop або використовуй FastAPI/Flask окремим файлом.
    asyncio.run(main_loop())
