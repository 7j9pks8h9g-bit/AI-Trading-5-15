# Що змінено (синхронні ціни з Polymarket)

Polymarket закрив старий публічний стрім цін (RTDS) і віддає ціни Chainlink через PolyBolt
(wss://ws-live-v2.polymarket.com/ws), але тільки з ключами CLOB API.
Без ключів бот не має жодної ціни і пише «Chainlink: немає свіжих цін».

## Виправлення в main.py
1. Ціна береться з PolyBolt (Chainlink, те саме джерело, що на сторінці ринку Polymarket).
2. Після кожного (пере)підключення ціна береться зі snapshot одразу, а не чекає першого тіку.
3. Старий RTDS працює тільки як запасний, поки PolyBolt не віддає ціни, і сам вимикається, коли PolyBolt оживає.
4. На дашборді замість «немає свіжих цін» тепер причина (нема ключів / ключі не прийняті / немає з'єднання).
5. TWAP-підписка без зайвого provider; /health показує feed_ok, feed_problem і яке джерело віддав сервер.
6. CL_FRESH_SEC можна змінити змінною середовища (за замовчуванням 15 с, як було).

## Запуск (Render)
- Build: pip install -r requirements.txt
- Start: uvicorn main:app --host 0.0.0.0 --port $PORT
- Environment: POLYMARKET_API_KEY, POLYMARKET_API_SECRET, POLYMARKET_API_PASSPHRASE (див. .env.example)
- Перевірка: відкрий /health -> "feed_ok": true і "polybolt": {"authed": true}

## Запасне джерело без ключів: Coinbase
Pyth Hermes теж став платним/з ключем (401), тому за замовчуванням вимкнений (PYTH_FALLBACK=true щоб увімкнути).
Поки PolyBolt не працює, бот бере ціни зі спотового фіду Coinbase (BTC, ETH, SOL, XRP, DOGE). BNB і HYPE без ключів ціни не мають.
Це НЕ та сама ціна, що на Polymarket. «Price to beat» бот і далі бере в самого Polymarket.
Вимкнути: COINBASE_FALLBACK=false. Стан: /health -> feed_source.

## BASIS_FIX (коли ціна береться не з PolyBolt)
Open беремо з Polymarket, а поточну ціну Coinbase множимо на (open Polymarket / власна середня Coinbase на старті вікна),
щоб «bps від open» був порівнянний з тим, як рахує Polymarket. Вимкнути: BASIS_FIX=false. Діагностика: /api/open_debug.

## Telegram
Змінні в Render: TELEGRAM_BOT_TOKEN (від @BotFather) і TELEGRAM_CHAT_ID (ваш id; кілька id через кому).
Повідомлення йде в ту саму мить, коли сигнал потрапляє в історію (звичайний і 💎). Перевірка: відкрити /api/tg_test.
Історія: HISTORY_KEEP=200 (лише список і лічильники на дашборді, на сигнали й угоди не впливає).

## Створення ключів CLOB прямо на сервері (без Colab)
У Render додайте змінні MAKE_KEYS=1 і POLYMARKET_PRIVATE_KEY=<приватний ключ>, збережіть (буде перезапуск).
Через ~1-2 хв у Logs з'являться три рядки POLYMARKET_API_KEY / _SECRET / _PASSPHRASE.
Скопіюйте їх у змінні Render, а MAKE_KEYS і POLYMARKET_PRIVATE_KEY видаліть.

## r13: ключі застосовуються автоматично
Після створення ключів (MAKE_KEYS) бот одразу використовує їх у пам'яті й перепідключає PolyBolt, нічого копіювати в Render не треба.
Поки POLYMARKET_PRIVATE_KEY і MAKE_KEYS стоять у Render, ключі створюються заново при кожному старті (результат той самий).
Також значення POLYMARKET_API_* очищаються від пробілів, лапок і переносів рядків.
