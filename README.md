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

## Pyth (без ключів)
Поки PolyBolt не працює (немає/невірні ключі), бот бере ціни з публічного Pyth Hermes. Це інший оракл, ніж Chainlink,
тому ціна може трохи відрізнятись від Polymarket. «Price to beat» бот і далі бере в самого Polymarket.
Вимкнути: PYTH_FALLBACK=false. Стан: /health -> "pyth". Коли PolyBolt оживає, Pyth сам вимикається.
