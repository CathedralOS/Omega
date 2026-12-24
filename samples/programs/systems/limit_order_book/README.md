# Limit order book

Run `./target/release/xtask sample-gate --filter samples/programs/systems/limit_order_book --no-cache` to compare native and Psi execution with the same settlement and depth checks.

The book handles a single instrument in whole units and integer cents. Each of twelve slots belongs to one order ID for the session. A scan chooses the best opposite price, then the oldest arrival at that price. Trades clear at the resting price. Limit remainders rest and market remainders expire. Price zero denotes a market order.

A modification specifies the new **open** quantity. A reduction at the same price keeps its place. An increase or price change replaces the open quantity and competes immediately with a new timestamp. The slot keeps its execution history.

The scenario places an older ask in slot 7 ahead of slot 2, then moves it behind slot 2 by increasing its quantity. A repriced ask sweeps a bid and rests. A buy limited to 100 takes two units at 98 and leaves the ask at 102 untouched. A later sell tests price and time priority on the bid side. Borrowed queries check the depth between events. The final audit reconciles each order's entered units against open, removed and filled units and compares both sides' cash and volume.
