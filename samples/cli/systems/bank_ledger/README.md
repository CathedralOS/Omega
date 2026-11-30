# Bank Ledger

A fixed-capacity transaction ledger using a `[i32 in Saturating; 8]` array.
Combines deposit/withdraw operations (withdrawals stored as negatives),
bounds-checked indexed array writes, and a running-balance sum computed from all
slots.

Transactions and expected balance:

```
deposit(500)   -> txns[0] = +500,  cumulative = 500
deposit(200)   -> txns[1] = +200,  cumulative = 700
withdraw(150)  -> txns[2] = -150,  cumulative = 550
deposit(300)   -> txns[3] = +300,  cumulative = 850
withdraw(80)   -> txns[4] = -80,   cumulative = 770
withdraw(700)  -> txns[5] = -700,  cumulative = 70
```

Final balance `500+200-150+300-80-700 = 70`. Exits **70**.

```
omega --target windows_x86_64 --build-dir build samples/cli/systems/bank_ledger/main.omg
./build/omega-program.exe   # exit 70
```

Exercises: `[i32 in Saturating; 8]` fixed array, bounds-checked indexed writes,
const-indexed reads in an arithmetic sum, machine-to-machine call chaining
(`withdraw` calls `deposit`), and `[copy]`.
