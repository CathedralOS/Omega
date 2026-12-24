# Decimal state contract

The program extracts the decimal digits of 999 by repeated subtraction. Each recursive call decreases the remainder. Subtracting 100 and incrementing the hundreds count preserves the bound `embed(rest) + embed(count) * 100 <= 999`. The tens loop uses the same argument with a weight of 10 and a bound of 99. Both loops use trapping arithmetic.

The program returns normally when the tens and units digits are both 9. A different result traps. Run the Linux x86-64 sample gate from the repository root to check package review and compare the native and Psi results.

```sh
./target/release/xtask sample-gate --target linux_x86_64 --no-cache --exact --filter samples/programs/arithmetic/decimal_state_contract
```
