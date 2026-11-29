# Non-Zero Divisor Domain

A case payload carries a predicate domain through a division. The probe has no
standard-library dependency.

- `domain i32::NonZero requires self != 0` — a predicate
  domain, not an interval: `NonZero` excludes one value from the
  middle of i32, so no bounded carrier represents it.
- `Divisor::By(amount: i32 in NonZero)` — construction proves `7 != 0`.
- `Divisor::By { amount }` — record-name case-payload destructure; the
  dispatched payload carries the nonzero fact into `490 / (amount as -NonZero)`,
  discharging the divisor obligation with no guard.
- `hits` proves the quotient arm ran.

The entry returns normally after the quotient arm. From a fresh checkout, check the source before publishing the host-specific lock, then compare the locked Product on native and Psi.

```sh
mbx run -p omega -- --check samples/cli/probes/nonzero_divisor/main.omg
mbx run -p omega -- packages update --project samples/cli/probes/nonzero_divisor
mbx xtask sample-gate --filter probes/nonzero_divisor
```

Package review publishes a checkout-local `omega.lock`.
