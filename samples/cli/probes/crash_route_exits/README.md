# Crash Route Exits

Depend-free compile-scope probe: explicit crash routes — the first sample
declaring `crashes Trap` on ordinary machines.

- `inspect` declares its unrecoverable route: the `n < 0` arm reaches
  `crash Trap;` — an unwind-free terminal outcome — while the other arm
  returns true.
- `probe` covers the callee's route by declaration: `crashes Trap` on its
  own signature propagates `inspect`'s route without discharging it.
- The entry likewise declares `crashes Trap` and calls `probe(5)` on the
  dormant path — every route exists in the checked program while none
  fires in this run.

The program exits 0 when the nonnegative input returns true.

```sh
mbx xtask sample-gate --filter samples/cli/probes/crash_route_exits
```
