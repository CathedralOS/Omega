# Boundary Crash Route

Depend-free compile-scope probe: a boundary operator with a conditional
crash route.

- The boundary trait `Comparison` declares `==` for `i32 in Compared`,
  the probe's own domain home (bare i32 operands would join the core's
  primitive family), with a conditional crash route:
  `crashes? Trap !(right >= 0)` — any `==` whose right operand can't be
  proven non-negative propagates the Trap route.
- `Checked satisfies Comparison` supplies the operator, and `build.omg`
  selects it as the provider on every target.
- `safe` discharges the route with `requires value >= 0`; `may_crash`
  publishes it with `crashes? Trap` and `wrapper` covers it by declaration.
- The entry calls both on the dormant path (right = 0 ≥ 0).

Compile-checked only (no system dependency, no ProcessExit provider):

```sh
mbx run -p omega -- --check samples/cli/probes/boundary_crash_route/main.omg
mbx run -p omega -- packages update --project samples/cli/probes/boundary_crash_route
```

Both green on Linux x86-64; `omega.lock` publishes locally, ignored.
