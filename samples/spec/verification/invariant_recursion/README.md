# Invariant Recursion

Compile-scope probe: measured tail-recursion with a multi-clause
requires roster. No standard-library dependency. `triangle`
accumulates twice the triangle number (`triangle(4, 0)` is 20), so no
bound needs halving.

- `requires n <= 100, acc <= 10100, acc + (n + 1) * n <= 10100;` —
  comma-separated clauses; the nonlinear invariant relates BOTH
  parameters (independent bounds would admit `triangle(100, 10100)`
  whose next step violates the bound).
- `terminates by n` measures the descent.
- One-arm `transition n == 0 { true -> acc }` then a bare
  `triangle(n - 1, acc + 2 * n)` tail call as the body tail.

Compile-checked only (no ProcessExit provider):

```sh
mbx run -p omega -- --check samples/spec/verification/invariant_recursion/main.omg
mbx run -p omega -- packages update --project samples/spec/verification/invariant_recursion
```

Both green on Linux x86-64; `omega.lock` publishes locally, ignored.
