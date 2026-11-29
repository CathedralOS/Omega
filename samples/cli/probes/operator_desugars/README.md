# Operator Desugars

The ordinary operator surface — the first
sample exercising compound assignment, bitwise, shift, and unary
operators in one program.

- `v += 5; v -= 3; v *= 2; v /= 4; v %= 4` each desugars to
  `v = v OP rhs`; chaining in one state forces every later read to
  observe the prior write.
- `&`, `|`, `^` produce integers (not booleans) and carry no arithmetic
  domain obligation; `2u64 << 8` shifts on the annotated type; `-v`
  negates.

The machine walks v through the compound chain to 2, checks the bitwise
results (8, 14, 6), the negation (-10), and the shift (512).

The program exits 0 when its checks pass and traps on a wrong result.

```sh
mbx xtask sample-gate --filter samples/cli/probes/operator_desugars
```
