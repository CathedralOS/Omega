# Affine Move Carry

Affine values — the first sample where
plain data (no `[copy]` marker) moves through calls and cycles exactly
once.

- `route` moves `ticket` into `take` on the true arm only; the false arm
  leaves the binding untouched and hands `take` a fresh Ticket — each
  arm consumes exactly one value.
- `loop_until` carries `ticket` through the `spin` cycle on every
  iteration and delivers it to `finish` on exit — the affine value stays
  live across the loop without copying.
- `direct` reads a moved-into-call result (70) and `diverted` reads the
  untouched arm's fresh construction (71).

The program exits 0 when its checks pass and traps on a wrong result.

```sh
mbx xtask sample-gate --filter samples/cli/probes/affine_move_carry
```
