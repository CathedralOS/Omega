# Gated Data Bounds

Gated (dependent) data — the first sample
with `data ... where` field bounds, where literal construction IS the
gate.

- `Player` carries `health >= 1, health <= 100`: `Player { health: 50 }`
  constructs because the literal proves the bounds; zero health is not a
  Player.
- `Gauge` narrows `level` to 0..=3 the same way.
- `wound` mutates inside the gate under a dominating guard — the
  `health > 30` transition arms the `health - 30` assignment, so the
  stored value still satisfies the bound and the exact-arithmetic
  obligation discharges at the same time.

The machine wounds a 50-health player to 20, reads it with a 3-level
gauge, and accepts on 20 + 3 == 23.

The program exits 0 when its checks pass and traps on a wrong result.

```sh
mbx xtask sample-gate --filter samples/cli/probes/gated_data_bounds
```
