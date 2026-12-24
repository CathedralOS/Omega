# Spatial combat

Four fighters start in opposite corners of a six-by-five arena. Each pair
charges along its row, hits a wall and follows an A* detour to melee range.
Cells are numbered in row order from zero. The initial layout is

```text
0.##.1
......
......
......
2.##.3
```

- `main.omg` builds the three-bucket spatial hash and snapshots 64 component
  slots plus the grid by value before each tick. Only slots 0 through 3 are
  active. Velocity is signed by a separate direction flag, with a vertical
  step spanning six cell indices.
- `path/path.omg` searches four neighbors with a Manhattan heuristic. Each
  improved path carries its first step. Equal priorities favor lower cell IDs.
- `space/space.omg` sweeps unit boxes along one axis at a time. Testing every
  crossed tile is exact for these grid-aligned bodies. A second sweep from
  cell 6 checks the hash chains as the upper lane fills. Circular melee reach
  excludes diagonal neighbors.
- `combat/combat.omg` reads the same snapshot for all four actions. A strike
  borrows an entity's receiver, selects a damage channel, projects its array
  and writes a subslice while updating the separate hit count. Damage takes
  effect after all actions, so a defeated fighter can still land a final blow.

On ticks 5 and 8 both pairs exchange hits. Only the upper pair fights on
tick 11. The final health values are 1, 0, 0 and 3. Starting at 17, the
checksum folds position, speed, direction, health and AI state in entity
order after each tick, multiplying by 131 and adding each value modulo
100000000. The twelve-tick result is `95273856`.

Run `./target/release/xtask sample-gate --filter samples/programs/games/ecs_spatial_combat --no-cache`
from the repository root.
