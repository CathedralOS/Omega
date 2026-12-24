# Traffic Light

A traffic-light state machine that cycles through Red → Green → Yellow → Red.
Showcases `case` member types with `[copy]` property, case-value
dispatch in transitions, and accumulated scalar state across multiple machine
calls. Runs to exit **70**.

Run the sample directly with its Build entry, or verify all five programs on
native and Psi from the repository root.

```sh
omega run samples/cli/simulation/traffic_light/build.omg < samples/cli/simulation/traffic_light/input.txt
./target/release/xtask sample-gate --filter samples/cli/simulation/traffic_light
```

The machine starts in `Red` (zero-initialized) and calls `advance(@mutable light)` four
times. The third advance must return the light to `Red` or the sample exits 73.
After the fourth advance it checks the count (exit 71 on failure) and the final
`Green` phase (exit 72 on failure) before exiting 70.

Features exercised:
- `data Phase [copy] { case Red; case Green; case Yellow; }`
- `data Light [copy]` holding a `Phase` field
- `transition light.phase { Phase::Green -> ... _ -> ... }`
- Repeated calls to `advance` update the borrowed light

## Scalar contract migration

This `CANONICALIZE-SCALAR-RANGE-CONTRACTS` customer retains its original
`7a9a7b8287e6` field restrictions on the containing data declarations:

`Light.advances`: `0 <= self.advances && self.advances <= 100`.

The sample waits for Enter on each exit path. `input.txt` supplies one newline
and then EOF. `expected_stdout.txt` pins the complete independently derived
142-byte transcript. Native and Psi must each produce it with empty stderr
and exit 70. Other hosted targets retain their entry bindings and need
matching-host execution.

The original `(counter + 1) % 101` expression replaces the redundant inner
remainder. Its pre-store 0..=100 owner invariant proves the exact intermediate
is 1..=101, and the stored remainder is again 0..=100. The invariant is the
premise for forming the addition; the desired result is not its own premise.

## Phase and failure controls

The sample gate command above discovers the four Omega programs in `controls/`
alongside the sample. Each uses the same phase transitions and exit checks in
`cycle/main.omg`. The controls observe or change the light between advances.
Each pins its complete stdout, empty stderr and exit with one newline of input.

| Control | Expected observation | Exit |
| --- | --- | ---: |
| `phase_trace` | Red, Green, Yellow, Red, Green | 70 |
| `wrong_count` | The counter never increments | 71 |
| `wrong_final` | The fourth advance leaves Yellow | 72 |
| `stuck_green` | The third advance fails to return to Red | 73 |

Every exit path reads a line before exiting. Those paths and their callers
declare `terminates? blocks?` because the console can wait indefinitely for
input. The phase and counter updates in `advance` still guarantee termination.
