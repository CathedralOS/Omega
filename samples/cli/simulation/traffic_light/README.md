# Traffic Light

A traffic-light state machine that cycles through Red → Green → Yellow → Red.
Showcases `case` member types with `[copy]` property, case-value
dispatch in transitions, and accumulated scalar state across multiple machine
calls. Runs to exit **70**.

```sh
omega run samples/cli/simulation/traffic_light/main.omg < samples/cli/simulation/traffic_light/input.txt
```

To compare the published native program with the interpreter, run
`mbx xtask sample-gate --filter samples/cli/simulation/traffic_light` from the repository root.

The machine starts in `Red` (zero-initialized) and calls `advance(main)` four
times. The third advance must return the light to `Red` or the sample exits 73.
After the fourth advance it checks the count (exit 71 on failure) and the final
`Green` phase (exit 72 on failure) before exiting 70.

Features exercised:
- `data Phase [copy] { case Red; case Green; case Yellow; }`
- `data Light [copy]` holding a `Phase` field
- `transition main.light.phase { Phase::Green -> ... _ -> ... }`
- Repeated `advance(main)` calls mutate the explicit `main: @mutable Main` context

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

Run `bash samples/cli/simulation/traffic_light/check_controls.sh` from the
repository root to run the sample and its four controls on native and Psi.
Each fixture patches a temporary copy of the sample, uses the same newline
input and empty stderr fixture, and pins its complete stdout and exit.

| Control | Expected observation | Exit |
| --- | --- | ---: |
| `phase_trace` | Red, Green, Yellow, Red, Green | 70 |
| `wrong_count` | The counter never increments | 71 |
| `wrong_final` | The fourth advance leaves Yellow | 72 |
| `stuck_green` | The third advance fails to return to Red | 73 |

Every exit path reads a line before exiting. Those paths and their callers
declare `terminates? blocks?` because the console can wait indefinitely for
input. The phase and counter updates in `advance` still guarantee termination.
