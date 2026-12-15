# A puck slowing under linear drag

Run ten seconds at 60 Hz. The puck starts at (−120, 50) m/s. Each line
shows one second of progress in millimeters per second.

```sh
sample=samples/programs/verification/linear_drag
timeout 60 omega run --target linux_x86_64 "$sample/build.omg" </dev/null
timeout 30 omega --check --verify "$sample/drag.omg" </dev/null
timeout 60 omega build "$sample/build.omg" </dev/null
# On Windows
timeout 10 "$sample/build/omega-program.exe" </dev/null
```

At frame 60 the velocity is (−46973, 19562) mm/s. By frame 480 the
northward component has reached zero while the puck still moves west.
Integer truncation eventually stops the puck. Ideal exponential decay
would keep it moving indefinitely.

## What Omega checks

For linear drag with rate 15/16 per second, one frame has exponent
(15/16)/60 = 4/256. [main.omg](main.omg) evaluates the positive
exponential once using the [grid library](../exponential_grid/README.md).
[drag.omg](drag.omg) divides each component magnitude times a billion
by that integer. This rounds toward rest without storing a reciprocal.

* The step accepts magnitudes through 120000 mm/s. The largest numerator
  is 120000000000000, which fits in u64. The divisor is at least a billion.
* The postcondition guarantees the returned magnitude never increases.
  An explicit cap establishes this even though the checker cannot infer
  the inequality directly from the quotient. The direction of each axis
  is fixed outside the step, so neither component can reverse.
* [build.omg](build.omg) checks rest, coasting, the smallest moving speed
  and maximum grid drag. It also compares the westward magnitude with a
  single division using grid index 4 times the frame number, from frame
  0 through 128. A difference above 66 mm/s prevents publication.

To test the contract, replace `(candidate)` on the successful transition
in a copy of `drag.omg` with `(speed + 1)`. Run `omega --check --verify`
on the copy. Omega refuses that exit at `result <= speed`.

## Error relative to continuous motion

The following bound is a mathematical argument, separate from the
compiler checks. Assume the grid's nearest-billionth guarantee. Both the
exact exponential and its approximation are at least one, so taking their
reciprocals changes the decay factor by at most 0.5 × 10⁻⁹. At the maximum
speed this contributes at most 0.00006 mm/s. Truncation costs less than
1 mm/s. The cap cannot alter the quotient because the divisor is at least
the scale.

For either component, let E be its absolute error in mm/s from the exact
trajectory at a frame boundary. The next error is at most
exp(−1/64) × E + 1.00006. Since exp(1/64) ≥ 1 + 1/64, old error contracts
by a factor of at most 64/65. Starting from exact integer inputs, the
geometric sum bounds the error by 65 × 1.00006 < 66 mm/s at every frame.
The direct grid check also truncates, so it is a regression test against
a second integer calculation.
