# Fixed-point exponentials and logarithms

The [original grid](../exponential_grid/README.md) accepts 513 inputs spaced
1/256 apart. The [exp_log library](../../../../source/library/core/math/exp_log.omg)
accepts inputs spaced one billionth apart. Pass the input multiplied by
1,000,000,000. For example, a rate of 0.6 per second at 60 Hz gives a drag
exponent of −0.01 per frame.

```omega
use {omega}/language/core/math/exp_log.omg;
```

| Call | Result |
| --- | --- |
| `\|exp_log\|::exp_rounded(-10000000)` | `Rounded` with value 990049834 |
| `\|exp_log\|::ln_billionths(500000000)` | −693147181 |
| `\|exp_log\|::exp_billionths(0)` | coefficient 1000000000000000000 and power 0 |

For drag, compute the multiplier once when the rate or frame duration
changes. Multiply each speed magnitude by 990049834 in u128 and divide by
1000000000, rounding toward rest. A speed of 120000 mm/s becomes 118805 mm/s.
Each frame introduces its own rounding error. See [linear drag](../linear_drag/README.md)
for a separate example of bounding that accumulation.

## Choosing an output

* `exp_billionths` accepts any i64. Read its result as
  `coefficient × 2^power / 10^18`. Keep both fields for very large or tiny
  results. The exponent can exceed the width of a machine shift.
* `exp_rounded` accepts the same inputs. It rounds both ends of the error
  interval to the nearest billionth, with ties rounded up. Handle all three
  cases as shown in [main.omg](main.omg). `Rounded` gives the common u64
  result, which can be zero. `Between` gives inclusive lower and upper
  candidates when the bound leaves rounding uncertain. `OutOfRange` means
  the enclosure exceeds u64. Use the scaled representation in that case.
* `ln_billionths` requires a positive u64 and returns an i64 in billionths.
  Guard a possibly zero value before calling. Near a rounding boundary the
  answer can differ from the nearest integer by one.

## Evidence and limits

Omega checks the integer arithmetic, input contracts and declared result
bounds. For both series, Omega checks that the result of each call to
`product` or `log_product`, multiplied by 10¹⁸ and added to the exact
remainder, recovers the original wide product. For `round_product` the
same identity uses the product plus 500000000 and a divisor of 10⁹.
These checks tie the discarded digits to the actual returned integers.
They leave the accumulated error across the series and range reduction open.

[Bounds.lean](Bounds.lean) proves two error bounds for independent
mathematical models of the integer algorithms.

* `FixedExp.accurate` bounds the absolute difference between the coefficient
  and `exp(input / 10^9) × 10^18 / 2^power` by 128 over the full signed domain.
  It accounts for reducing by multiples of ln(2), the degree-20 polynomial
  and integer division. The conversion uses this margin on both sides.
* `FixedLog.accurate` bounds the absolute error by 0.500038 billionths over
  all positive u64 inputs. It includes normalization, the degree-39 series,
  the scale correction and final rounding.

The Lean proofs do not establish equivalence with the compiled Omega code
or verify the conversion to the three exponential result cases. The sample
compares all 513 grid results, checks independent decimal reference values
including the integer endpoints, and exercises each conversion case.
The bounds apply to the encoded inputs. Include input quantization and
integration error separately when reasoning about an entire simulation.

## Reproduce

From the repository root with Omega on PATH, run the following on Linux x86-64.
Both programs should print `exp and ln passed` and exit successfully.

```sh
sample=samples/programs/verification/exp_log
export OMEGA_LIBRARY_ROOT="$PWD/source/library"
timeout 480 omega run "$sample/build.omg" </dev/null
timeout 230 omega build --target linux_x86_64 --build-dir "$sample/build" "$sample/build.omg" </dev/null
timeout 15 "$sample/build/omega-program" </dev/null
```

With Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
on LEAN_PATH, run `timeout 125 lean "$sample/Bounds.lean" </dev/null`.
Both theorems use only `propext`, `Classical.choice` and `Quot.sound`.
