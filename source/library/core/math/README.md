# Arithmetic and real numbers

Start with [machine arithmetic](math.omg) for fixed-width values.
For a mathematical construction, start with the number system or the
approximation whose bound you need.

| Question | Follow |
| --- | --- |
| Which representation does an operation use? | [Natural](nat.omg), [integer](int.omg), [rational](rat.omg), [real](real.omg) and [complex](../../../../packages/scientific/complex.omg) numbers |
| How are real values approximated? | [Sequences](seq.omg), [Cauchy samples](cauchy.omg) and [rational bounds](rational_bounds.omg) |
| How do bounds propagate through a calculation? | [Addition](real_addition.omg), [multiplication](real_multiplication.omg) and [exponentiation](real_exponential.omg) |
| How is the exponential series bounded? | [Series](exponential_series.omg), [partial sums](taylor_sequence.omg) and [tail bounds](taylor_tail.omg) |

For `exp(index / 256)` rounded to billionths, go directly to
[`exp_q8_billionths`](exponential.omg).

[Core library](../main.omg) · [Source libraries](../../README.md)
