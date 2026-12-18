// Scalar arithmetic, comparison, conversion, and range-analysis lowering for Stage 05.
//
// Each legalized scalar instruction enters here from the scalar-graph builder and is lowered
// into target-constrained `SelectedInstruction` sequences over normalized 64-bit integer
// carriers, native IEEE-754 float registers (`FLOAT64` / `VECTOR128`), or software bit-level
// fallbacks. Before emission begins, we run three function-wide pre-analyses that feed the
// emitters: `scoped_ranges::ScopedValueRanges` propagates proved integer intervals and
// branch/contract order facts; `integer_arithmetic::ImmediateConstants` identifies foldable
// immediates, power-of-two strength reductions, and statically decided comparisons; and
// `ieee_float_arithmetic::ScalarFloatPlan` plus `integer_conversion::ConversionAliasPlan`
// decide which float and integer results can stay in native registers or alias their source
// without redundant copies.

// Scope boundary: this module handles <=64-bit integers, Booleans, and scalar IEEE-754
// floats (`f32` / `f64`). Multiword integers (>64 bits) belong to `wide_integer`, and
// aggregate/structural memory transport belongs to `aggregates` and `structural`.

pub(crate) mod boolean_value;
pub(crate) mod conversion_policy;
pub(crate) mod float_result_policy;
pub(crate) mod ieee_comparison;
pub(crate) mod ieee_float_arithmetic;
pub(crate) mod integer_arithmetic;
pub(crate) mod integer_conversion;
pub(crate) mod saturation;
pub(crate) mod scoped_ranges;
pub(crate) mod shift_count;
mod value_slots;
