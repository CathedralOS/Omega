// Floating-point proof search split by the three proof-kernel rules that accept
// float obligations:
// - `float_meaning` selects connected meaning equations via a flat CSR graph
//   and delegates exact representability and projection comparisons to
//   `proof_admission::check_float_meaning_normalization`.
// - `ieee_float_order` searches positive IEEE-754 order and equality chains
//   bridged only by kernel-decided literal relations, and refutes exact logical
//   complements or impossible literal cycles.
// - `float_integer` bridges float-to-integer conversion equalities and exact
//   integer-cast preconditions.
//
// Scope boundary: we never invent a total order over IEEE floats or inspect
// host floating-point arithmetic. Ordered predicates (`<`, `<=`, `==`) and
// NaN-inclusive complements (`!=`, `!<`, `!<=`) stay distinct throughout; any
// literal comparison must be decided by the kernel's `ClosedIeeeFloatRelation`
// primitive.

pub(super) mod float_integer;
pub(super) mod float_meaning;
pub(super) mod ieee_float_order;
