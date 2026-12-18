// Integer order and comparison search split into three layers:
// - `comparison` proves fixed-carrier `<` / `<=` goals via direct facts, value-
//   to-value BFS chains, successor/saturating/remainder/bitwise-and steps, and
//   interval endpoint comparison.
// - `order` handles mathematical-integer order goals: lifting carrier orders,
//   unfolding exact arithmetic definitions, translating bounds across addends
//   and products, and following exact cast chains.
// - `premise_order` solves general cross-carrier difference constraints
//   (`x + c <= y`) via lazy Bellman-Ford + meet-at-zero search, detects
//   positive-weight cycles as contradictions, and produces validated
//   counterexamples when an order goal fails.
//
// Scope boundary: every chain or bound found here must be re-expressed in the
// proof kernel's own rules (`IntegerLessOrEqualTransitivity`,
// `IntegerStrictOrderTransitivity`, `IntegerOrderDiscreteness`,
// `IntegerMathOrderTranslation`, `IntegerMultiplyOrder`, `IntegerCastBound`).
// General linear combinations across three or more variables belong in
// `arithmetic::linear`, not here.

pub(super) mod comparison;
pub(super) mod order;
#[path = "premise_order/premise_order.rs"]
pub(super) mod premise_order;

pub(crate) use premise_order::{CounterexampleSubject, OrderCounterexample};
