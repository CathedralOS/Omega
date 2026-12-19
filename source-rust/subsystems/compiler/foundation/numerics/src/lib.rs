//! The language's scalar numeric laws and sealed intrinsic contracts.
//! Generic exact arithmetic lives in bignum; source literal records live in
//! numeric-literals. These laws operate on values and do not compile, activate
//! declarations, choose a native provider or confer a checking verdict.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// Mechanism (Notes Last Updated: 2026-12-17)
//
// We house the compiler's shared scalar numeric laws so every stage (typing,
// lowering, lowered-form checking, Psi publication, interpreter, and native
// lowering) agrees on the same types, policies, bounds, and wire tags:
//   - `integer_carrier`: sign + positive arbitrary bit-width `FixedInteger`.
//   - `arithmetic` & `integer_policy`: `ArithmeticDomain` and the formation/trap
//     laws bridging each integer primitive to its policy.
//   - `integer_bounds` & `scalar_predicates`: stack-based exact interval and
//     Boolean/integer predicate evaluators used during contract checking.
//   - `float_semantics`, `float_facts`, `float_projection`: host-independent
//     IEEE-754 meanings, 1-byte dataflow facts, and `Float::meaning32/64`
//     projection contract identities.
//   - `intrinsics`: Psi-retained `NumericIntrinsic` signatures, canonical wire
//     encodings, and Core integer operator selection.

// Scope Boundary
//
// We define pure value-level numeric laws and sealed contract identities only.
// Arbitrary-precision integer/rational arithmetic lives in `bignum`, source
// literal spelling/landing records live in `numeric-literals`, and compilation
// verdicts or target provider selection live in downstream compiler stages.

pub(crate) use ::wire::digest_encoder;

pub mod float_facts;
pub mod float_semantics;
pub mod integer_carrier;
#[path = "intrinsics/intrinsics.rs"]
pub mod intrinsics;

pub use float_semantics as float_semantics_catalog;

pub mod arithmetic;

pub mod integer_bounds;

pub mod integer_policy;

pub mod scalar_predicates;

pub mod float_projection;
