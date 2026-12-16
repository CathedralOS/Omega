//! The language's scalar numeric laws and sealed intrinsic contracts.
//! Generic exact arithmetic lives in bignum; source literal records live in
//! numeric-literals. These laws operate on values and do not compile, activate
//! declarations, choose a native provider or confer a checking verdict.

#![forbid(unsafe_code)]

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
