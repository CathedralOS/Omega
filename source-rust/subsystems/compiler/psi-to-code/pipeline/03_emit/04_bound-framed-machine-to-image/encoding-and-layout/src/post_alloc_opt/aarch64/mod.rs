// AArch64 post-allocation peepholes, pairing, decoding, and record passes.

#[path = "ir/arguments.rs"]
pub(super) mod arguments;
#[path = "peephole/arithmetic.rs"]
pub(super) mod arithmetic;
#[path = "peephole/borrow.rs"]
pub(super) mod borrow;
#[path = "peephole/bounds.rs"]
pub(super) mod bounds;
#[path = "peephole/control.rs"]
pub(super) mod control;
#[path = "ir/decode.rs"]
pub(super) mod decode;
#[path = "simd/lanes.rs"]
pub(super) mod lanes;
#[path = "peephole/ldpstp.rs"]
pub(super) mod ldpstp;
#[path = "simd/neon.rs"]
pub(super) mod neon;
#[path = "simd/pairwise.rs"]
pub(super) mod pairwise;
#[path = "simd/ramp.rs"]
pub(super) mod ramp;
#[path = "ir/records.rs"]
pub(super) mod records;
#[path = "simd/vector_copy.rs"]
pub(super) mod vector_copy;
