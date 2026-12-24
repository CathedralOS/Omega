// AArch64 post-allocation peepholes, pairing, decoding, and record passes.

pub(super) mod arguments;
pub(super) mod arithmetic;
pub(super) mod borrow;
pub(super) mod bounds;
pub(super) mod control;
pub(super) mod decode;
pub(super) mod lanes;
pub(super) mod ldpstp;
pub(super) mod neon;
pub(super) mod pairwise;
pub(super) mod ramp;
pub(super) mod records;
pub(super) mod vector_copy;
