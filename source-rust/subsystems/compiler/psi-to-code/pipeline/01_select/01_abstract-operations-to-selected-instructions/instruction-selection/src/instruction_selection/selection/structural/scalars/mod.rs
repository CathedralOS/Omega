// Scalar-backed structural lowering for instruction selection: non-canonical scalar codecs,
// bit-fragmented fields, IEEE float classification, single-attempt atomic outcomes, packed
// SIMD operations, and scalar field stores.
//
// `encoded_scalar` handles odd-width and non-canonical endianness codecs via runtime-encoded
// load/store instructions; `fragmented_scalar` assembles and read-modify-writes `AuthoredBitFragments`
// byte by byte; `atomic_outcome` and `ieee_float_classify` materialize structural sum results
// for hardware atomic and float-classify operations; `packed_*` and `scalar_store` lower SIMD
// lanes and ordinary scalar field stores.

pub(crate) mod atomic_outcome;
pub(crate) mod encoded_scalar;
pub(crate) mod fragmented_scalar;
pub(crate) mod ieee_float_classify;
pub(crate) mod packed_f32x8;
pub(crate) mod packed_int256;
pub(crate) mod packed_integer;
pub(crate) mod packed_primitive_map;
pub(crate) mod scalar_store;
