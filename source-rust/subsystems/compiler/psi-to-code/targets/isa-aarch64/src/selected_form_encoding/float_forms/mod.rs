// AArch64 floating-point selected-form encoders: raw bit transfers, IEEE
// arithmetic and conversions, result-policy checks, FPCR boundary saves, and
// register-resident scalar FP operations.
//
// Two operand conventions coexist here because register allocation migrated
// incrementally from GPR-carried floats to native D-register values. The
// GPR-carried encoders (`ieee_float_arithmetic`, `float_result_policy`) shuttle
// operands from GPRs into fixed scratch vector registers (`v16..v18`) and back,
// so any GPR aliasing is harmless. The register-resident encoder
// (`scalar_float_reg`) operates directly on allocator-assigned `d0..d31` views
// to avoid `fmov` round-trips, and declares its `fpcr`/`nzcv` unit effects on
// the footprint.
//
// Scope boundary: this module handles scalar floating-point forms and FPCR
// save/restore only. Packed 128-bit NEON vector forms live in `packed_neon`.

pub(crate) mod float_bits;
pub(crate) mod float_result_policy;
pub(crate) mod floating_control;
pub(crate) mod ieee_float_arithmetic;
pub(crate) mod scalar_float_reg;
