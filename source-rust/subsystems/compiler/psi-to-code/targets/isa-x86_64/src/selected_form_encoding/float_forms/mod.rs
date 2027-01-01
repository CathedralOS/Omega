// x86-64 IEEE 754 floating-point selected-form encoders and validators.
//
// Five submodules partition the float surface by carrier and responsibility:
// - `float_bits`: raw `movd`/`movq` bit transfers between XMM and GPR registers.
// - `floating_control`: MXCSR save/restore (`stmxcsr`/`ldmxcsr`) at boundary stack slots.
// - `float_result_policy`: non-finite trapping and infinity-to-max-finite clamping.
// - `ieee_float_arithmetic`: GPR-carried float arithmetic, directed rounding,
//   integer conversions, and bit-level classification via fixed scratch XMMs (`xmm3`..`xmm5`).
// - `scalar_float_reg`: direct XMM register-resident float moves, two-address SSE2
//   arithmetic, zero materialization, and `ucomis{s,d}` comparisons with zero scratch clobbers.
//
// Scope: `ieee_float_arithmetic` and `scalar_float_reg` are intentionally separate
// representations—the former shuttles GPR bit-patterns through fixed scratch XMMs,
// while the latter operates directly on register-allocated XMM operands.

use super::request_validation::{
    guard_canonical, resolve_gpr64_code, resolve_registers, validate_request,
};
use super::{
    MachineAlternativeFamily as Family, MachineAlternativeKey, MachineEncodedEffects,
    RegisterViewId, SelectedInstructionKind as Kind, ValidatedPhysicalRegisterModel,
    ValidatedX86_64SelectedFormEncoding, X86_64SelectedFormEncodingError as Error,
    X86_64SelectedFormFootprint,
};
use selected_instructions::{
    FloatResultPolicyForm, IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation as FloatOp,
    IeeeFloatBinaryOperation, IeeeFloatIntegerCarrier as IntCarrier, IeeeFloatRoundingDirection,
    IeeeFloatToIntegerDomain, float_bit_transfer_properties,
};

pub(super) mod float_bits;

pub(crate) mod floating_control;

pub(crate) mod float_result_policy;

pub(crate) mod ieee_float_arithmetic;

pub(super) mod scalar_float_reg;

// Legacy register-register 0F forms. REX follows the mandatory prefix.
fn emit_sse(
    bytes: &mut Vec<u8>,
    prefix: Option<u8>,
    wide: bool,
    opcode: u8,
    register: u8,
    source: u8,
) {
    bytes.extend(prefix);
    let rex = 0x40 | (u8::from(wide) << 3) | ((register >> 3) << 2) | (source >> 3);
    if rex != 0x40 {
        bytes.push(rex);
    }
    bytes.extend([0x0f, opcode, 0xc0 | ((register & 7) << 3) | (source & 7)]);
}
