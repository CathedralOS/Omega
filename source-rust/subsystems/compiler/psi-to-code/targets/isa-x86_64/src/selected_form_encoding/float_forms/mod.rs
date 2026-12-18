// x86-64 IEEE 754 floating-point selected-form encoders and validators.
//
// Five submodules partition the float surface by carrier and responsibility:
// - `float_bits`: raw `vmovd`/`vmovq` bit transfers between XMM and GPR registers.
// - `floating_control`: MXCSR save/restore (`stmxcsr`/`ldmxcsr`) at boundary stack slots.
// - `float_result_policy`: non-finite trapping and infinity-to-max-finite clamping.
// - `ieee_float_arithmetic`: GPR-carried float arithmetic, directed rounding,
//   integer conversions, and bit-level classification via fixed scratch XMMs (`xmm3`..`xmm5`).
// - `scalar_float_reg`: direct XMM register-resident float moves, 3-address VEX
//   arithmetic, zero materialization, and `vucomis{s,d}` comparisons with zero scratch clobbers.
//
// Scope: `ieee_float_arithmetic` and `scalar_float_reg` are intentionally separate
// representations—the former shuttles GPR bit-patterns through fixed scratch XMMs,
// while the latter operates directly on register-allocated XMM operands.

use super::request_validation::{guard_canonical, resolve_registers, validate_request};
use super::{
    MachineAlternativeFamily as Family, MachineAlternativeKey, MachineEncodedEffects,
    RegisterViewId, SelectedInstructionKind as Kind, ValidatedPhysicalRegisterModel,
    ValidatedX86_64SelectedFormEncoding, X86_64SelectedFormEncodingError as Error,
    X86_64SelectedFormFootprint,
};
use selected_instructions::{
    FloatResultPolicyForm, IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation as FloatOp,
    IeeeFloatBinaryOperation, IeeeFloatIntegerCarrier as IntCarrier, IeeeFloatRoundingDirection,
    IeeeFloatToIntegerDomain, LocalStorageSlotId, MachineSemanticKind,
    float_bit_transfer_properties,
};

pub(super) mod float_bits;

pub(crate) mod floating_control;

pub(crate) mod float_result_policy;

pub(crate) mod ieee_float_arithmetic;

pub(super) mod scalar_float_reg;
