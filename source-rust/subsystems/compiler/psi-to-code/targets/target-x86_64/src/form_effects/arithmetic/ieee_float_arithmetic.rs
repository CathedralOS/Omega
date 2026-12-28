// Declares machine effects, scratch XMM/flag clobbers, and temporary stack
// usage for x86-64 scalar IEEE floating-point operations.

use register_model::{RegisterConstraintKey, RegisterUnitId};
use selected_instructions::{
    IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation, IeeeFloatIntegerCarrier,
    IeeeFloatToIntegerDomain, MachineEffectDeclaration, MachineEncodedEffects,
    MachineSizeKnowledge,
};

pub fn implicit_uses() -> Vec<RegisterUnitId> {
    let cached = super::cached_units();
    cached.slice(cached.mxcsr).to_vec()
}

pub fn clobbers() -> Vec<RegisterUnitId> {
    let cached = super::cached_units();
    cached.slice(cached.xmm4_xmm5).to_vec()
}

// Operations that branch on NaN/class/range or emulate unsigned 64-bit
// conversions clobber condition flags in addition to `xmm4`/`xmm5`.
pub fn conversion_control(form: IeeeFloatArithmeticForm) -> bool {
    matches!(
        form.operation,
        IeeeFloatArithmeticOperation::IsNan
            | IeeeFloatArithmeticOperation::IsInfinite
            | IeeeFloatArithmeticOperation::IsFinite
            | IeeeFloatArithmeticOperation::IsNormal
            | IeeeFloatArithmeticOperation::IsSubnormal
            | IeeeFloatArithmeticOperation::Classify
            | IeeeFloatArithmeticOperation::FromInteger(IeeeFloatIntegerCarrier::U64)
            | IeeeFloatArithmeticOperation::TruncateToInteger {
                target: IeeeFloatIntegerCarrier::U64,
                ..
            }
            | IeeeFloatArithmeticOperation::TruncateToInteger {
                domain: IeeeFloatToIntegerDomain::Trapping,
                ..
            }
    )
}

pub fn effects(form: IeeeFloatArithmeticForm) -> MachineEncodedEffects {
    let cached = super::cached_units();
    let directed = form.operation.rounding_direction().is_some();
    let clobbers = cached
        .slice(if form.operand_count() == 3 {
            cached.xmm3_xmm4_xmm5
        } else if conversion_control(form) {
            cached.xmm4_xmm5_cond_flags
        } else {
            cached.xmm4_xmm5
        })
        .to_vec();
    let uses = cached
        .slice(if directed {
            cached.rsp_mxcsr
        } else {
            cached.mxcsr
        })
        .to_vec();
    // Directed-rounding sequences save, override, and restore `MXCSR` through a
    // 16-byte temporary stack slot (`rsp`), so they touch stack memory and may fault.
    MachineEncodedEffects::ieee_float_v1(
        form,
        uses,
        clobbers,
        directed.then_some((cached.rsp_view, 16)),
    )
}

pub fn size(form: IeeeFloatArithmeticForm) -> MachineSizeKnowledge {
    crate::float_sizes::ieee_float_arithmetic_size(form)
}

pub fn declaration(
    form: IeeeFloatArithmeticForm,
    constraint: RegisterConstraintKey,
) -> MachineEffectDeclaration {
    MachineEffectDeclaration::ieee_float_arithmetic(
        form,
        constraint,
        size(form),
        effects(form),
        form.operation.rounding_direction().is_some(),
    )
}
