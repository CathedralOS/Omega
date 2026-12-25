// Declares machine effects, scratch XMM/flag clobbers, and temporary stack
// usage for x86-64 scalar IEEE floating-point operations.

use register_model::RegisterConstraintKey;
use register_model::RegisterUnitId;
use selected_instructions::IeeeFloatArithmeticForm;
use selected_instructions::IeeeFloatArithmeticOperation;
use selected_instructions::IeeeFloatIntegerCarrier;
use selected_instructions::IeeeFloatToIntegerDomain;
use selected_instructions::MachineAlternativeFamily;
use selected_instructions::MachineBarrier;
use selected_instructions::MachineEffectDeclaration;
use selected_instructions::MachineEncodedControlEffect;
use selected_instructions::MachineEncodedEffects;
use selected_instructions::MachineEncodedTrapBehavior;
use selected_instructions::MachineMemoryEffect;
use selected_instructions::MachineSemanticKind;
use selected_instructions::MachineSizeKnowledge;
use selected_instructions::MachineTrapBehavior;
use selected_instructions::ieee_float_arithmetic_is_trapping;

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
    let inputs = form.operand_count() as u16;
    let directed = form.operation.rounding_direction().is_some();
    let clobbers = if form.operand_count() == 3 {
        cached.slice(cached.xmm3_xmm4_xmm5).to_vec()
    } else if conversion_control(form) {
        cached.slice(cached.xmm4_xmm5_cond_flags).to_vec()
    } else {
        cached.slice(cached.xmm4_xmm5).to_vec()
    };
    let mut encoded = MachineEncodedEffects {
        implicit_unit_uses: if directed {
            cached.slice(cached.rsp_mxcsr).to_vec()
        } else {
            cached.slice(cached.mxcsr).to_vec()
        },
        implicit_unit_clobbers: clobbers,
        ..MachineEncodedEffects::fallthrough_v1((0..inputs).collect(), vec![inputs])
    };
    // Directed-rounding sequences save, override, and restore `MXCSR` through a
    // 16-byte temporary stack slot (`rsp`), so they touch stack memory and may fault.
    if directed {
        encoded.memory =
            selected_instructions::MachineEncodedMemoryEffect::TemporaryStackStorageV1 {
                stack_pointer: cached.rsp_view,
                byte_count: 16,
            };
        encoded.stack = selected_instructions::MachineEncodedStackEffect::TemporaryBytesV1 {
            stack_pointer: cached.rsp_view,
            byte_count: 16,
        };
        encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    }
    if ieee_float_arithmetic_is_trapping(form) {
        encoded.trap = MachineEncodedTrapBehavior::TrappingIntegerV1;
        encoded.control = MachineEncodedControlEffect::FallThroughOrTrapV1;
    }
    encoded
}

pub fn size(form: IeeeFloatArithmeticForm) -> MachineSizeKnowledge {
    crate::float_sizes::ieee_float_arithmetic_size(form)
}

pub fn declaration(
    form: IeeeFloatArithmeticForm,
    constraint: RegisterConstraintKey,
) -> MachineEffectDeclaration {
    MachineEffectDeclaration::single(
        MachineSemanticKind::NearestIeeeFloatArithmetic(form),
        constraint,
        if form.operation.rounding_direction().is_some() {
            MachineMemoryEffect::TemporaryStackStorageV1
        } else {
            MachineMemoryEffect::NoneV1
        },
        if form.operation.rounding_direction().is_some() {
            MachineTrapBehavior::MayArchitecturalFaultV1
        } else if ieee_float_arithmetic_is_trapping(form) {
            MachineTrapBehavior::TrappingIntegerV1
        } else {
            MachineTrapBehavior::NeverV1
        },
        if ieee_float_arithmetic_is_trapping(form) {
            MachineBarrier::ExternalEffect
        } else {
            MachineBarrier::None
        },
        MachineAlternativeFamily::NearestIeeeFloatArithmetic(form),
        size(form),
        effects(form),
    )
}
