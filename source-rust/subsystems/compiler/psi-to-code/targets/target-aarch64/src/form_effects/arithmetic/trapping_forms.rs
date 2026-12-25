// Effect declarations, operand counts, and exact byte sizes for trapping AArch64 integer forms.

use register_model::RegisterConstraintKey;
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
use selected_instructions::SaturatingCarrier;
use selected_instructions::TrappingForm;
use selected_instructions::TrappingOperation;
use semantic_vocabulary::IntegerSign;

pub fn effects(reads: Vec<u16>, writes: Vec<u16>) -> MachineEncodedEffects {
    MachineEncodedEffects {
        implicit_unit_clobbers: {
            let units = crate::form_effects::cached_units();
            units.slice(units.nzcv_units).to_vec()
        },
        trap: MachineEncodedTrapBehavior::TrappingIntegerV1,
        control: MachineEncodedControlEffect::FallThroughOrTrapV1,
        ..MachineEncodedEffects::fallthrough_v1(reads, writes)
    }
}

pub fn declaration(
    form: TrappingForm,
    constraint: RegisterConstraintKey,
) -> MachineEffectDeclaration {
    let sources = form.source_count() as u16;
    MachineEffectDeclaration::single(
        MachineSemanticKind::TrappingInteger(form),
        constraint,
        MachineMemoryEffect::NoneV1,
        MachineTrapBehavior::TrappingIntegerV1,
        MachineBarrier::ExternalEffect,
        MachineAlternativeFamily::TrappingInteger(form),
        MachineSizeKnowledge::ExactBytes(byte_size(form)),
        effects(
            (0..sources).collect(),
            (sources..operand_count(form) as u16).collect(),
        ),
    )
}

// Every trapping form reserves two operands beyond its inputs: the destination
// register and a scratch register used by the overflow/range check.
pub const fn operand_count(form: TrappingForm) -> usize {
    form.source_count() + 2
}

// Returns the first bit position that must be clear for a conversion to fit
// without truncation, or None when the carrier already covers the source or
// uses sign-extension equality instead of a high-bit test.
pub const fn conversion_high_bit(source: IntegerSign, carrier: SaturatingCarrier) -> Option<u8> {
    match (source, carrier) {
        (IntegerSign::Signed, SaturatingCarrier::I64)
        | (IntegerSign::Unsigned, SaturatingCarrier::U64) => None,
        (IntegerSign::Signed, carrier) if carrier.is_signed() => None,
        (IntegerSign::Signed, SaturatingCarrier::U64) => Some(63),
        (_, carrier) if carrier.is_signed() => Some(carrier.bits() as u8 - 1),
        (_, carrier) => Some(carrier.bits() as u8),
    }
}

// Exact A64 word counts (4 bytes per word) matching the emitted trapping
// sequences. Narrow carriers append a 3-word range check (extend, compare,
// conditional trap).
pub fn byte_size(form: TrappingForm) -> u16 {
    use TrappingOperation::*;
    let carrier = form.carrier;
    let narrow_check = 3;
    let words = match form.operation {
        Convert { source } => {
            1 + match conversion_high_bit(source, carrier) {
                Some(63) => 2,
                Some(_) => narrow_check,
                None if source == IntegerSign::Signed && carrier != SaturatingCarrier::I64 => {
                    narrow_check
                }
                None => 0,
            }
        }
        Add | Subtract => {
            if carrier.is_narrow() {
                1 + narrow_check
            } else {
                3
            }
        }
        Multiply => {
            if carrier.is_narrow() {
                1 + narrow_check
            } else if carrier.is_signed() {
                5
            } else {
                4
            }
        }
        Divide | Remainder => {
            let overflow = if carrier == SaturatingCarrier::I64 {
                4
            } else if carrier.is_signed() && carrier.is_narrow() {
                narrow_check
            } else {
                0
            };
            3 + overflow + u16::from(form.operation == Remainder)
        }
        ShiftRight => 4,
        ShiftLeft => 4 + if carrier.is_narrow() { narrow_check } else { 4 },
    };
    words * 4
}
