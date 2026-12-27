// Canonical BLAKE3 identity encoding (`machine_effect_catalog_identity`) and pinned family/semantic tags for `MachineEffectCatalog`.

use crate::{
    MachineAlternativeApplicability, MachineAlternativeFamily, MachineBarrier,
    MachineEffectCatalog, MachineEffectCatalogIdentity, MachineEncodedControlEffect,
    MachineEncodedEffects, MachineEncodedStackEffect, MachineEncodedTrapBehavior,
    MachineLatencyKnowledge, MachineMemoryEffect, MachineSemanticKind, MachineSizeKnowledge,
    MachineTrapBehavior, SaturatingCarrier, SaturatingOperation,
};
use register_model::{RegisterConstraintKey, RegisterUnitId};

use super::alternative_family::with_machine_alternative_families;

pub trait MachineIdentityBytes {
    fn identity_bytes(&mut self, bytes: &[u8]);
}

impl MachineIdentityBytes for Vec<u8> {
    fn identity_bytes(&mut self, bytes: &[u8]) {
        self.extend_from_slice(bytes);
    }
}

impl MachineIdentityBytes for wire::crypto::blake3::Hasher {
    fn identity_bytes(&mut self, bytes: &[u8]) {
        self.update(bytes);
    }
}

impl MachineIdentityBytes for ::wire::digest_encoder::DomainDigestEncoder {
    fn identity_bytes(&mut self, bytes: &[u8]) {
        self.raw(bytes);
    }
}

#[inline]
fn encode_constraint_key_into<Sink: MachineIdentityBytes + ?Sized>(
    bytes: &mut Sink,
    key: RegisterConstraintKey,
) {
    let mut buffer = [0u8; 5];
    buffer[0] = key.family.tag();
    buffer[1..5].copy_from_slice(&key.variant.to_le_bytes());
    bytes.identity_bytes(&buffer);
}

#[inline]
fn encode_tag_u16_2<Sink: MachineIdentityBytes + ?Sized>(
    bytes: &mut Sink,
    tag: u8,
    first: u16,
    second: u16,
) {
    let mut buffer = [0u8; 5];
    buffer[0] = tag;
    buffer[1..3].copy_from_slice(&first.to_le_bytes());
    buffer[3..5].copy_from_slice(&second.to_le_bytes());
    bytes.identity_bytes(&buffer);
}

#[inline]
fn encode_tag_u16_3<Sink: MachineIdentityBytes + ?Sized>(
    bytes: &mut Sink,
    tag: u8,
    first: u16,
    second: u16,
    third: u16,
) {
    let mut buffer = [0u8; 7];
    buffer[0] = tag;
    buffer[1..3].copy_from_slice(&first.to_le_bytes());
    buffer[3..5].copy_from_slice(&second.to_le_bytes());
    buffer[5..7].copy_from_slice(&third.to_le_bytes());
    bytes.identity_bytes(&buffer);
}

const fn memory_effect_tag(effect: MachineMemoryEffect) -> u8 {
    use MachineMemoryEffect as M;
    match effect {
        M::NoneV1 => 0,
        M::ReadPointerV1 => 1,
        M::WriteFrameStorageV1 => 2,
        M::HostedWriteByteV1 => 3,
        M::WritePointerV1 => 4,
        M::CopyBytesV1 => 6,
        M::ReadFrameStorageV1 => 7,
        M::AtomicPointerV1 => 8,
        M::TemporaryStackStorageV1 => 9,
        M::ScanByteSequenceV1 => 10,
        M::CompareByteSequencesV1 => 11,
        M::ZeroBytesV1 => 12,
        M::ReadEncodedScalarV1 => 13,
        M::WriteEncodedScalarV1 => 14,
        M::AtomicFenceV1 => 15,
        M::CatalogFenceV1 => 16,
        M::PrivateCallbackMaterializationV1 => 17,
        M::TaskRegisterActivationV1 => 18,
        M::SegmentDescriptorReloadV1 => 19,
        M::InstalledInterruptCpuCheckV1 => 20,
        M::InstalledInterruptTaskCommitV1 => 21,
        M::InstalledInterruptTablePublicationV1 => 22,
        M::PackedBinary16BytesV1 => 23,
        M::PackedUnary16To16BytesV1 => 24,
        M::PackedUnary8To16BytesV1 => 25,
        M::PackedUnary16To8BytesV1 => 26,
        M::PackedUnary4To16BytesV1 => 27,
        M::PackedUnary16To4BytesV1 => 28,
        M::PackedVectorLoadBytesV1 => 29,
        M::PackedVectorStoreBytesV1 => 30,
        M::PackedTernary16BytesV1 => 31,
    }
}

macro_rules! trap_behavior_tag {
    ($enum:ident, $value:expr) => {
        match $value {
            $enum::NeverV1 => 0,
            $enum::MayArchitecturalFaultV1 => 1,
            $enum::HostedWriteFailureV1 => 2,
            $enum::HostedExitReturnedV1 => 3,
            $enum::ExplicitCrashV1 => 5,
            $enum::TrappingIntegerV1 => 6,
        }
    };
}

macro_rules! presence_flags {
    ($keys:expr => $($field:ident),* $(,)?) => {
        [$(u8::from($keys.$field.is_some())),*]
    };
}

pub fn machine_effect_catalog_identity(
    catalog: &MachineEffectCatalog,
) -> MachineEffectCatalogIdentity {
    let mut encoded = Vec::with_capacity(65_536);
    encoded.extend_from_slice(b"omega.terminal-machine-effect-catalog.v44\0");
    encoded.extend_from_slice(&catalog.target.identity_bytes());
    encoded.extend_from_slice(&catalog.register_constraints.bytes());
    // Hash explicit presence bits before the flattened `selected_keys` list so
    // moving a key between two optional slots changes the digest even when the
    // flattened list of present keys is unchanged.
    let key_presence: [u8; 37] = presence_flags!(
        catalog.selected_keys =>
        port_write, privileged_crash, installed_interrupt_cpu_check,
        installed_interrupt_task_commit, installed_interrupt_table_publication,
        atomic_fence, atomic_load, access_read, access_write, atomic_store,
        atomic_update, atomic_compare_exchange, atomic_compare_exchange_once,
        atomic_bitwise_update, copy_bytes, hosted_write_byte_i32, store,
        address_offset, load64, load_packed, store_packed, load8, load16, load32,
        load8_indexed, scaled_indexed_load, store64, frame_address,
        byte_literal_image_address, float32_to_bits, float64_to_bits,
        bits_to_float32, bits_to_float64, save_floating_control,
        restore_floating_control, float_result_trapping, float_result_saturating
    );
    encoded.extend_from_slice(&key_presence);
    encode_len(&mut encoded, catalog.selected_keys.call_unit.len());
    encode_len(&mut encoded, catalog.selected_keys.call_unit_mixed.len());
    encode_len(&mut encoded, catalog.selected_keys.call_scalar.len());
    encode_len(&mut encoded, catalog.selected_keys.call_aggregate.len());
    encode_len(&mut encoded, catalog.selected_keys.invoke_no_normal.len());
    for key in &catalog.selected_keys.invoke_no_normal {
        encode_constraint_key_into(&mut encoded, *key);
    }
    encode_len(
        &mut encoded,
        catalog.selected_keys.call_normalized_foreign.len(),
    );
    encode_len(&mut encoded, catalog.selected_keys.return_aggregate.len());
    let selected_keys = catalog.selected_keys.in_identity_order();
    encode_len(&mut encoded, selected_keys.len());
    for key in selected_keys {
        encode_constraint_key_into(&mut encoded, key);
    }
    encode_len(&mut encoded, catalog.declarations.len());
    for declaration in &catalog.declarations {
        encoded.extend_from_slice(&semantic_kind_tag(declaration.semantic).to_le_bytes());
        if let Some(payload) = semantic_kind_payload(declaration.semantic) {
            encoded.push(payload);
        }
        encode_constraint_key_into(&mut encoded, declaration.constraint);
        let mem_tag = memory_effect_tag(declaration.memory);
        let trap_tag = trap_behavior_tag!(MachineTrapBehavior, declaration.trap);
        let barrier_tag = match declaration.barrier {
            MachineBarrier::None => 0,
            MachineBarrier::ControlFlow => 1,
            MachineBarrier::Call => 2,
            MachineBarrier::ExternalEffect => 3,
        };
        let cleanup_tag = match declaration.cleanup {
            crate::MachineCleanupEffect::NoneV1 => 0,
        };
        let (call_tag, alignment) = match declaration.call {
            crate::MachineCallEffect::NoneV1 => (0, None),
            crate::MachineCallEffect::InternalNormalReturnV1 {
                pre_call_stack_alignment,
            } => (1, Some(pre_call_stack_alignment)),
            crate::MachineCallEffect::ExternalNormalReturnV1 {
                pre_call_stack_alignment,
            } => (2, Some(pre_call_stack_alignment)),
            crate::MachineCallEffect::SupervisorNormalReturnV1 => (3, None),
            crate::MachineCallEffect::InternalNoNormalV1 {
                pre_call_stack_alignment,
            } => (4, Some(pre_call_stack_alignment)),
        };
        match alignment {
            None => {
                encoded.extend_from_slice(&[mem_tag, trap_tag, barrier_tag, call_tag, cleanup_tag]);
            }
            Some(pre_call_stack_alignment) => {
                let align = pre_call_stack_alignment.to_le_bytes();
                encoded.extend_from_slice(&[
                    mem_tag,
                    trap_tag,
                    barrier_tag,
                    call_tag,
                    align[0],
                    align[1],
                    cleanup_tag,
                ]);
            }
        }
        encode_len(&mut encoded, declaration.alternatives.len());
        for alternative in declaration.alternatives.iter() {
            encode_machine_alternative_identity(&mut encoded, alternative);
        }
    }
    let mut hasher = wire::crypto::blake3::Hasher::new();
    hasher.update(&encoded);
    MachineEffectCatalogIdentity::from_bytes(hasher.finalize().into())
}

pub fn encode_machine_alternative_identity<Sink: MachineIdentityBytes + ?Sized>(
    bytes: &mut Sink,
    alternative: &crate::MachineAlternative,
) {
    encode_machine_alternative_key_identity(bytes, alternative.key);
    match alternative.applicability {
        MachineAlternativeApplicability::Always => bytes.identity_bytes(&[0]),
        MachineAlternativeApplicability::ResultAliasesOperand { result, operand } => {
            encode_tag_u16_2(bytes, 1, result, operand);
        }
        MachineAlternativeApplicability::ResultAliasesOperandAndDistinctFromOperand {
            result,
            aliased_operand,
            distinct_operand,
        } => encode_tag_u16_3(bytes, 2, result, aliased_operand, distinct_operand),
        MachineAlternativeApplicability::ResultAliasesOperands {
            result,
            left,
            right,
        } => {
            encode_tag_u16_3(bytes, 3, result, left, right);
        }
        MachineAlternativeApplicability::ResultDistinctFromOperands {
            result,
            left,
            right,
        } => {
            encode_tag_u16_3(bytes, 4, result, left, right);
        }
        MachineAlternativeApplicability::AtLeastOneOperandDoesNotAliasView {
            left,
            right,
            excluded_view,
        } => encode_tag_u16_3(bytes, 5, left, right, excluded_view.0),
        MachineAlternativeApplicability::OptimizationSelected { optimization } => {
            bytes.identity_bytes(&[6, optimization as u8]);
        }
    }
    let latency_tag = match alternative.latency {
        MachineLatencyKnowledge::StableBaselineUnavailable => 0,
    };
    match alternative.size {
        MachineSizeKnowledge::ExactBytes(count) => {
            let count_bytes = count.to_le_bytes();
            bytes.identity_bytes(&[0, count_bytes[0], count_bytes[1], latency_tag]);
        }
        MachineSizeKnowledge::EncoderResolved {
            minimum_bytes,
            maximum_bytes,
        } => {
            let min = minimum_bytes.to_le_bytes();
            match maximum_bytes {
                None => bytes.identity_bytes(&[1, min[0], min[1], 0, latency_tag]),
                Some(maximum) => {
                    let max = maximum.to_le_bytes();
                    bytes.identity_bytes(&[1, min[0], min[1], 1, max[0], max[1], latency_tag]);
                }
            }
        }
    }
    encode_machine_encoded_effects_identity(bytes, &alternative.encoded);
}

pub fn encode_machine_encoded_effects_identity<Sink: MachineIdentityBytes + ?Sized>(
    bytes: &mut Sink,
    effects: &MachineEncodedEffects,
) {
    encode_u16s(bytes, &effects.external_operand_reads);
    encode_u16s(bytes, &effects.external_operand_writes);
    encode_units(bytes, &effects.implicit_unit_uses);
    encode_units(bytes, &effects.implicit_unit_defs);
    encode_units(bytes, &effects.implicit_unit_clobbers);
    bytes.identity_bytes(&[effects.implicit_state as u8]);
    effects.memory.encode(bytes);
    match effects.stack {
        MachineEncodedStackEffect::UnchangedV1 => bytes.identity_bytes(&[0]),
        MachineEncodedStackEffect::PopBytesV1 {
            stack_pointer,
            byte_count,
        } => {
            encode_tag_u16_2(bytes, 1, stack_pointer.0, byte_count);
        }
        MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
            stack_pointer,
            return_address_byte_count,
        } => encode_tag_u16_2(bytes, 2, stack_pointer.0, return_address_byte_count),
        MachineEncodedStackEffect::TemporaryBytesV1 {
            stack_pointer,
            byte_count,
        } => {
            encode_tag_u16_2(bytes, 3, stack_pointer.0, byte_count);
        }
    }
    let trap_tag = trap_behavior_tag!(MachineEncodedTrapBehavior, effects.trap);
    if let MachineEncodedControlEffect::ReturnIndirectRegisterV1 { target } = effects.control {
        let target_bytes = target.0.to_le_bytes();
        bytes.identity_bytes(&[trap_tag, 3, target_bytes[0], target_bytes[1]]);
        return;
    }
    let control_tag = match effects.control {
        MachineEncodedControlEffect::FallThroughV1 => 0,
        MachineEncodedControlEffect::ConditionalRelativeBranchV1 => 1,
        MachineEncodedControlEffect::ReturnFromActivationStackV1 => 2,
        MachineEncodedControlEffect::ReturnIndirectRegisterV1 { .. } => 3,
        MachineEncodedControlEffect::DirectRelativeCallV1 => 4,
        MachineEncodedControlEffect::UnconditionalRelativeBranchV1 => 5,
        MachineEncodedControlEffect::HostedWriteReturnOrTrapV1 => 6,
        MachineEncodedControlEffect::HostedExitOrTrapV1 => 7,
        MachineEncodedControlEffect::CrashV1 => 9,
        MachineEncodedControlEffect::FallThroughOrTrapV1 => 10,
        MachineEncodedControlEffect::SupervisorCallV1 => 11,
        MachineEncodedControlEffect::AtomicRetryUntilCommitV1 => 12,
        MachineEncodedControlEffect::IndirectTableCallOrTrapV1 => 13,
        MachineEncodedControlEffect::IndirectExternalCallV1 => 14,
        MachineEncodedControlEffect::FallThroughOrStopV1 => 15,
        MachineEncodedControlEffect::PrivilegedStopV1 => 16,
        MachineEncodedControlEffect::DirectRelativeTailCallV1 => 17,
    };
    bytes.identity_bytes(&[trap_tag, control_tag]);
}

fn encode_u16s<Sink: MachineIdentityBytes + ?Sized>(bytes: &mut Sink, values: &[u16]) {
    encode_len(bytes, values.len());
    for value in values {
        bytes.identity_bytes(&value.to_le_bytes());
    }
}

fn encode_units<Sink: MachineIdentityBytes + ?Sized>(bytes: &mut Sink, units: &[RegisterUnitId]) {
    encode_len(bytes, units.len());
    for unit in units {
        bytes.identity_bytes(&unit.0.to_le_bytes());
    }
}

macro_rules! match_effect_tag {
    ($enum:ident; $value:expr; $( $variant:ident $( ( $bind:ident : $payload:ident ) )? => $tag:expr, $state:ident $( on $target:ident )?; )*) => {
        match $value {
            $( $enum::$variant $( ( $bind ) )? => $tag, )*
        }
    };
}

macro_rules! effect_payload {
    ($enum:ident, $value:expr) => {{
        // Subset dispatch over the 690-variant catalog for the 4 payload-carrying forms.
        #[allow(clippy::wildcard_enum_match_arm)]
        match $value {
            $enum::AccessorScalarAccess(form) => Some(form.machine_payload()),
            $enum::NearestIeeeFloatArithmetic(form) => Some(form.machine_payload()),
            $enum::FloatResultPolicy(form) => Some(form.machine_payload()),
            $enum::AtomicAccess(form) => form.machine_payload(),
            _ => None,
        }
    }};
}

pub(crate) const fn semantic_kind_tag(kind: MachineSemanticKind) -> u16 {
    with_machine_alternative_families!(match_effect_tag, MachineSemanticKind, kind)
}

pub(crate) const fn semantic_kind_payload(kind: MachineSemanticKind) -> Option<u8> {
    effect_payload!(MachineSemanticKind, kind)
}

pub const fn alternative_family_tag(family: MachineAlternativeFamily) -> u16 {
    with_machine_alternative_families!(match_effect_tag, MachineAlternativeFamily, family)
}

pub(crate) const fn alternative_family_payload(family: MachineAlternativeFamily) -> Option<u8> {
    effect_payload!(MachineAlternativeFamily, family)
}

fn encode_len<Sink: MachineIdentityBytes + ?Sized>(bytes: &mut Sink, value: usize) {
    bytes.identity_bytes(
        &u64::try_from(value)
            .expect("machine-effect catalog length fits u64")
            .to_le_bytes(),
    );
}

pub fn encode_machine_alternative_key_identity<Sink: MachineIdentityBytes + ?Sized>(
    bytes: &mut Sink,
    key: crate::MachineAlternativeKey,
) {
    bytes.identity_bytes(&alternative_family_tag(key.family).to_le_bytes());
    if let Some(payload) = alternative_family_payload(key.family) {
        bytes.identity_bytes(&[payload]);
    }
    bytes.identity_bytes(&key.variant.to_le_bytes());
}

pub const fn saturating_family_tag(
    operation: SaturatingOperation,
    carrier: SaturatingCarrier,
) -> u8 {
    match (operation, carrier) {
        (SaturatingOperation::Subtract, SaturatingCarrier::U64) => 54,
        (SaturatingOperation::Add, SaturatingCarrier::U64) => 55,
        (SaturatingOperation::Add, SaturatingCarrier::I32) => 60,
        (SaturatingOperation::Subtract, SaturatingCarrier::I32) => 61,
        (SaturatingOperation::Divide, SaturatingCarrier::I32) => 62,
        (SaturatingOperation::Add, carrier) => 63 + carrier.ordinal(),
        (SaturatingOperation::Subtract, carrier) => 71 + carrier.ordinal(),
        (SaturatingOperation::Divide, carrier) => 79 + carrier.ordinal(),
        (SaturatingOperation::Remainder, carrier) => 95 + carrier.ordinal(),
        (SaturatingOperation::Multiply, carrier) => 114 + carrier.ordinal(),
    }
}

pub const fn trapping_family_tag(form: crate::TrappingForm) -> u8 {
    122 + form.ordinal()
}

#[cfg(test)]
mod tests;
