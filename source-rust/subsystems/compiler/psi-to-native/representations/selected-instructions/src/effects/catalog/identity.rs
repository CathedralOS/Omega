/*
  Canonical SHA-256 identity encoding (`machine_effect_catalog_identity`) for
  `MachineEffectCatalog`, alternative keys, and encoded machine effects.
*/

use register_model::encode_constraint_key;

use crate::codec_bytes::push_encoded;
use crate::{
    MachineAlternativeApplicability, MachineAlternativeFamily, MachineBarrier,
    MachineEffectCatalog, MachineEffectCatalogIdentity, MachineEncodedControlEffect,
    MachineEncodedEffects, MachineEncodedStackEffect, MachineEncodedTrapBehavior,
    MachineLatencyKnowledge, MachineSemanticKind, MachineSizeKnowledge, SaturatingCarrier,
    SaturatingOperation,
};
use register_model::RegisterUnitId;

pub trait MachineIdentityBytes {
    fn identity_bytes(&mut self, bytes: &[u8]);
}

impl MachineIdentityBytes for Vec<u8> {
    fn identity_bytes(&mut self, bytes: &[u8]) {
        self.extend_from_slice(bytes);
    }
}

impl MachineIdentityBytes for sha2::Sha256 {
    fn identity_bytes(&mut self, bytes: &[u8]) {
        sha2::Digest::update(self, bytes);
    }
}

impl MachineIdentityBytes for ::wire::digest_encoder::DomainDigestEncoder {
    fn identity_bytes(&mut self, bytes: &[u8]) {
        self.raw(bytes);
    }
}

pub fn machine_effect_catalog_identity(
    catalog: &MachineEffectCatalog,
) -> MachineEffectCatalogIdentity {
    let mut bytes = Vec::new();
    bytes.extend_from_slice(b"omega.terminal-machine-effect-catalog.v44\0");
    bytes.extend_from_slice(&catalog.target.identity_bytes());
    bytes.extend_from_slice(&catalog.register_constraints.bytes());
    for key in [
        catalog.selected_keys.port_write,
        catalog.selected_keys.privileged_crash,
        catalog.selected_keys.installed_interrupt_cpu_check,
        catalog.selected_keys.installed_interrupt_task_commit,
        catalog.selected_keys.installed_interrupt_table_publication,
        catalog.selected_keys.atomic_fence,
        catalog.selected_keys.atomic_load,
        catalog.selected_keys.access_read,
        catalog.selected_keys.access_write,
        catalog.selected_keys.atomic_store,
        catalog.selected_keys.atomic_update,
        catalog.selected_keys.atomic_compare_exchange,
        catalog.selected_keys.atomic_compare_exchange_once,
        catalog.selected_keys.atomic_bitwise_update,
        catalog.selected_keys.copy_bytes,
        catalog.selected_keys.hosted_read_byte,
        catalog.selected_keys.hosted_write_byte_i32,
        catalog.selected_keys.store,
        catalog.selected_keys.address_offset,
        catalog.selected_keys.load64,
        catalog.selected_keys.load_packed,
        catalog.selected_keys.store_packed,
        catalog.selected_keys.load8,
        catalog.selected_keys.load16,
        catalog.selected_keys.load32,
        catalog.selected_keys.load8_indexed,
        catalog.selected_keys.scaled_indexed_load,
        catalog.selected_keys.store64,
        catalog.selected_keys.frame_address,
        catalog.selected_keys.byte_literal_image_address,
        catalog.selected_keys.float32_to_bits,
        catalog.selected_keys.float64_to_bits,
        catalog.selected_keys.bits_to_float32,
        catalog.selected_keys.bits_to_float64,
        catalog.selected_keys.save_floating_control,
        catalog.selected_keys.restore_floating_control,
        catalog.selected_keys.float_result_trapping,
        catalog.selected_keys.float_result_saturating,
    ] {
        bytes.push(u8::from(key.is_some()));
    }
    encode_len(&mut bytes, catalog.selected_keys.call_unit.len());
    encode_len(&mut bytes, catalog.selected_keys.call_unit_mixed.len());
    encode_len(&mut bytes, catalog.selected_keys.call_scalar.len());
    encode_len(&mut bytes, catalog.selected_keys.call_aggregate.len());
    encode_len(&mut bytes, catalog.selected_keys.invoke_no_normal.len());
    for key in &catalog.selected_keys.invoke_no_normal {
        encode_constraint_key(&mut bytes, *key);
    }
    encode_len(
        &mut bytes,
        catalog.selected_keys.call_normalized_foreign.len(),
    );
    encode_len(&mut bytes, catalog.selected_keys.return_aggregate.len());
    let selected_keys = catalog.selected_keys.in_identity_order();
    encode_len(&mut bytes, selected_keys.len());
    for key in selected_keys {
        encode_constraint_key(&mut bytes, key);
    }
    encode_len(&mut bytes, catalog.declarations.len());
    for declaration in &catalog.declarations {
        bytes.extend_from_slice(&semantic_kind_tag(declaration.semantic).to_le_bytes());
        bytes.extend(semantic_kind_payload(declaration.semantic));
        encode_constraint_key(&mut bytes, declaration.constraint);
        bytes.push(match declaration.memory {
            crate::MachineMemoryEffect::PackedBinary16BytesV1 => 23,
            crate::MachineMemoryEffect::PackedUnary16To16BytesV1 => 24,
            crate::MachineMemoryEffect::PackedUnary8To16BytesV1 => 25,
            crate::MachineMemoryEffect::PackedUnary16To8BytesV1 => 26,
            crate::MachineMemoryEffect::PackedUnary4To16BytesV1 => 27,
            crate::MachineMemoryEffect::PackedUnary16To4BytesV1 => 28,
            crate::MachineMemoryEffect::PackedVectorLoadBytesV1 => 29,
            crate::MachineMemoryEffect::PackedVectorStoreBytesV1 => 30,
            crate::MachineMemoryEffect::CopyBytesV1 => 6,
            crate::MachineMemoryEffect::AtomicFenceV1 => 15,
            crate::MachineMemoryEffect::CatalogFenceV1 => 16,
            crate::MachineMemoryEffect::PrivateCallbackMaterializationV1 => 17,
            crate::MachineMemoryEffect::AtomicPointerV1 => 8,
            crate::MachineMemoryEffect::TemporaryStackStorageV1 => 9,
            crate::MachineMemoryEffect::TaskRegisterActivationV1 => 18,
            crate::MachineMemoryEffect::InstalledInterruptCpuCheckV1 => 20,
            crate::MachineMemoryEffect::InstalledInterruptTaskCommitV1 => 21,
            crate::MachineMemoryEffect::InstalledInterruptTablePublicationV1 => 22,

            crate::MachineMemoryEffect::SegmentDescriptorReloadV1 => 19,
            crate::MachineMemoryEffect::NoneV1 => 0,
            crate::MachineMemoryEffect::ReadPointerV1 => 1,
            crate::MachineMemoryEffect::HostedReadByteV1 => 5,
            crate::MachineMemoryEffect::HostedWriteByteV1 => 3,
            crate::MachineMemoryEffect::WriteFrameStorageV1 => 2,
            crate::MachineMemoryEffect::ReadFrameStorageV1 => 7,
            crate::MachineMemoryEffect::WritePointerV1 => 4,
            crate::MachineMemoryEffect::ScanByteSequenceV1 => 10,
            crate::MachineMemoryEffect::ReadEncodedScalarV1 => 13,
            crate::MachineMemoryEffect::WriteEncodedScalarV1 => 14,
            crate::MachineMemoryEffect::CompareByteSequencesV1 => 11,
            crate::MachineMemoryEffect::ZeroBytesV1 => 12,
        });
        bytes.push(match declaration.trap {
            crate::MachineTrapBehavior::ExplicitCrashV1 => 5,
            crate::MachineTrapBehavior::TrappingIntegerV1 => 6,
            crate::MachineTrapBehavior::NeverV1 => 0,
            crate::MachineTrapBehavior::HostedExitReturnedV1 => 3,
            crate::MachineTrapBehavior::HostedReadFailureV1 => 4,
            crate::MachineTrapBehavior::HostedWriteFailureV1 => 2,
            crate::MachineTrapBehavior::MayArchitecturalFaultV1 => 1,
        });
        bytes.push(match declaration.barrier {
            MachineBarrier::None => 0,
            MachineBarrier::ControlFlow => 1,
            MachineBarrier::ExternalEffect => 3,
            MachineBarrier::Call => 2,
        });
        match declaration.call {
            crate::MachineCallEffect::InternalNoNormalV1 {
                pre_call_stack_alignment,
            } => {
                bytes.push(4);
                push_encoded(&mut bytes, pre_call_stack_alignment.to_le_bytes());
            }
            crate::MachineCallEffect::NoneV1 => bytes.push(0),
            crate::MachineCallEffect::SupervisorNormalReturnV1 => bytes.push(3),
            crate::MachineCallEffect::InternalNormalReturnV1 {
                pre_call_stack_alignment,
            } => {
                bytes.push(1);
                push_encoded(&mut bytes, pre_call_stack_alignment.to_le_bytes());
            }
            crate::MachineCallEffect::ExternalNormalReturnV1 {
                pre_call_stack_alignment,
            } => {
                bytes.push(2);
                push_encoded(&mut bytes, pre_call_stack_alignment.to_le_bytes());
            }
        }
        bytes.push(match declaration.cleanup {
            crate::MachineCleanupEffect::NoneV1 => 0,
        });
        encode_len(&mut bytes, declaration.alternatives.len());
        for alternative in &declaration.alternatives {
            encode_machine_alternative_identity(&mut bytes, alternative);
        }
    }
    MachineEffectCatalogIdentity::from_canonical_bytes(&bytes)
}

pub fn encode_machine_alternative_identity<Sink: MachineIdentityBytes + ?Sized>(
    bytes: &mut Sink,
    alternative: &crate::MachineAlternative,
) {
    encode_machine_alternative_key_identity(bytes, alternative.key);
    match alternative.applicability {
        MachineAlternativeApplicability::Always => bytes.identity_bytes(&[0]),
        MachineAlternativeApplicability::ResultAliasesOperand { result, operand } => {
            bytes.identity_bytes(&[1]);
            bytes.identity_bytes(&result.to_le_bytes());
            bytes.identity_bytes(&operand.to_le_bytes());
        }
        MachineAlternativeApplicability::ResultAliasesOperandAndDistinctFromOperand {
            result,
            aliased_operand,
            distinct_operand,
        } => {
            bytes.identity_bytes(&[2]);
            bytes.identity_bytes(&result.to_le_bytes());
            bytes.identity_bytes(&aliased_operand.to_le_bytes());
            bytes.identity_bytes(&distinct_operand.to_le_bytes());
        }
        MachineAlternativeApplicability::ResultAliasesOperands {
            result,
            left,
            right,
        } => {
            bytes.identity_bytes(&[3]);
            bytes.identity_bytes(&result.to_le_bytes());
            bytes.identity_bytes(&left.to_le_bytes());
            bytes.identity_bytes(&right.to_le_bytes());
        }
        MachineAlternativeApplicability::ResultDistinctFromOperands {
            result,
            left,
            right,
        } => {
            bytes.identity_bytes(&[4]);
            bytes.identity_bytes(&result.to_le_bytes());
            bytes.identity_bytes(&left.to_le_bytes());
            bytes.identity_bytes(&right.to_le_bytes());
        }
        MachineAlternativeApplicability::AtLeastOneOperandDoesNotAliasView {
            left,
            right,
            excluded_view,
        } => {
            bytes.identity_bytes(&[5]);
            bytes.identity_bytes(&left.to_le_bytes());
            bytes.identity_bytes(&right.to_le_bytes());
            bytes.identity_bytes(&excluded_view.0.to_le_bytes());
        }
        MachineAlternativeApplicability::OptimizationSelected { optimization } => {
            bytes.identity_bytes(&[6]);
            bytes.identity_bytes(&[optimization as u8]);
        }
    }
    match alternative.size {
        MachineSizeKnowledge::ExactBytes(count) => {
            bytes.identity_bytes(&[0]);
            bytes.identity_bytes(&count.to_le_bytes());
        }
        MachineSizeKnowledge::EncoderResolved {
            minimum_bytes,
            maximum_bytes,
        } => {
            bytes.identity_bytes(&[1]);
            bytes.identity_bytes(&minimum_bytes.to_le_bytes());
            match maximum_bytes {
                None => bytes.identity_bytes(&[0]),
                Some(maximum) => {
                    bytes.identity_bytes(&[1]);
                    bytes.identity_bytes(&maximum.to_le_bytes());
                }
            }
        }
    }
    bytes.identity_bytes(&[match alternative.latency {
        MachineLatencyKnowledge::StableBaselineUnavailable => 0,
    }]);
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
    effects.memory.encode(bytes);
    match effects.stack {
        MachineEncodedStackEffect::TemporaryBytesV1 {
            stack_pointer,
            byte_count,
        } => {
            bytes.identity_bytes(&[3]);
            bytes.identity_bytes(&stack_pointer.0.to_le_bytes());
            bytes.identity_bytes(&byte_count.to_le_bytes());
        }
        MachineEncodedStackEffect::UnchangedV1 => bytes.identity_bytes(&[0]),
        MachineEncodedStackEffect::PopBytesV1 {
            stack_pointer,
            byte_count,
        } => {
            bytes.identity_bytes(&[1]);
            bytes.identity_bytes(&stack_pointer.0.to_le_bytes());
            bytes.identity_bytes(&byte_count.to_le_bytes());
        }
        MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
            stack_pointer,
            return_address_byte_count,
        } => {
            bytes.identity_bytes(&[2]);
            bytes.identity_bytes(&stack_pointer.0.to_le_bytes());
            bytes.identity_bytes(&return_address_byte_count.to_le_bytes());
        }
    }
    bytes.identity_bytes(&[match effects.trap {
        MachineEncodedTrapBehavior::ExplicitCrashV1 => 5,
        MachineEncodedTrapBehavior::TrappingIntegerV1 => 6,
        MachineEncodedTrapBehavior::NeverV1 => 0,
        MachineEncodedTrapBehavior::HostedExitReturnedV1 => 3,
        MachineEncodedTrapBehavior::HostedReadFailureV1 => 4,
        MachineEncodedTrapBehavior::HostedWriteFailureV1 => 2,
        MachineEncodedTrapBehavior::MayArchitecturalFaultV1 => 1,
    }]);
    match effects.control {
        MachineEncodedControlEffect::CrashV1 => bytes.identity_bytes(&[9]),
        MachineEncodedControlEffect::FallThroughOrTrapV1 => bytes.identity_bytes(&[10]),
        MachineEncodedControlEffect::FallThroughOrStopV1 => bytes.identity_bytes(&[15]),
        MachineEncodedControlEffect::PrivilegedStopV1 => bytes.identity_bytes(&[16]),
        MachineEncodedControlEffect::HostedExitOrTrapV1 => bytes.identity_bytes(&[7]),
        MachineEncodedControlEffect::HostedReadReturnOrTrapV1 => bytes.identity_bytes(&[8]),
        MachineEncodedControlEffect::HostedWriteReturnOrTrapV1 => bytes.identity_bytes(&[6]),
        MachineEncodedControlEffect::FallThroughV1 => bytes.identity_bytes(&[0]),
        MachineEncodedControlEffect::ConditionalRelativeBranchV1 => bytes.identity_bytes(&[1]),
        MachineEncodedControlEffect::ReturnFromActivationStackV1 => bytes.identity_bytes(&[2]),
        MachineEncodedControlEffect::ReturnIndirectRegisterV1 { target } => {
            bytes.identity_bytes(&[3]);
            bytes.identity_bytes(&target.0.to_le_bytes());
        }
        MachineEncodedControlEffect::DirectRelativeCallV1 => bytes.identity_bytes(&[4]),
        MachineEncodedControlEffect::IndirectExternalCallV1 => bytes.identity_bytes(&[14]),
        MachineEncodedControlEffect::IndirectTableCallOrTrapV1 => bytes.identity_bytes(&[13]),
        MachineEncodedControlEffect::SupervisorCallV1 => bytes.identity_bytes(&[11]),
        MachineEncodedControlEffect::AtomicRetryUntilCommitV1 => bytes.identity_bytes(&[12]),
        MachineEncodedControlEffect::UnconditionalRelativeBranchV1 => bytes.identity_bytes(&[5]),
    }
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

#[rustfmt::skip]
macro_rules! effect_tag_arms {
    ($enum:ident, $value:expr) => {
        match $value {
            $enum::PackedAddI16x8 => 273,
            $enum::PackedSubI16x8 => 274,
            $enum::PackedShuffleI16x8 => 275,
            $enum::PackedShuffleGeneralI16x8 => 276,
            $enum::PackedShiftRightArithmeticI16x8 => 277,
            $enum::PackedWidenU8x8ToI16x8 => 278,
            $enum::PackedNarrowI16x8ToU8x8Saturating => 279,
            $enum::PackedLoadI16x4ZeroExtend => 280,
            $enum::PackedWidenU8x4ToI16x8 => 281,
            $enum::PackedNarrowI16x8ToU8x4Saturating => 282,
            $enum::PackedLoad128 => 283,
            $enum::PackedStore128 => 284,
            $enum::PackedLoad64ZeroExtend => 285,
            $enum::PackedStore64 => 286,
            $enum::PackedLoad32ZeroExtend => 287,
            $enum::PackedStore32 => 288,
            $enum::PackedMaterializeZero => 289,
            $enum::PackedFromGpr64ZeroExtend => 290,
            $enum::PackedFromGpr64Pair => 291,
            $enum::PackedAddI16x8Reg => 292,
            $enum::PackedSubI16x8Reg => 293,
            $enum::PackedShiftRightArithmeticI16x8Reg => 294,
            $enum::PackedShuffleI16x8Reg => 295,
            $enum::PackedWidenU8x8ToI16x8Reg => 296,
            $enum::PackedNarrowI16x8ToU8x8SaturatingReg => 297,
            $enum::PackedAddU8x16 => 298,
            $enum::PackedMinI16x8 => 299,
            $enum::PackedCmpGtI16x8 => 300,
            $enum::PackedBitAndI16x8 => 301,
            $enum::PackedBitAndNotI16x8 => 302,
            $enum::PackedAbsI16x8 => 303,
            $enum::PackedAddU8x16Reg => 304,
            $enum::PackedMinI16x8Reg => 305,
            $enum::PackedCmpGtI16x8Reg => 306,
            $enum::PackedBitAndI16x8Reg => 307,
            $enum::PackedBitAndNotI16x8Reg => 308,
            $enum::PackedAbsI16x8Reg => 309,
            $enum::PackedAddU32x4 => 310,
            $enum::PackedUdotU8x16ToU32x4 => 311,
            $enum::PackedBitXorU64x2 => 312,
            $enum::PackedClmulStepU64x2 => 313,
            $enum::PackedAddU32x4Reg => 314,
            $enum::PackedUdotU8x16ToU32x4Reg => 315,
            $enum::PackedBitXorU64x2Reg => 316,
            $enum::PackedClmulStepU64x2Reg => 317,
            $enum::PackedClmulXorU64x2Reg => 318,
            $enum::CopyBytes => 59,
            $enum::ScanByteSequence => 233,
            $enum::LoadEncodedScalar => 236,
            $enum::StoreEncodedScalar => 237,
            $enum::CompareByteSequences => 234,
            $enum::ZeroBytes => 235,
            $enum::CallAggregate => 35,
            $enum::ReturnAggregate => 36,
            $enum::CompareI64Zero => 0,
            $enum::MaterializeI64 => 1,
            $enum::CopyI64 => 2,
            $enum::Float32ToBits => 26,
            $enum::Float64ToBits => 27,
            $enum::BitsToFloat32 => 28,
            $enum::BitsToFloat64 => 29,
            $enum::ZeroExtendU8 => 15,
            $enum::ZeroExtendU32 => 20,
            $enum::ZeroExtendU16 => 37,
            $enum::ExtendIntegerWord => 310,
            $enum::SignExtendI8 => 38,
            $enum::SignExtendI16 => 39,
            $enum::SignExtendI32 => 40,
            $enum::MaterializeBooleanEqual => 41,
            $enum::MaterializeBooleanU64LessThan => 42,
            $enum::MaterializeBooleanI64LessThan => 43,
            $enum::MaterializeBooleanU64LessOrEqual => 44,
            $enum::MaterializeBooleanI64LessOrEqual => 45,
            $enum::Load64 => 16,
            $enum::LoadPacked3 => 46,
            $enum::LoadPacked5 => 47,
            $enum::LoadPacked6 => 48,
            $enum::LoadPacked7 => 49,
            $enum::StorePacked => 50,
            $enum::Load8 => 33,
            $enum::Load16 => 34,
            $enum::Load32 => 30,
            $enum::Crash => 111,
            $enum::PrivilegedCrash => 269,
            $enum::HostedExitProcessI32 => 31,
            $enum::HostedReadByte => 32,
            $enum::HostedWriteByteI32 => 23,
            $enum::Store => 24,
            $enum::AddressOffset => 25,
            $enum::ByteViewAddress => 22,
            $enum::Load8Indexed => 21,
            $enum::Load16Indexed => 270,
            $enum::Load32Indexed => 271,
            $enum::Load64Indexed => 272,
            $enum::Store64 => 17,
            $enum::FrameAddress => 18,
            $enum::ImageAddress => 232,
            $enum::CallUnit => 19,
            $enum::ExactAddI64 => 3,
            $enum::BitwiseAndI64 => 51,
            $enum::BitwiseXorI64 => 52,
            $enum::ExactDivideU64 => 56,
            $enum::WrappingRemainderI64 => 57,
            $enum::WrappingAddI64 => 58,
            $enum::SaturatingAdd(carrier) => {
                saturating_family_tag(SaturatingOperation::Add, carrier) as u16
            }
            $enum::SaturatingSubtract(carrier) => {
                saturating_family_tag(SaturatingOperation::Subtract, carrier) as u16
            }
            $enum::SaturatingDivide(carrier) => {
                saturating_family_tag(SaturatingOperation::Divide, carrier) as u16
            }
            $enum::SaturatingRemainder(carrier) => {
                saturating_family_tag(SaturatingOperation::Remainder, carrier) as u16
            }
            $enum::ExactAddI64Immediate => 4,
            $enum::ExactSubtractI64 => 5,
            $enum::ConditionalBranchNonZero => 6,
            $enum::ReturnScalar => 7,
            $enum::ExactSubtractI64Immediate => 8,
            $enum::ReturnUnit => 9,
            $enum::CompareI64 => 10,
            $enum::CompareI64Immediate => 53,
            $enum::ConditionalBranchU64LessThan => 11,
            $enum::ConditionalBranchI64LessThan => 12,
            $enum::CallScalar => 13,
            $enum::Jump => 14,
            $enum::NormalizedForeignCall => 87,
            $enum::ExactMultiplyI64 => 88,
            $enum::ExactRemainderU64 => 89,
            $enum::WrappingSubtractI64 => 90,
            $enum::WrappingMultiplyI64 => 91,
            $enum::WrappingDivideI64 => 92,
            $enum::BitwiseOrI64 => 93,
            $enum::BitwiseNotI64 => 94,
            $enum::SaveFloatingControl => 103,
            $enum::RestoreFloatingControl => 104,
            $enum::WrappingShiftLeftI64 => 105,
            $enum::WrappingShiftRightI64 => 106,
            $enum::WrappingShiftRightU64 => 107,
            $enum::ExactShiftLeftI64 => 108,
            $enum::ExactShiftRightI64 => 109,
            $enum::ExactShiftRightU64 => 110,
            $enum::ExactDivideI64 => 112,
            $enum::ExactRemainderI64 => 113,
            $enum::SaturatingMultiply(carrier) => {
                saturating_family_tag(SaturatingOperation::Multiply, carrier) as u16
            }
            $enum::TrappingInteger(form) => trapping_family_tag(form) as u16,
            $enum::PortWrite => 239,
            $enum::SystemRegisterRead => 247,
            $enum::SystemRegisterWrite => 248,
            $enum::PortRegisterRead => 249,
            $enum::PortRegisterWrite => 250,
            $enum::ModelSpecificRead => 251,
            $enum::ModelSpecificWrite => 252,
            $enum::ProcessorHalt => 253,
            $enum::GlobalDescriptorTableLoad => 259,
            $enum::GlobalDescriptorTableStore => 260,
            $enum::TaskRegisterActivate => 261,
            $enum::TaskRegisterRead => 262,
            $enum::InstalledInterruptCpuCheck => 266,
            $enum::InstalledInterruptTaskCommit => 267,
            $enum::InstalledInterruptTablePublication => 268,

            $enum::CodeSegmentReload => 263,
            $enum::DataSegmentReload => 264,
            $enum::SegmentSelectorRead => 265,
            $enum::ControlRegisterRead => 254,
            $enum::ControlRegisterWrite => 255,
            $enum::InterruptControl => 256,
            $enum::MemoryFence => 257,
            $enum::InvokeNoNormal => 258,

            $enum::AtomicFence => 238,
            $enum::AtomicAccess(form) => form.machine_tag() as u16,
            $enum::AccessorScalarAccess(form) => form.machine_tag() as u16,
            $enum::NearestIeeeFloatArithmetic(form) => form.machine_tag() as u16,
            $enum::FloatResultPolicy(form) => form.machine_tag() as u16,
        }
    };
}

pub(crate) const fn semantic_kind_tag(kind: MachineSemanticKind) -> u16 {
    effect_tag_arms!(MachineSemanticKind, kind)
}

pub(crate) const fn semantic_kind_payload(kind: MachineSemanticKind) -> Option<u8> {
    match kind {
        MachineSemanticKind::AccessorScalarAccess(form) => Some(form.machine_payload()),
        MachineSemanticKind::NearestIeeeFloatArithmetic(form) => Some(form.machine_payload()),
        MachineSemanticKind::FloatResultPolicy(form) => Some(form.machine_payload()),
        MachineSemanticKind::AtomicAccess(form) => form.machine_payload(),
        _ => None,
    }
}

pub const fn alternative_family_tag(family: MachineAlternativeFamily) -> u16 {
    effect_tag_arms!(MachineAlternativeFamily, family)
}

pub(crate) const fn alternative_family_payload(family: MachineAlternativeFamily) -> Option<u8> {
    match family {
        MachineAlternativeFamily::AccessorScalarAccess(form) => Some(form.machine_payload()),
        MachineAlternativeFamily::NearestIeeeFloatArithmetic(form) => Some(form.machine_payload()),
        MachineAlternativeFamily::FloatResultPolicy(form) => Some(form.machine_payload()),
        MachineAlternativeFamily::AtomicAccess(form) => form.machine_payload(),
        _ => None,
    }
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
mod tests {
    use super::{
        MachineAlternativeApplicability, MachineAlternativeFamily, MachineBarrier,
        MachineEffectCatalog, MachineEncodedControlEffect, MachineEncodedEffects,
        MachineEncodedStackEffect, MachineEncodedTrapBehavior, MachineSemanticKind,
        alternative_family_tag, encode_machine_alternative_identity,
        encode_machine_alternative_key_identity, encode_machine_encoded_effects_identity,
        machine_effect_catalog_identity, semantic_kind_tag,
    };
    use crate::MachineEncodedMemoryEffect;
    use crate::{
        MachineAlternative, MachineAlternativeKey, MachineCallEffect, MachineCleanupEffect,
        MachineEffectDeclaration, MachineLatencyKnowledge, MachineMemoryEffect,
        MachineSizeKnowledge, MachineTrapBehavior, SelectedConstraintKeys,
    };
    use crate::{SaturatingCarrier, TrappingForm, TrappingOperation};
    use register_model::{
        RegisterConstraintCatalogIdentity, RegisterConstraintFamily, RegisterConstraintKey,
        RegisterUnitId, RegisterViewId, TargetRegisterEnvironmentConstraintKeys,
    };
    use semantic_vocabulary::IntegerSign::{Signed, Unsigned};
    use target::NativeTarget;

    const fn instruction(variant: u32) -> RegisterConstraintKey {
        RegisterConstraintKey {
            family: RegisterConstraintFamily::Instruction,
            variant,
        }
    }

    macro_rules! eq {
        ($left:expr => $right:expr) => {
            assert_eq!($left, $right);
        };
    }

    #[test]
    fn crash_identity_tags_do_not_alias_other_instruction_families() {
        for semantic in MachineSemanticKind::ALL {
            if semantic == MachineSemanticKind::Crash {
                continue;
            }
            assert_ne!(
                semantic_kind_tag(MachineSemanticKind::Crash),
                semantic_kind_tag(semantic),
                "{semantic:?}",
            );
            assert_ne!(
                alternative_family_tag(MachineAlternativeFamily::Crash),
                alternative_family_tag(semantic.into()),
                "{semantic:?}",
            );
        }
    }

    fn keys() -> SelectedConstraintKeys {
        {
            let rows = TargetRegisterEnvironmentConstraintKeys {
                port_write: Some(instruction(803)),
                system_register_read: Some(instruction(804)),
                system_register_write: Some(instruction(805)),
                control_register_read: Some(instruction(812)),
                control_register_write: Some(instruction(813)),
                port_register_read: Some(instruction(806)),
                port_register_write: Some(instruction(807)),
                model_specific_read: Some(instruction(808)),
                model_specific_write: Some(instruction(809)),
                processor_halt: Some(instruction(810)),
                interrupt_control: Some(instruction(811)),
                global_descriptor_table: Some(instruction(906)),
                task_register_activate: Some(instruction(907)),
                task_register_read: Some(instruction(908)),
                installed_interrupt_cpu_check: Some(instruction(912)),
                installed_interrupt_task_commit: Some(instruction(913)),
                installed_interrupt_table_publication: Some(instruction(914)),
                code_segment_reload: Some(instruction(909)),
                data_segment_reload: Some(instruction(910)),
                segment_selector_read: Some(instruction(911)),
                memory_fence: Some(instruction(812)),
                atomic_fence: Some(instruction(800)),
                access_read: Some(instruction(806)),
                access_write: Some(instruction(807)),
                atomic_load: Some(instruction(54)),
                atomic_store: Some(instruction(55)),
                atomic_update: Some(instruction(56)),
                atomic_compare_exchange: Some(instruction(57)),
                atomic_compare_exchange_once: Some(instruction(59)),
                atomic_bitwise_update: Some(instruction(58)),
                crash: instruction(780),
                privileged_crash: Some(instruction(915)),
                packed_add_i16x8: Some(instruction(920)),
                packed_sub_i16x8: Some(instruction(921)),
                packed_shuffle_i16x8: Some(instruction(922)),
                packed_shuffle_general_i16x8: Some(instruction(923)),
                packed_shift_right_i16x8: Some(instruction(924)),
                packed_widen_u8x8_to_i16x8: Some(instruction(925)),
                packed_narrow_i16x8_to_u8x8_saturating: Some(instruction(926)),
                packed_load_i16x4_zero_extend: Some(instruction(927)),
                packed_widen_u8x4_to_i16x8: Some(instruction(928)),
                packed_narrow_i16x8_to_u8x4_saturating: Some(instruction(929)),
                packed_load_128: Some(instruction(930)),
                packed_store_128: Some(instruction(931)),
                packed_load_64_zero_extend: Some(instruction(932)),
                packed_store_64: Some(instruction(933)),
                packed_load_32_zero_extend: Some(instruction(934)),
                packed_store_32: Some(instruction(935)),
                packed_materialize_zero: Some(instruction(936)),
                packed_from_gpr64_zero_extend: Some(instruction(937)),
                packed_from_gpr64_pair: Some(instruction(938)),
                packed_add_i16x8_reg: Some(instruction(939)),
                packed_sub_i16x8_reg: Some(instruction(940)),
                packed_shift_right_i16x8_reg: Some(instruction(941)),
                packed_shuffle_i16x8_reg: Some(instruction(942)),
                packed_widen_u8x8_to_i16x8_reg: Some(instruction(943)),
                packed_narrow_i16x8_to_u8x8_saturating_reg: Some(instruction(944)),
                packed_add_u8x16: Some(instruction(945)),
                packed_min_i16x8: Some(instruction(946)),
                packed_cmpgt_i16x8: Some(instruction(947)),
                packed_bit_and_i16x8: Some(instruction(948)),
                packed_bit_andnot_i16x8: Some(instruction(949)),
                packed_abs_i16x8: Some(instruction(950)),
                packed_add_u8x16_reg: Some(instruction(951)),
                packed_min_i16x8_reg: Some(instruction(952)),
                packed_cmpgt_i16x8_reg: Some(instruction(953)),
                packed_bit_and_i16x8_reg: Some(instruction(954)),
                packed_bit_andnot_i16x8_reg: Some(instruction(955)),
                packed_abs_i16x8_reg: Some(instruction(956)),
                packed_add_u32x4: Some(instruction(957)),
                packed_udot_u8x16_to_u32x4: Some(instruction(958)),
                packed_bit_xor_u64x2: Some(instruction(959)),
                packed_clmul_step_u64x2: Some(instruction(960)),
                packed_add_u32x4_reg: Some(instruction(961)),
                packed_udot_u8x16_to_u32x4_reg: Some(instruction(962)),
                packed_bit_xor_u64x2_reg: Some(instruction(963)),
                packed_clmul_step_u64x2_reg: Some(instruction(964)),
                packed_clmul_xor_u64x2_reg: Some(instruction(965)),
                copy_bytes: Some(instruction(40)),
                zero_bytes: Some(instruction(60)),
                scan_byte_sequence: Some(instruction(41)),
                load_encoded_scalar: Some(instruction(61)),
                store_encoded_scalar: Some(instruction(62)),
                compare_byte_sequences: Some(instruction(42)),
                save_floating_control: Some(instruction(44)),
                restore_floating_control: Some(instruction(45)),
                call_aggregate: vec![RegisterConstraintKey {
                    family: RegisterConstraintFamily::Call,
                    variant: 1000,
                }],
                return_aggregate: vec![RegisterConstraintKey {
                    family: RegisterConstraintFamily::Return,
                    variant: 10,
                }],
                hosted_read_byte: Some(instruction(33)),
                hosted_write_byte_i32: Some(instruction(24)),
                hosted_exit_process_i32: Some(instruction(32)),
                load64: Some(instruction(20)),
                load_packed: Some(instruction(36)),
                store_packed: Some(instruction(37)),
                load8: Some(instruction(34)),
                load16: Some(instruction(35)),
                load32: Some(instruction(27)),
                load8_indexed: Some(instruction(23)),
                scaled_indexed_load: Some(instruction(960)),
                store: Some(instruction(25)),
                address_offset: Some(instruction(26)),
                store64: Some(instruction(21)),
                frame_address: Some(instruction(22)),
                byte_literal_image_address: Some(instruction(58)),
                call_unit: vec![RegisterConstraintKey {
                    family: RegisterConstraintFamily::Call,
                    variant: 2,
                }],
                call_unit_mixed: Vec::new(),
                call_scalar: vec![RegisterConstraintKey {
                    family: RegisterConstraintFamily::Call,
                    variant: 3,
                }],
                call_normalized_foreign: vec![RegisterConstraintKey {
                    family: RegisterConstraintFamily::Call,
                    variant: 3000,
                }],
                materialize_i64: instruction(0),
                materialize_boolean: instruction(0),
                copy_i64: instruction(1),
                extend_integer_word: instruction(848),
                float32_to_bits: Some(instruction(28)),
                float64_to_bits: Some(instruction(29)),
                bits_to_float32: Some(instruction(30)),
                bits_to_float64: Some(instruction(31)),
                ieee_float_arithmetic: Some(instruction(785)),
                ieee_float_directed_binary: Some(instruction(792)),
                ieee_float_directed_ternary: Some(instruction(787)),
                ieee_float_directed_unary: Some(instruction(793)),
                ieee_float_unary: Some(instruction(786)),
                ieee_float_conversion_control: Some(instruction(788)),
                ieee_float_ternary: Some(instruction(787)),
                float_result_trapping: Some(instruction(789)),
                float_result_saturating: Some(instruction(790)),
                add_i64: instruction(2),
                subtract_i64: instruction(4),
                multiply_i64: instruction(44),
                saturating_subtract_unsigned: instruction(4),
                saturating_add_u64: instruction(4),
                divide_u64: instruction(4),
                remainder_u64: instruction(45),
                remainder_i64: instruction(38),
                divide_i64: instruction(46),
                shift_i64: instruction(47),
                saturating_add_clamped: instruction(40),
                saturating_subtract_clamped: instruction(41),
                saturating_divide_signed: instruction(42),
                saturating_multiply_clamped: instruction(48),
                saturating_multiply_u64: instruction(49),
                trapping_binary: instruction(50),
                trapping_fixed_pair: instruction(51),
                trapping_shift: instruction(52),
                trapping_convert: instruction(53),
                add_i64_immediate: instruction(3),
                subtract_i64_immediate: instruction(8),
                compare_i64_zero: instruction(5),
                compare_i64: instruction(15),
                compare_i64_immediate: instruction(17),
                conditional_branch: instruction(6),
                jump: instruction(16),
                return_float: Vec::new(),
                return_i64: RegisterConstraintKey {
                    family: RegisterConstraintFamily::Return,
                    variant: 0,
                },
                return_unit: RegisterConstraintKey {
                    family: RegisterConstraintFamily::Return,
                    variant: 1,
                },
            };
            let mut completed = SelectedConstraintKeys {
                rows,
                invoke_no_normal: Vec::new(),
            };
            completed.invoke_no_normal = completed.ordinary_call_constraints();
            completed
        }
    }

    fn declaration(semantic: MachineSemanticKind) -> MachineEffectDeclaration {
        let keys = keys();
        let constraint = keys
            .for_semantic(semantic)
            .or_else(|| {
                if semantic == MachineSemanticKind::InvokeNoNormal {
                    return keys.invoke_no_normal.first().copied();
                }
                if semantic == MachineSemanticKind::CallAggregate {
                    return keys.call_aggregate.first().copied();
                }
                if semantic == MachineSemanticKind::ReturnAggregate {
                    return keys.return_aggregate.first().copied();
                }
                (matches!(
                    semantic,
                    MachineSemanticKind::CallScalar | MachineSemanticKind::CallUnit
                ))
                .then_some(keys.call_scalar[0])
                .or_else(|| {
                    (semantic == MachineSemanticKind::NormalizedForeignCall)
                        .then(|| keys.call_normalized_foreign[0])
                })
            })
            .expect("test catalog declares every semantic constraint");
        MachineEffectDeclaration {
            semantic,
            constraint,
            memory: if semantic == MachineSemanticKind::CopyBytes {
                MachineMemoryEffect::CopyBytesV1
            } else if semantic == MachineSemanticKind::ZeroBytes {
                MachineMemoryEffect::ZeroBytesV1
            } else if semantic == MachineSemanticKind::HostedWriteByteI32 {
                MachineMemoryEffect::HostedWriteByteV1
            } else {
                MachineMemoryEffect::NoneV1
            },
            trap: if matches!(
                semantic,
                MachineSemanticKind::CopyBytes | MachineSemanticKind::ZeroBytes
            ) {
                MachineTrapBehavior::MayArchitecturalFaultV1
            } else if semantic == MachineSemanticKind::HostedExitProcessI32 {
                MachineTrapBehavior::HostedExitReturnedV1
            } else if semantic == MachineSemanticKind::HostedWriteByteI32 {
                MachineTrapBehavior::HostedWriteFailureV1
            } else {
                MachineTrapBehavior::NeverV1
            },
            barrier: if matches!(
                semantic,
                MachineSemanticKind::HostedWriteByteI32 | MachineSemanticKind::HostedExitProcessI32
            ) {
                MachineBarrier::ExternalEffect
            } else if matches!(
                semantic,
                MachineSemanticKind::ConditionalBranchNonZero
                    | MachineSemanticKind::ConditionalBranchU64LessThan
                    | MachineSemanticKind::ConditionalBranchI64LessThan
                    | MachineSemanticKind::ReturnScalar
                    | MachineSemanticKind::ReturnUnit
                    | MachineSemanticKind::ReturnAggregate
            ) {
                MachineBarrier::ControlFlow
            } else if matches!(
                semantic,
                MachineSemanticKind::CallScalar
                    | MachineSemanticKind::CallUnit
                    | MachineSemanticKind::CallAggregate
                    | MachineSemanticKind::NormalizedForeignCall
            ) {
                MachineBarrier::Call
            } else {
                MachineBarrier::None
            },
            call: if semantic == MachineSemanticKind::NormalizedForeignCall {
                MachineCallEffect::ExternalNormalReturnV1 {
                    pre_call_stack_alignment: 16,
                }
            } else if matches!(
                semantic,
                MachineSemanticKind::CallScalar
                    | MachineSemanticKind::CallUnit
                    | MachineSemanticKind::CallAggregate
            ) {
                MachineCallEffect::InternalNormalReturnV1 {
                    pre_call_stack_alignment: 16,
                }
            } else {
                MachineCallEffect::NoneV1
            },
            cleanup: MachineCleanupEffect::NoneV1,
            alternatives: vec![MachineAlternative {
                key: MachineAlternativeKey {
                    family: semantic.into(),
                    variant: 0,
                },
                applicability: MachineAlternativeApplicability::Always,
                size: MachineSizeKnowledge::ExactBytes(
                    if semantic == MachineSemanticKind::CopyBytes {
                        36
                    } else {
                        4
                    },
                ),
                latency: MachineLatencyKnowledge::StableBaselineUnavailable,
                encoded: if semantic == MachineSemanticKind::CopyBytes {
                    let mut encoded =
                        MachineEncodedEffects::fallthrough_v1(vec![0, 1, 2], vec![3, 4]);
                    encoded.memory = MachineEncodedMemoryEffect::CopyBytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                        count_operand: 2,
                    };
                    encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
                    encoded.implicit_unit_clobbers = vec![register_model::RegisterUnitId(0)];
                    encoded
                } else if semantic == MachineSemanticKind::ZeroBytes {
                    let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2]);
                    encoded.memory = MachineEncodedMemoryEffect::ZeroBytesV1 {
                        destination_pointer_operand: 0,
                        count_operand: 1,
                    };
                    encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
                    encoded.implicit_unit_clobbers = vec![register_model::RegisterUnitId(0)];
                    encoded
                } else if semantic == MachineSemanticKind::HostedExitProcessI32 {
                    let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0], vec![]);
                    encoded.trap = MachineEncodedTrapBehavior::HostedExitReturnedV1;
                    encoded.control = MachineEncodedControlEffect::HostedExitOrTrapV1;
                    encoded
                } else if semantic == MachineSemanticKind::HostedWriteByteI32 {
                    let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0], vec![]);
                    encoded.memory = MachineEncodedMemoryEffect::HostedWriteByteV1 {
                        stack_pointer: register_model::RegisterViewId(7),
                    };
                    encoded.trap = MachineEncodedTrapBehavior::HostedWriteFailureV1;
                    encoded.control = MachineEncodedControlEffect::HostedWriteReturnOrTrapV1;
                    encoded
                } else {
                    MachineEncodedEffects::fallthrough_v1(vec![], vec![])
                },
            }],
        }
    }

    fn catalog() -> MachineEffectCatalog {
        MachineEffectCatalog {
            target: NativeTarget::linux_x64(),
            register_constraints: RegisterConstraintCatalogIdentity::from_bytes([1; 32]),
            selected_keys: keys(),
            declarations: MachineSemanticKind::ALL
                .into_iter()
                .map(declaration)
                .collect(),
        }
    }

    #[test]
    fn byte_copy_catalog_identity_binds_key_and_both_dynamic_pointers() {
        let source = catalog();
        let baseline = machine_effect_catalog_identity(&source);
        for mutation in 0..3 {
            let mut changed = source.clone();
            if mutation == 0 {
                changed.selected_keys.copy_bytes = None;
            } else {
                let declaration = changed
                    .declaration_by_semantic_mut(MachineSemanticKind::CopyBytes)
                    .unwrap();
                declaration.alternatives[0].encoded.memory =
                    MachineEncodedMemoryEffect::CopyBytesV1 {
                        source_pointer_operand: if mutation == 1 { 1 } else { 0 },
                        destination_pointer_operand: if mutation == 2 { 0 } else { 1 },
                        count_operand: 2,
                    };
            }
            assert_ne!(baseline, machine_effect_catalog_identity(&changed));
        }
    }

    #[test]
    fn zero_fill_catalog_identity_binds_key_and_dynamic_operands() {
        let source = catalog();
        let baseline = machine_effect_catalog_identity(&source);
        for mutation in 0..4 {
            let mut changed = source.clone();
            if mutation == 0 {
                changed.selected_keys.zero_bytes = None;
            } else {
                let declaration = changed
                    .declarations
                    .iter_mut()
                    .find(|declaration| declaration.semantic == MachineSemanticKind::ZeroBytes)
                    .unwrap();
                if mutation == 3 {
                    declaration.memory = MachineMemoryEffect::CopyBytesV1;
                } else {
                    declaration.alternatives[0].encoded.memory =
                        MachineEncodedMemoryEffect::ZeroBytesV1 {
                            destination_pointer_operand: if mutation == 1 { 1 } else { 0 },
                            count_operand: if mutation == 2 { 2 } else { 1 },
                        };
                }
            }
            assert_ne!(baseline, machine_effect_catalog_identity(&changed));
        }
    }

    #[test]
    fn wrapping_add_catalog_reuses_the_add_constraint_without_exact_semantics() {
        assert_eq!(semantic_kind_tag(MachineSemanticKind::WrappingAddI64), 58);
        eq!(alternative_family_tag(MachineAlternativeFamily::WrappingAddI64) => 58);
        eq!(keys().for_semantic(MachineSemanticKind::WrappingAddI64) => Some(keys().add_i64));
        let source = catalog();
        let baseline = machine_effect_catalog_identity(&source);
        let mut changed = source;
        let declaration = changed
            .declaration_by_semantic_mut(MachineSemanticKind::WrappingAddI64)
            .unwrap();
        declaration.semantic = MachineSemanticKind::ExactAddI64;
        assert_ne!(baseline, machine_effect_catalog_identity(&changed));
    }

    #[test]
    fn remainder_catalog_identity_binds_its_key_and_distinct_semantic_family() {
        assert_eq!(semantic_kind_tag(MachineSemanticKind::ExactDivideU64), 56);
        eq!(semantic_kind_tag(MachineSemanticKind::WrappingRemainderI64) => 57);
        eq!(alternative_family_tag(MachineAlternativeFamily::ExactDivideU64) => 56);
        eq!(alternative_family_tag(MachineAlternativeFamily::WrappingRemainderI64) => 57);
        let source = catalog();
        let baseline = machine_effect_catalog_identity(&source);
        let mut changed = source.clone();
        changed.selected_keys.remainder_i64 = instruction(39);
        assert_ne!(baseline, machine_effect_catalog_identity(&changed));
        let mut changed = source;
        let declaration = changed
            .declarations
            .iter_mut()
            .find(|declaration| declaration.semantic == MachineSemanticKind::WrappingRemainderI64)
            .unwrap();
        declaration.semantic = MachineSemanticKind::ExactDivideU64;
        assert_ne!(baseline, machine_effect_catalog_identity(&changed));
    }

    #[test]
    fn widened_arithmetic_semantics_bind_distinct_tags_and_keys() {
        for (semantic, tag) in [
            (MachineSemanticKind::ExactRemainderU64, 89),
            (MachineSemanticKind::WrappingSubtractI64, 90),
            (MachineSemanticKind::WrappingMultiplyI64, 91),
            (MachineSemanticKind::WrappingDivideI64, 92),
            (MachineSemanticKind::BitwiseOrI64, 93),
            (MachineSemanticKind::BitwiseNotI64, 94),
            (MachineSemanticKind::WrappingShiftLeftI64, 105),
            (MachineSemanticKind::WrappingShiftRightI64, 106),
            (MachineSemanticKind::WrappingShiftRightU64, 107),
            (MachineSemanticKind::ExactShiftLeftI64, 108),
            (MachineSemanticKind::ExactShiftRightI64, 109),
            (MachineSemanticKind::ExactShiftRightU64, 110),
            (MachineSemanticKind::ExactDivideI64, 112),
            (MachineSemanticKind::ExactRemainderI64, 113),
        ] {
            assert_eq!(semantic_kind_tag(semantic), tag);
            eq!(alternative_family_tag(MachineAlternativeFamily::from(semantic)) => tag);
            assert!(MachineSemanticKind::ALL.contains(&semantic));
        }
        let keys = keys();
        eq!(keys.for_semantic(MachineSemanticKind::ExactRemainderU64) => Some(keys.remainder_u64));
        eq!(keys.for_semantic(MachineSemanticKind::WrappingDivideI64) => Some(keys.divide_i64));
        eq!(keys.for_semantic(MachineSemanticKind::WrappingSubtractI64) => Some(keys.subtract_i64));
        eq!(keys.for_semantic(MachineSemanticKind::WrappingMultiplyI64) => Some(keys.multiply_i64));
        eq!(keys.for_semantic(MachineSemanticKind::BitwiseOrI64) => Some(keys.subtract_i64));
        eq!(keys.for_semantic(MachineSemanticKind::BitwiseNotI64) => Some(keys.copy_i64));
        eq!(keys.for_semantic(MachineSemanticKind::ExtendIntegerWord) => Some(keys.extend_integer_word));
        for semantic in [
            MachineSemanticKind::WrappingShiftLeftI64,
            MachineSemanticKind::WrappingShiftRightI64,
            MachineSemanticKind::WrappingShiftRightU64,
            MachineSemanticKind::ExactShiftLeftI64,
            MachineSemanticKind::ExactShiftRightI64,
            MachineSemanticKind::ExactShiftRightU64,
        ] {
            assert_eq!(keys.for_semantic(semantic), Some(keys.shift_i64));
        }
        let source = catalog();
        let baseline = machine_effect_catalog_identity(&source);
        for mutation in 0..4 {
            let mut changed = source.clone();
            match mutation {
                0 => changed.selected_keys.remainder_u64 = instruction(47),
                1 => changed.selected_keys.divide_i64 = instruction(47),
                2 => {
                    changed
                        .declaration_by_semantic_mut(MachineSemanticKind::ExactRemainderU64)
                        .unwrap()
                        .semantic = MachineSemanticKind::ExactDivideU64
                }
                _ => {
                    changed
                        .declaration_by_semantic_mut(MachineSemanticKind::WrappingDivideI64)
                        .unwrap()
                        .semantic = MachineSemanticKind::WrappingRemainderI64
                }
            }
            assert_ne!(
                baseline,
                machine_effect_catalog_identity(&changed),
                "mutation {mutation}"
            );
        }
    }

    #[test]
    fn integer_float_conversions_select_their_exact_control_constraint() {
        use crate::{
            IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation, IeeeFloatFormat,
            IeeeFloatIntegerCarrier, IeeeFloatToIntegerDomain,
        };

        let keys = keys();
        let semantic = |operation| {
            MachineSemanticKind::NearestIeeeFloatArithmetic(IeeeFloatArithmeticForm {
                operation,
                format: IeeeFloatFormat::Binary64,
            })
        };
        for operation in [
            IeeeFloatArithmeticOperation::FromInteger(IeeeFloatIntegerCarrier::U64),
            IeeeFloatArithmeticOperation::TruncateToInteger {
                target: IeeeFloatIntegerCarrier::U64,
                domain: IeeeFloatToIntegerDomain::Exact,
            },
            IeeeFloatArithmeticOperation::TruncateToInteger {
                target: IeeeFloatIntegerCarrier::I32,
                domain: IeeeFloatToIntegerDomain::Trapping,
            },
        ] {
            eq!(keys.for_semantic(semantic(operation)) => keys.ieee_float_conversion_control);
        }
        for operation in [
            IeeeFloatArithmeticOperation::Negate,
            IeeeFloatArithmeticOperation::FromInteger(IeeeFloatIntegerCarrier::I64),
            IeeeFloatArithmeticOperation::TruncateToInteger {
                target: IeeeFloatIntegerCarrier::I32,
                domain: IeeeFloatToIntegerDomain::Exact,
            },
            IeeeFloatArithmeticOperation::TruncateToInteger {
                target: IeeeFloatIntegerCarrier::I32,
                domain: IeeeFloatToIntegerDomain::Saturating,
            },
        ] {
            eq!(keys.for_semantic(semantic(operation)) => keys.ieee_float_unary);
        }

        let mut aliased = keys;
        aliased.ieee_float_conversion_control = aliased.ieee_float_unary;
        let inventory = aliased.in_identity_order();
        assert_eq!(
            inventory
                .iter()
                .filter(|key| Some(**key) == aliased.ieee_float_unary)
                .count(),
            1
        );
    }

    #[test]
    fn saturating_catalog_identity_binds_keys_and_gives_every_carrier_a_distinct_family() {
        use crate::{SaturatingCarrier, SaturatingOperation, saturating_family_tag};
        eq!(saturating_family_tag(SaturatingOperation::Subtract, SaturatingCarrier::U64) => 54);
        eq!(saturating_family_tag(SaturatingOperation::Add, SaturatingCarrier::U64) => 55);
        eq!(saturating_family_tag(SaturatingOperation::Add, SaturatingCarrier::I32) => 60);
        eq!(saturating_family_tag(SaturatingOperation::Subtract, SaturatingCarrier::I32) => 61);
        eq!(saturating_family_tag(SaturatingOperation::Divide, SaturatingCarrier::I32) => 62);
        let mut tags = Vec::new();
        for carrier in SaturatingCarrier::ALL {
            for (semantic, family, operation) in [
                (
                    MachineSemanticKind::SaturatingAdd(carrier),
                    MachineAlternativeFamily::SaturatingAdd(carrier),
                    SaturatingOperation::Add,
                ),
                (
                    MachineSemanticKind::SaturatingSubtract(carrier),
                    MachineAlternativeFamily::SaturatingSubtract(carrier),
                    SaturatingOperation::Subtract,
                ),
                (
                    MachineSemanticKind::SaturatingDivide(carrier),
                    MachineAlternativeFamily::SaturatingDivide(carrier),
                    SaturatingOperation::Divide,
                ),
                (
                    MachineSemanticKind::SaturatingRemainder(carrier),
                    MachineAlternativeFamily::SaturatingRemainder(carrier),
                    SaturatingOperation::Remainder,
                ),
                (
                    MachineSemanticKind::SaturatingMultiply(carrier),
                    MachineAlternativeFamily::SaturatingMultiply(carrier),
                    SaturatingOperation::Multiply,
                ),
            ] {
                let tag = saturating_family_tag(operation, carrier);
                assert_eq!(semantic_kind_tag(semantic), u16::from(tag));
                assert_eq!(alternative_family_tag(family), u16::from(tag));
                assert_eq!(MachineAlternativeFamily::from(semantic), family);
                assert!(MachineSemanticKind::ALL.contains(&semantic));
                tags.push(tag);
            }
        }
        let every_tag: std::collections::BTreeSet<(u16, Option<u8>)> = MachineSemanticKind::ALL
            .iter()
            .map(|semantic| {
                (
                    semantic_kind_tag(*semantic),
                    super::semantic_kind_payload(*semantic),
                )
            })
            .collect();
        assert_eq!(every_tag.len(), MachineSemanticKind::ALL.len());
        tags.sort_unstable();
        tags.dedup();
        assert_eq!(tags.len(), 40);
        let source = catalog();
        let baseline = machine_effect_catalog_identity(&source);
        for mutation in 0..9 {
            let mut changed = source.clone();
            match mutation {
                0 => changed.selected_keys.saturating_add_clamped = instruction(43),
                1 => changed.selected_keys.saturating_subtract_clamped = instruction(43),
                2 => changed.selected_keys.saturating_divide_signed = instruction(43),
                7 => changed.selected_keys.saturating_multiply_clamped = instruction(43),
                8 => changed.selected_keys.saturating_multiply_u64 = instruction(43),
                _ => {
                    let (from, to) = match mutation {
                        3 => (
                            MachineSemanticKind::SaturatingAdd(SaturatingCarrier::I32),
                            MachineSemanticKind::SaturatingAdd(SaturatingCarrier::U64),
                        ),
                        4 => (
                            MachineSemanticKind::SaturatingSubtract(SaturatingCarrier::I32),
                            MachineSemanticKind::SaturatingAdd(SaturatingCarrier::I32),
                        ),
                        5 => (
                            MachineSemanticKind::SaturatingDivide(SaturatingCarrier::I32),
                            MachineSemanticKind::ExactDivideU64,
                        ),
                        _ => (
                            MachineSemanticKind::SaturatingAdd(SaturatingCarrier::I8),
                            MachineSemanticKind::SaturatingAdd(SaturatingCarrier::I16),
                        ),
                    };
                    changed
                        .declarations
                        .iter_mut()
                        .find(|declaration| declaration.semantic == from)
                        .unwrap()
                        .semantic = to;
                }
            }
            assert_ne!(
                baseline,
                machine_effect_catalog_identity(&changed),
                "mutation {mutation}"
            );
        }
    }

    #[test]
    fn identity_binds_memory_call_and_subtraction_alternatives() {
        let source = catalog();
        let baseline = machine_effect_catalog_identity(&source);
        assert_eq!(baseline, machine_effect_catalog_identity(&source));

        let mut changed = source.clone();
        changed.target = NativeTarget::linux_arm64();
        assert_ne!(baseline, machine_effect_catalog_identity(&changed));
        let mut changed = source.clone();
        changed.register_constraints = RegisterConstraintCatalogIdentity::from_bytes([2; 32]);
        assert_ne!(baseline, machine_effect_catalog_identity(&changed));
        let mut changed = source.clone();
        changed.selected_keys.subtract_i64 = instruction(99);
        assert_ne!(baseline, machine_effect_catalog_identity(&changed));
        let mut changed = source.clone();
        changed.selected_keys.call_unit.clear();
        assert_ne!(baseline, machine_effect_catalog_identity(&changed));
        let mut changed = source.clone();
        let call = changed
            .declaration_by_semantic_mut(MachineSemanticKind::CallUnit)
            .unwrap();
        call.call = MachineCallEffect::InternalNormalReturnV1 {
            pre_call_stack_alignment: 32,
        };
        assert_ne!(baseline, machine_effect_catalog_identity(&changed));
        let mut changed = source.clone();
        let subtract = changed
            .declaration_by_semantic_mut(MachineSemanticKind::ExactSubtractI64)
            .unwrap();
        subtract.alternatives[0].applicability =
            MachineAlternativeApplicability::ResultAliasesOperand {
                result: 2,
                operand: 0,
            };
        assert_ne!(baseline, machine_effect_catalog_identity(&changed));
        let mut changed = source;
        changed.declarations[0].barrier = MachineBarrier::ControlFlow;
        assert_ne!(baseline, machine_effect_catalog_identity(&changed));
    }

    #[test]
    fn identity_distinguishes_call_arity_order_and_role_boundaries() {
        let mut source = catalog();
        source
            .selected_keys
            .call_scalar
            .push(RegisterConstraintKey {
                family: RegisterConstraintFamily::Call,
                variant: 4,
            });
        let baseline = machine_effect_catalog_identity(&source);
        let mut reordered = source.clone();
        reordered.selected_keys.call_scalar.swap(0, 1);
        assert_ne!(baseline, machine_effect_catalog_identity(&reordered));
        let mut relabeled = source.clone();
        let structural_key = relabeled.selected_keys.call_unit.remove(0);
        relabeled
            .selected_keys
            .call_scalar
            .insert(0, structural_key);
        eq!(source.selected_keys.in_identity_order() => relabeled.selected_keys.in_identity_order());
        assert_ne!(baseline, machine_effect_catalog_identity(&relabeled));
    }

    #[test]
    fn identity_distinguishes_foreign_call_and_return_role_boundaries() {
        let source = catalog();
        let mut relabeled = source.clone();
        let call_key = relabeled.selected_keys.call_normalized_foreign.remove(0);
        relabeled.selected_keys.return_aggregate.insert(0, call_key);
        eq!(source.selected_keys.in_identity_order() => relabeled.selected_keys.in_identity_order());
        assert_ne!(
            machine_effect_catalog_identity(&source),
            machine_effect_catalog_identity(&relabeled)
        );
    }

    #[test]
    fn identity_distinguishes_narrow_load_keys_and_semantics() {
        let source = catalog();
        let baseline = machine_effect_catalog_identity(&source);
        for mutation in 0..3 {
            let mut changed = source.clone();
            match mutation {
                0 => changed.selected_keys.load8 = None,
                1 => changed.selected_keys.load16 = None,
                _ => {
                    let load = changed
                        .declaration_by_semantic_mut(MachineSemanticKind::Load8)
                        .unwrap();
                    load.semantic = MachineSemanticKind::Load16;
                }
            }
            assert_ne!(baseline, machine_effect_catalog_identity(&changed));
        }
    }

    macro_rules! row {
        ($a:expr => $b:expr) => {
            ($a, $b)
        };
    }

    const PINNED_ALTERNATIVE_FAMILY_TAGS: [(MachineAlternativeFamily, u16); 189] = [
        (MachineAlternativeFamily::InterruptControl, 256),
        (MachineAlternativeFamily::MemoryFence, 257),
        (MachineAlternativeFamily::InvokeNoNormal, 258),
        (MachineAlternativeFamily::GlobalDescriptorTableLoad, 259),
        (MachineAlternativeFamily::GlobalDescriptorTableStore, 260),
        (MachineAlternativeFamily::TaskRegisterActivate, 261),
        (MachineAlternativeFamily::TaskRegisterRead, 262),
        (MachineAlternativeFamily::CodeSegmentReload, 263),
        (MachineAlternativeFamily::DataSegmentReload, 264),
        (MachineAlternativeFamily::SegmentSelectorRead, 265),
        (MachineAlternativeFamily::PortWrite, 239),
        (MachineAlternativeFamily::SystemRegisterRead, 247),
        (MachineAlternativeFamily::SystemRegisterWrite, 248),
        (MachineAlternativeFamily::PortRegisterRead, 249),
        (MachineAlternativeFamily::PortRegisterWrite, 250),
        (MachineAlternativeFamily::ModelSpecificRead, 251),
        (MachineAlternativeFamily::ModelSpecificWrite, 252),
        (MachineAlternativeFamily::ProcessorHalt, 253),
        (MachineAlternativeFamily::ControlRegisterRead, 254),
        (MachineAlternativeFamily::ControlRegisterWrite, 255),
        (MachineAlternativeFamily::AtomicFence, 238),
        (MachineAlternativeFamily::Crash, 111),
        (MachineAlternativeFamily::InstalledInterruptCpuCheck, 266),
        (MachineAlternativeFamily::InstalledInterruptTaskCommit, 267),
        (
            MachineAlternativeFamily::InstalledInterruptTablePublication,
            268,
        ),
        (MachineAlternativeFamily::PrivilegedCrash, 269),
        (MachineAlternativeFamily::PackedAddI16x8, 273),
        (MachineAlternativeFamily::PackedSubI16x8, 274),
        (MachineAlternativeFamily::PackedShuffleI16x8, 275),
        (MachineAlternativeFamily::PackedShuffleGeneralI16x8, 276),
        (
            MachineAlternativeFamily::PackedShiftRightArithmeticI16x8,
            277,
        ),
        (MachineAlternativeFamily::PackedWidenU8x8ToI16x8, 278),
        (
            MachineAlternativeFamily::PackedNarrowI16x8ToU8x8Saturating,
            279,
        ),
        (MachineAlternativeFamily::PackedLoadI16x4ZeroExtend, 280),
        (MachineAlternativeFamily::PackedWidenU8x4ToI16x8, 281),
        (
            MachineAlternativeFamily::PackedNarrowI16x8ToU8x4Saturating,
            282,
        ),
        (MachineAlternativeFamily::PackedLoad128, 283),
        (MachineAlternativeFamily::PackedStore128, 284),
        (MachineAlternativeFamily::PackedLoad64ZeroExtend, 285),
        (MachineAlternativeFamily::PackedStore64, 286),
        (MachineAlternativeFamily::PackedLoad32ZeroExtend, 287),
        (MachineAlternativeFamily::PackedStore32, 288),
        (MachineAlternativeFamily::PackedMaterializeZero, 289),
        (MachineAlternativeFamily::PackedFromGpr64ZeroExtend, 290),
        (MachineAlternativeFamily::PackedFromGpr64Pair, 291),
        (MachineAlternativeFamily::PackedAddI16x8Reg, 292),
        (MachineAlternativeFamily::PackedSubI16x8Reg, 293),
        (
            MachineAlternativeFamily::PackedShiftRightArithmeticI16x8Reg,
            294,
        ),
        (MachineAlternativeFamily::PackedShuffleI16x8Reg, 295),
        (MachineAlternativeFamily::PackedWidenU8x8ToI16x8Reg, 296),
        (
            MachineAlternativeFamily::PackedNarrowI16x8ToU8x8SaturatingReg,
            297,
        ),
        (MachineAlternativeFamily::PackedAddU8x16, 298),
        (MachineAlternativeFamily::PackedMinI16x8, 299),
        (MachineAlternativeFamily::PackedCmpGtI16x8, 300),
        (MachineAlternativeFamily::PackedBitAndI16x8, 301),
        (MachineAlternativeFamily::PackedBitAndNotI16x8, 302),
        (MachineAlternativeFamily::PackedAbsI16x8, 303),
        (MachineAlternativeFamily::PackedAddU8x16Reg, 304),
        (MachineAlternativeFamily::PackedMinI16x8Reg, 305),
        (MachineAlternativeFamily::PackedCmpGtI16x8Reg, 306),
        (MachineAlternativeFamily::PackedBitAndI16x8Reg, 307),
        (MachineAlternativeFamily::PackedBitAndNotI16x8Reg, 308),
        (MachineAlternativeFamily::PackedAbsI16x8Reg, 309),
        (MachineAlternativeFamily::PackedAddU32x4, 310),
        (MachineAlternativeFamily::PackedUdotU8x16ToU32x4, 311),
        (MachineAlternativeFamily::PackedBitXorU64x2, 312),
        (MachineAlternativeFamily::PackedClmulStepU64x2, 313),
        (MachineAlternativeFamily::PackedAddU32x4Reg, 314),
        (MachineAlternativeFamily::PackedUdotU8x16ToU32x4Reg, 315),
        (MachineAlternativeFamily::PackedBitXorU64x2Reg, 316),
        (MachineAlternativeFamily::PackedClmulStepU64x2Reg, 317),
        (MachineAlternativeFamily::PackedClmulXorU64x2Reg, 318),
        (MachineAlternativeFamily::CopyBytes, 59),
        (MachineAlternativeFamily::BitwiseAndI64, 51),
        (MachineAlternativeFamily::BitwiseXorI64, 52),
        (MachineAlternativeFamily::CallAggregate, 35),
        (MachineAlternativeFamily::ReturnAggregate, 36),
        (MachineAlternativeFamily::HostedExitProcessI32, 31),
        (MachineAlternativeFamily::LoadPacked3, 46),
        (MachineAlternativeFamily::LoadPacked5, 47),
        (MachineAlternativeFamily::LoadPacked6, 48),
        (MachineAlternativeFamily::LoadPacked7, 49),
        (MachineAlternativeFamily::StorePacked, 50),
        (MachineAlternativeFamily::Load8, 33),
        (MachineAlternativeFamily::Load16, 34),
        (MachineAlternativeFamily::Load32, 30),
        (MachineAlternativeFamily::Float32ToBits, 26),
        (MachineAlternativeFamily::Float64ToBits, 27),
        (MachineAlternativeFamily::BitsToFloat32, 28),
        (MachineAlternativeFamily::BitsToFloat64, 29),
        (MachineAlternativeFamily::Load8Indexed, 21),
        (MachineAlternativeFamily::Load16Indexed, 270),
        (MachineAlternativeFamily::Load32Indexed, 271),
        (MachineAlternativeFamily::Load64Indexed, 272),
        (MachineAlternativeFamily::CompareI64Zero, 0),
        (MachineAlternativeFamily::MaterializeI64, 1),
        (MachineAlternativeFamily::CopyI64, 2),
        (MachineAlternativeFamily::ExactAddI64, 3),
        (MachineAlternativeFamily::ExactAddI64Immediate, 4),
        (MachineAlternativeFamily::ExactSubtractI64, 5),
        (MachineAlternativeFamily::ExactDivideU64, 56),
        (MachineAlternativeFamily::ExactSubtractI64Immediate, 8),
        (MachineAlternativeFamily::ConditionalBranchNonZero, 6),
        (MachineAlternativeFamily::ReturnScalar, 7),
        (MachineAlternativeFamily::ReturnUnit, 9),
        (MachineAlternativeFamily::CompareI64, 10),
        (MachineAlternativeFamily::CompareI64Immediate, 53),
        (MachineAlternativeFamily::ConditionalBranchU64LessThan, 11),
        (MachineAlternativeFamily::ConditionalBranchI64LessThan, 12),
        (MachineAlternativeFamily::CallScalar, 13),
        (MachineAlternativeFamily::Jump, 14),
        (MachineAlternativeFamily::ZeroExtendU8, 15),
        (MachineAlternativeFamily::ZeroExtendU32, 20),
        (MachineAlternativeFamily::ZeroExtendU16, 37),
        (MachineAlternativeFamily::ExtendIntegerWord, 310),
        (MachineAlternativeFamily::SignExtendI8, 38),
        (MachineAlternativeFamily::SignExtendI16, 39),
        (MachineAlternativeFamily::SignExtendI32, 40),
        (MachineAlternativeFamily::Load64, 16),
        (MachineAlternativeFamily::Store64, 17),
        (MachineAlternativeFamily::FrameAddress, 18),
        (MachineAlternativeFamily::ImageAddress, 232),
        (MachineAlternativeFamily::ScanByteSequence, 233),
        (MachineAlternativeFamily::CompareByteSequences, 234),
        (MachineAlternativeFamily::ZeroBytes, 235),
        (MachineAlternativeFamily::LoadEncodedScalar, 236),
        (MachineAlternativeFamily::StoreEncodedScalar, 237),
        (MachineAlternativeFamily::CallUnit, 19),
        (MachineAlternativeFamily::ByteViewAddress, 22),
        (MachineAlternativeFamily::HostedReadByte, 32),
        (MachineAlternativeFamily::HostedWriteByteI32, 23),
        (MachineAlternativeFamily::Store, 24),
        (MachineAlternativeFamily::AddressOffset, 25),
        (MachineAlternativeFamily::MaterializeBooleanEqual, 41),
        (MachineAlternativeFamily::MaterializeBooleanU64LessThan, 42),
        (MachineAlternativeFamily::MaterializeBooleanI64LessThan, 43),
        row!(MachineAlternativeFamily::MaterializeBooleanU64LessOrEqual => 44),
        row!(MachineAlternativeFamily::MaterializeBooleanI64LessOrEqual => 45),
        (MachineAlternativeFamily::WrappingRemainderI64, 57),
        (MachineAlternativeFamily::WrappingAddI64, 58),
        row!(MachineAlternativeFamily::SaturatingAdd(SaturatingCarrier::I8) => 63),
        row!(MachineAlternativeFamily::SaturatingAdd(SaturatingCarrier::I16) => 64),
        row!(MachineAlternativeFamily::SaturatingAdd(SaturatingCarrier::I32) => 60),
        row!(MachineAlternativeFamily::SaturatingAdd(SaturatingCarrier::I64) => 66),
        row!(MachineAlternativeFamily::SaturatingAdd(SaturatingCarrier::U8) => 67),
        row!(MachineAlternativeFamily::SaturatingAdd(SaturatingCarrier::U16) => 68),
        row!(MachineAlternativeFamily::SaturatingAdd(SaturatingCarrier::U32) => 69),
        row!(MachineAlternativeFamily::SaturatingAdd(SaturatingCarrier::U64) => 55),
        row!(MachineAlternativeFamily::SaturatingSubtract(SaturatingCarrier::I8) => 71),
        row!(MachineAlternativeFamily::SaturatingSubtract(SaturatingCarrier::I16) => 72),
        row!(MachineAlternativeFamily::SaturatingSubtract(SaturatingCarrier::I32) => 61),
        row!(MachineAlternativeFamily::SaturatingSubtract(SaturatingCarrier::I64) => 74),
        row!(MachineAlternativeFamily::SaturatingSubtract(SaturatingCarrier::U8) => 75),
        row!(MachineAlternativeFamily::SaturatingSubtract(SaturatingCarrier::U16) => 76),
        row!(MachineAlternativeFamily::SaturatingSubtract(SaturatingCarrier::U32) => 77),
        row!(MachineAlternativeFamily::SaturatingSubtract(SaturatingCarrier::U64) => 54),
        row!(MachineAlternativeFamily::SaturatingDivide(SaturatingCarrier::I8) => 79),
        row!(MachineAlternativeFamily::SaturatingDivide(SaturatingCarrier::I16) => 80),
        row!(MachineAlternativeFamily::SaturatingDivide(SaturatingCarrier::I32) => 62),
        row!(MachineAlternativeFamily::SaturatingDivide(SaturatingCarrier::I64) => 82),
        row!(MachineAlternativeFamily::SaturatingDivide(SaturatingCarrier::U8) => 83),
        row!(MachineAlternativeFamily::SaturatingDivide(SaturatingCarrier::U16) => 84),
        row!(MachineAlternativeFamily::SaturatingDivide(SaturatingCarrier::U32) => 85),
        row!(MachineAlternativeFamily::SaturatingDivide(SaturatingCarrier::U64) => 86),
        row!(MachineAlternativeFamily::SaturatingRemainder(SaturatingCarrier::I8) => 95),
        row!(MachineAlternativeFamily::SaturatingRemainder(SaturatingCarrier::I16) => 96),
        row!(MachineAlternativeFamily::SaturatingRemainder(SaturatingCarrier::I32) => 97),
        row!(MachineAlternativeFamily::SaturatingRemainder(SaturatingCarrier::I64) => 98),
        row!(MachineAlternativeFamily::SaturatingRemainder(SaturatingCarrier::U8) => 99),
        row!(MachineAlternativeFamily::SaturatingRemainder(SaturatingCarrier::U16) => 100),
        row!(MachineAlternativeFamily::SaturatingRemainder(SaturatingCarrier::U32) => 101),
        row!(MachineAlternativeFamily::SaturatingRemainder(SaturatingCarrier::U64) => 102),
        (MachineAlternativeFamily::NormalizedForeignCall, 87),
        (MachineAlternativeFamily::ExactMultiplyI64, 88),
        (MachineAlternativeFamily::ExactRemainderU64, 89),
        (MachineAlternativeFamily::WrappingSubtractI64, 90),
        (MachineAlternativeFamily::WrappingMultiplyI64, 91),
        (MachineAlternativeFamily::WrappingDivideI64, 92),
        (MachineAlternativeFamily::BitwiseOrI64, 93),
        (MachineAlternativeFamily::BitwiseNotI64, 94),
        (MachineAlternativeFamily::SaveFloatingControl, 103),
        (MachineAlternativeFamily::RestoreFloatingControl, 104),
        (MachineAlternativeFamily::WrappingShiftLeftI64, 105),
        (MachineAlternativeFamily::WrappingShiftRightI64, 106),
        (MachineAlternativeFamily::WrappingShiftRightU64, 107),
        (MachineAlternativeFamily::ExactShiftLeftI64, 108),
        (MachineAlternativeFamily::ExactShiftRightI64, 109),
        (MachineAlternativeFamily::ExactShiftRightU64, 110),
        (MachineAlternativeFamily::ExactDivideI64, 112),
        (MachineAlternativeFamily::ExactRemainderI64, 113),
        row!(MachineAlternativeFamily::SaturatingMultiply(SaturatingCarrier::I8) => 114),
        row!(MachineAlternativeFamily::SaturatingMultiply(SaturatingCarrier::I16) => 115),
        row!(MachineAlternativeFamily::SaturatingMultiply(SaturatingCarrier::I32) => 116),
        row!(MachineAlternativeFamily::SaturatingMultiply(SaturatingCarrier::I64) => 117),
        row!(MachineAlternativeFamily::SaturatingMultiply(SaturatingCarrier::U8) => 118),
        row!(MachineAlternativeFamily::SaturatingMultiply(SaturatingCarrier::U16) => 119),
        row!(MachineAlternativeFamily::SaturatingMultiply(SaturatingCarrier::U32) => 120),
        row!(MachineAlternativeFamily::SaturatingMultiply(SaturatingCarrier::U64) => 121),
    ];

    #[test]
    fn alternative_family_tag_is_pinned_for_every_family() {
        for (family, expected) in PINNED_ALTERNATIVE_FAMILY_TAGS {
            assert_eq!(alternative_family_tag(family), expected, "{family:?}");
        }
        for semantic in MachineSemanticKind::ALL {
            let family = MachineAlternativeFamily::from(semantic);
            if matches!(
                family,
                MachineAlternativeFamily::AccessorScalarAccess(_)
                    | MachineAlternativeFamily::TrappingInteger(_)
                    | MachineAlternativeFamily::AtomicAccess(_)
                    | MachineAlternativeFamily::NearestIeeeFloatArithmetic(_)
                    | MachineAlternativeFamily::FloatResultPolicy(_)
            ) {
                continue;
            }
            assert!(
                PINNED_ALTERNATIVE_FAMILY_TAGS
                    .iter()
                    .any(|(pinned, _)| *pinned == family),
                "{family:?} has no pinned identity tag",
            );
        }
    }

    const PINNED_TRAPPING_FAMILY_TAGS: [(TrappingOperation, SaturatingCarrier, u16); 7] = [
        (TrappingOperation::Add, SaturatingCarrier::I8, 122),
        (TrappingOperation::Add, SaturatingCarrier::U64, 129),
        (TrappingOperation::Subtract, SaturatingCarrier::I8, 130),
        (TrappingOperation::Remainder, SaturatingCarrier::I64, 157),
        (TrappingOperation::ShiftLeft, SaturatingCarrier::U8, 166),
        (
            TrappingOperation::Convert { source: Signed },
            SaturatingCarrier::I8,
            178,
        ),
        (
            TrappingOperation::Convert { source: Unsigned },
            SaturatingCarrier::U64,
            193,
        ),
    ];

    #[test]
    fn trapping_family_tags_are_dense_distinct_and_pinned() {
        for (operation, carrier, expected) in PINNED_TRAPPING_FAMILY_TAGS {
            let form = TrappingForm { operation, carrier };
            let family = MachineAlternativeFamily::TrappingInteger(form);
            assert_eq!(alternative_family_tag(family), expected, "{form:?}");
            eq!(semantic_kind_tag(MachineSemanticKind::TrappingInteger(form)) => expected);
        }
        let fixed = PINNED_ALTERNATIVE_FAMILY_TAGS
            .iter()
            .map(|(_, tag)| *tag)
            .collect::<std::collections::BTreeSet<_>>();
        for form in TrappingForm::ALL {
            let tag = alternative_family_tag(MachineAlternativeFamily::TrappingInteger(form));
            assert_eq!(tag, 122 + u16::from(form.ordinal()));
            assert!(!fixed.contains(&tag), "{form:?} aliases a fixed family tag");
            assert!(MachineSemanticKind::ALL.contains(&MachineSemanticKind::TrappingInteger(form)));
        }
        let every_tag = MachineSemanticKind::ALL
            .iter()
            .map(|semantic| {
                (
                    semantic_kind_tag(*semantic),
                    super::semantic_kind_payload(*semantic),
                )
            })
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(every_tag.len(), MachineSemanticKind::ALL.len());
    }

    #[test]
    fn atomic_family_tags_and_encoded_widths_are_pinned() {
        for (ordinal, form) in crate::AtomicForm::ALL.into_iter().enumerate() {
            assert_eq!(usize::from(form.ordinal()), ordinal);
            let once = matches!(form.operation, crate::AtomicOperation::CompareExchangeOnce);
            let tag = if once {
                u16::from(crate::AtomicForm::ONCE_FAMILY_TAG)
            } else {
                194 + u16::from(form.ordinal())
            };
            assert!(tag < 230 || tag == 240, "{form:?} {tag}");
            assert_eq!(
                alternative_family_tag(MachineAlternativeFamily::AtomicAccess(form)),
                tag,
                "{form:?}"
            );
            eq!(semantic_kind_tag(MachineSemanticKind::AtomicAccess(form)) => tag);
            assert_eq!(
                super::semantic_kind_payload(MachineSemanticKind::AtomicAccess(form)),
                once.then(|| form.width.ordinal())
            );
            let encoded = pinned_effects(
                MachineEncodedMemoryEffect::AtomicPointerV1 {
                    pointer_operand: 0x0201,
                    form,
                },
                MachineEncodedStackEffect::UnchangedV1,
                MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
                MachineEncodedControlEffect::FallThroughV1,
            );
            let mut expected = EMPTY_LIST_PREFIX.to_vec();
            expected.extend_from_slice(&[11, 1, 2, ordinal as u8, 0, 1, 0]);
            assert_eq!(encoded_identity(&encoded), expected);
        }
    }

    #[test]
    fn machine_alternative_key_identity_bytes_are_pinned() {
        for (family, tag) in PINNED_ALTERNATIVE_FAMILY_TAGS {
            let mut bytes = Vec::new();
            encode_machine_alternative_key_identity(
                &mut bytes,
                MachineAlternativeKey {
                    family,
                    variant: 0x0403_0201,
                },
            );
            let mut expected = tag.to_le_bytes().to_vec();
            expected.extend([0x01, 0x02, 0x03, 0x04]);
            assert_eq!(bytes, expected, "{family:?}");
        }
    }

    fn pinned_effects(
        memory: MachineEncodedMemoryEffect,
        stack: MachineEncodedStackEffect,
        trap: MachineEncodedTrapBehavior,
        control: MachineEncodedControlEffect,
    ) -> MachineEncodedEffects {
        MachineEncodedEffects {
            external_operand_reads: Vec::new(),
            external_operand_writes: Vec::new(),
            implicit_unit_uses: Vec::new(),
            implicit_unit_defs: Vec::new(),
            implicit_unit_clobbers: Vec::new(),
            memory,
            stack,
            trap,
            control,
        }
    }

    const EMPTY_LIST_PREFIX: [u8; 40] = [0; 40];

    fn encoded_identity(effects: &MachineEncodedEffects) -> Vec<u8> {
        let mut bytes = Vec::new();
        encode_machine_encoded_effects_identity(&mut bytes, effects);
        bytes
    }

    #[test]
    fn encoded_effect_lists_are_length_prefixed_in_pinned_order() {
        let mut effects = pinned_effects(
            MachineEncodedMemoryEffect::NoneV1,
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::NeverV1,
            MachineEncodedControlEffect::FallThroughV1,
        );
        effects.external_operand_reads = vec![0x0201];
        effects.external_operand_writes = vec![0x0403, 0x0605];
        effects.implicit_unit_uses = vec![RegisterUnitId(0x0807)];
        effects.implicit_unit_defs = vec![RegisterUnitId(0x0a09)];
        effects.implicit_unit_clobbers = vec![RegisterUnitId(0x0c0b)];
        assert_eq!(
            encoded_identity(&effects),
            vec![
                1, 0, 0, 0, 0, 0, 0, 0, 0x01, 0x02, 2, 0, 0, 0, 0, 0, 0, 0, 0x03, 0x04, 0x05, 0x06,
                1, 0, 0, 0, 0, 0, 0, 0, 0x07, 0x08, 1, 0, 0, 0, 0, 0, 0, 0, 0x09, 0x0a, 1, 0, 0, 0,
                0, 0, 0, 0, 0x0b, 0x0c, 0, 0, 0, 0,
            ],
        );
    }

    #[test]
    fn encoded_memory_effect_identity_bytes_are_pinned() {
        let cases: [(MachineEncodedMemoryEffect, &[u8]); 13] = [
            (MachineEncodedMemoryEffect::NoneV1, &[0]),
            (MachineEncodedMemoryEffect::CatalogFenceV1, &[28]),
            (
                MachineEncodedMemoryEffect::ReadTableFieldV1 {
                    pointer_operand: 0x0102,
                    byte_offset: 0x03040506,
                },
                &[19, 2, 1, 6, 5, 4, 3],
            ),
            (
                MachineEncodedMemoryEffect::ReadActivationStackV1 {
                    stack_pointer: RegisterViewId(0x0201),
                    byte_count: 0x0403,
                },
                &[1, 0x01, 0x02, 0x03, 0x04],
            ),
            (
                MachineEncodedMemoryEffect::WriteReturnAddressBelowStackPointerV1 {
                    stack_pointer: RegisterViewId(0x0201),
                    byte_count: 0x0403,
                },
                &[2, 0x01, 0x02, 0x03, 0x04],
            ),
            (
                MachineEncodedMemoryEffect::ReadPointerV1 {
                    pointer_operand: 0x0201,
                    byte_count: 0x0403,
                },
                &[3, 0x01, 0x02, 0x03, 0x04],
            ),
            (
                MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                    stack_pointer: RegisterViewId(0x0201),
                    byte_count: 0x0403,
                },
                &[4, 0x01, 0x02, 0x03, 0x04],
            ),
            (
                MachineEncodedMemoryEffect::ReadIndexedPointerV1 {
                    pointer_operand: 0x0201,
                    index_operand: 0x0403,
                    byte_count: 0x0605,
                },
                &[5, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06],
            ),
            (
                MachineEncodedMemoryEffect::HostedWriteByteV1 {
                    stack_pointer: RegisterViewId(0x0201),
                },
                &[6, 0x01, 0x02],
            ),
            (
                MachineEncodedMemoryEffect::WritePointerV1 {
                    pointer_operand: 0x0201,
                },
                &[7, 0x01, 0x02],
            ),
            (
                MachineEncodedMemoryEffect::HostedReadByteV1 {
                    stack_pointer: RegisterViewId(0x0201),
                },
                &[8, 0x01, 0x02],
            ),
            (
                MachineEncodedMemoryEffect::CopyBytesV1 {
                    source_pointer_operand: 0x0201,
                    destination_pointer_operand: 0x0403,
                    count_operand: 0x0605,
                },
                &[9, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06],
            ),
            (
                MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                    stack_pointer: RegisterViewId(0x0201),
                    byte_count: 0x0403,
                },
                &[10, 0x01, 0x02, 0x03, 0x04],
            ),
        ];
        for (memory, expected) in cases {
            let mut wanted = EMPTY_LIST_PREFIX.to_vec();
            wanted.extend_from_slice(expected);
            wanted.extend_from_slice(&[0, 0, 0]);
            assert_eq!(
                encoded_identity(&pinned_effects(
                    memory,
                    MachineEncodedStackEffect::UnchangedV1,
                    MachineEncodedTrapBehavior::NeverV1,
                    MachineEncodedControlEffect::FallThroughV1,
                )),
                wanted,
                "{memory:?}",
            );
        }
    }

    #[test]
    fn encoded_stack_effect_identity_bytes_are_pinned() {
        let cases: [(MachineEncodedStackEffect, &[u8]); 3] = [
            (MachineEncodedStackEffect::UnchangedV1, &[0]),
            (
                MachineEncodedStackEffect::PopBytesV1 {
                    stack_pointer: RegisterViewId(0x0201),
                    byte_count: 0x0403,
                },
                &[1, 0x01, 0x02, 0x03, 0x04],
            ),
            (
                MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
                    stack_pointer: RegisterViewId(0x0201),
                    return_address_byte_count: 0x0403,
                },
                &[2, 0x01, 0x02, 0x03, 0x04],
            ),
        ];
        for (stack, expected) in cases {
            let mut wanted = EMPTY_LIST_PREFIX.to_vec();
            wanted.push(0);
            wanted.extend_from_slice(expected);
            wanted.extend_from_slice(&[0, 0]);
            assert_eq!(
                encoded_identity(&pinned_effects(
                    MachineEncodedMemoryEffect::NoneV1,
                    stack,
                    MachineEncodedTrapBehavior::NeverV1,
                    MachineEncodedControlEffect::FallThroughV1,
                )),
                wanted,
                "{stack:?}",
            );
        }
    }

    #[test]
    fn encoded_trap_behavior_identity_bytes_are_pinned() {
        let cases: [(MachineEncodedTrapBehavior, u8); 7] = [
            (MachineEncodedTrapBehavior::NeverV1, 0),
            (MachineEncodedTrapBehavior::MayArchitecturalFaultV1, 1),
            (MachineEncodedTrapBehavior::HostedWriteFailureV1, 2),
            (MachineEncodedTrapBehavior::HostedExitReturnedV1, 3),
            (MachineEncodedTrapBehavior::HostedReadFailureV1, 4),
            (MachineEncodedTrapBehavior::ExplicitCrashV1, 5),
            (MachineEncodedTrapBehavior::TrappingIntegerV1, 6),
        ];
        for (trap, expected) in cases {
            let mut wanted = EMPTY_LIST_PREFIX.to_vec();
            wanted.extend_from_slice(&[0, 0, expected, 0]);
            assert_eq!(
                encoded_identity(&pinned_effects(
                    MachineEncodedMemoryEffect::NoneV1,
                    MachineEncodedStackEffect::UnchangedV1,
                    trap,
                    MachineEncodedControlEffect::FallThroughV1,
                )),
                wanted,
                "{trap:?}",
            );
        }
    }

    #[test]
    fn encoded_control_effect_identity_bytes_are_pinned() {
        let cases: [(MachineEncodedControlEffect, &[u8]); 15] = [
            (MachineEncodedControlEffect::FallThroughV1, &[0]),
            row!(MachineEncodedControlEffect::ConditionalRelativeBranchV1 => &[1]),
            row!(MachineEncodedControlEffect::ReturnFromActivationStackV1 => &[2]),
            (
                MachineEncodedControlEffect::ReturnIndirectRegisterV1 {
                    target: RegisterViewId(0x0201),
                },
                &[3, 0x01, 0x02],
            ),
            (MachineEncodedControlEffect::DirectRelativeCallV1, &[4]),
            row!(MachineEncodedControlEffect::UnconditionalRelativeBranchV1 => &[5]),
            (MachineEncodedControlEffect::HostedWriteReturnOrTrapV1, &[6]),
            (MachineEncodedControlEffect::HostedExitOrTrapV1, &[7]),
            (MachineEncodedControlEffect::HostedReadReturnOrTrapV1, &[8]),
            (MachineEncodedControlEffect::CrashV1, &[9]),
            (MachineEncodedControlEffect::FallThroughOrTrapV1, &[10]),
            (MachineEncodedControlEffect::FallThroughOrStopV1, &[15]),
            (MachineEncodedControlEffect::PrivilegedStopV1, &[16]),
            (MachineEncodedControlEffect::SupervisorCallV1, &[11]),
            (MachineEncodedControlEffect::AtomicRetryUntilCommitV1, &[12]),
        ];
        for (control, expected) in cases {
            let mut wanted = EMPTY_LIST_PREFIX.to_vec();
            wanted.extend_from_slice(&[0, 0, 0]);
            wanted.extend_from_slice(expected);
            assert_eq!(
                encoded_identity(&pinned_effects(
                    MachineEncodedMemoryEffect::NoneV1,
                    MachineEncodedStackEffect::UnchangedV1,
                    MachineEncodedTrapBehavior::NeverV1,
                    control,
                )),
                wanted,
                "{control:?}",
            );
        }
    }

    fn pinned_neutral_effects_tail() -> Vec<u8> {
        let mut tail = EMPTY_LIST_PREFIX.to_vec();
        tail.extend_from_slice(&[0, 0, 0, 0]);
        tail
    }

    fn pinned_alternative(
        applicability: MachineAlternativeApplicability,
        size: MachineSizeKnowledge,
    ) -> MachineAlternative {
        MachineAlternative {
            key: MachineAlternativeKey {
                family: MachineAlternativeFamily::CompareI64Zero,
                variant: 0x0403_0201,
            },
            applicability,
            size,
            latency: MachineLatencyKnowledge::StableBaselineUnavailable,
            encoded: pinned_effects(
                MachineEncodedMemoryEffect::NoneV1,
                MachineEncodedStackEffect::UnchangedV1,
                MachineEncodedTrapBehavior::NeverV1,
                MachineEncodedControlEffect::FallThroughV1,
            ),
        }
    }

    #[test]
    fn machine_alternative_identity_bytes_are_pinned_for_every_variant() {
        let applicabilities: [(MachineAlternativeApplicability, &[u8]); 6] = [
            (MachineAlternativeApplicability::Always, &[0]),
            (
                MachineAlternativeApplicability::ResultAliasesOperand {
                    result: 0x0201,
                    operand: 0x0403,
                },
                &[1, 0x01, 0x02, 0x03, 0x04],
            ),
            (
                MachineAlternativeApplicability::ResultAliasesOperandAndDistinctFromOperand {
                    result: 0x0201,
                    aliased_operand: 0x0403,
                    distinct_operand: 0x0605,
                },
                &[2, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06],
            ),
            (
                MachineAlternativeApplicability::ResultAliasesOperands {
                    result: 0x0201,
                    left: 0x0403,
                    right: 0x0605,
                },
                &[3, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06],
            ),
            (
                MachineAlternativeApplicability::ResultDistinctFromOperands {
                    result: 0x0201,
                    left: 0x0403,
                    right: 0x0605,
                },
                &[4, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06],
            ),
            (
                MachineAlternativeApplicability::AtLeastOneOperandDoesNotAliasView {
                    left: 0x0201,
                    right: 0x0403,
                    excluded_view: RegisterViewId(0x0605),
                },
                &[5, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06],
            ),
        ];
        let sizes: [(MachineSizeKnowledge, &[u8]); 3] = [
            (MachineSizeKnowledge::ExactBytes(0x0201), &[0, 0x01, 0x02]),
            (
                MachineSizeKnowledge::EncoderResolved {
                    minimum_bytes: 0x0201,
                    maximum_bytes: None,
                },
                &[1, 0x01, 0x02, 0],
            ),
            (
                MachineSizeKnowledge::EncoderResolved {
                    minimum_bytes: 0x0201,
                    maximum_bytes: Some(0x0403),
                },
                &[1, 0x01, 0x02, 1, 0x03, 0x04],
            ),
        ];
        for (applicability, applicability_bytes) in applicabilities {
            for (size, size_bytes) in sizes {
                let mut expected = alternative_family_tag(MachineAlternativeFamily::CompareI64Zero)
                    .to_le_bytes()
                    .to_vec();
                expected.extend([0x01, 0x02, 0x03, 0x04]);
                expected.extend_from_slice(applicability_bytes);
                expected.extend_from_slice(size_bytes);
                expected.push(0);
                expected.extend_from_slice(&pinned_neutral_effects_tail());
                let mut bytes = Vec::new();
                encode_machine_alternative_identity(
                    &mut bytes,
                    &pinned_alternative(applicability, size),
                );
                assert_eq!(bytes, expected, "{applicability:?} {size:?}");
            }
        }
    }

    #[test]
    fn float_forms_share_one_tag_and_pin_their_payload_ordinals() {
        use crate::{IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation, IeeeFloatFormat};
        let pinned = [
            (
                IeeeFloatArithmeticOperation::Add,
                IeeeFloatFormat::Binary32,
                0,
            ),
            (
                IeeeFloatArithmeticOperation::Add,
                IeeeFloatFormat::Binary64,
                1,
            ),
            (
                IeeeFloatArithmeticOperation::Subtract,
                IeeeFloatFormat::Binary64,
                3,
            ),
            (
                IeeeFloatArithmeticOperation::Divide,
                IeeeFloatFormat::Binary64,
                7,
            ),
            (
                IeeeFloatArithmeticOperation::Minimum,
                IeeeFloatFormat::Binary32,
                8,
            ),
            (
                IeeeFloatArithmeticOperation::SquareRoot,
                IeeeFloatFormat::Binary64,
                15,
            ),
        ];
        for (operation, format, payload) in pinned {
            let form = IeeeFloatArithmeticForm { operation, format };
            let family = MachineAlternativeFamily::NearestIeeeFloatArithmetic(form);
            let semantic = MachineSemanticKind::NearestIeeeFloatArithmetic(form);
            assert_eq!(alternative_family_tag(family), 230);
            assert_eq!(semantic_kind_tag(semantic), 230);
            assert_eq!(super::alternative_family_payload(family), Some(payload));
            assert_eq!(super::semantic_kind_payload(semantic), Some(payload));
        }
        let dense_atomic = crate::AtomicForm::ALL
            .iter()
            .filter(|form| !matches!(form.operation, crate::AtomicOperation::CompareExchangeOnce))
            .map(|form| form.machine_tag())
            .max()
            .unwrap();
        assert_eq!(dense_atomic, 229);
        assert_eq!(IeeeFloatArithmeticForm::FAMILY_TAG, 230);
        assert!(IeeeFloatArithmeticForm::FAMILY_TAG > dense_atomic);
        assert_eq!(crate::AtomicForm::ONCE_FAMILY_TAG, 240);
        for semantic in MachineSemanticKind::ALL {
            let float = matches!(semantic, MachineSemanticKind::NearestIeeeFloatArithmetic(_));
            let policy = matches!(semantic, MachineSemanticKind::FloatResultPolicy(_));
            let once = matches!(
                semantic,
                MachineSemanticKind::AtomicAccess(form)
                    if matches!(form.operation, crate::AtomicOperation::CompareExchangeOnce)
            );
            assert_eq!(
                super::semantic_kind_payload(semantic).is_some(),
                float
                    || policy
                    || once
                    || matches!(semantic, MachineSemanticKind::AccessorScalarAccess(_))
            );
            assert_eq!(semantic_kind_tag(semantic) == 230, float, "{semantic:?}");
        }
        let form = IeeeFloatArithmeticForm::ALL[9];
        let mut bytes = Vec::new();
        crate::encode_machine_alternative_key_identity(
            &mut bytes,
            crate::MachineAlternativeKey {
                family: MachineAlternativeFamily::NearestIeeeFloatArithmetic(form),
                variant: 0,
            },
        );
        assert_eq!(bytes[..3], [230, 0, 9]);
    }

    #[test]
    fn float_result_policy_identities_and_constraint_selection_are_exact() {
        use crate::{FloatResultPolicyForm, FloatResultPolicyKind};
        let mut selected_keys = keys();
        let mut identities = Vec::new();
        for form in FloatResultPolicyForm::ALL {
            let semantic = MachineSemanticKind::FloatResultPolicy(form);
            let family = MachineAlternativeFamily::from(semantic);
            assert_eq!(semantic_kind_tag(semantic), 231);
            assert_eq!(alternative_family_tag(family), 231);
            assert_eq!(super::semantic_kind_payload(semantic), Some(form.ordinal()));
            eq!(super::alternative_family_payload(family) => Some(form.ordinal()));
            let mut bytes = Vec::new();
            encode_machine_alternative_key_identity(
                &mut bytes,
                MachineAlternativeKey { family, variant: 0 },
            );
            assert_eq!(&bytes[..3], &[231, 0, form.ordinal()]);
            identities.push(bytes);
            let expected = match form.policy {
                FloatResultPolicyKind::Trapping => selected_keys.float_result_trapping,
                FloatResultPolicyKind::Saturating => selected_keys.float_result_saturating,
            };
            assert_eq!(selected_keys.for_semantic(semantic), expected);
        }
        identities.sort();
        identities.dedup();
        assert_eq!(identities.len(), FloatResultPolicyForm::COUNT);
        let extended_inventory = selected_keys.in_identity_order();
        selected_keys.float_result_trapping = None;
        selected_keys.float_result_saturating = None;
        eq!(&extended_inventory[..extended_inventory.len() - 2] => selected_keys.in_identity_order());
        for form in FloatResultPolicyForm::ALL {
            eq!(selected_keys.for_semantic(MachineSemanticKind::FloatResultPolicy(form)) => None);
        }
        assert!(MachineSemanticKind::ALL.is_sorted());
        let mut trapping_only = catalog();
        trapping_only.selected_keys.float_result_saturating = None;
        let mut saturating_only = trapping_only.clone();
        saturating_only.selected_keys.float_result_saturating =
            saturating_only.selected_keys.float_result_trapping.take();
        assert_eq!(
            trapping_only.selected_keys.in_identity_order(),
            saturating_only.selected_keys.in_identity_order()
        );
        assert_ne!(
            machine_effect_catalog_identity(&trapping_only),
            machine_effect_catalog_identity(&saturating_only)
        );
    }

    #[test]
    fn atomic_fence_identity_tags_do_not_alias_other_instruction_families() {
        for semantic in MachineSemanticKind::ALL {
            if semantic == MachineSemanticKind::AtomicFence {
                continue;
            }
            assert_ne!(
                semantic_kind_tag(MachineSemanticKind::AtomicFence),
                semantic_kind_tag(semantic),
                "{semantic:?}"
            );
            assert_ne!(
                alternative_family_tag(MachineAlternativeFamily::AtomicFence),
                alternative_family_tag(semantic.into()),
                "{semantic:?}"
            );
        }
    }
}
