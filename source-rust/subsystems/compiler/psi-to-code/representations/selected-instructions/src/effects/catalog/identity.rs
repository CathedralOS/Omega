// Canonical BLAKE3 identity encoding (`machine_effect_catalog_identity`) and pinned family/semantic tags for `MachineEffectCatalog`.

use crate::{
    MachineAlternativeApplicability, MachineAlternativeFamily, MachineBarrier,
    MachineEffectCatalog, MachineEffectCatalogIdentity, MachineEncodedControlEffect,
    MachineEncodedEffects, MachineEncodedStackEffect, MachineEncodedTrapBehavior,
    MachineLatencyKnowledge, MachineSemanticKind, MachineSizeKnowledge, SaturatingCarrier,
    SaturatingOperation,
};
use register_model::{RegisterConstraintKey, RegisterUnitId};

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

pub fn machine_effect_catalog_identity(
    catalog: &MachineEffectCatalog,
) -> MachineEffectCatalogIdentity {
    let mut hasher = wire::crypto::blake3::Hasher::new();
    hasher.update(b"omega.terminal-machine-effect-catalog.v44\0");
    hasher.update(&catalog.target.identity_bytes());
    hasher.update(&catalog.register_constraints.bytes());
    // Hash explicit presence bits before the flattened `selected_keys` list so
    // moving a key between two optional slots changes the digest even when the
    // flattened list of present keys is unchanged.
    let key_presence: [u8; 37] = [
        u8::from(catalog.selected_keys.port_write.is_some()),
        u8::from(catalog.selected_keys.privileged_crash.is_some()),
        u8::from(
            catalog
                .selected_keys
                .installed_interrupt_cpu_check
                .is_some(),
        ),
        u8::from(
            catalog
                .selected_keys
                .installed_interrupt_task_commit
                .is_some(),
        ),
        u8::from(
            catalog
                .selected_keys
                .installed_interrupt_table_publication
                .is_some(),
        ),
        u8::from(catalog.selected_keys.atomic_fence.is_some()),
        u8::from(catalog.selected_keys.atomic_load.is_some()),
        u8::from(catalog.selected_keys.access_read.is_some()),
        u8::from(catalog.selected_keys.access_write.is_some()),
        u8::from(catalog.selected_keys.atomic_store.is_some()),
        u8::from(catalog.selected_keys.atomic_update.is_some()),
        u8::from(catalog.selected_keys.atomic_compare_exchange.is_some()),
        u8::from(catalog.selected_keys.atomic_compare_exchange_once.is_some()),
        u8::from(catalog.selected_keys.atomic_bitwise_update.is_some()),
        u8::from(catalog.selected_keys.copy_bytes.is_some()),
        u8::from(catalog.selected_keys.hosted_write_byte_i32.is_some()),
        u8::from(catalog.selected_keys.store.is_some()),
        u8::from(catalog.selected_keys.address_offset.is_some()),
        u8::from(catalog.selected_keys.load64.is_some()),
        u8::from(catalog.selected_keys.load_packed.is_some()),
        u8::from(catalog.selected_keys.store_packed.is_some()),
        u8::from(catalog.selected_keys.load8.is_some()),
        u8::from(catalog.selected_keys.load16.is_some()),
        u8::from(catalog.selected_keys.load32.is_some()),
        u8::from(catalog.selected_keys.load8_indexed.is_some()),
        u8::from(catalog.selected_keys.scaled_indexed_load.is_some()),
        u8::from(catalog.selected_keys.store64.is_some()),
        u8::from(catalog.selected_keys.frame_address.is_some()),
        u8::from(catalog.selected_keys.byte_literal_image_address.is_some()),
        u8::from(catalog.selected_keys.float32_to_bits.is_some()),
        u8::from(catalog.selected_keys.float64_to_bits.is_some()),
        u8::from(catalog.selected_keys.bits_to_float32.is_some()),
        u8::from(catalog.selected_keys.bits_to_float64.is_some()),
        u8::from(catalog.selected_keys.save_floating_control.is_some()),
        u8::from(catalog.selected_keys.restore_floating_control.is_some()),
        u8::from(catalog.selected_keys.float_result_trapping.is_some()),
        u8::from(catalog.selected_keys.float_result_saturating.is_some()),
    ];
    hasher.update(&key_presence);
    encode_len(&mut hasher, catalog.selected_keys.call_unit.len());
    encode_len(&mut hasher, catalog.selected_keys.call_unit_mixed.len());
    encode_len(&mut hasher, catalog.selected_keys.call_scalar.len());
    encode_len(&mut hasher, catalog.selected_keys.call_aggregate.len());
    encode_len(&mut hasher, catalog.selected_keys.invoke_no_normal.len());
    for key in &catalog.selected_keys.invoke_no_normal {
        encode_constraint_key_into(&mut hasher, *key);
    }
    encode_len(
        &mut hasher,
        catalog.selected_keys.call_normalized_foreign.len(),
    );
    encode_len(&mut hasher, catalog.selected_keys.return_aggregate.len());
    let selected_keys = catalog.selected_keys.in_identity_order();
    encode_len(&mut hasher, selected_keys.len());
    for key in selected_keys {
        encode_constraint_key_into(&mut hasher, key);
    }
    encode_len(&mut hasher, catalog.declarations.len());
    for declaration in &catalog.declarations {
        hasher.update(&semantic_kind_tag(declaration.semantic).to_le_bytes());
        if let Some(payload) = semantic_kind_payload(declaration.semantic) {
            hasher.update(&[payload]);
        }
        encode_constraint_key_into(&mut hasher, declaration.constraint);
        let mem_tag = match declaration.memory {
            crate::MachineMemoryEffect::PackedBinary16BytesV1 => 23,
            crate::MachineMemoryEffect::PackedUnary16To16BytesV1 => 24,
            crate::MachineMemoryEffect::PackedUnary8To16BytesV1 => 25,
            crate::MachineMemoryEffect::PackedUnary16To8BytesV1 => 26,
            crate::MachineMemoryEffect::PackedUnary4To16BytesV1 => 27,
            crate::MachineMemoryEffect::PackedUnary16To4BytesV1 => 28,
            crate::MachineMemoryEffect::PackedVectorLoadBytesV1 => 29,
            crate::MachineMemoryEffect::PackedVectorStoreBytesV1 => 30,
            crate::MachineMemoryEffect::PackedTernary16BytesV1 => 31,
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
            crate::MachineMemoryEffect::HostedWriteByteV1 => 3,
            crate::MachineMemoryEffect::WriteFrameStorageV1 => 2,
            crate::MachineMemoryEffect::ReadFrameStorageV1 => 7,
            crate::MachineMemoryEffect::WritePointerV1 => 4,
            crate::MachineMemoryEffect::ScanByteSequenceV1 => 10,
            crate::MachineMemoryEffect::ReadEncodedScalarV1 => 13,
            crate::MachineMemoryEffect::WriteEncodedScalarV1 => 14,
            crate::MachineMemoryEffect::CompareByteSequencesV1 => 11,
            crate::MachineMemoryEffect::ZeroBytesV1 => 12,
        };
        let trap_tag = match declaration.trap {
            crate::MachineTrapBehavior::ExplicitCrashV1 => 5,
            crate::MachineTrapBehavior::TrappingIntegerV1 => 6,
            crate::MachineTrapBehavior::NeverV1 => 0,
            crate::MachineTrapBehavior::HostedExitReturnedV1 => 3,
            crate::MachineTrapBehavior::HostedWriteFailureV1 => 2,
            crate::MachineTrapBehavior::MayArchitecturalFaultV1 => 1,
        };
        let barrier_tag = match declaration.barrier {
            MachineBarrier::None => 0,
            MachineBarrier::ControlFlow => 1,
            MachineBarrier::ExternalEffect => 3,
            MachineBarrier::Call => 2,
        };
        let cleanup_tag = match declaration.cleanup {
            crate::MachineCleanupEffect::NoneV1 => 0,
        };
        match declaration.call {
            crate::MachineCallEffect::NoneV1 => {
                hasher.update(&[mem_tag, trap_tag, barrier_tag, 0, cleanup_tag]);
            }
            crate::MachineCallEffect::SupervisorNormalReturnV1 => {
                hasher.update(&[mem_tag, trap_tag, barrier_tag, 3, cleanup_tag]);
            }
            crate::MachineCallEffect::InternalNormalReturnV1 {
                pre_call_stack_alignment,
            } => {
                let align = pre_call_stack_alignment.to_le_bytes();
                hasher.update(&[
                    mem_tag,
                    trap_tag,
                    barrier_tag,
                    1,
                    align[0],
                    align[1],
                    cleanup_tag,
                ]);
            }
            crate::MachineCallEffect::ExternalNormalReturnV1 {
                pre_call_stack_alignment,
            } => {
                let align = pre_call_stack_alignment.to_le_bytes();
                hasher.update(&[
                    mem_tag,
                    trap_tag,
                    barrier_tag,
                    2,
                    align[0],
                    align[1],
                    cleanup_tag,
                ]);
            }
            crate::MachineCallEffect::InternalNoNormalV1 {
                pre_call_stack_alignment,
            } => {
                let align = pre_call_stack_alignment.to_le_bytes();
                hasher.update(&[
                    mem_tag,
                    trap_tag,
                    barrier_tag,
                    4,
                    align[0],
                    align[1],
                    cleanup_tag,
                ]);
            }
        }
        encode_len(&mut hasher, declaration.alternatives.len());
        for alternative in declaration.alternatives.iter() {
            encode_machine_alternative_identity(&mut hasher, alternative);
        }
    }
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
            let mut buffer = [0u8; 5];
            buffer[0] = 1;
            buffer[1..3].copy_from_slice(&result.to_le_bytes());
            buffer[3..5].copy_from_slice(&operand.to_le_bytes());
            bytes.identity_bytes(&buffer);
        }
        MachineAlternativeApplicability::ResultAliasesOperandAndDistinctFromOperand {
            result,
            aliased_operand,
            distinct_operand,
        } => {
            let mut buffer = [0u8; 7];
            buffer[0] = 2;
            buffer[1..3].copy_from_slice(&result.to_le_bytes());
            buffer[3..5].copy_from_slice(&aliased_operand.to_le_bytes());
            buffer[5..7].copy_from_slice(&distinct_operand.to_le_bytes());
            bytes.identity_bytes(&buffer);
        }
        MachineAlternativeApplicability::ResultAliasesOperands {
            result,
            left,
            right,
        } => {
            let mut buffer = [0u8; 7];
            buffer[0] = 3;
            buffer[1..3].copy_from_slice(&result.to_le_bytes());
            buffer[3..5].copy_from_slice(&left.to_le_bytes());
            buffer[5..7].copy_from_slice(&right.to_le_bytes());
            bytes.identity_bytes(&buffer);
        }
        MachineAlternativeApplicability::ResultDistinctFromOperands {
            result,
            left,
            right,
        } => {
            let mut buffer = [0u8; 7];
            buffer[0] = 4;
            buffer[1..3].copy_from_slice(&result.to_le_bytes());
            buffer[3..5].copy_from_slice(&left.to_le_bytes());
            buffer[5..7].copy_from_slice(&right.to_le_bytes());
            bytes.identity_bytes(&buffer);
        }
        MachineAlternativeApplicability::AtLeastOneOperandDoesNotAliasView {
            left,
            right,
            excluded_view,
        } => {
            let mut buffer = [0u8; 7];
            buffer[0] = 5;
            buffer[1..3].copy_from_slice(&left.to_le_bytes());
            buffer[3..5].copy_from_slice(&right.to_le_bytes());
            buffer[5..7].copy_from_slice(&excluded_view.0.to_le_bytes());
            bytes.identity_bytes(&buffer);
        }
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
        MachineEncodedStackEffect::TemporaryBytesV1 {
            stack_pointer,
            byte_count,
        } => {
            let mut buffer = [0u8; 5];
            buffer[0] = 3;
            buffer[1..3].copy_from_slice(&stack_pointer.0.to_le_bytes());
            buffer[3..5].copy_from_slice(&byte_count.to_le_bytes());
            bytes.identity_bytes(&buffer);
        }
        MachineEncodedStackEffect::UnchangedV1 => bytes.identity_bytes(&[0]),
        MachineEncodedStackEffect::PopBytesV1 {
            stack_pointer,
            byte_count,
        } => {
            let mut buffer = [0u8; 5];
            buffer[0] = 1;
            buffer[1..3].copy_from_slice(&stack_pointer.0.to_le_bytes());
            buffer[3..5].copy_from_slice(&byte_count.to_le_bytes());
            bytes.identity_bytes(&buffer);
        }
        MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
            stack_pointer,
            return_address_byte_count,
        } => {
            let mut buffer = [0u8; 5];
            buffer[0] = 2;
            buffer[1..3].copy_from_slice(&stack_pointer.0.to_le_bytes());
            buffer[3..5].copy_from_slice(&return_address_byte_count.to_le_bytes());
            bytes.identity_bytes(&buffer);
        }
    }
    let trap_tag = match effects.trap {
        MachineEncodedTrapBehavior::ExplicitCrashV1 => 5,
        MachineEncodedTrapBehavior::TrappingIntegerV1 => 6,
        MachineEncodedTrapBehavior::NeverV1 => 0,
        MachineEncodedTrapBehavior::HostedExitReturnedV1 => 3,
        MachineEncodedTrapBehavior::HostedWriteFailureV1 => 2,
        MachineEncodedTrapBehavior::MayArchitecturalFaultV1 => 1,
    };
    match effects.control {
        MachineEncodedControlEffect::ReturnIndirectRegisterV1 { target } => {
            let target_bytes = target.0.to_le_bytes();
            bytes.identity_bytes(&[trap_tag, 3, target_bytes[0], target_bytes[1]]);
        }
        MachineEncodedControlEffect::CrashV1 => bytes.identity_bytes(&[trap_tag, 9]),
        MachineEncodedControlEffect::FallThroughOrTrapV1 => bytes.identity_bytes(&[trap_tag, 10]),
        MachineEncodedControlEffect::FallThroughOrStopV1 => bytes.identity_bytes(&[trap_tag, 15]),
        MachineEncodedControlEffect::PrivilegedStopV1 => bytes.identity_bytes(&[trap_tag, 16]),
        MachineEncodedControlEffect::HostedExitOrTrapV1 => bytes.identity_bytes(&[trap_tag, 7]),
        MachineEncodedControlEffect::HostedWriteReturnOrTrapV1 => {
            bytes.identity_bytes(&[trap_tag, 6])
        }
        MachineEncodedControlEffect::FallThroughV1 => bytes.identity_bytes(&[trap_tag, 0]),
        MachineEncodedControlEffect::ConditionalRelativeBranchV1 => {
            bytes.identity_bytes(&[trap_tag, 1])
        }
        MachineEncodedControlEffect::ReturnFromActivationStackV1 => {
            bytes.identity_bytes(&[trap_tag, 2])
        }
        MachineEncodedControlEffect::DirectRelativeCallV1 => bytes.identity_bytes(&[trap_tag, 4]),
        MachineEncodedControlEffect::DirectRelativeTailCallV1 => {
            bytes.identity_bytes(&[trap_tag, 17])
        }
        MachineEncodedControlEffect::IndirectExternalCallV1 => {
            bytes.identity_bytes(&[trap_tag, 14])
        }
        MachineEncodedControlEffect::IndirectTableCallOrTrapV1 => {
            bytes.identity_bytes(&[trap_tag, 13])
        }
        MachineEncodedControlEffect::SupervisorCallV1 => bytes.identity_bytes(&[trap_tag, 11]),
        MachineEncodedControlEffect::AtomicRetryUntilCommitV1 => {
            bytes.identity_bytes(&[trap_tag, 12])
        }
        MachineEncodedControlEffect::UnconditionalRelativeBranchV1 => {
            bytes.identity_bytes(&[trap_tag, 5])
        }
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

// @Volatile: Numeric tags are part of the canonical catalog identity encoding
// and are pinned by `identity/tests.rs` (`PINNED_ALTERNATIVE_FAMILY_TAGS`).
// Never renumber or reuse a tag without bumping the catalog domain tag.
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
            $enum::PackedBroadcastGpr => 605,
            $enum::PackedFromGpr64Pair => 291,
            $enum::PackedAddI16x8Reg => 292,
            $enum::PackedSubI16x8Reg => 293,
            $enum::PackedShiftRightArithmeticI16x8Reg => 294,
            $enum::PackedShuffleI16x8Reg => 295,
            $enum::PackedWidenHighU8x16ToI16x8Reg => 1974,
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
            $enum::PackedAddU32x4 => 311,
            $enum::PackedUdotU8x16ToU32x4 => 312,
            $enum::PackedBitXorU64x2 => 313,
            $enum::PackedClmulStepU64x2 => 314,
            $enum::PackedAddU32x4Reg => 315,
            $enum::PackedUdotU8x16ToU32x4Reg => 316,
            $enum::PackedBitXorU64x2Reg => 317,
            $enum::PackedClmulStepU64x2Reg => 318,
            $enum::PackedClmulXorU64x2Reg => 319,
            $enum::PackedAddF32x4 => 320,
            $enum::PackedIntegerBinary512 => 1993,
            $enum::PackedIntegerUnary512 => 1994,
            $enum::PackedInsertHigh256Of512Reg => 1996,
            $enum::PackedVexShiftLeftUniformI16x8Reg => 1999,
            $enum::PackedExtract256Of512Reg => 1997,
            $enum::PackedWidenU8x32ToI16x32Reg => 1998,
            $enum::PackedBroadcastGpr512 => 1995,
            $enum::PackedAddF32x16 => 1941,
            $enum::PackedSubF32x4 => 321,
            $enum::PackedMulF32x4 => 322,
            $enum::PackedMulF32x16 => 1942,
            $enum::PackedFmaF32x4 => 323,
            $enum::PackedUsdotAddU8I8x64ToI32x16 => 1944,
            $enum::Vpternlogd128 => 2019,
            $enum::Vpternlogd256 => 2020,
            $enum::Vpternlogd512 => 2021,
            $enum::PackedFmaF32x16 => 1943,
            $enum::PackedAddF32x4Reg => 324,
            $enum::PackedSubF32x4Reg => 325,
            $enum::PackedMulF32x4Reg => 326,
            $enum::PackedFmaF32x4Reg => 327,
            $enum::PackedAbsDiffI16x8 => 328,
            $enum::PackedMulI16x8 => 329,
            $enum::PackedTblU8x16 => 330,
            $enum::PackedBitOrU8x16 => 331,
            $enum::PackedMulI32x4 => 332,
            $enum::PackedShiftRightArithmeticI32x4 => 333,
            $enum::PackedWidenI16x4ToI32x4 => 334,
            $enum::PackedNarrowI32x4ToI16x4Saturating => 335,
            $enum::PackedSubI32x4 => 345,
            $enum::PackedPackI32x4PairToI16x8Saturating => 346,
            $enum::PackedDeinterleave3U8x16 => 347,
            $enum::PackedInterleave3U8x16 => 348,
            $enum::PackedConcatU8x8 => 349,
            $enum::PackedDeinterleave4U8x16 => 350,
            $enum::PackedNarrowPairI16x8ToU8x16Saturating => 353,
            $enum::PackedInterleave4U8x16 => 354,
            $enum::PackedInterleave4U8x8 => 355,
            $enum::PackedWidenDupU8x4ToI16x8 => 356,
            $enum::PackedRoundingShiftRightArithmeticI32x4 => 357,
            $enum::PackedWidenLowI16x8ToI32x4 => 361,
            $enum::PackedWidenHighI16x8ToI32x4 => 362,
            $enum::PackedAbsDiffI16x8Reg => 336,
            $enum::PackedDifferenceReg => 1955,
            $enum::PackedBitSelectI16x8Reg => 337,
            $enum::PackedMulI16x8Reg => 338,
            $enum::PackedTblU8x16Reg => 339,
            $enum::PackedBitOrU8x16Reg => 340,
            $enum::PackedMulI32x4Reg => 341,
            $enum::PackedShiftRightArithmeticI32x4Reg => 342,
            $enum::PackedWidenI16x4ToI32x4Reg => 343,
            $enum::PackedNarrowI32x4ToI16x4SaturatingReg => 344,
            $enum::PackedNarrowI32x4ToI16x4WrappingReg => 1954,
            $enum::PackedSubI32x4Reg => 351,
            $enum::PackedPackI32x4PairToI16x8SaturatingReg => 352,
            $enum::PackedNarrowPairI16x8ToU8x16SaturatingReg => 358,
            $enum::PackedWidenDupU8x4ToI16x8Reg => 359,
            $enum::PackedRoundingShiftRightArithmeticI32x4Reg => 360,
            $enum::PackedWidenLowI16x8ToI32x4Reg => 363,
            $enum::PackedWidenHighI16x8ToI32x4Reg => 364,
            $enum::PackedMulAddI32x4Reg => 371,
            $enum::PackedMulSubI32x4Reg => 2032,
            $enum::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg => 372,
            $enum::PackedCmpEqU8x16 => 373,
            $enum::PackedCmpGtI8x16 => 374,
            $enum::PackedBitAndU8x16 => 375,
            $enum::PackedMovemaskU8x16 => 376,
            $enum::PackedMovemaskU32x4 => 624,
            $enum::PackedMovemaskU64x2 => 626,
            $enum::PackedCmpEqU8x16Reg => 377,
            $enum::PackedCmpGtI8x16Reg => 378,
            $enum::PackedBitAndU8x16Reg => 379,
            $enum::PackedShiftLeftU32x4 => 380,
            $enum::PackedShiftRightLogicalU32x4 => 381,
            $enum::PackedBitAndU32x4 => 382,
            $enum::PackedBitAndNotU32x4 => 383,
            $enum::PackedBitXorU32x4 => 384,
            $enum::PackedBitOrU32x4 => 385,
            $enum::PackedShiftLeftU32x4Reg => 386,
            $enum::PackedShiftRightLogicalU32x4Reg => 387,
            $enum::PackedBitAndU32x4Reg => 388,
            $enum::PackedBitAndNotU32x4Reg => 389,
            $enum::PackedBitXorU32x4Reg => 390,
            $enum::PackedBitOrU32x4Reg => 391,
            $enum::PackedCopy128Reg => 392,
            $enum::PackedConcatU8x8Reg => 393,
            $enum::PackedShuffleGeneralI16x8Reg => 394,
            $enum::PackedDeinterleave3U8x16MemToRegs => 395,
            $enum::PackedInterleave3U8x16RegsToMem => 396,
            $enum::PackedDeinterleave4U8x16MemToRegs => 397,
            $enum::PackedInterleave4U8x16RegsToMem => 398,
            $enum::PackedInterleave4U8x8RegsToMem => 399,
            $enum::ScalarFloatBinaryReg => 403,
            $enum::ScalarFloatUnaryReg => 404,
            $enum::ScalarFloatCompareReg => 405,
            $enum::VZeroUpper => 406,
            $enum::PackedLoad512 => 1945,
            $enum::PackedLoad256 => 407,
            $enum::PackedStore512 => 1946,
            $enum::PackedStore256 => 408,
            $enum::PackedCopy512Reg => 1947,
            $enum::PackedCopy256Reg => 409,
            $enum::PackedMaterializeZero256 => 1938,
            $enum::PackedMaterializeZero512 => 2024,
            $enum::PackedBroadcastGpr256 => 1939,
            $enum::PackedSplatF32x8Reg => 410,
            $enum::PackedAddF32x8Reg => 411,
            $enum::PackedSubF32x8Reg => 412,
            $enum::PackedMulF32x8Reg => 413,
            $enum::PackedFmaF32x8Reg => 414,
            $enum::PackedSdotAddI8x32ToI32x8Reg => 720,
            $enum::PackedUsdotAddU8I8x32ToI32x8Reg => 721,
            $enum::PackedAvxVnniDotAddU8I8x32Reg => 1930,
            $enum::PackedAesEncryptRound => 1931,
            $enum::PackedAesEncryptLastRound => 1932,
            $enum::PackedAesDecryptRound => 1933,
            $enum::PackedAesDecryptLastRound => 1934,
            $enum::PackedSha256Message1 => 1935,
            $enum::PackedSha256Message2 => 1936,
            $enum::PackedSha256Rounds2 => 1937,
            $enum::PackedConvertF16x8ToF32x8Reg => 722,
            $enum::PackedConvertF32x8ToF16x8Reg => 723,
            $enum::PackedHsumF32x8ToF32Reg => 415,
            $enum::PackedAddI16x16Reg => 635,
            $enum::PackedSubI16x16Reg => 636,
            $enum::PackedMaddI16x16ToI32x8Reg => 637,
            $enum::PackedAddI32x8Reg => 638,
            $enum::PackedSubI32x8Reg => 639,
            $enum::PackedMulI32x8Reg => 640,
            $enum::PackedPackI32x8ToI16x16Reg => 641,
            $enum::PackedNarrowI16x16ToU8x32Reg => 642,
            $enum::PackedSraI16x16Reg => 643,
            $enum::PackedSraI32x8Reg => 644,
            $enum::PackedSllI32x8Reg => 1963,
            $enum::PackedWidenU8x16ToI16x16Reg => 645,
            $enum::PackedWidenI16x8ToI32x8Reg => 646,
            $enum::PackedAddU8x32Reg => 651,
            $enum::PackedSubU8x32Reg => 652,
            $enum::PackedSaturatingAddU8x32Reg => 739,
            $enum::PackedSaturatingSubU8x32Reg => 740,
            $enum::PackedSaturatingAddI16x16Reg => 2010,
            $enum::PackedSaturatingSubI16x16Reg => 2011,
            $enum::PackedMulHighRoundScaleI16x8RawReg => 741,
            $enum::PackedMulHighRoundScaleI16x16RawReg => 742,
            $enum::PackedXorU8x32Reg => 653,
            $enum::PackedAndU8x32Reg => 654,
            $enum::PackedOrU8x32Reg => 655,
            $enum::PackedMinU8x32Reg => 656,
            $enum::PackedShuffleBytesU8x32Reg => 708,
            $enum::PackedMaxU8x32Reg => 657,
            $enum::PackedEqualU8x32Reg => 658,
            $enum::PackedUnpackLowWordsI16x16Reg => 659,
            $enum::PackedUnpackHighWordsI16x16Reg => 660,
            $enum::PackedPackInLanesI32x8ToI16x16Reg => 661,
            $enum::PackedUnpackLowDoublewordsI16x16Reg => 668,
            $enum::PackedUnpackHighDoublewordsI16x16Reg => 669,
            $enum::PackedUnpackLowQuadwordsI16x16Reg => 670,
            $enum::PackedUnpackHighQuadwordsI16x16Reg => 671,
            $enum::PackedNarrowPairInLanesI16x16ToU8x32Reg => 672,
            $enum::PackedBroadcastLoad64To256 => 689,
            $enum::PackedBroadcastLoad128To256 => 690,
            $enum::PackedExtractLow128Of256Reg => 691,
            $enum::PackedExtractHigh128Of256Reg => 692,
            $enum::PackedBlendHalvesI256Reg => 693,
            $enum::PackedWidenLowInLanesU8x32Reg => 694,
            $enum::PackedWidenHighInLanesU8x32Reg => 695,
            $enum::PackedMulI16x16Reg => 701,
            $enum::PackedMulHighRoundScaleI16x16Reg => 702,
            $enum::PackedWidenU8x8ToI32x8Reg => 703,
            $enum::PackedUnpackLowBytesU8x32Reg => 704,
            $enum::PackedUnpackHighBytesU8x32Reg => 705,
            $enum::PackedUnpackLowBytesU8x16Reg => 706,
            $enum::PackedUnpackHighBytesU8x16Reg => 707,
            $enum::PackedMinI32x8Reg => 713,
            $enum::PackedMaxI32x8Reg => 714,
            $enum::PackedSrlI32x8Reg => 715,
            $enum::PackedPermuteVarI32x8Reg => 716,
            $enum::PackedMinI16x16Reg => 717,
            $enum::PackedMaxI16x16Reg => 718,
            $enum::PackedSllI16x16Reg => 719,
            $enum::PackedMinF32x8Reg => 724,
            $enum::PackedMaxF32x8Reg => 725,
            $enum::PackedConvertF32x8ToI32x8SaturatingReg => 726,
            $enum::PackedConvertI32x8ToF32x8Reg => 727,
            $enum::PackedCmpGtI16x16Reg => 728,
            $enum::PackedCmpF32x8Reg => 738,
            $enum::PackedAndNotU8x32Reg => 729,
            $enum::PackedAbsDiffI16x16Reg => 730,
            $enum::PackedInsertHigh128Of256Reg => 731,
            $enum::PackedMulHighI16x16Reg => 732,
            $enum::PackedMulAddBytesU8I8SatToI16x8 => 733,
            $enum::PackedMulAddBytesU8I8SatToI16x8Reg => 734,
            $enum::PackedMulAddBytesU8I8SatToI16x16Reg => 735,
            $enum::PackedAlignRightBytesU8x32Reg => 736,
            $enum::PackedPermute2x128I16x16Reg => 737,
            $enum::PackedToGpr64 => 418,
            $enum::PackedHighToGpr64 => 460,
            $enum::PackedLaneToGpr => 2033,
            $enum::PackedMovemaskU8x16Reg => 606,
            $enum::PackedMovemaskU32x4Reg => 625,
            $enum::PackedMovemaskU64x2Reg => 627,
            $enum::Float64ToVector128 => 427,
            $enum::Vector128ToFloat64 => 428,
            $enum::MaterializeScalarFloatImmediate => 430,
            $enum::ScalarFloatCompareFlags => 431,
            $enum::SelectI64 => 564,
            $enum::LoadIndexed8 => 595,
            $enum::LoadIndexed16 => 591,
            $enum::LoadIndexed32 => 592,
            $enum::LoadIndexed64 => 593,
            $enum::StoreIndexed => 596,
            $enum::CompareMemI64 => 597,
            $enum::CompareMemByteImmediate => 594,
            $enum::CompareMemI64Immediate => 589,
            $enum::AddMemI64 => 590,
            $enum::Load8Frame => 568,
            $enum::Load16Frame => 569,
            $enum::Load32Frame => 570,
            $enum::Load64Frame => 571,
            $enum::Store8Frame => 572,
            $enum::Store16Frame => 573,
            $enum::Store32Frame => 574,
            $enum::PackedLoad256Frame => 2006,
            $enum::PackedLoad512Frame => 2008,
            $enum::PackedLoad128Frame => 575,
            $enum::PackedStore256Frame => 2007,
            $enum::PackedStore512Frame => 2009,
            $enum::PackedStore128Frame => 576,
            $enum::LoadFloat64Frame => 628,
            $enum::StoreFloat64Frame => 629,
            $enum::CopyFloat64 => 432,
            $enum::TailCall => 433,
            $enum::PackedSubU8x16 => 436,
            $enum::PackedMinU8x16 => 437,
            $enum::PackedMaxU8x16 => 438,
            $enum::PackedCmpEqU32x4 => 439,
            $enum::PackedCmpGtI32x4 => 440,
            $enum::PackedSubU8x16Reg => 441,
            $enum::PackedMinU8x16Reg => 442,
            $enum::PackedMaxU8x16Reg => 443,
            $enum::PackedCmpEqU32x4Reg => 444,
            $enum::PackedCmpGtI32x4Reg => 445,
            $enum::PackedDivF32x4 => 446,
            $enum::PackedAddF64x2 => 447,
            $enum::PackedSubF64x2 => 448,
            $enum::PackedMulF64x2 => 449,
            $enum::PackedDivF64x2 => 450,
            $enum::PackedDivF32x4Reg => 451,
            $enum::PackedAddF64x2Reg => 452,
            $enum::PackedSubF64x2Reg => 453,
            $enum::PackedMulF64x2Reg => 454,
            $enum::PackedDivF64x2Reg => 455,
            $enum::PackedMulHighI16x8 => 456,
            $enum::PackedMulHighRoundScaleI16x8 => 457,
            $enum::PackedMulHighI16x8Reg => 458,
            $enum::PackedMulHighRoundScaleI16x8Reg => 459,
            $enum::PackedAddU64x2 => 461,
            $enum::PackedSubU64x2 => 462,
            $enum::PackedMaxI16x8 => 463,
            $enum::PackedCmpEqI16x8 => 464,
            $enum::PackedAddU64x2Reg => 465,
            $enum::PackedSubU64x2Reg => 466,
            $enum::PackedMaxI16x8Reg => 467,
            $enum::PackedCmpEqI16x8Reg => 468,
            $enum::PackedSaturatingAddU8x16 => 475,
            $enum::PackedSaturatingSubU8x16 => 476,
            $enum::PackedSaturatingAddI8x16 => 477,
            $enum::PackedSaturatingSubI8x16 => 478,
            $enum::PackedSaturatingAddI16x8 => 479,
            $enum::PackedSaturatingSubI16x8 => 480,
            $enum::PackedSaturatingAddU16x8 => 481,
            $enum::PackedSaturatingSubU16x8 => 482,
            $enum::PackedSaturatingAddU8x16Reg => 483,
            $enum::PackedSaturatingSubU8x16Reg => 484,
            $enum::PackedSaturatingAddI8x16Reg => 485,
            $enum::PackedSaturatingSubI8x16Reg => 486,
            $enum::PackedSaturatingAddI16x8Reg => 487,
            $enum::PackedSaturatingSubI16x8Reg => 488,
            $enum::PackedSaturatingAddU16x8Reg => 489,
            $enum::PackedSaturatingSubU16x8Reg => 490,
            $enum::PackedMinI8x16 => 491,
            $enum::PackedMaxI8x16 => 492,
            $enum::PackedMinU16x8 => 493,
            $enum::PackedMaxU16x8 => 494,
            $enum::PackedMinI32x4 => 495,
            $enum::PackedMaxI32x4 => 496,
            $enum::PackedMinU32x4 => 497,
            $enum::PackedMaxU32x4 => 498,
            $enum::PackedMinI8x16Reg => 499,
            $enum::PackedMaxI8x16Reg => 500,
            $enum::PackedMinU16x8Reg => 501,
            $enum::PackedMaxU16x8Reg => 502,
            $enum::PackedMinI32x4Reg => 503,
            $enum::PackedMaxI32x4Reg => 504,
            $enum::PackedMinU32x4Reg => 505,
            $enum::PackedMaxU32x4Reg => 506,
            $enum::PackedAvgU8x16 => 508,
            $enum::PackedAvgU16x8 => 509,
            $enum::PackedMulHighU16x8 => 510,
            $enum::PackedMulAddWordsToI32x4 => 511,
            $enum::PackedCmpEqU64x2 => 512,
            $enum::PackedCmpGtI64x2 => 513,
            $enum::PackedAvgU8x16Reg => 514,
            $enum::PackedAvgU16x8Reg => 515,
            $enum::PackedMulHighU16x8Reg => 516,
            $enum::PackedMulAddWordsToI32x4Reg => 517,
            $enum::PackedCmpEqU64x2Reg => 518,
            $enum::PackedCmpGtI64x2Reg => 519,
            $enum::PackedSqrtF32x4 => 520,
            $enum::PackedSqrtF64x2 => 521,
            $enum::PackedSqrtF32x4Reg => 522,
            $enum::PackedSqrtF64x2Reg => 523,
            $enum::PackedShiftLeftI16x8 => 524,
            $enum::PackedShiftRightLogicalI16x8 => 525,
            $enum::PackedShiftLeftU64x2 => 526,
            $enum::PackedShiftRightLogicalU64x2 => 527,
            $enum::PackedShiftLeftI16x8Reg => 528,
            $enum::PackedShiftRightLogicalI16x8Reg => 529,
            $enum::PackedShiftLeftU64x2Reg => 530,
            $enum::PackedShiftRightLogicalU64x2Reg => 531,
            $enum::PackedCmpEqF32x4 => 532,
            $enum::PackedCmpLtF32x4 => 533,
            $enum::PackedCmpLeF32x4 => 534,
            $enum::PackedCmpEqF64x2 => 535,
            $enum::PackedCmpLtF64x2 => 536,
            $enum::PackedCmpLeF64x2 => 537,
            $enum::PackedCmpEqF32x4Reg => 538,
            $enum::PackedCmpLtF32x4Reg => 539,
            $enum::PackedCmpLeF32x4Reg => 540,
            $enum::PackedCmpEqF64x2Reg => 541,
            $enum::PackedCmpLtF64x2Reg => 542,
            $enum::PackedCmpLeF64x2Reg => 543,
            $enum::PackedFmaF64x2 => 544,
            $enum::PackedAbsI8x16 => 545,
            $enum::PackedAbsI32x4 => 546,
            $enum::PackedFmaF64x2Reg => 547,
            $enum::PackedAbsI8x16Reg => 548,
            $enum::PackedAbsI32x4Reg => 549,
            $enum::PackedShiftLeftBytesU8x16 => 550,
            $enum::PackedShiftRightBytesU8x16 => 551,
            $enum::PackedShiftLeftBytesU8x16Reg => 552,
            $enum::PackedShiftRightBytesU8x16Reg => 553,
            $enum::PackedConvertI32x4ToF32x4 => 554,
            $enum::PackedConvertF32x4ToI32x4Saturating => 555,
            $enum::PackedConvertI32x4ToF32x4Reg => 556,
            $enum::PackedConvertF16x4ToF32x4Reg => 711,
            $enum::PackedConvertF32x4ToF16x4Reg => 712,
            $enum::PackedConvertF32x4ToI32x4SaturatingReg => 557,
            $enum::PackedAlignRightBytesU8x16 => 558,
            $enum::PackedAlignRightBytesU8x16Reg => 559,
            $enum::PackedShuffleU32x4 => 560,
            $enum::PackedShuffleU32x4Reg => 561,
            $enum::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg => 562,
            $enum::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg => 2043,
            $enum::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg => 563,
            $enum::PackedMinF32x4 => 577,
            $enum::PackedMaxF32x4 => 578,
            $enum::PackedMinF64x2 => 579,
            $enum::PackedMaxF64x2 => 580,
            $enum::PackedMinF32x4Reg => 581,
            $enum::PackedMaxF32x4Reg => 582,
            $enum::PackedMinF64x2Reg => 583,
            $enum::PackedMaxF64x2Reg => 584,
            $enum::PackedTableLookup2U8x16 => 586,
            $enum::PackedTableLookup2U8x16Reg => 587,
            $enum::PackedNegF32x4 => 598,
            $enum::PackedNegF32x4Reg => 599,
            $enum::PackedBitSelectF32x4 => 600,
            $enum::PackedBitSelectF32x4Reg => 601,
            $enum::PackedLoad32ZeroExtendIndexed => 602,
            $enum::PackedLoad32ScaledIndexed => 1981,
            $enum::PackedStore32Indexed => 603,
            $enum::PackedLoad128Indexed => 633,
            $enum::PackedStore128Indexed => 634,
            $enum::PackedLoad256Indexed => 1960,
            $enum::PackedStore256Indexed => 1961,
            $enum::PackedStore64Indexed => 1953,
            $enum::PackedLoad64ZeroExtendIndexed => 1971,
            $enum::Load64Pair => 647,
            $enum::Store64Pair => 648,
            $enum::PackedLoad128Pair => 649,
            $enum::PackedStore128Pair => 650,
            $enum::PackedStore128Streaming => 2042,
            $enum::PackedSanitizeTblIndicesU8x16Reg => 608,
            $enum::PackedTblU8x16RawReg => 609,
            $enum::PackedMulAddI16x8Reg => 615,
            $enum::PackedMulSubI16x8Reg => 616,
            $enum::PackedWidenAddU8x8ToI16x8 => 617,
            $enum::PackedWidenAddLowU8x16ToI16x8 => 618,
            $enum::PackedWidenAddHighU8x16ToI16x8 => 619,
            $enum::PackedWidenAddU8x8ToI16x8Reg => 620,
            $enum::PackedWidenAddHighU8x16ToI16x8Reg => 621,
            $enum::PackedWidenMulHighU8x16ToU16x8Reg => 1975,
            $enum::PackedWidenMulU8x8ToU16x8Reg => 630,
            $enum::PackedWidenMulAddHighU8x16ToU16x8Reg => 1976,
            $enum::PackedWidenMulAddU8x8ToU16x8Reg => 631,
            $enum::PackedWidenMulHighI16x8ToI32x4Reg => 1977,
            $enum::PackedWidenMulI16x4ToI32x4Reg => 1972,
            $enum::PackedWidenMulAddHighI16x8ToI32x4Reg => 1978,
            $enum::PackedWidenMulAddI16x4ToI32x4Reg => 1973,
            $enum::PackedWidenMulI32x2ToI64x2Reg => 2034,
            $enum::PackedWidenMulHighI32x4ToI64x2Reg => 2035,
            $enum::PackedWidenMulU32x2ToU64x2Reg => 2036,
            $enum::PackedWidenMulHighU32x4ToU64x2Reg => 2037,
            $enum::PackedWidenMulAddI32x2ToI64x2Reg => 2038,
            $enum::PackedWidenMulAddHighI32x4ToI64x2Reg => 2039,
            $enum::PackedWidenMulAddU32x2ToU64x2Reg => 2040,
            $enum::PackedWidenMulAddHighU32x4ToU64x2Reg => 2041,
            $enum::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg => 632,
            $enum::PackedLoad128FramePair => 662,
            $enum::PackedStore128FramePair => 663,
            $enum::PackedUdotAddU8x16ToU32x4 => 664,
            $enum::PackedUdotAddU8x16ToU32x4Reg => 665,
            $enum::PackedSdotAddI8x16ToI32x4 => 666,
            $enum::PackedUsdotAddU8I8x16ToI32x4 => 709,
            $enum::PackedSdotAddI8x16ToI32x4Reg => 667,
            $enum::PackedUsdotAddU8I8x16ToI32x4Reg => 710,
            $enum::PackedCmpGeU16x8Reg => 673,
            $enum::PackedCmpGtU16x8Reg => 674,
            $enum::PackedSubHalvingU16x8Reg => 675,
            $enum::PackedShiftLanesI16x8Reg => 676,
            $enum::PackedShiftLeftUniformI16x8Reg => 1962,
            $enum::PackedSseBinary128Reg => 1964,
            $enum::PackedSseUnary128Reg => 1979,
            $enum::PackedSseMaterializeZero => 1980,
            $enum::PackedSadU8x32Reg => 1982,
            $enum::PackedSaturatingAddI8x32Reg => 2000,
            $enum::PackedSaturatingAddU16x16Reg => 2012,
            $enum::PackedSaturatingSubU16x16Reg => 2013,
            $enum::PackedCmpEqI16x16Reg => 2014,
            $enum::PackedAddI64x4Reg => 2015,
            $enum::PackedSubI64x4Reg => 2016,
            $enum::PackedCmpEqI64x4Reg => 2017,
            $enum::PackedCmpGtI64x4Reg => 2018,
            $enum::PackedSaturatingSubI8x32Reg => 2001,
            $enum::PackedMinI8x32Reg => 2002,
            $enum::PackedMaxI8x32Reg => 2003,
            $enum::PackedCmpGtI8x32Reg => 2004,
            $enum::PackedAbsI8x32Reg => 2005,
            $enum::PackedAbsI16x16Reg => 1983,
            $enum::PackedAbsI32x8Reg => 1984,
            $enum::PackedMinU16x16Reg => 1985,
            $enum::PackedMaxU16x16Reg => 1986,
            $enum::PackedMinU32x8Reg => 1987,
            $enum::PackedMaxU32x8Reg => 1988,
            $enum::PackedShiftLanesU16x8Reg => 677,
            $enum::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg => 678,
            $enum::PackedAbsF32x4Reg => 679,
            $enum::PackedAbsF64x2Reg => 680,
            $enum::PackedNegF64x2Reg => 681,
            $enum::PackedReduceIntReg => 682,
            $enum::PackedReduceFloatReg => 683,
            $enum::CopyBytes => 59,
            $enum::VectorCopyBytes => 1949,
            $enum::StreamingCopy => 1904,
            $enum::ScanByteSequence => 233,
            $enum::LoadEncodedScalar => 236,
            $enum::StoreEncodedScalar => 237,
            $enum::CompareByteSequences => 234,
            $enum::ZeroBytes => 235,
            $enum::VectorZeroBytes => 1950,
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
            $enum::MaterializeBooleanNotEqual => 1940,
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
            $enum::HostedWriteByteI32 => 23,
            $enum::Store => 24,
            $enum::AddressOffset => 25,
            $enum::ByteViewAddress => 22,
            $enum::AddShiftedLeftI64 => 565,
            $enum::MultiplyAddI64 => 585,
            $enum::CompareShiftedI64 => 696,
            $enum::CompareShiftedI32 => 699,
            $enum::TestShiftedI64 => 697,
            $enum::TestShiftedI32 => 700,
            $enum::ShiftedAluI64 => 604,
            $enum::ShiftedAluI32 => 698,
            $enum::Load8Indexed => 21,
            $enum::Load16Indexed => 270,
            $enum::Load32Indexed => 271,
            $enum::Load64Indexed => 272,
            $enum::Store64 => 17,
            $enum::FrameAddress => 18,
            $enum::ImageAddress => 232,
            $enum::CallUnit => 19,
            $enum::ExactAddI64 => 3,
            $enum::Bmi1AndnI64 => 2022,
            $enum::Bmi1BlsrI64 => 2031,
            $enum::Bmi2BzhiU64 => 2023,
            $enum::BitwiseAndI64 => 51,
            $enum::BitwiseXorI64 => 52,
            $enum::ExactDivideU64 => 56,
            $enum::MultiplyHighU64 => 684,
            $enum::MultiplyHighI64 => 685,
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
            $enum::ShiftLeftI64Immediate => 367,
            $enum::ShiftRightU64Immediate => 368,
            $enum::ShiftRightI64Immediate => 369,
            $enum::RotateRightI64Immediate => 588,
            $enum::RotateRightI32Immediate => 688,
            $enum::BitwiseAndI64Mask => 370,
            $enum::ExtractBitsU64 => 623,
            $enum::WrappingAddI64Immediate => 610,
            $enum::BitwiseAndI64Immediate => 611,
            $enum::BitwiseOrI64Immediate => 622,
            $enum::BitwiseXorI64Immediate => 612,
            $enum::ExactSubtractI64 => 5,
            $enum::ConditionalBranchNonZero => 6,
            $enum::ConditionalBranchZero => 429,
            $enum::BranchIfNonZeroI64 => 566,
            $enum::BranchIfZeroI64 => 567,
            $enum::ReturnScalar => 7,
            $enum::ExactMultiplyI64Immediate => 1951,
            $enum::WrappingMultiplyI64Immediate => 1952,
            $enum::ExactSubtractI64Immediate => 8,
            $enum::WrappingSubtractI64Immediate => 607,
            $enum::ReturnUnit => 9,
            $enum::CompareI64 => 10,
            $enum::CompareI64Immediate => 53,
            $enum::ConditionalCompareI64 => 613,
            $enum::ConditionalCompareI64Immediate => 614,
            $enum::ConditionalBranchU64LessThan => 11,
            $enum::ConditionalBranchI64LessThan => 12,
            $enum::ConditionalBranchU64GreaterOrEqual => 434,
            $enum::ConditionalBranchI64GreaterOrEqual => 435,
            $enum::ConditionalBranchU64LessOrEqual => 686,
            $enum::ConditionalBranchU64GreaterThan => 687,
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
            $enum::Bmi1TrailingZerosU64 => 1991,
            $enum::Bmi1TrailingZerosU32 => 1992,
            $enum::PackedMovemaskU8x32Reg => 2025,
            $enum::PackedSrlI16x16Reg => 2026,
            $enum::CountOnesU64 => 2027,
            $enum::CountOnesU32 => 2028,
            $enum::Sse42CountOnesU64 => 2029,
            $enum::Sse42CountOnesU32 => 2030,
            $enum::TrailingZerosU64 => 469,
            $enum::TrailingZerosU32 => 470,
            $enum::LeadingZerosU64 => 471,
            $enum::LeadingZerosU32 => 472,
            $enum::SwapBytesU64 => 473,
            $enum::SwapBytesU32 => 474,
            $enum::SaveFloatingControl => 103,
            $enum::RestoreFloatingControl => 104,
            $enum::WrappingShiftLeftI64 => 105,
            $enum::WrappingShiftRightI64 => 106,
            $enum::WrappingShiftRightU64 => 107,
            $enum::ExactShiftLeftI64 => 108,
            $enum::ExactShiftRightI64 => 109,
            $enum::ExactShiftRightU64 => 110,
            $enum::Bmi2WrappingShiftI64 => 1989,
            $enum::Bmi2ExactShiftI64 => 1990,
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
            $enum::FxStateSave => 419,
            $enum::FxStateRestore => 420,
            $enum::PrivilegeInterruptReturn => 421,
            $enum::PrivilegeSystemReturn => 422,
            $enum::SwapGsBase => 423,
            $enum::PrivilegeInterruptReturnFullContext => 424,
            $enum::PrivilegeSystemReturnFullContext => 425,
            $enum::SoftwareInterrupt => 426,
            $enum::CpuFeatureProbe => 1948,
            $enum::TimeStampCounterRead => 507,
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
            $enum::CpuPause => 1902,
            $enum::PrefetchRead => 1903,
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
    // Subset dispatch over the 600+ variant ISA `MachineSemanticKind` catalog for the 4 payload-carrying forms.
    #[allow(clippy::wildcard_enum_match_arm)]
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
    // Subset dispatch over the 600+ variant ISA `MachineAlternativeFamily` catalog for the 4 payload-carrying families.
    #[allow(clippy::wildcard_enum_match_arm)]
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
mod tests;
