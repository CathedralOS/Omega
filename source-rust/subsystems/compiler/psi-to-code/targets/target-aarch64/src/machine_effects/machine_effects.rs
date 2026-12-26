// We build and validate the AArch64 `MachineEffectCatalog`
// (`aarch64_machine_effect_catalog` and `validate_aarch64_machine_effect_catalog`),
// pairing every `MachineSemanticKind` admitted by `aarch64_selected_constraint_keys`
// with its exact memory, trap, barrier, byte-size, and `MachineEncodedEffects`
// declaration. Parameterized families (atomics, trapping integers, IEEE/policy
// floats, hosted syscalls, system registers, and scalar/foreign calls) delegate to
// `crate::form_effects` and `scalar_call`, while the remaining ALU, memory, branch,
// and NEON packed forms are classified directly here using cached `RegisterUnitId`
// slices in `OnceLock<MachineEffectUnits>`.

// We declare static effect and size contracts only; instruction encoding lives in
// `isa-aarch64` and register allocation consumes this catalog read-only. Validation
// enforces exact agreement with the canonical catalog for the target.

// Tests live in sibling `tests.rs` and `scalar_call/tests.rs`.

use register_model::PreparedRegisterConstraintCatalog;
use selected_instructions::{
    MachineAlternative, MachineAlternativeApplicability, MachineAlternativeKey, MachineBarrier,
    MachineCallEffect, MachineCleanupEffect, MachineEffectCatalog, MachineEffectDeclaration,
    MachineEncodedControlEffect, MachineEncodedEffects, MachineEncodedMemoryEffect,
    MachineEncodedTrapBehavior, MachineLatencyKnowledge, MachineMemoryEffect, MachineSemanticKind,
    MachineSizeKnowledge, MachineTrapBehavior, SelectedConstraintKeys,
    isa_machine_effect_catalog_plumbing,
};
use target::{Architecture, NativeTarget};

use crate::saturating_forms::SaturatingRealization;

mod scalar_call;
pub use scalar_call::aarch64_normalized_foreign_call_declaration;
pub use scalar_call::normalized_foreign_constraint;

use scalar_call::declaration as scalar_call_declaration;

#[cfg(test)]
use crate::{
    AARCH64_AAPCS64_RETURN, AARCH64_AAPCS64_RETURN_UNIT, AARCH64_CONDITIONAL_BRANCH,
    AARCH64_COPY_I64, AARCH64_DARWIN_RETURN, AARCH64_DARWIN_RETURN_UNIT, AARCH64_SUBTRACT_I64,
};

pub use crate::constraint_keys::Aarch64SelectedAbi;
pub use crate::constraint_keys::aarch64_selected_constraint_keys;

pub fn aarch64_selected_abi(
    target: NativeTarget,
) -> Result<Aarch64SelectedAbi, Aarch64MachineEffectCatalogValidationError> {
    crate::constraint_keys::aarch64_selected_abi(target)
        .ok_or(Aarch64MachineEffectCatalogValidationError::UnsupportedTargetAbi)
}

isa_machine_effect_catalog_plumbing!(
    Aarch64MachineEffectCatalogValidationError,
    validate_aarch64_machine_effect_catalog,
    Architecture::Aarch64,
    "AArch64",
    aarch64_machine_effect_catalog
);

pub fn aarch64_machine_effect_catalog(
    target: NativeTarget,
    constraints: &PreparedRegisterConstraintCatalog,
) -> Result<MachineEffectCatalog, Aarch64MachineEffectCatalogValidationError> {
    if target.architecture != Architecture::Aarch64
        || constraints.architecture() != Architecture::Aarch64
    {
        return Err(Aarch64MachineEffectCatalogValidationError::TargetArchitectureMismatch);
    }
    let selected_keys = aarch64_selected_constraint_keys(target)
        .ok_or(Aarch64MachineEffectCatalogValidationError::UnsupportedTargetAbi)?;
    Ok(MachineEffectCatalog {
        target,
        register_constraints: constraints.identity(),
        selected_keys: selected_keys.clone(),
        declarations: selected_keys
            .declaration_keys()
            .into_iter()
            .map(|(semantic, constraint)| {
                if semantic == MachineSemanticKind::PrefetchRead {
                    return Ok(MachineEffectDeclaration::prefetch_read(
                        constraint,
                        MachineSizeKnowledge::ExactBytes(4),
                    ));
                }
                if semantic == MachineSemanticKind::CpuFeatureProbe {
                    return Ok(crate::form_effects::register_access::cpu_probe(constraint));
                }
                if semantic == MachineSemanticKind::CpuPause {
                    return Ok(MachineEffectDeclaration::cpu_pause(constraint, 4));
                }
                if semantic == MachineSemanticKind::MemoryFence {
                    return Ok(crate::form_effects::memory_fence::declaration(constraint));
                }
                if matches!(
                    semantic,
                    MachineSemanticKind::SystemRegisterRead
                        | MachineSemanticKind::SystemRegisterWrite
                ) {
                    return Ok(crate::form_effects::register_access::declaration(
                        semantic == MachineSemanticKind::SystemRegisterRead,
                        constraint,
                    ));
                }
                if semantic == MachineSemanticKind::AtomicFence {
                    return Ok(crate::form_effects::atomic_fence::declaration(constraint));
                }
                if let MachineSemanticKind::AtomicAccess(form) = semantic {
                    return Ok(crate::form_effects::atomic::declaration(form, constraint));
                }
                if let MachineSemanticKind::NearestIeeeFloatArithmetic(form) = semantic {
                    return Ok(crate::form_effects::ieee_float_arithmetic::declaration(
                        form, constraint,
                    ));
                }
                if let MachineSemanticKind::FloatResultPolicy(form) = semantic {
                    return Ok(crate::form_effects::float_result_policy::declaration(
                        form, constraint,
                    ));
                }
                if semantic == MachineSemanticKind::Crash {
                    return Ok(crate::form_effects::crash::declaration(
                        constraints.catalog().constraint(constraint).ok_or(
                            Aarch64MachineEffectCatalogValidationError::TargetSemanticMismatch,
                        )?,
                    ));
                }
                if let MachineSemanticKind::TrappingInteger(form) = semantic {
                    return Ok(crate::form_effects::trapping_forms::declaration(
                        form, constraint,
                    ));
                }
                if semantic == MachineSemanticKind::HostedExitProcessI32 {
                    return crate::form_effects::hosted_exit_process::declaration(
                        target, constraint,
                    )
                    .map_err(|_| {
                        Aarch64MachineEffectCatalogValidationError::TargetSemanticMismatch
                    });
                }
                if matches!(
                    semantic,
                    MachineSemanticKind::SaveFloatingControl
                        | MachineSemanticKind::RestoreFloatingControl
                ) {
                    return Ok(crate::form_effects::floating_control::declaration(
                        semantic, constraint,
                    ));
                }
                if semantic == MachineSemanticKind::HostedWriteByteI32 {
                    return Ok(crate::form_effects::hosted_write_byte::declaration(
                        target, constraint,
                    ));
                }
                Ok(
                    if matches!(
                        semantic,
                        MachineSemanticKind::ReturnAggregate | MachineSemanticKind::ReturnScalar
                    ) {
                        let mut returned =
                            declaration(MachineSemanticKind::ReturnScalar, target, &selected_keys)?;
                        returned.semantic = semantic;
                        returned.constraint = constraint;
                        returned
                            .map_alternatives(|alternative| {
                                alternative.key.family = semantic.into();
                                Ok::<(), ()>(())
                            })
                            .expect("infallible alternative update");
                        returned
                    } else if matches!(
                        semantic,
                        MachineSemanticKind::CallScalar
                            | MachineSemanticKind::InvokeNoNormal
                            | MachineSemanticKind::TailCall
                            | MachineSemanticKind::CallUnit
                            | MachineSemanticKind::CallAggregate
                            | MachineSemanticKind::NormalizedForeignCall
                    ) {
                        scalar_call_declaration(semantic, constraint, constraints)
                    } else {
                        declaration(semantic, target, &selected_keys)?
                    },
                )
            })
            .collect::<Result<Vec<_>, _>>()?,
    })
}

macro_rules! form_alternative {
    ($family:expr, $variant:expr, $size:expr, $encoded:expr) => {
        std::sync::Arc::from([std::sync::Arc::new(MachineAlternative {
            key: MachineAlternativeKey {
                family: $family,
                variant: $variant,
            },
            applicability: MachineAlternativeApplicability::Always,
            size: $size,
            latency: MachineLatencyKnowledge::StableBaselineUnavailable,
            encoded: $encoded,
        })])
    };
}

fn declaration(
    semantic: MachineSemanticKind,
    target: NativeTarget,
    keys: &SelectedConstraintKeys,
) -> Result<MachineEffectDeclaration, Aarch64MachineEffectCatalogValidationError> {
    // Apple Silicon guarantees FEAT_DotProd (variant 0); other AArch64 targets
    // use variant 1 (widening multiply-add fallback with extra vector clobbers).
    let has_dotprod = target == NativeTarget::macos_arm64();
    Ok(MachineEffectDeclaration {
        semantic,
        constraint: keys
            .for_semantic(semantic)
            .ok_or(Aarch64MachineEffectCatalogValidationError::TargetSemanticMismatch)?,
        memory: if let MachineSemanticKind::AccessorScalarAccess(form) = semantic {
            if form.write {
                MachineMemoryEffect::WritePointerV1
            } else {
                MachineMemoryEffect::ReadPointerV1
            }
        } else if matches!(
            semantic,
            MachineSemanticKind::CopyBytes
                | MachineSemanticKind::VectorCopyBytes
                | MachineSemanticKind::StreamingCopy
        ) {
            MachineMemoryEffect::CopyBytesV1
        } else if semantic == MachineSemanticKind::ZeroBytes {
            MachineMemoryEffect::ZeroBytesV1
        } else if semantic == MachineSemanticKind::LoadEncodedScalar {
            MachineMemoryEffect::ReadEncodedScalarV1
        } else if semantic == MachineSemanticKind::StoreEncodedScalar {
            MachineMemoryEffect::WriteEncodedScalarV1
        } else if semantic == MachineSemanticKind::ScanByteSequence {
            MachineMemoryEffect::ScanByteSequenceV1
        } else if semantic == MachineSemanticKind::CompareByteSequences {
            MachineMemoryEffect::CompareByteSequencesV1
        } else if matches!(
            semantic,
            MachineSemanticKind::Load8
                | MachineSemanticKind::Load16
                | MachineSemanticKind::Load32
                | MachineSemanticKind::Load64
                | MachineSemanticKind::Load64Pair
                | MachineSemanticKind::Load8Indexed
                | MachineSemanticKind::Load16Indexed
                | MachineSemanticKind::Load32Indexed
                | MachineSemanticKind::Load64Indexed
                | MachineSemanticKind::LoadIndexed8
                | MachineSemanticKind::LoadIndexed16
                | MachineSemanticKind::LoadIndexed32
                | MachineSemanticKind::LoadIndexed64
        ) || packed_load_width(semantic).is_some()
        {
            MachineMemoryEffect::ReadPointerV1
        } else if matches!(
            semantic,
            MachineSemanticKind::Store64
                | MachineSemanticKind::Store8Frame
                | MachineSemanticKind::Store16Frame
                | MachineSemanticKind::Store32Frame
                | MachineSemanticKind::StoreFloat64Frame
                | MachineSemanticKind::PackedStore128Frame
                | MachineSemanticKind::PackedStore128FramePair
        ) {
            MachineMemoryEffect::WriteFrameStorageV1
        } else if matches!(
            semantic,
            MachineSemanticKind::Load8Frame
                | MachineSemanticKind::Load16Frame
                | MachineSemanticKind::Load32Frame
                | MachineSemanticKind::Load64Frame
                | MachineSemanticKind::LoadFloat64Frame
                | MachineSemanticKind::PackedLoad128Frame
                | MachineSemanticKind::PackedLoad128FramePair
        ) {
            MachineMemoryEffect::ReadFrameStorageV1
        } else if matches!(
            semantic,
            MachineSemanticKind::PackedAddI16x8
                | MachineSemanticKind::PackedSubI16x8
                | MachineSemanticKind::PackedShuffleI16x8
                | MachineSemanticKind::PackedShuffleGeneralI16x8
                | MachineSemanticKind::PackedAddU8x16
                | MachineSemanticKind::PackedMinI16x8
                | MachineSemanticKind::PackedCmpGtI16x8
                | MachineSemanticKind::PackedBitAndI16x8
                | MachineSemanticKind::PackedBitAndNotI16x8
                | MachineSemanticKind::PackedAddU32x4
                | MachineSemanticKind::PackedUdotU8x16ToU32x4
                | MachineSemanticKind::PackedBitXorU64x2
                | MachineSemanticKind::PackedClmulStepU64x2
                | MachineSemanticKind::PackedAddF32x4
                | MachineSemanticKind::PackedSubF32x4
                | MachineSemanticKind::PackedMulF32x4
                | MachineSemanticKind::PackedAbsDiffI16x8
                | MachineSemanticKind::PackedMulI16x8
                | MachineSemanticKind::PackedTblU8x16
                | MachineSemanticKind::PackedAlignRightBytesU8x16
                | MachineSemanticKind::PackedBitOrU8x16
                | MachineSemanticKind::PackedMulI32x4
                | MachineSemanticKind::PackedSubI32x4
                | MachineSemanticKind::PackedPackI32x4PairToI16x8Saturating
                | MachineSemanticKind::PackedConcatU8x8
                | MachineSemanticKind::PackedWidenAddU8x8ToI16x8
                | MachineSemanticKind::PackedWidenAddLowU8x16ToI16x8
                | MachineSemanticKind::PackedWidenAddHighU8x16ToI16x8
                | MachineSemanticKind::PackedNarrowPairI16x8ToU8x16Saturating
                | MachineSemanticKind::PackedCmpEqU8x16
                | MachineSemanticKind::PackedCmpGtI8x16
                | MachineSemanticKind::PackedBitAndU8x16
                | MachineSemanticKind::PackedBitAndU32x4
                | MachineSemanticKind::PackedBitAndNotU32x4
                | MachineSemanticKind::PackedBitXorU32x4
                | MachineSemanticKind::PackedBitOrU32x4
                | MachineSemanticKind::PackedSubU8x16
                | MachineSemanticKind::PackedMinU8x16
                | MachineSemanticKind::PackedMaxU8x16
                | MachineSemanticKind::PackedCmpEqU32x4
                | MachineSemanticKind::PackedCmpGtI32x4
                | MachineSemanticKind::PackedDivF32x4
                | MachineSemanticKind::PackedAddF64x2
                | MachineSemanticKind::PackedSubF64x2
                | MachineSemanticKind::PackedMulF64x2
                | MachineSemanticKind::PackedDivF64x2
                | MachineSemanticKind::PackedMinF32x4
                | MachineSemanticKind::PackedMaxF32x4
                | MachineSemanticKind::PackedMinF64x2
                | MachineSemanticKind::PackedMaxF64x2
                | MachineSemanticKind::PackedCmpEqF32x4
                | MachineSemanticKind::PackedCmpLtF32x4
                | MachineSemanticKind::PackedCmpLeF32x4
                | MachineSemanticKind::PackedCmpEqF64x2
                | MachineSemanticKind::PackedCmpLtF64x2
                | MachineSemanticKind::PackedCmpLeF64x2
                | MachineSemanticKind::PackedMulHighI16x8
                | MachineSemanticKind::PackedMulHighRoundScaleI16x8
                | MachineSemanticKind::PackedAddU64x2
                | MachineSemanticKind::PackedSubU64x2
                | MachineSemanticKind::PackedMaxI16x8
                | MachineSemanticKind::PackedCmpEqI16x8
                | MachineSemanticKind::PackedSaturatingAddU8x16
                | MachineSemanticKind::PackedSaturatingSubU8x16
                | MachineSemanticKind::PackedSaturatingAddI8x16
                | MachineSemanticKind::PackedSaturatingSubI8x16
                | MachineSemanticKind::PackedSaturatingAddI16x8
                | MachineSemanticKind::PackedSaturatingSubI16x8
                | MachineSemanticKind::PackedSaturatingAddU16x8
                | MachineSemanticKind::PackedSaturatingSubU16x8
                | MachineSemanticKind::PackedMinI8x16
                | MachineSemanticKind::PackedMaxI8x16
                | MachineSemanticKind::PackedMinU16x8
                | MachineSemanticKind::PackedMaxU16x8
                | MachineSemanticKind::PackedMinI32x4
                | MachineSemanticKind::PackedMaxI32x4
                | MachineSemanticKind::PackedMinU32x4
                | MachineSemanticKind::PackedMaxU32x4
                | MachineSemanticKind::PackedAvgU8x16
                | MachineSemanticKind::PackedAvgU16x8
                | MachineSemanticKind::PackedMulHighU16x8
                | MachineSemanticKind::PackedMulAddWordsToI32x4
                | MachineSemanticKind::PackedMulAddBytesU8I8SatToI16x8
                | MachineSemanticKind::PackedCmpEqU64x2
                | MachineSemanticKind::PackedCmpGtI64x2
        ) {
            MachineMemoryEffect::PackedBinary16BytesV1
        } else if matches!(
            semantic,
            MachineSemanticKind::PackedFmaF32x4
                | MachineSemanticKind::PackedFmaF64x2
                | MachineSemanticKind::PackedBitSelectF32x4
                | MachineSemanticKind::PackedTableLookup2U8x16
                | MachineSemanticKind::PackedUdotAddU8x16ToU32x4
                | MachineSemanticKind::PackedSdotAddI8x16ToI32x4
                | MachineSemanticKind::PackedUsdotAddU8I8x16ToI32x4
        ) {
            MachineMemoryEffect::PackedTernary16BytesV1
        } else if matches!(
            semantic,
            MachineSemanticKind::PackedLoad128
                | MachineSemanticKind::PackedLoad64ZeroExtend
                | MachineSemanticKind::PackedLoad32ZeroExtend
                | MachineSemanticKind::PackedLoad32ZeroExtendIndexed
                | MachineSemanticKind::PackedLoad64ZeroExtendIndexed
                | MachineSemanticKind::PackedLoad128Indexed
                | MachineSemanticKind::PackedLoad128Pair
                | MachineSemanticKind::PackedDeinterleave3U8x16MemToRegs
                | MachineSemanticKind::PackedDeinterleave4U8x16MemToRegs
        ) {
            MachineMemoryEffect::PackedVectorLoadBytesV1
        } else if matches!(
            semantic,
            MachineSemanticKind::PackedStore128
                | MachineSemanticKind::PackedStore128Streaming
                | MachineSemanticKind::PackedStore64
                | MachineSemanticKind::PackedStore32
                | MachineSemanticKind::PackedStore32Indexed
                | MachineSemanticKind::PackedStore128Indexed
                | MachineSemanticKind::PackedStore64Indexed
                | MachineSemanticKind::PackedStore128Pair
                | MachineSemanticKind::PackedInterleave3U8x16RegsToMem
                | MachineSemanticKind::PackedInterleave4U8x16RegsToMem
                | MachineSemanticKind::PackedInterleave4U8x8RegsToMem
        ) {
            MachineMemoryEffect::PackedVectorStoreBytesV1
        } else if matches!(
            semantic,
            MachineSemanticKind::PackedAbsI16x8
                | MachineSemanticKind::PackedAbsI8x16
                | MachineSemanticKind::PackedAbsI32x4
                | MachineSemanticKind::PackedSqrtF32x4
                | MachineSemanticKind::PackedNegF32x4
                | MachineSemanticKind::PackedSqrtF64x2
                | MachineSemanticKind::PackedConvertI32x4ToF32x4
                | MachineSemanticKind::PackedConvertF32x4ToI32x4Saturating
                | MachineSemanticKind::PackedShiftRightArithmeticI16x8
                | MachineSemanticKind::PackedShiftRightArithmeticI32x4
                | MachineSemanticKind::PackedRoundingShiftRightArithmeticI32x4
                | MachineSemanticKind::PackedShiftLeftU32x4
                | MachineSemanticKind::PackedShiftRightLogicalU32x4
                | MachineSemanticKind::PackedShiftLeftI16x8
                | MachineSemanticKind::PackedShiftRightLogicalI16x8
                | MachineSemanticKind::PackedShiftLeftU64x2
                | MachineSemanticKind::PackedShiftRightLogicalU64x2
                | MachineSemanticKind::PackedShiftLeftBytesU8x16
                | MachineSemanticKind::PackedShiftRightBytesU8x16
                | MachineSemanticKind::PackedShuffleU32x4
                | MachineSemanticKind::PackedWidenLowI16x8ToI32x4
                | MachineSemanticKind::PackedWidenHighI16x8ToI32x4
                | MachineSemanticKind::PackedDeinterleave3U8x16
                | MachineSemanticKind::PackedInterleave3U8x16
                | MachineSemanticKind::PackedDeinterleave4U8x16
                | MachineSemanticKind::PackedInterleave4U8x16
                | MachineSemanticKind::PackedInterleave4U8x8
        ) {
            MachineMemoryEffect::PackedUnary16To16BytesV1
        } else if matches!(
            semantic,
            MachineSemanticKind::PackedWidenU8x8ToI16x8
                | MachineSemanticKind::PackedLoadI16x4ZeroExtend
                | MachineSemanticKind::PackedWidenI16x4ToI32x4
        ) {
            MachineMemoryEffect::PackedUnary8To16BytesV1
        } else if matches!(
            semantic,
            MachineSemanticKind::PackedNarrowI16x8ToU8x8Saturating
                | MachineSemanticKind::PackedNarrowI32x4ToI16x4Saturating
        ) {
            MachineMemoryEffect::PackedUnary16To8BytesV1
        } else if matches!(
            semantic,
            MachineSemanticKind::PackedWidenU8x4ToI16x8
                | MachineSemanticKind::PackedWidenDupU8x4ToI16x8
        ) {
            MachineMemoryEffect::PackedUnary4To16BytesV1
        } else if matches!(
            semantic,
            MachineSemanticKind::PackedNarrowI16x8ToU8x4Saturating
                | MachineSemanticKind::PackedMovemaskU8x16
                | MachineSemanticKind::PackedMovemaskU32x4
                | MachineSemanticKind::PackedMovemaskU64x2
        ) {
            MachineMemoryEffect::PackedUnary16To4BytesV1
        } else if matches!(
            semantic,
            MachineSemanticKind::Store
                | MachineSemanticKind::Store64Pair
                | MachineSemanticKind::StorePacked
                | MachineSemanticKind::StoreIndexed
        ) {
            MachineMemoryEffect::WritePointerV1
        } else {
            MachineMemoryEffect::NoneV1
        },
        trap: if matches!(
            semantic,
            MachineSemanticKind::AccessorScalarAccess(_)
                | MachineSemanticKind::CopyBytes
                | MachineSemanticKind::VectorCopyBytes
                | MachineSemanticKind::StreamingCopy
                | MachineSemanticKind::ZeroBytes
                | MachineSemanticKind::Load8
                | MachineSemanticKind::Load16
                | MachineSemanticKind::Load32
                | MachineSemanticKind::Load64
                | MachineSemanticKind::Load64Pair
                | MachineSemanticKind::Load8Indexed
                | MachineSemanticKind::Load16Indexed
                | MachineSemanticKind::Load32Indexed
                | MachineSemanticKind::Load64Indexed
                | MachineSemanticKind::LoadIndexed8
                | MachineSemanticKind::LoadIndexed16
                | MachineSemanticKind::LoadIndexed32
                | MachineSemanticKind::LoadIndexed64
                | MachineSemanticKind::StoreIndexed
                | MachineSemanticKind::Store64
                | MachineSemanticKind::Load8Frame
                | MachineSemanticKind::Load16Frame
                | MachineSemanticKind::Load32Frame
                | MachineSemanticKind::Load64Frame
                | MachineSemanticKind::Store8Frame
                | MachineSemanticKind::Store16Frame
                | MachineSemanticKind::Store32Frame
                | MachineSemanticKind::LoadFloat64Frame
                | MachineSemanticKind::StoreFloat64Frame
                | MachineSemanticKind::PackedLoad128Frame
                | MachineSemanticKind::PackedStore128Frame
                | MachineSemanticKind::Store
                | MachineSemanticKind::Store64Pair
                | MachineSemanticKind::LoadPacked3
                | MachineSemanticKind::LoadPacked5
                | MachineSemanticKind::LoadPacked6
                | MachineSemanticKind::LoadPacked7
                | MachineSemanticKind::StorePacked
                | MachineSemanticKind::ScanByteSequence
                | MachineSemanticKind::LoadEncodedScalar
                | MachineSemanticKind::StoreEncodedScalar
                | MachineSemanticKind::CompareByteSequences
                | MachineSemanticKind::PackedAddI16x8
                | MachineSemanticKind::PackedSubI16x8
                | MachineSemanticKind::PackedShuffleI16x8
                | MachineSemanticKind::PackedShuffleGeneralI16x8
                | MachineSemanticKind::PackedAddU8x16
                | MachineSemanticKind::PackedMinI16x8
                | MachineSemanticKind::PackedCmpGtI16x8
                | MachineSemanticKind::PackedBitAndI16x8
                | MachineSemanticKind::PackedBitAndNotI16x8
                | MachineSemanticKind::PackedAddU32x4
                | MachineSemanticKind::PackedUdotU8x16ToU32x4
                | MachineSemanticKind::PackedBitXorU64x2
                | MachineSemanticKind::PackedClmulStepU64x2
                | MachineSemanticKind::PackedAddF32x4
                | MachineSemanticKind::PackedSubF32x4
                | MachineSemanticKind::PackedMulF32x4
                | MachineSemanticKind::PackedFmaF32x4
                | MachineSemanticKind::PackedFmaF64x2
                | MachineSemanticKind::PackedBitSelectF32x4
                | MachineSemanticKind::PackedTableLookup2U8x16
                | MachineSemanticKind::PackedUdotAddU8x16ToU32x4
                | MachineSemanticKind::PackedSdotAddI8x16ToI32x4
                | MachineSemanticKind::PackedUsdotAddU8I8x16ToI32x4
                | MachineSemanticKind::PackedAbsDiffI16x8
                | MachineSemanticKind::PackedMulI16x8
                | MachineSemanticKind::PackedTblU8x16
                | MachineSemanticKind::PackedAlignRightBytesU8x16
                | MachineSemanticKind::PackedBitOrU8x16
                | MachineSemanticKind::PackedMulI32x4
                | MachineSemanticKind::PackedSubI32x4
                | MachineSemanticKind::PackedPackI32x4PairToI16x8Saturating
                | MachineSemanticKind::PackedConcatU8x8
                | MachineSemanticKind::PackedWidenAddU8x8ToI16x8
                | MachineSemanticKind::PackedWidenAddLowU8x16ToI16x8
                | MachineSemanticKind::PackedWidenAddHighU8x16ToI16x8
                | MachineSemanticKind::PackedNarrowPairI16x8ToU8x16Saturating
                | MachineSemanticKind::PackedCmpEqU8x16
                | MachineSemanticKind::PackedCmpGtI8x16
                | MachineSemanticKind::PackedBitAndU8x16
                | MachineSemanticKind::PackedMovemaskU8x16
                | MachineSemanticKind::PackedMovemaskU32x4
                | MachineSemanticKind::PackedMovemaskU64x2
                | MachineSemanticKind::PackedBitAndU32x4
                | MachineSemanticKind::PackedBitAndNotU32x4
                | MachineSemanticKind::PackedBitXorU32x4
                | MachineSemanticKind::PackedBitOrU32x4
                | MachineSemanticKind::PackedSubU8x16
                | MachineSemanticKind::PackedMinU8x16
                | MachineSemanticKind::PackedMaxU8x16
                | MachineSemanticKind::PackedCmpEqU32x4
                | MachineSemanticKind::PackedCmpGtI32x4
                | MachineSemanticKind::PackedDivF32x4
                | MachineSemanticKind::PackedAddF64x2
                | MachineSemanticKind::PackedSubF64x2
                | MachineSemanticKind::PackedMulF64x2
                | MachineSemanticKind::PackedDivF64x2
                | MachineSemanticKind::PackedMinF32x4
                | MachineSemanticKind::PackedMaxF32x4
                | MachineSemanticKind::PackedMinF64x2
                | MachineSemanticKind::PackedMaxF64x2
                | MachineSemanticKind::PackedCmpEqF32x4
                | MachineSemanticKind::PackedCmpLtF32x4
                | MachineSemanticKind::PackedCmpLeF32x4
                | MachineSemanticKind::PackedCmpEqF64x2
                | MachineSemanticKind::PackedCmpLtF64x2
                | MachineSemanticKind::PackedCmpLeF64x2
                | MachineSemanticKind::PackedMulHighI16x8
                | MachineSemanticKind::PackedMulHighRoundScaleI16x8
                | MachineSemanticKind::PackedAddU64x2
                | MachineSemanticKind::PackedSubU64x2
                | MachineSemanticKind::PackedMaxI16x8
                | MachineSemanticKind::PackedCmpEqI16x8
                | MachineSemanticKind::PackedSaturatingAddU8x16
                | MachineSemanticKind::PackedSaturatingSubU8x16
                | MachineSemanticKind::PackedSaturatingAddI8x16
                | MachineSemanticKind::PackedSaturatingSubI8x16
                | MachineSemanticKind::PackedSaturatingAddI16x8
                | MachineSemanticKind::PackedSaturatingSubI16x8
                | MachineSemanticKind::PackedSaturatingAddU16x8
                | MachineSemanticKind::PackedSaturatingSubU16x8
                | MachineSemanticKind::PackedMinI8x16
                | MachineSemanticKind::PackedMaxI8x16
                | MachineSemanticKind::PackedMinU16x8
                | MachineSemanticKind::PackedMaxU16x8
                | MachineSemanticKind::PackedMinI32x4
                | MachineSemanticKind::PackedMaxI32x4
                | MachineSemanticKind::PackedMinU32x4
                | MachineSemanticKind::PackedMaxU32x4
                | MachineSemanticKind::PackedAvgU8x16
                | MachineSemanticKind::PackedAvgU16x8
                | MachineSemanticKind::PackedMulHighU16x8
                | MachineSemanticKind::PackedMulAddWordsToI32x4
                | MachineSemanticKind::PackedMulAddBytesU8I8SatToI16x8
                | MachineSemanticKind::PackedCmpEqU64x2
                | MachineSemanticKind::PackedCmpGtI64x2
                | MachineSemanticKind::PackedAbsI16x8
                | MachineSemanticKind::PackedAbsI8x16
                | MachineSemanticKind::PackedAbsI32x4
                | MachineSemanticKind::PackedSqrtF32x4
                | MachineSemanticKind::PackedNegF32x4
                | MachineSemanticKind::PackedSqrtF64x2
                | MachineSemanticKind::PackedConvertI32x4ToF32x4
                | MachineSemanticKind::PackedConvertF32x4ToI32x4Saturating
                | MachineSemanticKind::PackedShiftRightArithmeticI16x8
                | MachineSemanticKind::PackedShiftRightArithmeticI32x4
                | MachineSemanticKind::PackedRoundingShiftRightArithmeticI32x4
                | MachineSemanticKind::PackedShiftLeftU32x4
                | MachineSemanticKind::PackedShiftRightLogicalU32x4
                | MachineSemanticKind::PackedShiftLeftI16x8
                | MachineSemanticKind::PackedShiftRightLogicalI16x8
                | MachineSemanticKind::PackedShiftLeftU64x2
                | MachineSemanticKind::PackedShiftRightLogicalU64x2
                | MachineSemanticKind::PackedShiftLeftBytesU8x16
                | MachineSemanticKind::PackedShiftRightBytesU8x16
                | MachineSemanticKind::PackedShuffleU32x4
                | MachineSemanticKind::PackedWidenLowI16x8ToI32x4
                | MachineSemanticKind::PackedWidenHighI16x8ToI32x4
                | MachineSemanticKind::PackedDeinterleave3U8x16
                | MachineSemanticKind::PackedInterleave3U8x16
                | MachineSemanticKind::PackedDeinterleave4U8x16
                | MachineSemanticKind::PackedInterleave4U8x16
                | MachineSemanticKind::PackedInterleave4U8x8
                | MachineSemanticKind::PackedLoadI16x4ZeroExtend
                | MachineSemanticKind::PackedWidenU8x8ToI16x8
                | MachineSemanticKind::PackedWidenI16x4ToI32x4
                | MachineSemanticKind::PackedNarrowI16x8ToU8x8Saturating
                | MachineSemanticKind::PackedNarrowI32x4ToI16x4Saturating
                | MachineSemanticKind::PackedWidenU8x4ToI16x8
                | MachineSemanticKind::PackedWidenDupU8x4ToI16x8
                | MachineSemanticKind::PackedNarrowI16x8ToU8x4Saturating
                | MachineSemanticKind::PackedLoad128
                | MachineSemanticKind::PackedStore128
                | MachineSemanticKind::PackedStore128Streaming
                | MachineSemanticKind::PackedLoad128FramePair
                | MachineSemanticKind::PackedStore128FramePair
                | MachineSemanticKind::PackedLoad64ZeroExtend
                | MachineSemanticKind::PackedStore64
                | MachineSemanticKind::PackedLoad32ZeroExtend
                | MachineSemanticKind::PackedStore32
                | MachineSemanticKind::PackedLoad32ZeroExtendIndexed
                | MachineSemanticKind::PackedLoad64ZeroExtendIndexed
                | MachineSemanticKind::PackedLoad128Indexed
                | MachineSemanticKind::PackedLoad128Pair
                | MachineSemanticKind::PackedStore32Indexed
                | MachineSemanticKind::PackedStore128Indexed
                | MachineSemanticKind::PackedStore64Indexed
                | MachineSemanticKind::PackedStore128Pair
                | MachineSemanticKind::PackedDeinterleave3U8x16MemToRegs
                | MachineSemanticKind::PackedInterleave3U8x16RegsToMem
                | MachineSemanticKind::PackedDeinterleave4U8x16MemToRegs
                | MachineSemanticKind::PackedInterleave4U8x16RegsToMem
                | MachineSemanticKind::PackedInterleave4U8x8RegsToMem
        ) {
            MachineTrapBehavior::MayArchitecturalFaultV1
        } else {
            MachineTrapBehavior::NeverV1
        },
        barrier: if matches!(semantic, MachineSemanticKind::AccessorScalarAccess(_)) {
            MachineBarrier::ExternalEffect
        } else if matches!(
            semantic,
            MachineSemanticKind::ConditionalBranchNonZero
                | MachineSemanticKind::ConditionalBranchZero
                | MachineSemanticKind::BranchIfNonZeroI64
                | MachineSemanticKind::BranchIfZeroI64
                | MachineSemanticKind::ConditionalBranchU64LessThan
                | MachineSemanticKind::ConditionalBranchI64LessThan
                | MachineSemanticKind::ConditionalBranchU64GreaterOrEqual
                | MachineSemanticKind::ConditionalBranchI64GreaterOrEqual
                | MachineSemanticKind::ConditionalBranchU64LessOrEqual
                | MachineSemanticKind::ConditionalBranchU64GreaterThan
                | MachineSemanticKind::ReturnScalar
                | MachineSemanticKind::Jump
                | MachineSemanticKind::ReturnUnit
        ) {
            MachineBarrier::ControlFlow
        } else {
            MachineBarrier::None
        },
        call: MachineCallEffect::NoneV1,
        cleanup: MachineCleanupEffect::NoneV1,
        alternatives: {
            let variant = if matches!(
                semantic,
                MachineSemanticKind::PackedUdotAddU8x16ToU32x4
                    | MachineSemanticKind::PackedSdotAddI8x16ToI32x4
                    | MachineSemanticKind::PackedUdotAddU8x16ToU32x4Reg
                    | MachineSemanticKind::PackedSdotAddI8x16ToI32x4Reg
            ) && !has_dotprod
            {
                1
            } else {
                0
            };
            form_alternative!(
                semantic.into(),
                variant,
                size(semantic, has_dotprod),
                encoded_effects(semantic, has_dotprod)?
            )
        },
    })
}

// Pre-resolved views and unit slices for registers referenced across `encoded_effects`.
struct MachineEffectUnits {
    sp_view: register_model::RegisterViewId,
    x30_view: register_model::RegisterViewId,
    units: std::sync::Arc<[register_model::RegisterUnitId]>,
    fpcr: crate::form_effects::UnitRange,
    nzcv: crate::form_effects::UnitRange,
    pc: crate::form_effects::UnitRange,
    sp: crate::form_effects::UnitRange,
    x30: crate::form_effects::UnitRange,
    q0: crate::form_effects::UnitRange,
    q1: crate::form_effects::UnitRange,
    q2: crate::form_effects::UnitRange,
    q3: crate::form_effects::UnitRange,
    q4: crate::form_effects::UnitRange,
    q28: crate::form_effects::UnitRange,
    q29: crate::form_effects::UnitRange,
    q30: crate::form_effects::UnitRange,
    q31: crate::form_effects::UnitRange,
}

fn cached_effect_units() -> &'static MachineEffectUnits {
    static UNITS: std::sync::OnceLock<MachineEffectUnits> = std::sync::OnceLock::new();
    UNITS.get_or_init(|| {
        let physical = crate::aarch64_physical_register_model_ref();
        let mut pool = Vec::new();
        let mut push_units = |name: &str| {
            let source = &physical
                .view_named(name)
                .unwrap_or_else(|| panic!("canonical AArch64 model declares {name}"))
                .units;
            let start = u16::try_from(pool.len()).expect("AArch64 unit pool start fits in u16");
            let len = u16::try_from(source.len()).expect("AArch64 unit pool len fits in u16");
            pool.extend_from_slice(source);
            crate::form_effects::UnitRange::from_parts(start, len)
        };
        let view_id = |name: &str| {
            physical
                .view_named(name)
                .unwrap_or_else(|| panic!("canonical AArch64 model declares {name}"))
                .id
        };
        let fpcr = push_units("fpcr");
        let nzcv = push_units("nzcv");
        let pc = push_units("pc");
        let sp = push_units("sp");
        let x30 = push_units("x30");
        let q0 = push_units("q0");
        let q1 = push_units("q1");
        let q2 = push_units("q2");
        let q3 = push_units("q3");
        let q4 = push_units("q4");
        let q28 = push_units("q28");
        let q29 = push_units("q29");
        let q30 = push_units("q30");
        let q31 = push_units("q31");
        MachineEffectUnits {
            sp_view: view_id("sp"),
            x30_view: view_id("x30"),
            units: std::sync::Arc::from(pool),
            fpcr,
            nzcv,
            pc,
            sp,
            x30,
            q0,
            q1,
            q2,
            q3,
            q4,
            q28,
            q29,
            q30,
            q31,
        }
    })
}

/// Classifies operands and implicit effects together, including explicit flag-transparent forms.
fn encoded_effects(
    semantic: MachineSemanticKind,
    has_dotprod: bool,
) -> Result<MachineEncodedEffects, Aarch64MachineEffectCatalogValidationError> {
    use MachineSemanticKind as S;
    let resolved = cached_effect_units();
    let units = |name: &str| -> Result<
        Vec<register_model::RegisterUnitId>,
        Aarch64MachineEffectCatalogValidationError,
    > {
        let range = match name {
            "fpcr" => resolved.fpcr,
            "nzcv" => resolved.nzcv,
            "pc" => resolved.pc,
            "sp" => resolved.sp,
            "x30" => resolved.x30,
            "q0" => resolved.q0,
            "q1" => resolved.q1,
            "q2" => resolved.q2,
            "q3" => resolved.q3,
            "q4" => resolved.q4,
            "q28" => resolved.q28,
            "q29" => resolved.q29,
            "q30" => resolved.q30,
            "q31" => resolved.q31,
            _ => {
                return crate::aarch64_physical_register_model_ref()
                    .view_named(name)
                    .map(|view| view.units.clone())
                    .ok_or(Aarch64MachineEffectCatalogValidationError::TargetSemanticMismatch);
            }
        };
        Ok(range.slice(&resolved.units).to_vec())
    };
    let view = |name: &str| -> Result<
        register_model::RegisterViewId,
        Aarch64MachineEffectCatalogValidationError,
    > {
        match name {
            "sp" => Ok(resolved.sp_view),
            "x30" => Ok(resolved.x30_view),
            _ => crate::aarch64_physical_register_model_ref()
                .view_named(name)
                .map(|view| view.id)
                .ok_or(Aarch64MachineEffectCatalogValidationError::TargetSemanticMismatch),
        }
    };
    let plain = MachineEncodedEffects::fallthrough_v1;
    let memory = |reads, writes, memory| {
        let mut effects = plain(reads, writes);
        effects.memory = memory;
        effects.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
        effects
    };
    let bulk = |reads, writes, footprint| {
        let mut effects = memory(reads, writes, footprint);
        effects.implicit_unit_clobbers = units("nzcv")?;
        Ok::<_, Aarch64MachineEffectCatalogValidationError>(effects)
    };
    let load = |byte_count, writes| {
        memory(
            vec![0],
            writes,
            MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 0,
                byte_count,
            },
        )
    };
    Ok(match semantic {
        S::Crash => MachineEncodedEffects::crash_v1(&units("pc")?),
        S::CpuFeatureProbe => crate::form_effects::register_access::probe_effects(),
        S::SystemRegisterRead => crate::form_effects::register_access::effects(true),
        S::SystemRegisterWrite => crate::form_effects::register_access::effects(false),
        S::MemoryFence => MachineEncodedEffects::catalog_fence_v1(),
        S::CpuPause => MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new()),
        S::PrefetchRead => MachineEncodedEffects::fallthrough_v1(vec![0], Vec::new()),
        S::AtomicFence => MachineEncodedEffects::atomic_fence_v1(),
        S::AtomicAccess(form) => crate::form_effects::atomic::effects(form),
        S::NearestIeeeFloatArithmetic(form) => {
            crate::form_effects::ieee_float_arithmetic::effects(form)
        }
        S::FloatResultPolicy(form) => crate::form_effects::float_result_policy::effects(form),
        S::AccessorScalarAccess(form) => {
            if form.write {
                memory(
                    vec![0, 1],
                    vec![],
                    MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 0 },
                )
            } else {
                load(u16::from(form.bytes), vec![1])
            }
        }
        S::CopyBytes | S::StreamingCopy => bulk(
            vec![0, 1, 2],
            vec![3, 4],
            MachineEncodedMemoryEffect::CopyBytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
                count_operand: 2,
            },
        )?,
        S::VectorCopyBytes => {
            let mut effects = bulk(
                vec![0, 1, 2],
                vec![3, 4],
                MachineEncodedMemoryEffect::CopyBytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                    count_operand: 2,
                },
            )?;
            for name in ["q0", "q1", "q2", "q3"] {
                effects.implicit_unit_clobbers.extend(units(name)?);
            }
            if !effects.implicit_unit_clobbers.is_sorted() {
                effects.implicit_unit_clobbers.sort_unstable();
            }
            effects.implicit_unit_clobbers.dedup();
            effects
        }
        S::ZeroBytes => bulk(
            vec![0, 1],
            vec![2],
            MachineEncodedMemoryEffect::ZeroBytesV1 {
                destination_pointer_operand: 0,
                count_operand: 1,
            },
        )?,
        S::ScanByteSequence => bulk(
            vec![0, 1],
            vec![2, 3, 4],
            MachineEncodedMemoryEffect::ScanByteSequenceV1 {
                base_pointer_operand: 0,
                count_operand: 1,
            },
        )?,
        S::CompareByteSequences => bulk(
            vec![0, 1, 2, 3],
            vec![4, 5, 6, 7],
            MachineEncodedMemoryEffect::CompareByteSequencesV1 {
                left_base_operand: 0,
                left_count_operand: 1,
                right_base_operand: 2,
                right_count_operand: 3,
            },
        )?,
        S::LoadEncodedScalar => bulk(
            vec![0, 1],
            vec![2, 3, 4, 5],
            MachineEncodedMemoryEffect::ReadEncodedScalarV1 {
                pointer_operand: 0,
                codec_operand: 1,
            },
        )?,
        S::StoreEncodedScalar => bulk(
            vec![0, 1, 2],
            vec![3, 4, 5],
            MachineEncodedMemoryEffect::WriteEncodedScalarV1 {
                pointer_operand: 0,
                codec_operand: 1,
            },
        )?,
        S::Load8 => load(1, vec![1]),
        S::Load16 => load(2, vec![1]),
        S::Load32 => load(4, vec![1]),
        S::Load64 => load(8, vec![1]),
        S::Load64Pair => load(16, vec![1, 2]),
        S::LoadPacked3 => load(3, vec![1, 2]),
        S::LoadPacked5 => load(5, vec![1, 2]),
        S::LoadPacked6 => load(6, vec![1, 2]),
        S::LoadPacked7 => load(7, vec![1, 2]),
        S::Load8Indexed
        | S::Load16Indexed
        | S::Load32Indexed
        | S::Load64Indexed
        | S::LoadIndexed8
        | S::LoadIndexed16
        | S::LoadIndexed32
        | S::LoadIndexed64 => memory(
            vec![0, 1],
            vec![2],
            MachineEncodedMemoryEffect::ReadIndexedPointerV1 {
                pointer_operand: 0,
                index_operand: 1,
                byte_count: semantic.indexed_load_bytes().expect("indexed load width"),
            },
        ),
        S::StoreIndexed => memory(
            vec![0, 1, 2],
            vec![],
            MachineEncodedMemoryEffect::WriteIndexedPointerV1 {
                pointer_operand: 0,
                index_operand: 1,
            },
        ),
        S::Store => memory(
            vec![0, 1],
            vec![],
            MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 0 },
        ),
        S::Store64Pair => memory(
            vec![0, 1, 2],
            vec![],
            MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 0 },
        ),
        S::StorePacked => memory(
            vec![0, 1],
            vec![2],
            MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 0 },
        ),
        S::Store64
        | S::Store8Frame
        | S::Store16Frame
        | S::Store32Frame
        | S::StoreFloat64Frame
        | S::PackedStore128Frame
        | S::PackedStore128FramePair => {
            #[allow(clippy::wildcard_enum_match_arm)]
            // Subset dispatch over 600+ variant ISA catalog enum.
            let (byte_count, reads, writes) = match semantic {
                S::Store8Frame => (1, vec![0], vec![1]),
                S::Store16Frame => (2, vec![0], vec![1]),
                S::Store32Frame => (4, vec![0], vec![1]),
                S::Store64 | S::StoreFloat64Frame => (8, vec![0], vec![1]),
                S::PackedStore128Frame => (16, vec![0], vec![1]),
                S::PackedStore128FramePair => (32, vec![0, 1], vec![2]),
                _ => unreachable!(),
            };
            let mut effects = memory(
                reads,
                writes,
                MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                    stack_pointer: view("sp")?,
                    byte_count,
                },
            );
            effects.implicit_unit_uses = units("sp")?;
            effects
        }
        S::Load8Frame
        | S::Load16Frame
        | S::Load32Frame
        | S::Load64Frame
        | S::LoadFloat64Frame
        | S::PackedLoad128Frame
        | S::PackedLoad128FramePair => {
            #[allow(clippy::wildcard_enum_match_arm)]
            // Subset dispatch over 600+ variant ISA catalog enum.
            let (byte_count, writes) = match semantic {
                S::Load8Frame => (1, vec![0]),
                S::Load16Frame => (2, vec![0]),
                S::Load32Frame => (4, vec![0]),
                S::Load64Frame => (8, vec![0]),
                S::LoadFloat64Frame => (8, vec![0, 1]),
                S::PackedLoad128Frame => (16, vec![0, 1]),
                S::PackedLoad128FramePair => (32, vec![0, 1, 2]),
                _ => unreachable!(),
            };
            let mut effects = memory(
                vec![],
                writes,
                MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                    stack_pointer: view("sp")?,
                    byte_count,
                },
            );
            effects.implicit_unit_uses = units("sp")?;
            effects
        }
        S::FrameAddress => {
            let mut effects = plain(vec![], vec![0]);
            effects.implicit_unit_uses = units("sp")?;
            effects
        }
        S::CompareI64Zero
        | S::CompareI64Immediate
        | S::CompareI64
        | S::CompareShiftedI64
        | S::TestShiftedI64
        | S::CompareShiftedI32
        | S::TestShiftedI32 => {
            let reads = if matches!(
                semantic,
                S::CompareI64
                    | S::CompareShiftedI64
                    | S::TestShiftedI64
                    | S::CompareShiftedI32
                    | S::TestShiftedI32
            ) {
                vec![0, 1]
            } else {
                vec![0]
            };
            let mut effects = plain(reads, vec![]);
            effects.implicit_unit_defs = units("nzcv")?;
            effects
        }
        S::ConditionalCompareI64 | S::ConditionalCompareI64Immediate => {
            let reads = if semantic == S::ConditionalCompareI64 {
                vec![0, 1]
            } else {
                vec![0]
            };
            let mut effects = plain(reads, vec![]);
            effects.implicit_unit_uses = units("nzcv")?;
            effects.implicit_unit_defs = units("nzcv")?;
            effects
        }
        S::MaterializeBooleanEqual
        | S::MaterializeBooleanNotEqual
        | S::MaterializeBooleanU64LessThan
        | S::MaterializeBooleanI64LessThan
        | S::MaterializeBooleanU64LessOrEqual
        | S::MaterializeBooleanI64LessOrEqual => {
            let mut effects = plain(vec![], vec![0]);
            effects.implicit_unit_uses = units("nzcv")?;
            effects
        }
        S::MaterializeI64 | S::ImageAddress => plain(vec![], vec![0]),
        S::Float32ToBits
        | S::Float64ToBits
        | S::BitsToFloat32
        | S::BitsToFloat64
        | S::CopyI64
        | S::AddressOffset
        | S::ZeroExtendU8
        | S::ZeroExtendU16
        | S::ExtendIntegerWord
        | S::SignExtendI8
        | S::SignExtendI16
        | S::SignExtendI32
        | S::ZeroExtendU32
        | S::BitwiseNotI64
        | S::TrailingZerosU64
        | S::TrailingZerosU32
        | S::LeadingZerosU64
        | S::LeadingZerosU32
        | S::SwapBytesU64
        | S::SwapBytesU32
        | S::ExactAddI64Immediate
        | S::ExactSubtractI64Immediate
        | S::WrappingSubtractI64Immediate
        | S::ShiftLeftI64Immediate
        | S::ShiftRightU64Immediate
        | S::ShiftRightI64Immediate
        | S::RotateRightI64Immediate
        | S::RotateRightI32Immediate
        | S::BitwiseAndI64Mask
        | S::ExtractBitsU64
        | S::WrappingAddI64Immediate
        | S::BitwiseAndI64Immediate
        | S::BitwiseOrI64Immediate
        | S::BitwiseXorI64Immediate => plain(vec![0], vec![1]),
        S::SaturatingAdd(_)
        | S::SaturatingSubtract(_)
        | S::SaturatingDivide(_)
        | S::SaturatingRemainder(_)
        | S::SaturatingMultiply(_) => {
            let realization = SaturatingRealization::of_semantic(semantic)
                .ok_or(Aarch64MachineEffectCatalogValidationError::TargetSemanticMismatch)?;
            let mut effects = plain(
                vec![0, 1],
                (2..realization.operand_count() as u16).collect(),
            );
            if realization.defines_nzcv() {
                effects.implicit_unit_defs = units("nzcv")?;
            }
            effects
        }
        S::ExactDivideU64
        | S::ExactRemainderU64
        | S::MultiplyHighU64
        | S::MultiplyHighI64
        | S::WrappingRemainderI64
        | S::WrappingDivideI64
        | S::ExactDivideI64
        | S::ExactRemainderI64
        | S::ByteViewAddress
        | S::AddShiftedLeftI64
        | S::ShiftedAluI32
        | S::ShiftedAluI64
        | S::BitwiseAndI64
        | S::BitwiseOrI64
        | S::BitwiseXorI64
        | S::WrappingAddI64
        | S::WrappingSubtractI64
        | S::WrappingMultiplyI64
        | S::WrappingShiftLeftI64
        | S::WrappingShiftRightI64
        | S::WrappingShiftRightU64
        | S::ExactShiftLeftI64
        | S::ExactShiftRightI64
        | S::ExactShiftRightU64
        | S::ExactAddI64
        | S::ExactSubtractI64
        | S::ExactMultiplyI64 => plain(vec![0, 1], vec![2]),
        S::MultiplyAddI64 => plain(vec![0, 1, 2], vec![3]),
        S::BranchIfNonZeroI64 | S::BranchIfZeroI64 => {
            let mut effects = plain(vec![0], vec![]);
            effects.implicit_unit_uses = units("pc")?;
            effects.implicit_unit_defs = units("pc")?;
            effects.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
            effects.control = MachineEncodedControlEffect::ConditionalRelativeBranchV1;
            effects
        }
        S::Jump
        | S::ConditionalBranchNonZero
        | S::ConditionalBranchZero
        | S::ConditionalBranchU64LessThan
        | S::ConditionalBranchI64LessThan
        | S::ConditionalBranchU64GreaterOrEqual
        | S::ConditionalBranchI64GreaterOrEqual
        | S::ConditionalBranchU64LessOrEqual
        | S::ConditionalBranchU64GreaterThan => {
            let mut effects = plain(vec![], vec![]);
            effects.implicit_unit_uses = units("pc")?;
            if semantic != S::Jump {
                effects.implicit_unit_uses.extend(units("nzcv")?);
                if !effects.implicit_unit_uses.is_sorted() {
                    effects.implicit_unit_uses.sort_unstable();
                }
                effects.implicit_unit_uses.dedup();
            }
            effects.implicit_unit_defs = units("pc")?;
            effects.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
            effects.control = if semantic == S::Jump {
                MachineEncodedControlEffect::UnconditionalRelativeBranchV1
            } else {
                MachineEncodedControlEffect::ConditionalRelativeBranchV1
            };
            effects
        }
        S::ReturnScalar | S::ReturnAggregate | S::ReturnUnit => {
            let mut effects = plain(vec![], vec![]);
            effects.implicit_unit_uses = units("x30")?;
            effects.implicit_unit_defs = units("pc")?;
            effects.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
            effects.control = MachineEncodedControlEffect::ReturnIndirectRegisterV1 {
                target: view("x30")?,
            };
            effects
        }
        // Foreign/call/trapping forms need context owned by their dedicated declaration.
        // x86-only semantics have no AArch64 realization.
        S::PackedIntegerBinary512
        | S::PackedIntegerUnary512
        | S::PackedInsertHigh256Of512Reg
        | S::PackedVexShiftLeftUniformI16x8Reg
        | S::PackedExtract256Of512Reg
        | S::PackedWidenU8x32ToI16x32Reg
        | S::PackedBroadcastGpr512
        | S::PackedAddF32x16
        | S::PackedMulF32x16
        | S::PackedFmaF32x16
        | S::PackedUsdotAddU8I8x64ToI32x16
        | S::PackedAddI16x8
        | S::PackedSubI16x8
        | S::PackedShuffleI16x8
        | S::PackedAddU8x16
        | S::PackedMinI16x8
        | S::PackedCmpGtI16x8
        | S::PackedBitAndI16x8
        | S::PackedBitAndNotI16x8
        | S::PackedAddU32x4
        | S::PackedBitXorU64x2
        | S::PackedAddF32x4
        | S::PackedSubF32x4
        | S::PackedMulF32x4
        | S::PackedAbsDiffI16x8
        | S::PackedMulI16x8
        | S::PackedTblU8x16
        | S::PackedAlignRightBytesU8x16
        | S::PackedBitOrU8x16
        | S::PackedCmpEqU8x16
        | S::PackedCmpGtI8x16
        | S::PackedBitAndU8x16
        | S::PackedBitAndU32x4
        | S::PackedBitAndNotU32x4
        | S::PackedBitXorU32x4
        | S::PackedBitOrU32x4
        | S::PackedSubU8x16
        | S::PackedMinU8x16
        | S::PackedMaxU8x16
        | S::PackedCmpEqU32x4
        | S::PackedCmpGtI32x4
        | S::PackedDivF32x4
        | S::PackedAddF64x2
        | S::PackedSubF64x2
        | S::PackedMulF64x2
        | S::PackedDivF64x2
        | S::PackedMinF32x4
        | S::PackedMaxF32x4
        | S::PackedMinF64x2
        | S::PackedMaxF64x2
        | S::PackedCmpEqF32x4
        | S::PackedCmpLtF32x4
        | S::PackedCmpLeF32x4
        | S::PackedCmpEqF64x2
        | S::PackedCmpLtF64x2
        | S::PackedCmpLeF64x2
        | S::PackedMulHighRoundScaleI16x8
        | S::PackedAddU64x2
        | S::PackedSubU64x2
        | S::PackedMaxI16x8
        | S::PackedCmpEqI16x8
        | S::PackedSaturatingAddU8x16
        | S::PackedSaturatingSubU8x16
        | S::PackedSaturatingAddI8x16
        | S::PackedSaturatingSubI8x16
        | S::PackedSaturatingAddI16x8
        | S::PackedSaturatingSubI16x8
        | S::PackedSaturatingAddU16x8
        | S::PackedSaturatingSubU16x8
        | S::PackedMinI8x16
        | S::PackedMaxI8x16
        | S::PackedMinU16x8
        | S::PackedMaxU16x8
        | S::PackedMinI32x4
        | S::PackedMaxI32x4
        | S::PackedMinU32x4
        | S::PackedMaxU32x4
        | S::PackedAvgU8x16
        | S::PackedAvgU16x8
        | S::PackedCmpEqU64x2
        | S::PackedCmpGtI64x2
        | S::PackedMulI32x4
        | S::PackedSubI32x4
        | S::PackedPackI32x4PairToI16x8Saturating
        | S::PackedNarrowPairI16x8ToU8x16Saturating
        | S::PackedConcatU8x8
        | S::PackedWidenAddU8x8ToI16x8
        | S::PackedWidenAddLowU8x16ToI16x8
        | S::PackedWidenAddHighU8x16ToI16x8 => {
            let mut effects = memory(
                vec![0, 1, 2],
                vec![],
                MachineEncodedMemoryEffect::PackedBinary16BytesV1 {
                    left_pointer_operand: 0,
                    right_pointer_operand: 1,
                    destination_pointer_operand: 2,
                },
            );
            let mut clobbers = units("q0")?;
            clobbers.extend(units("q1")?);
            if !clobbers.is_sorted() {
                clobbers.sort_unstable();
            }
            clobbers.dedup();
            effects.implicit_unit_clobbers = clobbers;
            effects
        }
        S::PackedMulHighI16x8
        | S::PackedMulHighU16x8
        | S::PackedMulAddWordsToI32x4
        | S::PackedMulAddBytesU8I8SatToI16x8 => {
            let mut effects = memory(
                vec![0, 1, 2],
                vec![],
                MachineEncodedMemoryEffect::PackedBinary16BytesV1 {
                    left_pointer_operand: 0,
                    right_pointer_operand: 1,
                    destination_pointer_operand: 2,
                },
            );
            let mut clobbers = units("q0")?;
            clobbers.extend(units("q1")?);
            clobbers.extend(units("q2")?);
            clobbers.extend(units("q3")?);
            if !clobbers.is_sorted() {
                clobbers.sort_unstable();
            }
            clobbers.dedup();
            effects.implicit_unit_clobbers = clobbers;
            effects
        }
        S::PackedUdotU8x16ToU32x4 | S::PackedClmulStepU64x2 => {
            let mut effects = memory(
                vec![0, 1, 2],
                vec![],
                MachineEncodedMemoryEffect::PackedBinary16BytesV1 {
                    left_pointer_operand: 0,
                    right_pointer_operand: 1,
                    destination_pointer_operand: 2,
                },
            );
            let mut clobbers = units("q0")?;
            clobbers.extend(units("q1")?);
            clobbers.extend(units("q2")?);
            if !clobbers.is_sorted() {
                clobbers.sort_unstable();
            }
            clobbers.dedup();
            effects.implicit_unit_clobbers = clobbers;
            effects
        }
        S::PackedFmaF32x4
        | S::PackedFmaF64x2
        | S::PackedBitSelectF32x4
        | S::PackedTableLookup2U8x16
        | S::PackedUdotAddU8x16ToU32x4
        | S::PackedSdotAddI8x16ToI32x4
        | S::PackedUsdotAddU8I8x16ToI32x4 => {
            let mut effects = memory(
                vec![0, 1, 2, 3],
                vec![],
                MachineEncodedMemoryEffect::PackedTernary16BytesV1 {
                    a_pointer_operand: 0,
                    b_pointer_operand: 1,
                    c_pointer_operand: 2,
                    destination_pointer_operand: 3,
                },
            );
            let mut clobbers = units("q0")?;
            clobbers.extend(units("q1")?);
            clobbers.extend(units("q2")?);
            if semantic == S::PackedUsdotAddU8I8x16ToI32x4 {
                clobbers.extend(units("q3")?);
                clobbers.extend(units("q4")?);
                clobbers.extend(units("q5")?);
            }
            if matches!(
                semantic,
                S::PackedUdotAddU8x16ToU32x4 | S::PackedSdotAddI8x16ToI32x4
            ) && !has_dotprod
            {
                clobbers.extend(units("q3")?);
                clobbers.extend(units("q4")?);
            }
            if !clobbers.is_sorted() {
                clobbers.sort_unstable();
            }
            clobbers.dedup();
            effects.implicit_unit_clobbers = clobbers;
            effects
        }
        S::PackedShuffleGeneralI16x8 => {
            let mut effects = memory(
                vec![0, 1, 2],
                vec![3],
                MachineEncodedMemoryEffect::PackedBinary16BytesV1 {
                    left_pointer_operand: 0,
                    right_pointer_operand: 1,
                    destination_pointer_operand: 2,
                },
            );
            let mut clobbers = units("q0")?;
            clobbers.extend(units("q1")?);
            clobbers.extend(units("q2")?);
            if !clobbers.is_sorted() {
                clobbers.sort_unstable();
            }
            clobbers.dedup();
            effects.implicit_unit_clobbers = clobbers;
            effects
        }
        S::PackedMovemaskU8x16 | S::PackedMovemaskU32x4 | S::PackedMovemaskU64x2 => {
            let mut effects = memory(
                vec![0, 1],
                vec![2],
                MachineEncodedMemoryEffect::PackedUnary16To4BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
            );
            let mut clobbers = units("q0")?;
            clobbers.extend(units("q1")?);
            if !clobbers.is_sorted() {
                clobbers.sort_unstable();
            }
            clobbers.dedup();
            effects.implicit_unit_clobbers = clobbers;
            effects
        }
        S::PackedLoad128 | S::PackedLoad64ZeroExtend | S::PackedLoad32ZeroExtend => {
            #[allow(clippy::wildcard_enum_match_arm)]
            // Subset dispatch over 600+ variant ISA catalog enum.
            let byte_count = match semantic {
                S::PackedLoad128 => 16,
                S::PackedLoad64ZeroExtend => 8,
                _ => 4,
            };
            memory(
                vec![0],
                vec![1],
                MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                    pointer_operand: 0,
                    byte_count,
                },
            )
        }
        S::PackedStore128 | S::PackedStore64 | S::PackedStore32 => {
            #[allow(clippy::wildcard_enum_match_arm)]
            // Subset dispatch over 600+ variant ISA catalog enum.
            let byte_count = match semantic {
                S::PackedStore128 => 16,
                S::PackedStore64 => 8,
                _ => 4,
            };
            memory(
                vec![0, 1],
                vec![],
                MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                    pointer_operand: 0,
                    byte_count,
                },
            )
        }
        S::PackedStore128Streaming => {
            let mut effects = memory(
                vec![0, 1],
                vec![],
                MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                    pointer_operand: 0,
                    byte_count: 16,
                },
            );
            let mut clobbers = Vec::new();
            for name in ["q30", "q31"] {
                clobbers.extend(units(name)?);
            }
            effects.implicit_unit_clobbers = clobbers;
            effects
        }
        S::PackedLoad32ZeroExtendIndexed => memory(
            vec![0, 1],
            vec![2],
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 4,
            },
        ),
        S::PackedStore32Indexed => memory(
            vec![0, 1, 2],
            vec![],
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: 4,
            },
        ),
        S::PackedLoad128Indexed | S::PackedLoad64ZeroExtendIndexed => memory(
            vec![0, 1],
            vec![2],
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: if semantic == S::PackedLoad64ZeroExtendIndexed {
                    8
                } else {
                    16
                },
            },
        ),
        S::PackedStore128Indexed | S::PackedStore64Indexed => memory(
            vec![0, 1, 2],
            vec![],
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: if semantic == S::PackedStore64Indexed {
                    8
                } else {
                    16
                },
            },
        ),
        S::PackedLoad128Pair => memory(
            vec![0],
            vec![1, 2],
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count: 32,
            },
        ),
        S::PackedStore128Pair => memory(
            vec![0, 1, 2],
            vec![],
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count: 32,
            },
        ),
        S::PackedMaterializeZero | S::MaterializeScalarFloatImmediate => plain(vec![], vec![0]),
        S::PackedCopy128Reg | S::PackedShuffleU32x4Reg => plain(vec![0], vec![1]),
        S::PackedConcatU8x8Reg | S::PackedShuffleGeneralI16x8Reg => plain(vec![0, 1], vec![2]),
        S::PackedDeinterleave3U8x16MemToRegs | S::PackedDeinterleave4U8x16MemToRegs => {
            let (writes, byte_count, names): (Vec<u16>, u16, &[&str]) =
                if semantic == S::PackedDeinterleave3U8x16MemToRegs {
                    (vec![1, 2, 3], 48, &["q28", "q29", "q30"])
                } else {
                    (vec![1, 2, 3, 4], 64, &["q28", "q29", "q30", "q31"])
                };
            let mut effects = memory(
                vec![0],
                writes,
                MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                    pointer_operand: 0,
                    byte_count,
                },
            );
            let mut clobbers = Vec::new();
            for name in names {
                clobbers.extend(units(name)?);
            }
            if !clobbers.is_sorted() {
                clobbers.sort_unstable();
            }
            clobbers.dedup();
            effects.implicit_unit_clobbers = clobbers;
            effects
        }
        S::PackedInterleave3U8x16RegsToMem
        | S::PackedInterleave4U8x16RegsToMem
        | S::PackedInterleave4U8x8RegsToMem => {
            #[allow(clippy::wildcard_enum_match_arm)]
            // Subset dispatch over 600+ variant ISA catalog enum.
            let (reads, byte_count) = match semantic {
                S::PackedInterleave3U8x16RegsToMem => (vec![0, 1, 2, 3], 48),
                S::PackedInterleave4U8x16RegsToMem => (vec![0, 1, 2, 3, 4], 64),
                _ => (vec![0, 1, 2, 3, 4], 32),
            };
            let mut effects = memory(
                reads,
                vec![],
                MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                    pointer_operand: 0,
                    byte_count,
                },
            );
            let mut clobbers = Vec::new();
            for name in ["q27", "q28", "q29", "q30", "q31"] {
                clobbers.extend(units(name)?);
            }
            if !clobbers.is_sorted() {
                clobbers.sort_unstable();
            }
            clobbers.dedup();
            effects.implicit_unit_clobbers = clobbers;
            effects
        }
        S::PackedFromGpr64ZeroExtend
        | S::PackedBroadcastGpr
        | S::PackedToGpr64
        | S::PackedHighToGpr64
        | S::PackedLaneToGpr
        | S::Float64ToVector128
        | S::Vector128ToFloat64
        | S::CopyFloat64
        | S::PackedShiftRightArithmeticI16x8Reg
        | S::PackedWidenU8x8ToI16x8Reg
        | S::PackedWidenHighU8x16ToI16x8Reg
        | S::PackedNarrowI16x8ToU8x8SaturatingReg
        | S::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg
        | S::PackedAbsI16x8Reg
        | S::PackedAbsI8x16Reg
        | S::PackedAbsI32x4Reg
        | S::PackedSqrtF32x4Reg
        | S::PackedNegF32x4Reg
        | S::PackedSqrtF64x2Reg
        | S::PackedConvertI32x4ToF32x4Reg
        | S::PackedConvertF32x4ToI32x4SaturatingReg
        | S::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg
        | S::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg
        | S::PackedAbsF32x4Reg
        | S::PackedAbsF64x2Reg
        | S::PackedNegF64x2Reg
        | S::PackedReduceFloatReg
        | S::PackedShiftRightArithmeticI32x4Reg
        | S::PackedRoundingShiftRightArithmeticI32x4Reg
        | S::PackedShiftLeftU32x4Reg
        | S::PackedShiftRightLogicalU32x4Reg
        | S::PackedShiftLeftI16x8Reg
        | S::PackedShiftRightLogicalI16x8Reg
        | S::PackedShiftLeftU64x2Reg
        | S::PackedShiftRightLogicalU64x2Reg
        | S::PackedWidenLowI16x8ToI32x4Reg
        | S::PackedWidenHighI16x8ToI32x4Reg
        | S::PackedWidenI16x4ToI32x4Reg
        | S::PackedWidenDupU8x4ToI16x8Reg
        | S::PackedNarrowI32x4ToI16x4SaturatingReg
        | S::PackedNarrowI32x4ToI16x4WrappingReg => plain(vec![0], vec![1]),
        S::PackedFromGpr64Pair
        | S::PackedAddI16x8Reg
        | S::PackedSubI16x8Reg
        | S::PackedShuffleI16x8Reg
        | S::PackedAddU8x16Reg
        | S::PackedUnpackLowBytesU8x16Reg
        | S::PackedUnpackHighBytesU8x16Reg
        | S::PackedMinI16x8Reg
        | S::PackedCmpGtI16x8Reg
        | S::PackedBitAndI16x8Reg
        | S::PackedBitAndNotI16x8Reg
        | S::PackedAddU32x4Reg
        | S::PackedUdotU8x16ToU32x4Reg
        | S::PackedBitXorU64x2Reg
        | S::PackedCmpGeU16x8Reg
        | S::PackedCmpGtU16x8Reg
        | S::PackedSubHalvingU16x8Reg
        | S::PackedShiftLanesI16x8Reg
        | S::PackedShiftLanesU16x8Reg => plain(vec![0, 1], vec![2]),
        S::PackedAddF32x4Reg | S::PackedSubF32x4Reg | S::PackedMulF32x4Reg => {
            let mut effects = plain(vec![0, 1], vec![2]);
            effects.implicit_unit_uses = units("fpcr")?;
            effects
        }
        S::ScalarFloatBinaryReg => {
            let mut effects = plain(vec![0, 1], vec![2]);
            effects.implicit_unit_uses = units("fpcr")?;
            effects.implicit_unit_clobbers = units("nzcv")?;
            effects
        }
        S::ScalarFloatUnaryReg => {
            let mut effects = plain(vec![0], vec![1]);
            effects.implicit_unit_uses = units("fpcr")?;
            effects
        }
        S::ScalarFloatCompareReg => {
            let mut effects = plain(vec![0, 1], vec![2]);
            effects.implicit_unit_uses = units("fpcr")?;
            effects.implicit_unit_clobbers = units("nzcv")?;
            effects
        }
        S::ScalarFloatCompareFlags => {
            let mut effects = plain(vec![0, 1], vec![]);
            effects.implicit_unit_uses = units("fpcr")?;
            effects.implicit_unit_defs = units("nzcv")?;
            effects
        }
        S::SelectI64 => {
            let mut effects = plain(vec![0, 1], vec![2]);
            effects.implicit_unit_uses = units("nzcv")?;
            effects
        }
        S::PackedTableLookup2U8x16Reg => {
            let mut effects = plain(vec![0, 1, 2], vec![3]);
            let mut clobbers = units("q28")?;
            clobbers.extend(units("q29")?);
            clobbers.extend(units("q30")?);
            clobbers.extend(units("q31")?);
            if !clobbers.is_sorted() {
                clobbers.sort_unstable();
            }
            clobbers.dedup();
            effects.implicit_unit_clobbers = clobbers;
            effects
        }
        S::PackedFmaF32x4Reg
        | S::PackedFmaF64x2Reg
        | S::PackedMulAddI32x4Reg
        | S::PackedMulSubI32x4Reg
        | S::PackedMulAddI16x8Reg
        | S::PackedMulSubI16x8Reg
        | S::PackedWidenMulAddU8x8ToU16x8Reg
        | S::PackedWidenMulAddHighU8x16ToU16x8Reg
        | S::PackedWidenMulAddI16x4ToI32x4Reg
        | S::PackedWidenMulAddI32x2ToI64x2Reg
        | S::PackedWidenMulAddHighI32x4ToI64x2Reg
        | S::PackedWidenMulAddU32x2ToU64x2Reg
        | S::PackedWidenMulAddHighU32x4ToU64x2Reg
        | S::PackedWidenMulAddHighI16x8ToI32x4Reg => {
            let mut effects = plain(vec![0, 1, 2], vec![3]);
            let mut clobbers = Vec::new();
            for name in ["q28", "q29", "q30", "q31"] {
                clobbers.extend(units(name)?);
            }
            if !clobbers.is_sorted() {
                clobbers.sort_unstable();
            }
            clobbers.dedup();
            effects.implicit_unit_clobbers = clobbers;
            effects
        }
        S::PackedConvertF16x4ToF32x4Reg | S::PackedConvertF32x4ToF16x4Reg => {
            let mut effects = plain(vec![0], vec![1]);
            effects.implicit_unit_clobbers = units("x9")?;
            effects
        }
        S::PackedConvertF16x8ToF32x8Reg => {
            let mut effects = plain(vec![0], vec![1, 2]);
            effects.implicit_unit_clobbers = units("x9")?;
            effects
        }
        S::PackedUsdotAddU8I8x16ToI32x4Reg => {
            let mut effects = plain(vec![0, 1, 2], vec![3]);
            let mut clobbers = Vec::new();
            for name in ["q26", "q27", "q28", "q29", "q30", "q31"] {
                clobbers.extend(units(name)?);
            }
            if !clobbers.is_sorted() {
                clobbers.sort_unstable();
            }
            clobbers.dedup();
            effects.implicit_unit_clobbers = clobbers;
            effects
        }
        S::PackedUdotAddU8x16ToU32x4Reg | S::PackedSdotAddI8x16ToI32x4Reg => {
            let mut effects = plain(vec![0, 1, 2], vec![3]);
            let mut clobbers = Vec::new();
            let names: &[&str] = if has_dotprod {
                &["q28", "q29", "q30", "q31"]
            } else {
                &["q27", "q28", "q29", "q30", "q31"]
            };
            for name in names {
                clobbers.extend(units(name)?);
            }
            if !clobbers.is_sorted() {
                clobbers.sort_unstable();
            }
            clobbers.dedup();
            effects.implicit_unit_clobbers = clobbers;
            effects
        }
        S::PackedReduceIntReg | S::CountOnesU64 | S::CountOnesU32 => {
            let mut effects = plain(vec![0], vec![1]);
            effects.implicit_unit_clobbers = units("q31")?;
            effects
        }
        S::PackedMovemaskU8x16Reg | S::PackedMovemaskU32x4Reg | S::PackedMovemaskU64x2Reg => {
            let mut effects = plain(vec![0], vec![1]);
            let mut clobbers = units("q30")?;
            clobbers.extend(units("q31")?);
            if !clobbers.is_sorted() {
                clobbers.sort_unstable();
            }
            clobbers.dedup();
            effects.implicit_unit_clobbers = clobbers;
            effects
        }
        S::PackedBitSelectF32x4Reg => plain(vec![0, 1, 2], vec![3]),
        S::PackedTblU8x16RawReg => {
            let mut effects = plain(vec![0, 1], vec![2]);
            let mut clobbers = Vec::new();
            for name in ["q29", "q30", "q31"] {
                clobbers.extend(units(name)?);
            }
            if !clobbers.is_sorted() {
                clobbers.sort_unstable();
            }
            clobbers.dedup();
            effects.implicit_unit_clobbers = clobbers;
            effects
        }
        S::PackedAbsDiffI16x8Reg
        | S::PackedDifferenceReg
        | S::PackedWidenAddU8x8ToI16x8Reg
        | S::PackedWidenAddHighU8x16ToI16x8Reg
        | S::PackedWidenMulU8x8ToU16x8Reg
        | S::PackedWidenMulHighU8x16ToU16x8Reg
        | S::PackedWidenMulI16x4ToI32x4Reg
        | S::PackedWidenMulHighI16x8ToI32x4Reg
        | S::PackedWidenMulI32x2ToI64x2Reg
        | S::PackedWidenMulHighI32x4ToI64x2Reg
        | S::PackedWidenMulU32x2ToU64x2Reg
        | S::PackedWidenMulHighU32x4ToU64x2Reg
        | S::PackedMulI16x8Reg
        | S::PackedTblU8x16Reg
        | S::PackedAlignRightBytesU8x16Reg
        | S::PackedBitOrU8x16Reg
        | S::PackedCmpEqU8x16Reg
        | S::PackedCmpGtI8x16Reg
        | S::PackedBitAndU8x16Reg
        | S::PackedBitAndU32x4Reg
        | S::PackedBitAndNotU32x4Reg
        | S::PackedBitXorU32x4Reg
        | S::PackedBitOrU32x4Reg
        | S::PackedSubU8x16Reg
        | S::PackedMinU8x16Reg
        | S::PackedMaxU8x16Reg
        | S::PackedCmpEqU32x4Reg
        | S::PackedCmpGtI32x4Reg
        | S::PackedDivF32x4Reg
        | S::PackedAddF64x2Reg
        | S::PackedSubF64x2Reg
        | S::PackedMulF64x2Reg
        | S::PackedDivF64x2Reg
        | S::PackedMinF32x4Reg
        | S::PackedMaxF32x4Reg
        | S::PackedMinF64x2Reg
        | S::PackedMaxF64x2Reg
        | S::PackedCmpEqF32x4Reg
        | S::PackedCmpLtF32x4Reg
        | S::PackedCmpLeF32x4Reg
        | S::PackedCmpEqF64x2Reg
        | S::PackedCmpLtF64x2Reg
        | S::PackedCmpLeF64x2Reg
        | S::PackedMulHighRoundScaleI16x8Reg
        | S::PackedAddU64x2Reg
        | S::PackedSubU64x2Reg
        | S::PackedMaxI16x8Reg
        | S::PackedCmpEqI16x8Reg
        | S::PackedSaturatingAddU8x16Reg
        | S::PackedSaturatingSubU8x16Reg
        | S::PackedSaturatingAddI8x16Reg
        | S::PackedSaturatingSubI8x16Reg
        | S::PackedSaturatingAddI16x8Reg
        | S::PackedSaturatingSubI16x8Reg
        | S::PackedSaturatingAddU16x8Reg
        | S::PackedSaturatingSubU16x8Reg
        | S::PackedMinI8x16Reg
        | S::PackedMaxI8x16Reg
        | S::PackedMinU16x8Reg
        | S::PackedMaxU16x8Reg
        | S::PackedMinI32x4Reg
        | S::PackedMaxI32x4Reg
        | S::PackedMinU32x4Reg
        | S::PackedMaxU32x4Reg
        | S::PackedAvgU8x16Reg
        | S::PackedAvgU16x8Reg
        | S::PackedCmpEqU64x2Reg
        | S::PackedCmpGtI64x2Reg
        | S::PackedMulI32x4Reg
        | S::PackedSubI32x4Reg => plain(vec![0, 1], vec![2]),
        S::PackedMulHighI16x8Reg
        | S::PackedMulHighU16x8Reg
        | S::PackedMulAddWordsToI32x4Reg
        | S::PackedMulAddBytesU8I8SatToI16x8Reg => {
            let mut effects = plain(vec![0, 1], vec![2]);
            let mut clobbers = Vec::new();
            for name in ["q28", "q29", "q30", "q31"] {
                clobbers.extend(units(name)?);
            }
            if !clobbers.is_sorted() {
                clobbers.sort_unstable();
            }
            clobbers.dedup();
            effects.implicit_unit_clobbers = clobbers;
            effects
        }
        S::PackedPackI32x4PairToI16x8SaturatingReg
        | S::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg
        | S::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg
        | S::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg
        | S::PackedNarrowPairI16x8ToU8x16SaturatingReg => {
            let mut effects = plain(vec![0, 1], vec![2]);
            let mut clobbers = units("q30")?;
            clobbers.extend(units("q31")?);
            if !clobbers.is_sorted() {
                clobbers.sort_unstable();
            }
            clobbers.dedup();
            effects.implicit_unit_clobbers = clobbers;
            effects
        }
        S::PackedShiftLeftBytesU8x16Reg | S::PackedShiftRightBytesU8x16Reg => {
            let mut effects = plain(vec![0], vec![1]);
            let mut clobbers = units("q30")?;
            clobbers.extend(units("q31")?);
            if !clobbers.is_sorted() {
                clobbers.sort_unstable();
            }
            clobbers.dedup();
            effects.implicit_unit_clobbers = clobbers;
            effects
        }
        S::PackedShiftLeftBytesU8x16 | S::PackedShiftRightBytesU8x16 | S::PackedShuffleU32x4 => {
            let mut effects = memory(
                vec![0, 1],
                vec![],
                MachineEncodedMemoryEffect::PackedUnary16To16BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
            );
            let mut clobbers = units("q0")?;
            clobbers.extend(units("q1")?);
            if !clobbers.is_sorted() {
                clobbers.sort_unstable();
            }
            clobbers.dedup();
            effects.implicit_unit_clobbers = clobbers;
            effects
        }
        S::PackedDeinterleave3U8x16 | S::PackedInterleave3U8x16 => {
            let mut effects = memory(
                vec![0, 1],
                vec![],
                MachineEncodedMemoryEffect::PackedUnary16To16BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
            );
            let mut clobbers = units("q0")?;
            clobbers.extend(units("q1")?);
            clobbers.extend(units("q2")?);
            effects.implicit_unit_clobbers = clobbers;
            effects
        }
        S::PackedDeinterleave4U8x16 | S::PackedInterleave4U8x16 | S::PackedInterleave4U8x8 => {
            let mut effects = memory(
                vec![0, 1],
                vec![],
                MachineEncodedMemoryEffect::PackedUnary16To16BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
            );
            let mut clobbers = units("q0")?;
            clobbers.extend(units("q1")?);
            clobbers.extend(units("q2")?);
            clobbers.extend(units("q3")?);
            effects.implicit_unit_clobbers = clobbers;
            effects
        }
        S::PackedBitSelectI16x8Reg => plain(vec![0, 1, 2], vec![3]),
        S::PackedClmulStepU64x2Reg => {
            let mut effects = plain(vec![0, 1], vec![2]);
            let mut clobbers = Vec::new();
            for name in ["q16", "q17", "q18", "q19", "q20", "q21", "q22", "q23"] {
                clobbers.extend(units(name)?);
            }
            effects.implicit_unit_clobbers = clobbers;
            effects
        }
        S::PackedClmulXorU64x2Reg => {
            let mut effects = plain(vec![0, 1, 2], vec![3]);
            let mut clobbers = Vec::new();
            for name in ["q16", "q17", "q18", "q19", "q20", "q21", "q22", "q23"] {
                clobbers.extend(units(name)?);
            }
            effects.implicit_unit_clobbers = clobbers;
            effects
        }
        S::PackedAbsI16x8
        | S::PackedAbsI8x16
        | S::PackedAbsI32x4
        | S::PackedSqrtF32x4
        | S::PackedNegF32x4
        | S::PackedSqrtF64x2
        | S::PackedConvertI32x4ToF32x4
        | S::PackedConvertF32x4ToI32x4Saturating
        | S::PackedShiftRightArithmeticI16x8
        | S::PackedShiftRightArithmeticI32x4
        | S::PackedRoundingShiftRightArithmeticI32x4
        | S::PackedShiftLeftU32x4
        | S::PackedShiftRightLogicalU32x4
        | S::PackedShiftLeftI16x8
        | S::PackedShiftRightLogicalI16x8
        | S::PackedShiftLeftU64x2
        | S::PackedShiftRightLogicalU64x2
        | S::PackedWidenLowI16x8ToI32x4
        | S::PackedWidenHighI16x8ToI32x4 => {
            let mut effects = memory(
                vec![0, 1],
                vec![],
                MachineEncodedMemoryEffect::PackedUnary16To16BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
            );
            effects.implicit_unit_clobbers = units("q0")?;
            effects
        }
        S::PackedWidenU8x8ToI16x8 | S::PackedLoadI16x4ZeroExtend | S::PackedWidenI16x4ToI32x4 => {
            let mut effects = memory(
                vec![0, 1],
                vec![],
                MachineEncodedMemoryEffect::PackedUnary8To16BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
            );
            effects.implicit_unit_clobbers = units("q0")?;
            effects
        }
        S::PackedNarrowI16x8ToU8x8Saturating | S::PackedNarrowI32x4ToI16x4Saturating => {
            let mut effects = memory(
                vec![0, 1],
                vec![],
                MachineEncodedMemoryEffect::PackedUnary16To8BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
            );
            effects.implicit_unit_clobbers = units("q0")?;
            effects
        }
        S::PackedWidenU8x4ToI16x8 | S::PackedWidenDupU8x4ToI16x8 => {
            let mut effects = memory(
                vec![0, 1],
                vec![],
                MachineEncodedMemoryEffect::PackedUnary4To16BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
            );
            effects.implicit_unit_clobbers = units("q0")?;
            effects
        }
        S::PackedNarrowI16x8ToU8x4Saturating => {
            let mut effects = memory(
                vec![0, 1],
                vec![],
                MachineEncodedMemoryEffect::PackedUnary16To4BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
            );
            effects.implicit_unit_clobbers = units("q0")?;
            effects
        }
        S::HostedExitProcessI32
        | S::SaveFloatingControl
        | S::RestoreFloatingControl
        | S::HostedWriteByteI32
        | S::CallUnit
        | S::CallScalar
        | S::InvokeNoNormal
        | S::TailCall
        | S::CallAggregate
        | S::NormalizedForeignCall
        | S::TrappingInteger(_)
        | S::PrivilegedCrash
        | S::PortRegisterRead
        | S::PortRegisterWrite
        | S::ModelSpecificRead
        | S::ModelSpecificWrite
        | S::ProcessorHalt
        | S::SwapGsBase
        | S::TimeStampCounterRead
        | S::SoftwareInterrupt
        | S::InterruptControl
        | S::ControlRegisterRead
        | S::ControlRegisterWrite
        | S::GlobalDescriptorTableLoad
        | S::GlobalDescriptorTableStore
        | S::FxStateSave
        | S::FxStateRestore
        | S::PrivilegeInterruptReturn
        | S::PrivilegeInterruptReturnFullContext
        | S::PrivilegeSystemReturn
        | S::PrivilegeSystemReturnFullContext
        | S::TaskRegisterActivate
        | S::TaskRegisterRead
        | S::InstalledInterruptCpuCheck
        | S::InstalledInterruptTaskCommit
        | S::InstalledInterruptTablePublication
        | S::CodeSegmentReload
        | S::DataSegmentReload
        | S::SegmentSelectorRead
        | S::PortWrite
        | S::VZeroUpper
        | S::PackedShiftLeftUniformI16x8Reg
        | S::PackedSseBinary128Reg
        | S::PackedSseUnary128Reg
        | S::PackedSseMaterializeZero
        | S::PackedLoad32ScaledIndexed
        | S::PackedSadU8x32Reg
        | S::PackedAbsI8x32Reg
        | S::PackedAbsI16x16Reg
        | S::PackedAbsI32x8Reg
        | S::PackedMinU16x16Reg
        | S::PackedMaxU16x16Reg
        | S::PackedMinU32x8Reg
        | S::PackedMaxU32x8Reg
        | S::PackedLoad512
        | S::PackedLoad256Frame
        | S::PackedStore256Frame
        | S::PackedLoad512Frame
        | S::PackedStore512Frame
        | S::PackedLoad256
        | S::PackedStore512
        | S::PackedStore256
        | S::PackedLoad256Indexed
        | S::PackedStore256Indexed
        | S::PackedBroadcastLoad64To256
        | S::PackedBroadcastLoad128To256
        | S::PackedExtractLow128Of256Reg
        | S::PackedExtractHigh128Of256Reg
        | S::PackedBlendHalvesI256Reg
        | S::PackedInsertHigh128Of256Reg
        | S::PackedWidenLowInLanesU8x32Reg
        | S::PackedWidenHighInLanesU8x32Reg
        | S::PackedCopy512Reg
        | S::PackedCopy256Reg
        | S::PackedMaterializeZero256
        | S::PackedMaterializeZero512
        | S::PackedBroadcastGpr256
        | S::PackedSplatF32x8Reg
        | S::PackedAddF32x8Reg
        | S::PackedSubF32x8Reg
        | S::PackedMulF32x8Reg
        | S::PackedFmaF32x8Reg
        | S::PackedSdotAddI8x32ToI32x8Reg
        | S::PackedUsdotAddU8I8x32ToI32x8Reg
        | S::PackedAvxVnniDotAddU8I8x32Reg
        | S::Bmi1TrailingZerosU64
        | S::Bmi1TrailingZerosU32
        | S::Sse42CountOnesU64
        | S::Sse42CountOnesU32
        | S::PackedMovemaskU8x32Reg
        | S::Vpternlogd128
        | S::Vpternlogd256
        | S::Vpternlogd512
        | S::Bmi1AndnI64
        | S::Bmi1BlsrI64
        | S::Bmi2BzhiU64
        | S::Bmi2WrappingShiftI64
        | S::Bmi2ExactShiftI64
        | S::PackedAesEncryptRound
        | S::PackedAesEncryptLastRound
        | S::PackedAesDecryptRound
        | S::PackedAesDecryptLastRound
        | S::PackedSha256Message1
        | S::PackedSha256Message2
        | S::PackedSha256Rounds2
        | S::PackedConvertF32x8ToF16x8Reg
        | S::PackedHsumF32x8ToF32Reg
        | S::PackedMinF32x8Reg
        | S::PackedMaxF32x8Reg
        | S::PackedConvertF32x8ToI32x8SaturatingReg
        | S::PackedConvertI32x8ToF32x8Reg
        | S::PackedAddI16x16Reg
        | S::PackedSubI16x16Reg
        | S::PackedMaddI16x16ToI32x8Reg
        | S::PackedAddI32x8Reg
        | S::PackedSubI32x8Reg
        | S::PackedMulI32x8Reg
        | S::PackedPackI32x8ToI16x16Reg
        | S::PackedNarrowI16x16ToU8x32Reg
        | S::PackedSraI16x16Reg
        | S::PackedSraI32x8Reg
        | S::PackedSllI32x8Reg
        | S::PackedMinI32x8Reg
        | S::PackedMaxI32x8Reg
        | S::PackedSrlI32x8Reg
        | S::PackedPermuteVarI32x8Reg
        | S::PackedMinI16x16Reg
        | S::PackedMaxI16x16Reg
        | S::PackedSllI16x16Reg
        | S::PackedSrlI16x16Reg
        | S::PackedCmpGtI16x16Reg
        | S::PackedCmpF32x8Reg
        | S::PackedAndNotU8x32Reg
        | S::PackedAbsDiffI16x16Reg
        | S::PackedWidenU8x16ToI16x16Reg
        | S::PackedWidenI16x8ToI32x8Reg
        | S::PackedAddU8x32Reg
        | S::PackedSubU8x32Reg
        | S::PackedSaturatingAddU8x32Reg
        | S::PackedSaturatingSubU8x32Reg
        | S::PackedSaturatingAddI16x16Reg
        | S::PackedSaturatingSubI16x16Reg
        | S::PackedXorU8x32Reg
        | S::PackedAndU8x32Reg
        | S::PackedOrU8x32Reg
        | S::PackedSaturatingAddI8x32Reg
        | S::PackedSaturatingAddU16x16Reg
        | S::PackedSaturatingSubU16x16Reg
        | S::PackedCmpEqI16x16Reg
        | S::PackedAddI64x4Reg
        | S::PackedSubI64x4Reg
        | S::PackedCmpEqI64x4Reg
        | S::PackedCmpGtI64x4Reg
        | S::PackedSaturatingSubI8x32Reg
        | S::PackedMinI8x32Reg
        | S::PackedMaxI8x32Reg
        | S::PackedCmpGtI8x32Reg
        | S::PackedMinU8x32Reg
        | S::PackedShuffleBytesU8x32Reg
        | S::PackedMaxU8x32Reg
        | S::PackedEqualU8x32Reg
        | S::PackedUnpackLowWordsI16x16Reg
        | S::PackedUnpackHighWordsI16x16Reg
        | S::PackedPackInLanesI32x8ToI16x16Reg
        | S::PackedUnpackLowDoublewordsI16x16Reg
        | S::PackedUnpackHighDoublewordsI16x16Reg
        | S::PackedUnpackLowQuadwordsI16x16Reg
        | S::PackedUnpackHighQuadwordsI16x16Reg
        | S::PackedNarrowPairInLanesI16x16ToU8x32Reg
        | S::PackedMulI16x16Reg
        | S::PackedMulHighI16x16Reg
        | S::PackedMulHighRoundScaleI16x16Reg
        | S::PackedMulHighRoundScaleI16x8RawReg
        | S::PackedMulHighRoundScaleI16x16RawReg
        | S::PackedMulAddBytesU8I8SatToI16x16Reg
        | S::PackedAlignRightBytesU8x32Reg
        | S::PackedPermute2x128I16x16Reg
        | S::PackedWidenU8x8ToI32x8Reg
        | S::PackedUnpackLowBytesU8x32Reg
        | S::PackedUnpackHighBytesU8x32Reg
        | S::PackedSanitizeTblIndicesU8x16Reg
        | S::CompareMemI64
        | S::CompareMemByteImmediate
        | S::CompareMemI64Immediate
        | S::AddMemI64
        | S::ExactMultiplyI64Immediate
        | S::WrappingMultiplyI64Immediate
        | S::VectorZeroBytes => {
            return Err(Aarch64MachineEffectCatalogValidationError::TargetSemanticMismatch);
        }
    })
}

fn size(semantic: MachineSemanticKind, has_dotprod: bool) -> MachineSizeKnowledge {
    if let Some(width) = packed_load_width(semantic) {
        return MachineSizeKnowledge::ExactBytes((2 * width - 1) * 4);
    }
    if let Some(realization) = SaturatingRealization::of_semantic(semantic) {
        return MachineSizeKnowledge::ExactBytes(realization.byte_size());
    }
    #[allow(clippy::wildcard_enum_match_arm)] // Subset dispatch over 600+ variant ISA catalog enum.
    match semantic {
        MachineSemanticKind::PackedTblU8x16RawReg => MachineSizeKnowledge::ExactBytes(12),
        MachineSemanticKind::PrivilegedCrash => {
            unreachable!("AArch64 has no privileged termination key")
        }
        MachineSemanticKind::Crash => MachineSizeKnowledge::ExactBytes(4),
        MachineSemanticKind::Store64
        | MachineSemanticKind::Load8Frame
        | MachineSemanticKind::Load16Frame
        | MachineSemanticKind::Load32Frame
        | MachineSemanticKind::Load64Frame
        | MachineSemanticKind::Store8Frame
        | MachineSemanticKind::Store16Frame
        | MachineSemanticKind::Store32Frame
        | MachineSemanticKind::LoadFloat64Frame
        | MachineSemanticKind::StoreFloat64Frame
        | MachineSemanticKind::PackedLoad128Frame
        | MachineSemanticKind::PackedStore128Frame
        | MachineSemanticKind::PackedLoad128FramePair
        | MachineSemanticKind::PackedStore128FramePair => MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 4,
            maximum_bytes: Some(
                crate::form_effects::MAX_STORE64_BYTES + crate::form_effects::MAX_ADDRESS_BYTES + 8,
            ),
        },
        MachineSemanticKind::CopyI64 => MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 0,
            maximum_bytes: Some(4),
        },
        MachineSemanticKind::PackedCopy128Reg
        | MachineSemanticKind::CopyFloat64
        | MachineSemanticKind::Float64ToVector128
        | MachineSemanticKind::Vector128ToFloat64 => MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 0,
            maximum_bytes: Some(4),
        },
        MachineSemanticKind::PackedConcatU8x8Reg => MachineSizeKnowledge::ExactBytes(8),
        MachineSemanticKind::ScalarFloatBinaryReg => MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 4,
            maximum_bytes: Some(8),
        },
        MachineSemanticKind::ScalarFloatUnaryReg
        | MachineSemanticKind::ScalarFloatCompareFlags
        | MachineSemanticKind::SelectI64 => MachineSizeKnowledge::ExactBytes(4),
        MachineSemanticKind::ScalarFloatCompareReg => MachineSizeKnowledge::ExactBytes(8),
        MachineSemanticKind::PackedShuffleGeneralI16x8Reg => MachineSizeKnowledge::ExactBytes(32),
        MachineSemanticKind::PackedDeinterleave3U8x16MemToRegs => {
            MachineSizeKnowledge::EncoderResolved {
                minimum_bytes: 4,
                maximum_bytes: Some(16),
            }
        }
        MachineSemanticKind::PackedDeinterleave4U8x16MemToRegs
        | MachineSemanticKind::PackedInterleave3U8x16RegsToMem => {
            MachineSizeKnowledge::EncoderResolved {
                minimum_bytes: 4,
                maximum_bytes: Some(20),
            }
        }
        MachineSemanticKind::PackedInterleave4U8x16RegsToMem
        | MachineSemanticKind::PackedInterleave4U8x8RegsToMem => {
            MachineSizeKnowledge::EncoderResolved {
                minimum_bytes: 4,
                maximum_bytes: Some(24),
            }
        }
        MachineSemanticKind::CopyBytes => MachineSizeKnowledge::ExactBytes(68),
        MachineSemanticKind::VectorCopyBytes => MachineSizeKnowledge::ExactBytes(176),
        MachineSemanticKind::StreamingCopy => MachineSizeKnowledge::ExactBytes(104),
        MachineSemanticKind::ZeroBytes => MachineSizeKnowledge::ExactBytes(124),
        MachineSemanticKind::PackedLoad128Pair | MachineSemanticKind::PackedStore128Pair => {
            MachineSizeKnowledge::ExactBytes(4)
        }
        MachineSemanticKind::PackedStore128Streaming => MachineSizeKnowledge::ExactBytes(8),
        MachineSemanticKind::PackedConvertF16x4ToF32x4Reg
        | MachineSemanticKind::PackedConvertF32x4ToF16x4Reg => MachineSizeKnowledge::ExactBytes(16),
        MachineSemanticKind::PackedConvertF16x8ToF32x8Reg => MachineSizeKnowledge::ExactBytes(36),
        MachineSemanticKind::PackedUsdotAddU8I8x16ToI32x4 => MachineSizeKnowledge::ExactBytes(56),
        MachineSemanticKind::PackedUsdotAddU8I8x16ToI32x4Reg => {
            MachineSizeKnowledge::ExactBytes(40)
        }
        MachineSemanticKind::PackedUdotAddU8x16ToU32x4
        | MachineSemanticKind::PackedSdotAddI8x16ToI32x4 => {
            if has_dotprod {
                MachineSizeKnowledge::ExactBytes(20)
            } else {
                MachineSizeKnowledge::ExactBytes(40)
            }
        }
        MachineSemanticKind::PackedUdotAddU8x16ToU32x4Reg
        | MachineSemanticKind::PackedSdotAddI8x16ToI32x4Reg => {
            if has_dotprod {
                MachineSizeKnowledge::EncoderResolved {
                    minimum_bytes: 4,
                    maximum_bytes: Some(12),
                }
            } else {
                MachineSizeKnowledge::ExactBytes(24)
            }
        }
        MachineSemanticKind::PackedAddI16x8
        | MachineSemanticKind::PackedSubI16x8
        | MachineSemanticKind::PackedAddU8x16
        | MachineSemanticKind::PackedMinI16x8
        | MachineSemanticKind::PackedCmpGtI16x8
        | MachineSemanticKind::PackedBitAndI16x8
        | MachineSemanticKind::PackedBitAndNotI16x8
        | MachineSemanticKind::PackedAddU32x4
        | MachineSemanticKind::PackedBitXorU64x2
        | MachineSemanticKind::PackedAddF32x4
        | MachineSemanticKind::PackedSubF32x4
        | MachineSemanticKind::PackedMulF32x4
        | MachineSemanticKind::PackedAbsDiffI16x8
        | MachineSemanticKind::PackedMulI16x8
        | MachineSemanticKind::PackedTblU8x16
        | MachineSemanticKind::PackedAlignRightBytesU8x16
        | MachineSemanticKind::PackedBitOrU8x16
        | MachineSemanticKind::PackedCmpEqU8x16
        | MachineSemanticKind::PackedCmpGtI8x16
        | MachineSemanticKind::PackedBitAndU8x16
        | MachineSemanticKind::PackedBitAndU32x4
        | MachineSemanticKind::PackedBitAndNotU32x4
        | MachineSemanticKind::PackedBitXorU32x4
        | MachineSemanticKind::PackedBitOrU32x4
        | MachineSemanticKind::PackedSubU8x16
        | MachineSemanticKind::PackedMinU8x16
        | MachineSemanticKind::PackedMaxU8x16
        | MachineSemanticKind::PackedCmpEqU32x4
        | MachineSemanticKind::PackedCmpGtI32x4
        | MachineSemanticKind::PackedDivF32x4
        | MachineSemanticKind::PackedAddF64x2
        | MachineSemanticKind::PackedSubF64x2
        | MachineSemanticKind::PackedMulF64x2
        | MachineSemanticKind::PackedDivF64x2
        | MachineSemanticKind::PackedMinF32x4
        | MachineSemanticKind::PackedMaxF32x4
        | MachineSemanticKind::PackedMinF64x2
        | MachineSemanticKind::PackedMaxF64x2
        | MachineSemanticKind::PackedCmpEqF32x4
        | MachineSemanticKind::PackedCmpLtF32x4
        | MachineSemanticKind::PackedCmpLeF32x4
        | MachineSemanticKind::PackedCmpEqF64x2
        | MachineSemanticKind::PackedCmpLtF64x2
        | MachineSemanticKind::PackedCmpLeF64x2
        | MachineSemanticKind::PackedMulHighRoundScaleI16x8
        | MachineSemanticKind::PackedAddU64x2
        | MachineSemanticKind::PackedSubU64x2
        | MachineSemanticKind::PackedMaxI16x8
        | MachineSemanticKind::PackedCmpEqI16x8
        | MachineSemanticKind::PackedSaturatingAddU8x16
        | MachineSemanticKind::PackedSaturatingSubU8x16
        | MachineSemanticKind::PackedSaturatingAddI8x16
        | MachineSemanticKind::PackedSaturatingSubI8x16
        | MachineSemanticKind::PackedSaturatingAddI16x8
        | MachineSemanticKind::PackedSaturatingSubI16x8
        | MachineSemanticKind::PackedSaturatingAddU16x8
        | MachineSemanticKind::PackedSaturatingSubU16x8
        | MachineSemanticKind::PackedMinI8x16
        | MachineSemanticKind::PackedMaxI8x16
        | MachineSemanticKind::PackedMinU16x8
        | MachineSemanticKind::PackedMaxU16x8
        | MachineSemanticKind::PackedMinI32x4
        | MachineSemanticKind::PackedMaxI32x4
        | MachineSemanticKind::PackedMinU32x4
        | MachineSemanticKind::PackedMaxU32x4
        | MachineSemanticKind::PackedAvgU8x16
        | MachineSemanticKind::PackedAvgU16x8
        | MachineSemanticKind::PackedCmpEqU64x2
        | MachineSemanticKind::PackedCmpGtI64x2
        | MachineSemanticKind::PackedMulI32x4
        | MachineSemanticKind::PackedSubI32x4
        | MachineSemanticKind::PackedConcatU8x8
        | MachineSemanticKind::PackedWidenAddU8x8ToI16x8
        | MachineSemanticKind::PackedWidenAddLowU8x16ToI16x8
        | MachineSemanticKind::PackedWidenAddHighU8x16ToI16x8
        | MachineSemanticKind::PackedWidenDupU8x4ToI16x8
        | MachineSemanticKind::PackedShiftLeftBytesU8x16
        | MachineSemanticKind::PackedShiftRightBytesU8x16 => MachineSizeKnowledge::ExactBytes(16),
        MachineSemanticKind::PackedUdotU8x16ToU32x4
        | MachineSemanticKind::PackedFmaF32x4
        | MachineSemanticKind::PackedFmaF64x2
        | MachineSemanticKind::PackedBitSelectF32x4
        | MachineSemanticKind::PackedTableLookup2U8x16
        | MachineSemanticKind::PackedPackI32x4PairToI16x8Saturating
        | MachineSemanticKind::PackedNarrowPairI16x8ToU8x16Saturating => {
            MachineSizeKnowledge::ExactBytes(20)
        }
        MachineSemanticKind::PackedClmulStepU64x2
        | MachineSemanticKind::PackedMulHighI16x8
        | MachineSemanticKind::PackedMulHighU16x8
        | MachineSemanticKind::PackedMulAddWordsToI32x4 => MachineSizeKnowledge::ExactBytes(24),
        MachineSemanticKind::PackedMulAddBytesU8I8SatToI16x8 => {
            MachineSizeKnowledge::ExactBytes(48)
        }
        MachineSemanticKind::PackedUdotU8x16ToU32x4Reg
        | MachineSemanticKind::PackedWidenDupU8x4ToI16x8Reg
        | MachineSemanticKind::PackedShiftLeftBytesU8x16Reg
        | MachineSemanticKind::PackedShiftRightBytesU8x16Reg
        | MachineSemanticKind::TrailingZerosU64
        | MachineSemanticKind::TrailingZerosU32 => MachineSizeKnowledge::ExactBytes(8),
        MachineSemanticKind::CountOnesU64 | MachineSemanticKind::CountOnesU32 => {
            MachineSizeKnowledge::ExactBytes(16)
        }
        MachineSemanticKind::PackedFmaF32x4Reg
        | MachineSemanticKind::PackedFmaF64x2Reg
        | MachineSemanticKind::PackedMulAddI32x4Reg
        | MachineSemanticKind::PackedMulSubI32x4Reg
        | MachineSemanticKind::PackedMulAddI16x8Reg
        | MachineSemanticKind::PackedMulSubI16x8Reg
        | MachineSemanticKind::PackedWidenMulAddU8x8ToU16x8Reg
        | MachineSemanticKind::PackedWidenMulAddHighU8x16ToU16x8Reg
        | MachineSemanticKind::PackedWidenMulAddI16x4ToI32x4Reg
        | MachineSemanticKind::PackedWidenMulAddI32x2ToI64x2Reg
        | MachineSemanticKind::PackedWidenMulAddHighI32x4ToI64x2Reg
        | MachineSemanticKind::PackedWidenMulAddU32x2ToU64x2Reg
        | MachineSemanticKind::PackedWidenMulAddHighU32x4ToU64x2Reg
        | MachineSemanticKind::PackedWidenMulAddHighI16x8ToI32x4Reg => {
            MachineSizeKnowledge::EncoderResolved {
                minimum_bytes: 4,
                maximum_bytes: Some(12),
            }
        }
        MachineSemanticKind::PackedBitSelectF32x4Reg => MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 4,
            maximum_bytes: Some(8),
        },
        MachineSemanticKind::PackedClmulStepU64x2Reg
        | MachineSemanticKind::PackedClmulXorU64x2Reg
        | MachineSemanticKind::PackedMulHighI16x8Reg
        | MachineSemanticKind::PackedMulHighU16x8Reg
        | MachineSemanticKind::PackedMulAddWordsToI32x4Reg => MachineSizeKnowledge::ExactBytes(12),
        MachineSemanticKind::PackedMulAddBytesU8I8SatToI16x8Reg => {
            MachineSizeKnowledge::ExactBytes(36)
        }
        MachineSemanticKind::PackedTableLookup2U8x16Reg => MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 4,
            maximum_bytes: Some(20),
        },
        MachineSemanticKind::PackedShuffleI16x8 => MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 16,
            maximum_bytes: Some(20),
        },
        MachineSemanticKind::PackedShuffleU32x4 => MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 12,
            maximum_bytes: Some(24),
        },
        MachineSemanticKind::PackedShuffleU32x4Reg => MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 4,
            maximum_bytes: Some(16),
        },
        MachineSemanticKind::PackedShuffleGeneralI16x8 => MachineSizeKnowledge::ExactBytes(44),
        MachineSemanticKind::PackedMovemaskU8x16 => MachineSizeKnowledge::ExactBytes(52),
        MachineSemanticKind::PackedMovemaskU8x16Reg => MachineSizeKnowledge::ExactBytes(44),
        MachineSemanticKind::PackedMovemaskU32x4 => MachineSizeKnowledge::ExactBytes(44),
        MachineSemanticKind::PackedMovemaskU32x4Reg => MachineSizeKnowledge::ExactBytes(40),
        MachineSemanticKind::PackedMovemaskU64x2 => MachineSizeKnowledge::ExactBytes(36),
        MachineSemanticKind::PackedMovemaskU64x2Reg => MachineSizeKnowledge::ExactBytes(32),
        MachineSemanticKind::PackedFromGpr64Pair | MachineSemanticKind::PackedReduceIntReg => {
            MachineSizeKnowledge::ExactBytes(8)
        }
        MachineSemanticKind::PackedShuffleI16x8Reg
        | MachineSemanticKind::PackedDifferenceReg
        | MachineSemanticKind::PackedBitSelectI16x8Reg
        | MachineSemanticKind::PackedReduceFloatReg => MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 4,
            maximum_bytes: Some(8),
        },
        MachineSemanticKind::PackedPackI32x4PairToI16x8SaturatingReg
        | MachineSemanticKind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg
        | MachineSemanticKind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg
        | MachineSemanticKind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg
        | MachineSemanticKind::PackedNarrowPairI16x8ToU8x16SaturatingReg => {
            MachineSizeKnowledge::EncoderResolved {
                minimum_bytes: 8,
                maximum_bytes: Some(12),
            }
        }
        MachineSemanticKind::PackedAbsI16x8
        | MachineSemanticKind::PackedAbsI8x16
        | MachineSemanticKind::PackedAbsI32x4
        | MachineSemanticKind::PackedSqrtF32x4
        | MachineSemanticKind::PackedNegF32x4
        | MachineSemanticKind::PackedSqrtF64x2
        | MachineSemanticKind::PackedConvertI32x4ToF32x4
        | MachineSemanticKind::PackedConvertF32x4ToI32x4Saturating
        | MachineSemanticKind::PackedShiftRightArithmeticI16x8
        | MachineSemanticKind::PackedShiftRightArithmeticI32x4
        | MachineSemanticKind::PackedRoundingShiftRightArithmeticI32x4
        | MachineSemanticKind::PackedShiftLeftU32x4
        | MachineSemanticKind::PackedShiftRightLogicalU32x4
        | MachineSemanticKind::PackedShiftLeftI16x8
        | MachineSemanticKind::PackedShiftRightLogicalI16x8
        | MachineSemanticKind::PackedShiftLeftU64x2
        | MachineSemanticKind::PackedShiftRightLogicalU64x2
        | MachineSemanticKind::PackedWidenLowI16x8ToI32x4
        | MachineSemanticKind::PackedWidenHighI16x8ToI32x4
        | MachineSemanticKind::PackedWidenU8x8ToI16x8
        | MachineSemanticKind::PackedWidenI16x4ToI32x4
        | MachineSemanticKind::PackedNarrowI16x8ToU8x8Saturating
        | MachineSemanticKind::PackedNarrowI32x4ToI16x4Saturating
        | MachineSemanticKind::PackedWidenU8x4ToI16x8
        | MachineSemanticKind::PackedNarrowI16x8ToU8x4Saturating => {
            MachineSizeKnowledge::ExactBytes(12)
        }
        MachineSemanticKind::PackedLoadI16x4ZeroExtend
        | MachineSemanticKind::PackedDeinterleave3U8x16
        | MachineSemanticKind::PackedInterleave3U8x16
        | MachineSemanticKind::PackedDeinterleave4U8x16
        | MachineSemanticKind::PackedInterleave4U8x16
        | MachineSemanticKind::PackedInterleave4U8x8 => MachineSizeKnowledge::ExactBytes(8),
        MachineSemanticKind::LoadEncodedScalar | MachineSemanticKind::StoreEncodedScalar => {
            MachineSizeKnowledge::EncoderResolved {
                minimum_bytes: 16,
                maximum_bytes: None,
            }
        }
        MachineSemanticKind::ScanByteSequence => MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 20,
            maximum_bytes: None,
        },
        MachineSemanticKind::CompareByteSequences => MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 32,
            maximum_bytes: None,
        },
        MachineSemanticKind::StorePacked => MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 24,
            maximum_bytes: Some(56),
        },
        MachineSemanticKind::MaterializeI64 => MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 4,
            maximum_bytes: Some(16),
        },
        MachineSemanticKind::ImageAddress => MachineSizeKnowledge::ExactBytes(8),
        MachineSemanticKind::HostedExitProcessI32
        | MachineSemanticKind::SaveFloatingControl
        | MachineSemanticKind::RestoreFloatingControl
        | MachineSemanticKind::HostedWriteByteI32
        | MachineSemanticKind::CallUnit => {
            panic!("memory and Unit call forms are not admitted on this target")
        }
        MachineSemanticKind::CallScalar
        | MachineSemanticKind::InvokeNoNormal
        | MachineSemanticKind::TailCall
        | MachineSemanticKind::CallAggregate
        | MachineSemanticKind::NormalizedForeignCall => {
            panic!("scalar calls use their dedicated declaration")
        }
        MachineSemanticKind::ExactDivideU64
        | MachineSemanticKind::MultiplyHighU64
        | MachineSemanticKind::MultiplyHighI64
        | MachineSemanticKind::WrappingDivideI64
        | MachineSemanticKind::ExactDivideI64 => MachineSizeKnowledge::ExactBytes(4),
        MachineSemanticKind::ExactRemainderU64
        | MachineSemanticKind::WrappingRemainderI64
        | MachineSemanticKind::ExactRemainderI64 => MachineSizeKnowledge::ExactBytes(8),
        MachineSemanticKind::FrameAddress => MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 4,
            maximum_bytes: Some(crate::form_effects::MAX_ADDRESS_BYTES * 2 + 4),
        },
        MachineSemanticKind::AddressOffset => MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 4,
            maximum_bytes: Some(crate::form_effects::MAX_ADDRESS_BYTES),
        },
        MachineSemanticKind::ConditionalBranchNonZero
        | MachineSemanticKind::ConditionalBranchZero
        | MachineSemanticKind::BranchIfNonZeroI64
        | MachineSemanticKind::BranchIfZeroI64
        | MachineSemanticKind::ConditionalBranchU64LessThan
        | MachineSemanticKind::ConditionalBranchI64LessThan
        | MachineSemanticKind::ConditionalBranchU64GreaterOrEqual
        | MachineSemanticKind::ConditionalBranchI64GreaterOrEqual
        | MachineSemanticKind::ConditionalBranchU64LessOrEqual
        | MachineSemanticKind::ConditionalBranchU64GreaterThan => {
            MachineSizeKnowledge::EncoderResolved {
                minimum_bytes: 4,
                maximum_bytes: Some(8),
            }
        }
        _ => MachineSizeKnowledge::ExactBytes(4),
    }
}

const fn packed_load_width(semantic: MachineSemanticKind) -> Option<u16> {
    #[allow(clippy::wildcard_enum_match_arm)] // Subset dispatch over 600+ variant ISA catalog enum.
    match semantic {
        MachineSemanticKind::LoadPacked3 => Some(3),
        MachineSemanticKind::LoadPacked5 => Some(5),
        MachineSemanticKind::LoadPacked6 => Some(6),
        MachineSemanticKind::LoadPacked7 => Some(7),
        _ => None,
    }
}

#[cfg(test)]
mod tests;
