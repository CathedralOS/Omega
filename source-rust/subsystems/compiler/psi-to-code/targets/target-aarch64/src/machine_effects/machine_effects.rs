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
                #[allow(clippy::wildcard_enum_match_arm)]
                // Subset dispatch for dedicated form_effects modules; remaining forms route to `declaration`.
                match semantic {
                    MachineSemanticKind::PrefetchRead => {
                        Ok(MachineEffectDeclaration::prefetch_read(
                            constraint,
                            MachineSizeKnowledge::ExactBytes(4),
                        ))
                    }
                    MachineSemanticKind::CpuFeatureProbe => {
                        Ok(crate::form_effects::register_access::cpu_probe(constraint))
                    }
                    MachineSemanticKind::CpuPause => {
                        Ok(MachineEffectDeclaration::cpu_pause(constraint, 4))
                    }
                    MachineSemanticKind::MemoryFence => {
                        Ok(crate::form_effects::memory_fence::declaration(constraint))
                    }
                    MachineSemanticKind::SystemRegisterRead
                    | MachineSemanticKind::SystemRegisterWrite => {
                        Ok(crate::form_effects::register_access::declaration(
                            semantic == MachineSemanticKind::SystemRegisterRead,
                            constraint,
                        ))
                    }
                    MachineSemanticKind::AtomicFence => {
                        Ok(crate::form_effects::atomic_fence::declaration(constraint))
                    }
                    MachineSemanticKind::AtomicAccess(form) => {
                        Ok(crate::form_effects::atomic::declaration(form, constraint))
                    }
                    MachineSemanticKind::NearestIeeeFloatArithmetic(form) => Ok(
                        crate::form_effects::ieee_float_arithmetic::declaration(form, constraint),
                    ),
                    MachineSemanticKind::FloatResultPolicy(form) => Ok(
                        crate::form_effects::float_result_policy::declaration(form, constraint),
                    ),
                    MachineSemanticKind::Crash => Ok(crate::form_effects::crash::declaration(
                        constraints.catalog().constraint(constraint).ok_or(
                            Aarch64MachineEffectCatalogValidationError::TargetSemanticMismatch,
                        )?,
                    )),
                    MachineSemanticKind::TrappingInteger(form) => Ok(
                        crate::form_effects::trapping_forms::declaration(form, constraint),
                    ),
                    MachineSemanticKind::HostedExitProcessI32 => {
                        crate::form_effects::hosted_exit_process::declaration(target, constraint)
                            .map_err(|_| {
                                Aarch64MachineEffectCatalogValidationError::TargetSemanticMismatch
                            })
                    }
                    MachineSemanticKind::SaveFloatingControl
                    | MachineSemanticKind::RestoreFloatingControl => Ok(
                        crate::form_effects::floating_control::declaration(semantic, constraint),
                    ),
                    MachineSemanticKind::HostedWriteByteI32 => Ok(
                        crate::form_effects::hosted_write_byte::declaration(target, constraint),
                    ),
                    MachineSemanticKind::ReturnAggregate | MachineSemanticKind::ReturnScalar => {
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
                        Ok(returned)
                    }
                    MachineSemanticKind::CallScalar
                    | MachineSemanticKind::InvokeNoNormal
                    | MachineSemanticKind::TailCall
                    | MachineSemanticKind::CallUnit
                    | MachineSemanticKind::CallAggregate
                    | MachineSemanticKind::NormalizedForeignCall => {
                        Ok(scalar_call_declaration(semantic, constraint, constraints))
                    }
                    _ => declaration(semantic, target, &selected_keys),
                }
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

fn encoded_memory_summary(
    memory: MachineEncodedMemoryEffect,
) -> Result<MachineMemoryEffect, Aarch64MachineEffectCatalogValidationError> {
    memory
        .summary_effect()
        .ok_or(Aarch64MachineEffectCatalogValidationError::TargetSemanticMismatch)
}

fn declaration(
    semantic: MachineSemanticKind,
    target: NativeTarget,
    keys: &SelectedConstraintKeys,
) -> Result<MachineEffectDeclaration, Aarch64MachineEffectCatalogValidationError> {
    // Apple Silicon guarantees FEAT_DotProd (variant 0); other AArch64 targets
    // use variant 1 (widening multiply-add fallback with extra vector clobbers).
    let has_dotprod = target == NativeTarget::macos_arm64();
    let (encoded, knowledge) = encoded_and_size(semantic, has_dotprod)?;
    let memory = encoded_memory_summary(encoded.memory)?;
    let trap = if memory != MachineMemoryEffect::NoneV1 {
        MachineTrapBehavior::MayArchitecturalFaultV1
    } else {
        MachineTrapBehavior::NeverV1
    };
    let barrier = if matches!(semantic, MachineSemanticKind::AccessorScalarAccess(_)) {
        MachineBarrier::ExternalEffect
    } else {
        match encoded.control {
            MachineEncodedControlEffect::FallThroughV1 => MachineBarrier::None,
            MachineEncodedControlEffect::ConditionalRelativeBranchV1
            | MachineEncodedControlEffect::UnconditionalRelativeBranchV1
            | MachineEncodedControlEffect::ReturnIndirectRegisterV1 { .. } => {
                MachineBarrier::ControlFlow
            }
            MachineEncodedControlEffect::CrashV1
            | MachineEncodedControlEffect::FallThroughOrTrapV1
            | MachineEncodedControlEffect::FallThroughOrStopV1
            | MachineEncodedControlEffect::PrivilegedStopV1
            | MachineEncodedControlEffect::HostedExitOrTrapV1
            | MachineEncodedControlEffect::HostedWriteReturnOrTrapV1
            | MachineEncodedControlEffect::AtomicRetryUntilCommitV1
            | MachineEncodedControlEffect::ReturnFromActivationStackV1
            | MachineEncodedControlEffect::DirectRelativeCallV1
            | MachineEncodedControlEffect::DirectRelativeTailCallV1
            | MachineEncodedControlEffect::IndirectExternalCallV1
            | MachineEncodedControlEffect::IndirectTableCallOrTrapV1
            | MachineEncodedControlEffect::SupervisorCallV1 => {
                return Err(Aarch64MachineEffectCatalogValidationError::TargetSemanticMismatch);
            }
        }
    };
    let variant = u32::from(
        matches!(
            semantic,
            MachineSemanticKind::PackedUdotAddU8x16ToU32x4
                | MachineSemanticKind::PackedSdotAddI8x16ToI32x4
                | MachineSemanticKind::PackedUdotAddU8x16ToU32x4Reg
                | MachineSemanticKind::PackedSdotAddI8x16ToI32x4Reg
        ) && !has_dotprod,
    );
    Ok(MachineEffectDeclaration {
        semantic,
        constraint: keys
            .for_semantic(semantic)
            .ok_or(Aarch64MachineEffectCatalogValidationError::TargetSemanticMismatch)?,
        memory,
        trap,
        barrier,
        call: MachineCallEffect::NoneV1,
        cleanup: MachineCleanupEffect::NoneV1,
        alternatives: form_alternative!(semantic.into(), variant, knowledge, encoded),
    })
}

const CACHED_UNIT_NAMES: [&str; 14] = [
    "fpcr", "nzcv", "pc", "sp", "x30", "q0", "q1", "q2", "q3", "q4", "q28", "q29", "q30", "q31",
];

// Pre-resolved views and unit slices for registers referenced across `encoded_effects`.
struct MachineEffectUnits {
    sp_view: register_model::RegisterViewId,
    x30_view: register_model::RegisterViewId,
    units: std::sync::Arc<[register_model::RegisterUnitId]>,
    ranges: [crate::form_effects::UnitRange; CACHED_UNIT_NAMES.len()],
}

fn cached_effect_units() -> &'static MachineEffectUnits {
    static UNITS: std::sync::OnceLock<MachineEffectUnits> = std::sync::OnceLock::new();
    UNITS.get_or_init(|| {
        let physical = crate::aarch64_physical_register_model_ref();
        let mut pool = Vec::new();
        let ranges = std::array::from_fn(|index| {
            let name = CACHED_UNIT_NAMES[index];
            let source = &physical
                .view_named(name)
                .unwrap_or_else(|| panic!("canonical AArch64 model declares {name}"))
                .units;
            let start = u16::try_from(pool.len()).expect("AArch64 unit pool start fits in u16");
            let len = u16::try_from(source.len()).expect("AArch64 unit pool len fits in u16");
            pool.extend_from_slice(source);
            crate::form_effects::UnitRange::from_parts(start, len)
        });
        let view_id = |name: &str| {
            physical
                .view_named(name)
                .unwrap_or_else(|| panic!("canonical AArch64 model declares {name}"))
                .id
        };
        MachineEffectUnits {
            sp_view: view_id("sp"),
            x30_view: view_id("x30"),
            units: std::sync::Arc::from(pool),
            ranges,
        }
    })
}

/// Classifies operands, implicit effects, and byte sizes together in one table.
fn encoded_and_size(
    semantic: MachineSemanticKind,
    has_dotprod: bool,
) -> Result<(MachineEncodedEffects, MachineSizeKnowledge), Aarch64MachineEffectCatalogValidationError>
{
    use MachineSemanticKind as S;
    use MachineSizeKnowledge as Size;
    let resolved = cached_effect_units();
    let units = |name: &str| -> Result<
        Vec<register_model::RegisterUnitId>,
        Aarch64MachineEffectCatalogValidationError,
    > {
        if let Some(index) = CACHED_UNIT_NAMES.iter().position(|&cached| cached == name) {
            return Ok(resolved.ranges[index].slice(&resolved.units).to_vec());
        }
        crate::aarch64_physical_register_model_ref()
            .view_named(name)
            .map(|view| view.units.clone())
            .ok_or(Aarch64MachineEffectCatalogValidationError::TargetSemanticMismatch)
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
    let unit_list = |names: &[&str]| -> Result<
        Vec<register_model::RegisterUnitId>,
        Aarch64MachineEffectCatalogValidationError,
    > {
        let mut resolved_units = Vec::new();
        for name in names {
            resolved_units.extend(units(name)?);
        }
        if !resolved_units.is_sorted() {
            resolved_units.sort_unstable();
        }
        resolved_units.dedup();
        Ok(resolved_units)
    };
    let plain_clobber = |reads, writes, clobbers: &[&str]| {
        let mut effects = plain(reads, writes);
        effects.implicit_unit_clobbers = unit_list(clobbers)?;
        Ok::<_, Aarch64MachineEffectCatalogValidationError>(effects)
    };
    let mem_clobber = |reads, writes, effect, clobbers: &[&str]| {
        let mut effects = memory(reads, writes, effect);
        effects.implicit_unit_clobbers = unit_list(clobbers)?;
        Ok::<_, Aarch64MachineEffectCatalogValidationError>(effects)
    };
    let frame_store = |byte_count, reads, writes| {
        let mut effects = memory(
            reads,
            writes,
            MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                stack_pointer: view("sp")?,
                byte_count,
            },
        );
        effects.implicit_unit_uses = units("sp")?;
        Ok::<_, Aarch64MachineEffectCatalogValidationError>(effects)
    };
    let frame_load = |byte_count, writes| {
        let mut effects = memory(
            vec![],
            writes,
            MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                stack_pointer: view("sp")?,
                byte_count,
            },
        );
        effects.implicit_unit_uses = units("sp")?;
        Ok::<_, Aarch64MachineEffectCatalogValidationError>(effects)
    };
    let vector_load = |reads, writes, byte_count| {
        memory(
            reads,
            writes,
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count,
            },
        )
    };
    let vector_store = |reads, byte_count| {
        memory(
            reads,
            vec![],
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count,
            },
        )
    };
    let range = |minimum_bytes, maximum_bytes| Size::EncoderResolved {
        minimum_bytes,
        maximum_bytes,
    };
    let vec_load_clobber = |reads, writes, byte_count, clobbers: &[&str]| {
        mem_clobber(
            reads,
            writes,
            MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count,
            },
            clobbers,
        )
    };
    let vec_store_clobber = |reads, byte_count, clobbers: &[&str]| {
        mem_clobber(
            reads,
            vec![],
            MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count,
            },
            clobbers,
        )
    };
    let frame_size = range(
        4,
        Some(crate::form_effects::MAX_STORE64_BYTES + crate::form_effects::MAX_ADDRESS_BYTES + 8),
    );
    let packed_bin = |clobbers: &[&str]| {
        mem_clobber(
            vec![0, 1, 2],
            vec![],
            MachineEncodedMemoryEffect::PackedBinary16BytesV1 {
                left_pointer_operand: 0,
                right_pointer_operand: 1,
                destination_pointer_operand: 2,
            },
            clobbers,
        )
    };
    let packed_tern = |clobbers: &[&str]| {
        mem_clobber(
            vec![0, 1, 2, 3],
            vec![],
            MachineEncodedMemoryEffect::PackedTernary16BytesV1 {
                a_pointer_operand: 0,
                b_pointer_operand: 1,
                c_pointer_operand: 2,
                destination_pointer_operand: 3,
            },
            clobbers,
        )
    };
    let packed_unary =
        |effect, clobbers: &[&str]| mem_clobber(vec![0, 1], vec![], effect, clobbers);
    let unary_16_16 = MachineEncodedMemoryEffect::PackedUnary16To16BytesV1 {
        source_pointer_operand: 0,
        destination_pointer_operand: 1,
    };
    let unary_8_16 = MachineEncodedMemoryEffect::PackedUnary8To16BytesV1 {
        source_pointer_operand: 0,
        destination_pointer_operand: 1,
    };
    let unary_16_8 = MachineEncodedMemoryEffect::PackedUnary16To8BytesV1 {
        source_pointer_operand: 0,
        destination_pointer_operand: 1,
    };
    let unary_4_16 = MachineEncodedMemoryEffect::PackedUnary4To16BytesV1 {
        source_pointer_operand: 0,
        destination_pointer_operand: 1,
    };
    let unary_16_4 = MachineEncodedMemoryEffect::PackedUnary16To4BytesV1 {
        source_pointer_operand: 0,
        destination_pointer_operand: 1,
    };
    let branch_effects =
        |unconditional: bool| -> Result<_, Aarch64MachineEffectCatalogValidationError> {
            let mut effects = plain(vec![], vec![]);
            effects.implicit_unit_uses = if unconditional {
                units("pc")?
            } else {
                unit_list(&["nzcv", "pc"])?
            };
            effects.implicit_unit_defs = units("pc")?;
            effects.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
            effects.control = if unconditional {
                MachineEncodedControlEffect::UnconditionalRelativeBranchV1
            } else {
                MachineEncodedControlEffect::ConditionalRelativeBranchV1
            };
            Ok(effects)
        };
    let exact = Size::ExactBytes;
    macro_rules! match_semantic {
        ($target:expr, $fallback:expr; $( [ $($name:ident),+ $(,)? ] => $body:expr; )+) => {
            match $target {
                $( $( S::$name )|+ => $body, )+
                #[allow(clippy::wildcard_enum_match_arm)]
                // Subset dispatch over 600+ variant ISA catalog enum; fails closed on unsupported/dedicated forms.
                _ => $fallback,
            }
        };
    }
    #[allow(clippy::wildcard_enum_match_arm)]
    // Subset dispatch over 600+ variant ISA catalog enum; fails closed on unsupported/dedicated forms.
    Ok(match semantic {
        S::AtomicAccess(form) => (crate::form_effects::atomic::effects(form), exact(4)),
        S::NearestIeeeFloatArithmetic(form) => (
            crate::form_effects::ieee_float_arithmetic::effects(form),
            exact(4),
        ),
        S::FloatResultPolicy(form) => (
            crate::form_effects::float_result_policy::effects(form),
            exact(4),
        ),
        S::AccessorScalarAccess(form) => (
            if form.write {
                memory(
                    vec![0, 1],
                    vec![],
                    MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 0 },
                )
            } else {
                load(u16::from(form.bytes), vec![1])
            },
            exact(4),
        ),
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
            (effects, exact(realization.byte_size()))
        }
        _ => match_semantic! {
            semantic, return Err(Aarch64MachineEffectCatalogValidationError::TargetSemanticMismatch);
            [CopyBytes, StreamingCopy, VectorCopyBytes] => {
                let mut effects = bulk(
                    vec![0, 1, 2],
                    vec![3, 4],
                    MachineEncodedMemoryEffect::CopyBytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                        count_operand: 2,
                    },
                )?;
                let bytes = match semantic {
                    S::CopyBytes => 68,
                    S::StreamingCopy => 104,
                    _ => {
                        effects.implicit_unit_clobbers =
                            unit_list(&["nzcv", "q0", "q1", "q2", "q3"])?;
                        176
                    }
                };
                (effects, exact(bytes))
            };
            [ZeroBytes] => (bulk(vec![0, 1], vec![2], MachineEncodedMemoryEffect::ZeroBytesV1 { destination_pointer_operand: 0, count_operand: 1 })?, exact(124));
            [ScanByteSequence] => (bulk(vec![0, 1], vec![2, 3, 4], MachineEncodedMemoryEffect::ScanByteSequenceV1 { base_pointer_operand: 0, count_operand: 1 })?, range(20, None));
            [CompareByteSequences] => (bulk(vec![0, 1, 2, 3], vec![4, 5, 6, 7], MachineEncodedMemoryEffect::CompareByteSequencesV1 { left_base_operand: 0, left_count_operand: 1, right_base_operand: 2, right_count_operand: 3 })?, range(32, None));
            [LoadEncodedScalar] => (bulk(vec![0, 1], vec![2, 3, 4, 5], MachineEncodedMemoryEffect::ReadEncodedScalarV1 { pointer_operand: 0, codec_operand: 1 })?, range(16, None));
            [StoreEncodedScalar] => (bulk(vec![0, 1, 2], vec![3, 4, 5], MachineEncodedMemoryEffect::WriteEncodedScalarV1 { pointer_operand: 0, codec_operand: 1 })?, range(16, None));
            [Load8Indexed, Load16Indexed, Load32Indexed, Load64Indexed, LoadIndexed8,
                LoadIndexed16, LoadIndexed32, LoadIndexed64] => (
                memory(vec![0, 1], vec![2], MachineEncodedMemoryEffect::ReadIndexedPointerV1 {
                    pointer_operand: 0,
                    index_operand: 1,
                    byte_count: semantic.indexed_load_bytes().expect("indexed load width"),
                }),
                exact(4),
            );
            [StoreIndexed] => (memory(vec![0, 1, 2], vec![], MachineEncodedMemoryEffect::WriteIndexedPointerV1 { pointer_operand: 0, index_operand: 1 }), exact(4));
            [Store] => (memory(vec![0, 1], vec![], MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 0 }), exact(4));
            [Store64Pair] => (memory(vec![0, 1, 2], vec![], MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 0 }), exact(4));
            [StorePacked] => (memory(vec![0, 1], vec![2], MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 0 }), range(24, Some(56)));
            [FrameAddress] => {
                let mut effects = plain(vec![], vec![0]);
                effects.implicit_unit_uses = units("sp")?;
                (effects, range(4, Some(crate::form_effects::MAX_ADDRESS_BYTES * 2 + 4)))
            };
            [CompareI64Zero, CompareI64Immediate, CompareI64, CompareShiftedI64, TestShiftedI64,
                CompareShiftedI32, TestShiftedI32] => {
                let reads = if matches!(semantic, S::CompareI64Zero | S::CompareI64Immediate) { vec![0] } else { vec![0, 1] };
                let mut effects = plain(reads, vec![]);
                effects.implicit_unit_defs = units("nzcv")?;
                (effects, exact(4))
            };
            [ConditionalCompareI64, ConditionalCompareI64Immediate] => {
                let reads = if semantic == S::ConditionalCompareI64 { vec![0, 1] } else { vec![0] };
                let mut effects = plain(reads, vec![]);
                effects.implicit_unit_uses = units("nzcv")?;
                effects.implicit_unit_defs = units("nzcv")?;
                (effects, exact(4))
            };
            [MaterializeBooleanEqual, MaterializeBooleanNotEqual, MaterializeBooleanU64LessThan,
                MaterializeBooleanI64LessThan, MaterializeBooleanU64LessOrEqual,
                MaterializeBooleanI64LessOrEqual] => {
                let mut effects = plain(vec![], vec![0]);
                effects.implicit_unit_uses = units("nzcv")?;
                (effects, exact(4))
            };
            [BranchIfNonZeroI64, BranchIfZeroI64] => {
                let mut effects = plain(vec![0], vec![]);
                effects.implicit_unit_uses = units("pc")?;
                effects.implicit_unit_defs = units("pc")?;
                effects.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
                effects.control = MachineEncodedControlEffect::ConditionalRelativeBranchV1;
                (effects, range(4, Some(8)))
            };
            [Jump] => (branch_effects(true)?, exact(4));
            [ConditionalBranchNonZero, ConditionalBranchZero, ConditionalBranchU64LessThan,
                ConditionalBranchI64LessThan, ConditionalBranchU64GreaterOrEqual,
                ConditionalBranchI64GreaterOrEqual, ConditionalBranchU64LessOrEqual,
                ConditionalBranchU64GreaterThan] => (branch_effects(false)?, range(4, Some(8)));
            [ReturnScalar, ReturnAggregate, ReturnUnit] => {
                let mut effects = plain(vec![], vec![]);
                effects.implicit_unit_uses = units("x30")?;
                effects.implicit_unit_defs = units("pc")?;
                effects.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
                effects.control = MachineEncodedControlEffect::ReturnIndirectRegisterV1 { target: view("x30")? };
                (effects, exact(4))
            };
            [PackedIntegerBinary512, PackedIntegerUnary512, PackedInsertHigh256Of512Reg,
                PackedVexShiftLeftUniformI16x8Reg, PackedExtract256Of512Reg,
                PackedWidenU8x32ToI16x32Reg, PackedBroadcastGpr512, PackedAddF32x16,
                PackedMulF32x16, PackedFmaF32x16, PackedUsdotAddU8I8x64ToI32x16] => (packed_bin(&["q0", "q1"])?, exact(4));
            [PackedAddI16x8, PackedSubI16x8, PackedAddU8x16, PackedMinI16x8, PackedCmpGtI16x8,
                PackedBitAndI16x8, PackedBitAndNotI16x8, PackedAddU32x4, PackedBitXorU64x2,
                PackedAddF32x4, PackedSubF32x4, PackedMulF32x4, PackedAbsDiffI16x8, PackedMulI16x8,
                PackedTblU8x16, PackedAlignRightBytesU8x16, PackedBitOrU8x16, PackedCmpEqU8x16,
                PackedCmpGtI8x16, PackedBitAndU8x16, PackedBitAndU32x4, PackedBitAndNotU32x4,
                PackedBitXorU32x4, PackedBitOrU32x4, PackedSubU8x16, PackedMinU8x16, PackedMaxU8x16,
                PackedCmpEqU32x4, PackedCmpGtI32x4, PackedDivF32x4, PackedAddF64x2, PackedSubF64x2,
                PackedMulF64x2, PackedDivF64x2, PackedMinF32x4, PackedMaxF32x4, PackedMinF64x2,
                PackedMaxF64x2, PackedCmpEqF32x4, PackedCmpLtF32x4, PackedCmpLeF32x4,
                PackedCmpEqF64x2, PackedCmpLtF64x2, PackedCmpLeF64x2, PackedMulHighRoundScaleI16x8,
                PackedAddU64x2, PackedSubU64x2, PackedMaxI16x8, PackedCmpEqI16x8,
                PackedSaturatingAddU8x16, PackedSaturatingSubU8x16, PackedSaturatingAddI8x16,
                PackedSaturatingSubI8x16, PackedSaturatingAddI16x8, PackedSaturatingSubI16x8,
                PackedSaturatingAddU16x8, PackedSaturatingSubU16x8, PackedMinI8x16, PackedMaxI8x16,
                PackedMinU16x8, PackedMaxU16x8, PackedMinI32x4, PackedMaxI32x4, PackedMinU32x4,
                PackedMaxU32x4, PackedAvgU8x16, PackedAvgU16x8, PackedCmpEqU64x2, PackedCmpGtI64x2,
                PackedMulI32x4, PackedSubI32x4, PackedConcatU8x8, PackedWidenAddU8x8ToI16x8,
                PackedWidenAddLowU8x16ToI16x8, PackedWidenAddHighU8x16ToI16x8] => (packed_bin(&["q0", "q1"])?, exact(16));
            [PackedShuffleI16x8] => (packed_bin(&["q0", "q1"])?, range(16, Some(20)));
            [PackedPackI32x4PairToI16x8Saturating, PackedNarrowPairI16x8ToU8x16Saturating] => (packed_bin(&["q0", "q1"])?, exact(20));
            [PackedMulHighI16x8, PackedMulHighU16x8, PackedMulAddWordsToI32x4] => (packed_bin(&["q0", "q1", "q2", "q3"])?, exact(24));
            [PackedMulAddBytesU8I8SatToI16x8] => (packed_bin(&["q0", "q1", "q2", "q3"])?, exact(48));
            [PackedUdotU8x16ToU32x4] => (packed_bin(&["q0", "q1", "q2"])?, exact(20));
            [PackedClmulStepU64x2] => (packed_bin(&["q0", "q1", "q2"])?, exact(24));
            [PackedFmaF32x4, PackedFmaF64x2, PackedBitSelectF32x4, PackedTableLookup2U8x16] => (packed_tern(&["q0", "q1", "q2"])?, exact(20));
            [PackedUdotAddU8x16ToU32x4, PackedSdotAddI8x16ToI32x4] => (
                packed_tern(if has_dotprod { &["q0", "q1", "q2"] } else { &["q0", "q1", "q2", "q3", "q4"] })?,
                exact(if has_dotprod { 20 } else { 40 }),
            );
            [PackedUsdotAddU8I8x16ToI32x4] => (packed_tern(&["q0", "q1", "q2", "q3", "q4", "q5"])?, exact(56));
            [PackedShuffleGeneralI16x8] => (
                mem_clobber(vec![0, 1, 2], vec![3], MachineEncodedMemoryEffect::PackedBinary16BytesV1 {
                    left_pointer_operand: 0, right_pointer_operand: 1, destination_pointer_operand: 2,
                }, &["q0", "q1", "q2"])?,
                exact(44),
            );
            [PackedMovemaskU8x16, PackedMovemaskU32x4, PackedMovemaskU64x2] => {
                let bytes = match semantic {
                    S::PackedMovemaskU8x16 => 52,
                    S::PackedMovemaskU32x4 => 44,
                    _ => 36,
                };
                (mem_clobber(vec![0, 1], vec![2], unary_16_4, &["q0", "q1"])?, exact(bytes))
            };
            [PackedStore128Streaming] => (vec_store_clobber(vec![0, 1], 16, &["q30", "q31"])?, exact(8));
            [PackedDeinterleave3U8x16MemToRegs] => (vec_load_clobber(vec![0], vec![1, 2, 3], 48, &["q28", "q29", "q30"])?, range(4, Some(16)));
            [PackedDeinterleave4U8x16MemToRegs] => (vec_load_clobber(vec![0], vec![1, 2, 3, 4], 64, &["q28", "q29", "q30", "q31"])?, range(4, Some(20)));
            [PackedInterleave3U8x16RegsToMem] => (vec_store_clobber(vec![0, 1, 2, 3], 48, &["q27", "q28", "q29", "q30", "q31"])?, range(4, Some(20)));
            [PackedInterleave4U8x16RegsToMem] => (vec_store_clobber(vec![0, 1, 2, 3, 4], 64, &["q27", "q28", "q29", "q30", "q31"])?, range(4, Some(24)));
            [PackedInterleave4U8x8RegsToMem] => (vec_store_clobber(vec![0, 1, 2, 3, 4], 32, &["q27", "q28", "q29", "q30", "q31"])?, range(4, Some(24)));
            [PackedAddF32x4Reg, PackedSubF32x4Reg, PackedMulF32x4Reg] => {
                let mut effects = plain(vec![0, 1], vec![2]);
                effects.implicit_unit_uses = units("fpcr")?;
                (effects, exact(4))
            };
            [ScalarFloatBinaryReg, ScalarFloatCompareReg] => {
                let mut effects = plain(vec![0, 1], vec![2]);
                effects.implicit_unit_uses = units("fpcr")?;
                effects.implicit_unit_clobbers = units("nzcv")?;
                (effects, if semantic == S::ScalarFloatBinaryReg { range(4, Some(8)) } else { exact(8) })
            };
            [ScalarFloatUnaryReg] => {
                let mut effects = plain(vec![0], vec![1]);
                effects.implicit_unit_uses = units("fpcr")?;
                (effects, exact(4))
            };
            [ScalarFloatCompareFlags] => {
                let mut effects = plain(vec![0, 1], vec![]);
                effects.implicit_unit_uses = units("fpcr")?;
                effects.implicit_unit_defs = units("nzcv")?;
                (effects, exact(4))
            };
            [SelectI64] => {
                let mut effects = plain(vec![0, 1], vec![2]);
                effects.implicit_unit_uses = units("nzcv")?;
                (effects, exact(4))
            };
            [PackedTableLookup2U8x16Reg] => (plain_clobber(vec![0, 1, 2], vec![3], &["q28", "q29", "q30", "q31"])?, range(4, Some(20)));
            [PackedFmaF32x4Reg, PackedFmaF64x2Reg, PackedMulAddI32x4Reg, PackedMulSubI32x4Reg,
                PackedMulAddI16x8Reg, PackedMulSubI16x8Reg, PackedWidenMulAddU8x8ToU16x8Reg,
                PackedWidenMulAddHighU8x16ToU16x8Reg, PackedWidenMulAddI16x4ToI32x4Reg,
                PackedWidenMulAddI32x2ToI64x2Reg, PackedWidenMulAddHighI32x4ToI64x2Reg,
                PackedWidenMulAddU32x2ToU64x2Reg, PackedWidenMulAddHighU32x4ToU64x2Reg,
                PackedWidenMulAddHighI16x8ToI32x4Reg] => (plain_clobber(vec![0, 1, 2], vec![3], &["q28", "q29", "q30", "q31"])?, range(4, Some(12)));
            [PackedConvertF16x4ToF32x4Reg, PackedConvertF32x4ToF16x4Reg] => (plain_clobber(vec![0], vec![1], &["x9"])?, exact(16));
            [PackedConvertF16x8ToF32x8Reg] => (plain_clobber(vec![0], vec![1, 2], &["x9"])?, exact(36));
            [PackedUdotAddU8x16ToU32x4Reg, PackedSdotAddI8x16ToI32x4Reg] => (
                plain_clobber(vec![0, 1, 2], vec![3], if has_dotprod { &["q28", "q29", "q30", "q31"] } else { &["q27", "q28", "q29", "q30", "q31"] })?,
                if has_dotprod { range(4, Some(12)) } else { exact(24) },
            );
            [PackedReduceIntReg] => (plain_clobber(vec![0], vec![1], &["q31"])?, exact(8));
            [CountOnesU64, CountOnesU32] => (plain_clobber(vec![0], vec![1], &["q31"])?, exact(16));
            [PackedMovemaskU8x16Reg, PackedMovemaskU32x4Reg, PackedMovemaskU64x2Reg] => {
                let bytes = match semantic {
                    S::PackedMovemaskU8x16Reg => 44,
                    S::PackedMovemaskU32x4Reg => 40,
                    _ => 32,
                };
                (plain_clobber(vec![0], vec![1], &["q30", "q31"])?, exact(bytes))
            };
            [PackedMulHighI16x8Reg, PackedMulHighU16x8Reg, PackedMulAddWordsToI32x4Reg] => (plain_clobber(vec![0, 1], vec![2], &["q28", "q29", "q30", "q31"])?, exact(12));
            [PackedMulAddBytesU8I8SatToI16x8Reg] => (plain_clobber(vec![0, 1], vec![2], &["q28", "q29", "q30", "q31"])?, exact(36));
            [PackedPackI32x4PairToI16x8SaturatingReg, PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg,
                PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg,
                PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg,
                PackedNarrowPairI16x8ToU8x16SaturatingReg] => (plain_clobber(vec![0, 1], vec![2], &["q30", "q31"])?, range(8, Some(12)));
            [PackedShiftLeftBytesU8x16Reg, PackedShiftRightBytesU8x16Reg] => (plain_clobber(vec![0], vec![1], &["q30", "q31"])?, exact(8));
            [PackedShiftLeftBytesU8x16, PackedShiftRightBytesU8x16] => (packed_unary(unary_16_16, &["q0", "q1"])?, exact(16));
            [PackedShuffleU32x4] => (packed_unary(unary_16_16, &["q0", "q1"])?, range(12, Some(24)));
            [PackedDeinterleave3U8x16, PackedInterleave3U8x16] => (packed_unary(unary_16_16, &["q0", "q1", "q2"])?, exact(8));
            [PackedDeinterleave4U8x16, PackedInterleave4U8x16, PackedInterleave4U8x8] => (packed_unary(unary_16_16, &["q0", "q1", "q2", "q3"])?, exact(8));
            [PackedAbsI16x8, PackedAbsI8x16, PackedAbsI32x4, PackedSqrtF32x4, PackedNegF32x4,
                PackedSqrtF64x2, PackedConvertI32x4ToF32x4, PackedConvertF32x4ToI32x4Saturating,
                PackedShiftRightArithmeticI16x8, PackedShiftRightArithmeticI32x4,
                PackedRoundingShiftRightArithmeticI32x4, PackedShiftLeftU32x4,
                PackedShiftRightLogicalU32x4, PackedShiftLeftI16x8, PackedShiftRightLogicalI16x8,
                PackedShiftLeftU64x2, PackedShiftRightLogicalU64x2, PackedWidenLowI16x8ToI32x4,
                PackedWidenHighI16x8ToI32x4] => (packed_unary(unary_16_16, &["q0"])?, exact(12));
            [PackedWidenU8x8ToI16x8, PackedWidenI16x4ToI32x4, PackedLoadI16x4ZeroExtend] => (
                packed_unary(unary_8_16, &["q0"])?,
                exact(if semantic == S::PackedLoadI16x4ZeroExtend { 8 } else { 12 }),
            );
            [PackedNarrowI16x8ToU8x8Saturating, PackedNarrowI32x4ToI16x4Saturating] => (packed_unary(unary_16_8, &["q0"])?, exact(12));
            [PackedWidenU8x4ToI16x8, PackedWidenDupU8x4ToI16x8] => (
                packed_unary(unary_4_16, &["q0"])?,
                exact(if semantic == S::PackedWidenDupU8x4ToI16x8 { 16 } else { 12 }),
            );
            [PackedNarrowI16x8ToU8x4Saturating] => (packed_unary(unary_16_4, &["q0"])?, exact(12));
            [ExactDivideU64, MultiplyHighU64, MultiplyHighI64, WrappingDivideI64, ExactDivideI64,
                ByteViewAddress, AddShiftedLeftI64, ShiftedAluI32, ShiftedAluI64, BitwiseAndI64,
                BitwiseOrI64, BitwiseXorI64, WrappingAddI64, WrappingSubtractI64,
                WrappingMultiplyI64, WrappingShiftLeftI64, WrappingShiftRightI64,
                WrappingShiftRightU64, ExactShiftLeftI64, ExactShiftRightI64, ExactShiftRightU64,
                ExactAddI64, ExactSubtractI64, ExactMultiplyI64, PackedAddI16x8Reg,
                PackedSubI16x8Reg, PackedAddU8x16Reg, PackedUnpackLowBytesU8x16Reg,
                PackedUnpackHighBytesU8x16Reg, PackedMinI16x8Reg, PackedCmpGtI16x8Reg,
                PackedBitAndI16x8Reg, PackedBitAndNotI16x8Reg, PackedAddU32x4Reg,
                PackedBitXorU64x2Reg, PackedCmpGeU16x8Reg, PackedCmpGtU16x8Reg,
                PackedSubHalvingU16x8Reg, PackedShiftLanesI16x8Reg, PackedShiftLanesU16x8Reg,
                PackedAbsDiffI16x8Reg, PackedWidenAddU8x8ToI16x8Reg,
                PackedWidenAddHighU8x16ToI16x8Reg, PackedWidenMulU8x8ToU16x8Reg,
                PackedWidenMulHighU8x16ToU16x8Reg, PackedWidenMulI16x4ToI32x4Reg,
                PackedWidenMulHighI16x8ToI32x4Reg, PackedWidenMulI32x2ToI64x2Reg,
                PackedWidenMulHighI32x4ToI64x2Reg, PackedWidenMulU32x2ToU64x2Reg,
                PackedWidenMulHighU32x4ToU64x2Reg, PackedMulI16x8Reg, PackedTblU8x16Reg,
                PackedAlignRightBytesU8x16Reg, PackedBitOrU8x16Reg, PackedCmpEqU8x16Reg,
                PackedCmpGtI8x16Reg, PackedBitAndU8x16Reg, PackedBitAndU32x4Reg,
                PackedBitAndNotU32x4Reg, PackedBitXorU32x4Reg, PackedBitOrU32x4Reg,
                PackedSubU8x16Reg, PackedMinU8x16Reg, PackedMaxU8x16Reg, PackedCmpEqU32x4Reg,
                PackedCmpGtI32x4Reg, PackedDivF32x4Reg, PackedAddF64x2Reg, PackedSubF64x2Reg,
                PackedMulF64x2Reg, PackedDivF64x2Reg, PackedMinF32x4Reg, PackedMaxF32x4Reg,
                PackedMinF64x2Reg, PackedMaxF64x2Reg, PackedCmpEqF32x4Reg, PackedCmpLtF32x4Reg,
                PackedCmpLeF32x4Reg, PackedCmpEqF64x2Reg, PackedCmpLtF64x2Reg, PackedCmpLeF64x2Reg,
                PackedMulHighRoundScaleI16x8Reg, PackedAddU64x2Reg, PackedSubU64x2Reg,
                PackedMaxI16x8Reg, PackedCmpEqI16x8Reg, PackedSaturatingAddU8x16Reg,
                PackedSaturatingSubU8x16Reg, PackedSaturatingAddI8x16Reg,
                PackedSaturatingSubI8x16Reg, PackedSaturatingAddI16x8Reg,
                PackedSaturatingSubI16x8Reg, PackedSaturatingAddU16x8Reg,
                PackedSaturatingSubU16x8Reg, PackedMinI8x16Reg, PackedMaxI8x16Reg,
                PackedMinU16x8Reg, PackedMaxU16x8Reg, PackedMinI32x4Reg, PackedMaxI32x4Reg,
                PackedMinU32x4Reg, PackedMaxU32x4Reg, PackedAvgU8x16Reg, PackedAvgU16x8Reg,
                PackedCmpEqU64x2Reg, PackedCmpGtI64x2Reg, PackedMulI32x4Reg,
                PackedSubI32x4Reg] => (plain(vec![0, 1], vec![2]), exact(4));
            [Float32ToBits, Float64ToBits, BitsToFloat32, BitsToFloat64, ZeroExtendU8,
                ZeroExtendU16, ExtendIntegerWord, SignExtendI8, SignExtendI16, SignExtendI32,
                ZeroExtendU32, BitwiseNotI64, LeadingZerosU64, LeadingZerosU32, SwapBytesU64,
                SwapBytesU32, ExactAddI64Immediate, ExactSubtractI64Immediate,
                WrappingSubtractI64Immediate, ShiftLeftI64Immediate, ShiftRightU64Immediate,
                ShiftRightI64Immediate, RotateRightI64Immediate, RotateRightI32Immediate,
                BitwiseAndI64Mask, ExtractBitsU64, WrappingAddI64Immediate, BitwiseAndI64Immediate,
                BitwiseOrI64Immediate, BitwiseXorI64Immediate, PackedFromGpr64ZeroExtend,
                PackedBroadcastGpr, PackedToGpr64, PackedHighToGpr64, PackedLaneToGpr,
                PackedShiftRightArithmeticI16x8Reg, PackedWidenU8x8ToI16x8Reg,
                PackedWidenHighU8x16ToI16x8Reg, PackedNarrowI16x8ToU8x8SaturatingReg,
                PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg, PackedAbsI16x8Reg,
                PackedAbsI8x16Reg, PackedAbsI32x4Reg, PackedSqrtF32x4Reg, PackedNegF32x4Reg,
                PackedSqrtF64x2Reg, PackedConvertI32x4ToF32x4Reg,
                PackedConvertF32x4ToI32x4SaturatingReg,
                PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg,
                PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg, PackedAbsF32x4Reg,
                PackedAbsF64x2Reg, PackedNegF64x2Reg, PackedShiftRightArithmeticI32x4Reg,
                PackedRoundingShiftRightArithmeticI32x4Reg, PackedShiftLeftU32x4Reg,
                PackedShiftRightLogicalU32x4Reg, PackedShiftLeftI16x8Reg,
                PackedShiftRightLogicalI16x8Reg, PackedShiftLeftU64x2Reg,
                PackedShiftRightLogicalU64x2Reg, PackedWidenLowI16x8ToI32x4Reg,
                PackedWidenHighI16x8ToI32x4Reg, PackedWidenI16x4ToI32x4Reg,
                PackedNarrowI32x4ToI16x4SaturatingReg,
                PackedNarrowI32x4ToI16x4WrappingReg] => (plain(vec![0], vec![1]), exact(4));
            [ExactRemainderU64, WrappingRemainderI64, ExactRemainderI64, PackedConcatU8x8Reg,
                PackedFromGpr64Pair, PackedUdotU8x16ToU32x4Reg] => (plain(vec![0, 1], vec![2]), exact(8));
            [CopyI64, PackedCopy128Reg, Float64ToVector128, Vector128ToFloat64, CopyFloat64] => (plain(vec![0], vec![1]), range(0, Some(4)));
            [TrailingZerosU64, TrailingZerosU32, PackedWidenDupU8x4ToI16x8Reg] => (plain(vec![0], vec![1]), exact(8));
            [PackedBitSelectF32x4Reg, PackedBitSelectI16x8Reg] => (plain(vec![0, 1, 2], vec![3]), range(4, Some(8)));
            [PackedMaterializeZero, MaterializeScalarFloatImmediate] => (plain(vec![], vec![0]), exact(4));
            [PackedShuffleI16x8Reg, PackedDifferenceReg] => (plain(vec![0, 1], vec![2]), range(4, Some(8)));
            [Store64, StoreFloat64Frame] => (frame_store(8, vec![0], vec![1])?, frame_size);
            [AddressOffset] => (plain(vec![0], vec![1]), range(4, Some(crate::form_effects::MAX_ADDRESS_BYTES)));
            [AtomicFence] => (MachineEncodedEffects::atomic_fence_v1(), exact(4));
            [CpuFeatureProbe] => (crate::form_effects::register_access::probe_effects(), exact(4));
            [CpuPause] => (MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new()), exact(4));
            [Crash] => (MachineEncodedEffects::crash_v1(&units("pc")?), exact(4));
            [ImageAddress] => (plain(vec![], vec![0]), exact(8));
            [Load8] => (load(1, vec![1]), exact(4));
            [Load16] => (load(2, vec![1]), exact(4));
            [Load32] => (load(4, vec![1]), exact(4));
            [Load64] => (load(8, vec![1]), exact(4));
            [Load64Pair] => (load(16, vec![1, 2]), exact(4));
            [Load8Frame] => (frame_load(1, vec![0])?, frame_size);
            [Load16Frame] => (frame_load(2, vec![0])?, frame_size);
            [Load32Frame] => (frame_load(4, vec![0])?, frame_size);
            [Load64Frame] => (frame_load(8, vec![0])?, frame_size);
            [LoadFloat64Frame] => (frame_load(8, vec![0, 1])?, frame_size);
            [LoadPacked3] => (load(3, vec![1, 2]), exact(20));
            [LoadPacked5] => (load(5, vec![1, 2]), exact(36));
            [LoadPacked6] => (load(6, vec![1, 2]), exact(44));
            [LoadPacked7] => (load(7, vec![1, 2]), exact(52));
            [MaterializeI64] => (plain(vec![], vec![0]), range(4, Some(16)));
            [MemoryFence] => (MachineEncodedEffects::catalog_fence_v1(), exact(4));
            [MultiplyAddI64] => (plain(vec![0, 1, 2], vec![3]), exact(4));
            [PackedClmulStepU64x2Reg] => (plain_clobber(vec![0, 1], vec![2], &["q16", "q17", "q18", "q19", "q20", "q21", "q22", "q23"])?, exact(12));
            [PackedClmulXorU64x2Reg] => (plain_clobber(vec![0, 1, 2], vec![3], &["q16", "q17", "q18", "q19", "q20", "q21", "q22", "q23"])?, exact(12));
            [PackedLoad128] => (vector_load(vec![0], vec![1], 16), exact(4));
            [PackedLoad128Frame] => (frame_load(16, vec![0, 1])?, frame_size);
            [PackedLoad128FramePair] => (frame_load(32, vec![0, 1, 2])?, frame_size);
            [PackedLoad128Indexed] => (vector_load(vec![0, 1], vec![2], 16), exact(4));
            [PackedLoad128Pair] => (vector_load(vec![0], vec![1, 2], 32), exact(4));
            [PackedLoad32ZeroExtend] => (vector_load(vec![0], vec![1], 4), exact(4));
            [PackedLoad32ZeroExtendIndexed] => (vector_load(vec![0, 1], vec![2], 4), exact(4));
            [PackedLoad64ZeroExtend] => (vector_load(vec![0], vec![1], 8), exact(4));
            [PackedLoad64ZeroExtendIndexed] => (vector_load(vec![0, 1], vec![2], 8), exact(4));
            [PackedReduceFloatReg] => (plain(vec![0], vec![1]), range(4, Some(8)));
            [PackedShuffleGeneralI16x8Reg] => (plain(vec![0, 1], vec![2]), exact(32));
            [PackedShuffleU32x4Reg] => (plain(vec![0], vec![1]), range(4, Some(16)));
            [PackedStore128] => (vector_store(vec![0, 1], 16), exact(4));
            [PackedStore128Frame] => (frame_store(16, vec![0], vec![1])?, frame_size);
            [PackedStore128FramePair] => (frame_store(32, vec![0, 1], vec![2])?, frame_size);
            [PackedStore128Indexed] => (vector_store(vec![0, 1, 2], 16), exact(4));
            [PackedStore128Pair] => (vector_store(vec![0, 1, 2], 32), exact(4));
            [PackedStore32] => (vector_store(vec![0, 1], 4), exact(4));
            [PackedStore32Indexed] => (vector_store(vec![0, 1, 2], 4), exact(4));
            [PackedStore64] => (vector_store(vec![0, 1], 8), exact(4));
            [PackedStore64Indexed] => (vector_store(vec![0, 1, 2], 8), exact(4));
            [PackedTblU8x16RawReg] => (plain_clobber(vec![0, 1], vec![2], &["q29", "q30", "q31"])?, exact(12));
            [PackedUsdotAddU8I8x16ToI32x4Reg] => (plain_clobber(vec![0, 1, 2], vec![3], &["q26", "q27", "q28", "q29", "q30", "q31"])?, exact(40));
            [PrefetchRead] => (MachineEncodedEffects::fallthrough_v1(vec![0], Vec::new()), exact(4));
            [Store8Frame] => (frame_store(1, vec![0], vec![1])?, frame_size);
            [Store16Frame] => (frame_store(2, vec![0], vec![1])?, frame_size);
            [Store32Frame] => (frame_store(4, vec![0], vec![1])?, frame_size);
            [SystemRegisterRead] => (crate::form_effects::register_access::effects(true), exact(4));
            [SystemRegisterWrite] => (crate::form_effects::register_access::effects(false), exact(4));
        },
    })
}

#[cfg(test)]
fn encoded_effects(
    semantic: MachineSemanticKind,
    has_dotprod: bool,
) -> Result<MachineEncodedEffects, Aarch64MachineEffectCatalogValidationError> {
    encoded_and_size(semantic, has_dotprod).map(|(effects, _)| effects)
}

#[cfg(test)]
mod tests;
