// x86-64 machine-effect catalog construction and structural/semantic validation.
//
// We assemble `x86_64_machine_effect_catalog` by iterating the target's
// `SelectedConstraintKeys` and mapping each `MachineSemanticKind` to its
// `MachineEffectDeclaration` (alternatives, byte-size bounds, operand read/write
// sets, implicit register/flag/MXCSR uses/defs/clobbers, memory/stack/trap/control
// effects). Specialized form families delegate to `form_effects::*`, memory and
// `CallUnit` forms live in `memory.rs`, and call/syscall/foreign-call forms live
// in `scalar_call.rs`. `cached_units` resolves frequently referenced
// `RegisterUnitId` vectors and base foreign-call keys once in a `OnceLock`.

// Scope boundary: this module declares target effects and size bounds; it does
// not emit machine bytes (`isa-x86_64`) or define physical register rows (`register_model`).

// Provenance: catalog unit tests live in `machine_effects/tests.rs` and
// `machine_effects/scalar_call/tests.rs`.

use register_model::PreparedRegisterConstraintCatalog;
use selected_instructions::{
    MachineAlternative, MachineAlternativeApplicability, MachineAlternativeKey, MachineBarrier,
    MachineCallEffect, MachineCleanupEffect, MachineEffectCatalog, MachineEffectDeclaration,
    MachineEncodedControlEffect, MachineEncodedEffects, MachineEncodedMemoryEffect,
    MachineEncodedStackEffect, MachineEncodedTrapBehavior, MachineLatencyKnowledge,
    MachineMemoryEffect, MachineSemanticKind as Semantic, MachineSizeKnowledge as Size,
    MachineTrapBehavior, SaturatingCarrier, SaturatingOperation, SelectedConstraintKeys,
    isa_machine_effect_catalog_plumbing,
};
#[cfg(test)]
use target::ObjectFormat;
use target::{Architecture, NativeTarget};

mod memory;
mod scalar_call;
pub use scalar_call::x86_64_normalized_foreign_call_declaration;
pub use scalar_call::{
    normalized_foreign_constraint, user_direct_call_effects, user_direct_tail_call_effects,
};

use scalar_call::declaration as scalar_call_declaration;

use crate::form_effects::saturating_forms::SaturatingForm;
use crate::form_effects::trapping_forms::TrappingShape;
use crate::register_model::{units, units_of, view_of};
#[cfg(test)]
use crate::{
    X86_64_CONDITIONAL_BRANCH, X86_64_COPY_I64, X86_64_MICROSOFT_RETURN,
    X86_64_MICROSOFT_RETURN_UNIT, X86_64_SUBTRACT_I64, X86_64_SYSTEM_V_RETURN,
    X86_64_SYSTEM_V_RETURN_UNIT, x86_64_system_v_register_call_keys,
};

pub use crate::constraint_keys::X86_64SelectedAbi;
pub use crate::constraint_keys::x86_64_selected_constraint_keys;

pub(super) struct MachineEffectUnits {
    pub(super) rsp_view: register_model::RegisterViewId,
    units: std::sync::Arc<[register_model::RegisterUnitId]>,
    pub(super) condition_flags: crate::form_effects::UnitRange,
    pub(super) control_flags: crate::form_effects::UnitRange,
    pub(super) rip: crate::form_effects::UnitRange,
    pub(super) rsp: crate::form_effects::UnitRange,
    pub(super) rsp_rip: crate::form_effects::UnitRange,
    pub(super) condition_flags_rip: crate::form_effects::UnitRange,
    pub(super) mxcsr: crate::form_effects::UnitRange,
    pub(super) rax: crate::form_effects::UnitRange,
    pub(super) rdx_condition_flags: crate::form_effects::UnitRange,
    pub(super) xmm0_1: crate::form_effects::UnitRange,
    pub(super) xmm0_3: crate::form_effects::UnitRange,
    pub(super) xmm0_4: crate::form_effects::UnitRange,
    pub(super) xmm0_5: crate::form_effects::UnitRange,
    pub(super) ymm0_3: crate::form_effects::UnitRange,
    pub(super) ymm_high: crate::form_effects::UnitRange,
    pub(super) linux_syscall_key: register_model::RegisterConstraintKey,
    pub(super) sysv_foreign_key: register_model::RegisterConstraintKey,
    pub(super) ms_foreign_key: register_model::RegisterConstraintKey,
}

impl MachineEffectUnits {
    #[inline]
    pub(super) fn slice(
        &self,
        range: crate::form_effects::UnitRange,
    ) -> &[register_model::RegisterUnitId] {
        range.slice(&self.units)
    }
}

pub(super) fn cached_units() -> &'static MachineEffectUnits {
    static UNITS: std::sync::OnceLock<MachineEffectUnits> = std::sync::OnceLock::new();
    UNITS.get_or_init(|| {
        let mut pool = Vec::new();
        let mut push_vec = |source: Vec<register_model::RegisterUnitId>| {
            let start = u16::try_from(pool.len()).expect("x86-64 unit pool start fits in u16");
            let len = u16::try_from(source.len()).expect("x86-64 unit pool len fits in u16");
            pool.extend_from_slice(&source);
            crate::form_effects::UnitRange::from_parts(start, len)
        };
        let condition_flags = push_vec(units("condition_flags"));
        let control_flags = push_vec(units("control_flags"));
        let rip = push_vec(units("rip"));
        let rsp = push_vec(units("rsp"));
        let rsp_rip = push_vec(units_of(&["rsp", "rip"]));
        let condition_flags_rip = push_vec(units_of(&["condition_flags", "rip"]));
        let mxcsr = push_vec(units("mxcsr"));
        let rax = push_vec(units("rax"));
        let rdx_condition_flags = push_vec(units_of(&["rdx", "condition_flags"]));
        let xmm0_1 = push_vec(units_of(&["xmm0", "xmm1"]));
        let xmm0_3 = push_vec(units_of(&["xmm0", "xmm1", "xmm2", "xmm3"]));
        let xmm0_4 = push_vec(units_of(&["xmm0", "xmm1", "xmm2", "xmm3", "xmm4"]));
        let xmm0_5 = push_vec(units_of(&["xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5"]));
        let ymm0_3 = push_vec(units_of(&["ymm0", "ymm1", "ymm2", "ymm3"]));
        let ymm_high = push_vec(crate::register_model::ymm_high_units());
        MachineEffectUnits {
            rsp_view: view_of("rsp").id,
            units: std::sync::Arc::from(pool),
            condition_flags,
            control_flags,
            rip,
            rsp,
            rsp_rip,
            condition_flags_rip,
            mxcsr,
            rax,
            rdx_condition_flags,
            xmm0_1,
            xmm0_3,
            xmm0_4,
            xmm0_5,
            ymm0_3,
            ymm_high,
            linux_syscall_key: *crate::x86_64_linux_system_call_keys()
                .first()
                .expect("x86-64 linux syscall roster is non-empty"),
            sysv_foreign_key: *crate::x86_64_system_v_normalized_foreign_call_keys()
                .first()
                .expect("x86-64 system-v foreign call roster is non-empty"),
            ms_foreign_key: *crate::x86_64_microsoft_normalized_foreign_call_keys()
                .first()
                .expect("x86-64 microsoft foreign call roster is non-empty"),
        }
    })
}

pub fn x86_64_selected_abi(
    target: NativeTarget,
) -> Result<X86_64SelectedAbi, X86_64MachineEffectCatalogValidationError> {
    crate::constraint_keys::x86_64_selected_abi(target)
        .ok_or(X86_64MachineEffectCatalogValidationError::UnsupportedTargetAbi)
}

isa_machine_effect_catalog_plumbing!(
    X86_64MachineEffectCatalogValidationError,
    validate_x86_64_machine_effect_catalog,
    Architecture::X86_64,
    "x86-64",
    x86_64_machine_effect_catalog
);

pub fn x86_64_machine_effect_catalog(
    target: NativeTarget,
    constraints: &PreparedRegisterConstraintCatalog,
) -> Result<MachineEffectCatalog, X86_64MachineEffectCatalogValidationError> {
    if target.architecture != Architecture::X86_64
        || constraints.architecture() != Architecture::X86_64
    {
        return Err(X86_64MachineEffectCatalogValidationError::TargetArchitectureMismatch);
    }
    let selected_keys = x86_64_selected_constraint_keys(target)
        .ok_or(X86_64MachineEffectCatalogValidationError::UnsupportedTargetAbi)?;
    Ok(MachineEffectCatalog {
        target,
        register_constraints: constraints.identity(),
        selected_keys: selected_keys.clone(),
        declarations: selected_keys
            .declaration_keys()
            .into_iter()
            .map(|(semantic, constraint)| {
                if let Some(form) =
                    crate::form_effects::installed_interrupt::Form::from_semantic(semantic)
                {
                    return Ok(crate::form_effects::installed_interrupt::declaration(
                        form, constraint,
                    ));
                }
                if semantic == Semantic::MemoryFence {
                    return Ok(crate::form_effects::memory_fence::declaration(constraint));
                }
                if let Some(operation) = crate::form_effects::register_access::operation(semantic) {
                    return Ok(crate::form_effects::register_access::declaration(
                        operation, constraint,
                    ));
                }
                if semantic == Semantic::PortWrite {
                    return Ok(crate::form_effects::port_write::declaration(constraint));
                }
                if semantic == Semantic::AtomicFence {
                    return Ok(crate::form_effects::atomic_fence::declaration(constraint));
                }
                if semantic == Semantic::PrivilegedCrash {
                    return Ok(crate::form_effects::crash::privileged_declaration(
                        constraints.catalog().constraint(constraint).ok_or(
                            X86_64MachineEffectCatalogValidationError::TargetSemanticMismatch,
                        )?,
                    ));
                }
                if semantic == Semantic::Crash {
                    return Ok(crate::form_effects::crash::declaration(
                        constraints.catalog().constraint(constraint).ok_or(
                            X86_64MachineEffectCatalogValidationError::TargetSemanticMismatch,
                        )?,
                    ));
                }
                if let Semantic::FloatResultPolicy(form) = semantic {
                    return Ok(crate::form_effects::float_result_policy::declaration(
                        form, constraint,
                    ));
                }
                if let Semantic::NearestIeeeFloatArithmetic(form) = semantic {
                    return Ok(crate::form_effects::ieee_float_arithmetic::declaration(
                        form, constraint,
                    ));
                }
                if semantic == Semantic::HostedExitProcessI32 {
                    return crate::form_effects::hosted_exit_process::declaration(
                        target, constraint,
                    )
                    .map_err(|_| {
                        X86_64MachineEffectCatalogValidationError::TargetSemanticMismatch
                    });
                }
                if matches!(
                    semantic,
                    Semantic::SaveFloatingControl | Semantic::RestoreFloatingControl
                ) {
                    return Ok(crate::form_effects::floating_control::declaration(
                        semantic, constraint,
                    ));
                }
                if semantic == Semantic::HostedWriteByteI32 {
                    return Ok(crate::form_effects::hosted_write_byte::declaration(
                        target, constraint,
                    ));
                }
                Ok(if matches!(semantic, memory::declared_semantics!()) {
                    memory::declaration(semantic, constraint, constraints)
                } else if matches!(
                    semantic,
                    Semantic::CallScalar
                        | Semantic::CallAggregate
                        | Semantic::InvokeNoNormal
                        | Semantic::TailCall
                        | Semantic::NormalizedForeignCall
                ) {
                    scalar_call_declaration(semantic, constraint, constraints)
                } else if matches!(semantic, Semantic::ReturnAggregate | Semantic::ReturnScalar) {
                    let mut returned = declaration(Semantic::ReturnScalar, &selected_keys)?;
                    returned.semantic = semantic;
                    returned.constraint = constraint;
                    returned
                        .map_alternatives(|alternative| {
                            alternative.key.family = semantic.into();
                            Ok::<(), ()>(())
                        })
                        .expect("infallible alternative update");
                    returned
                } else {
                    declaration(semantic, &selected_keys)?
                })
            })
            .collect::<Result<Vec<_>, _>>()?,
    })
}

fn declaration(
    semantic: Semantic,
    keys: &SelectedConstraintKeys,
) -> Result<MachineEffectDeclaration, X86_64MachineEffectCatalogValidationError> {
    let always = |width| alternative(semantic, 0, MachineAlternativeApplicability::Always, width);
    #[allow(clippy::wildcard_enum_match_arm)] // Subset dispatch over 600+ variant ISA catalog enum.
    let alternatives = match semantic {
        Semantic::ExactDivideU64
        | Semantic::ExactRemainderU64
        | Semantic::MultiplyHighU64
        | Semantic::MultiplyHighI64
        | Semantic::WrappingRemainderI64
        | Semantic::WrappingDivideI64
        | Semantic::ExactDivideI64
        | Semantic::ExactRemainderI64
        | Semantic::SaturatingAdd(_)
        | Semantic::SaturatingSubtract(_)
        | Semantic::SaturatingDivide(_)
        | Semantic::SaturatingRemainder(_)
        | Semantic::SaturatingMultiply(_)
        | Semantic::TrappingInteger(_)
        | Semantic::Bmi1AndnI64
        | Semantic::Bmi1BlsrI64
        | Semantic::Bmi2BzhiU64
        | Semantic::BitwiseAndI64
        | Semantic::BitwiseOrI64
        | Semantic::BitwiseNotI64
        | Semantic::Bmi1TrailingZerosU64
        | Semantic::Bmi1TrailingZerosU32
        | Semantic::CountOnesU64
        | Semantic::CountOnesU32
        | Semantic::Sse42CountOnesU64
        | Semantic::Sse42CountOnesU32
        | Semantic::TrailingZerosU64
        | Semantic::TrailingZerosU32
        | Semantic::LeadingZerosU64
        | Semantic::LeadingZerosU32
        | Semantic::SwapBytesU64
        | Semantic::SwapBytesU32
        | Semantic::BitwiseXorI64
        | Semantic::ByteViewAddress
        | Semantic::AddShiftedLeftI64
        | Semantic::WrappingAddI64
        | Semantic::ExactAddI64 => {
            vec![always(size(semantic))?]
        }
        Semantic::ExactSubtractI64 | Semantic::WrappingSubtractI64 => binary_alias_ladder(
            semantic,
            [
                crate::encoder_resolved(2, Some(3)),
                Size::ExactBytes(3),
                Size::ExactBytes(6),
                Size::ExactBytes(6),
            ],
        )?,
        Semantic::ExactMultiplyI64 | Semantic::WrappingMultiplyI64 => binary_alias_ladder(
            semantic,
            [
                Size::ExactBytes(4),
                Size::ExactBytes(4),
                Size::ExactBytes(4),
                Size::ExactBytes(7),
            ],
        )?,
        Semantic::ConditionalBranchU64LessThan
        | Semantic::ConditionalBranchI64LessThan
        | Semantic::ConditionalBranchU64GreaterOrEqual
        | Semantic::ConditionalBranchI64GreaterOrEqual
        | Semantic::ConditionalBranchU64LessOrEqual
        | Semantic::ConditionalBranchU64GreaterThan => {
            vec![always(Size::ExactBytes(6))?]
        }
        Semantic::WrappingShiftLeftI64
        | Semantic::WrappingShiftRightI64
        | Semantic::WrappingShiftRightU64
        | Semantic::ExactShiftLeftI64
        | Semantic::ExactShiftRightI64
        | Semantic::ExactShiftRightU64 => {
            vec![always(Size::ExactBytes(6))?]
        }
        Semantic::MaterializeI64 => vec![
            always(size(semantic))?,
            // `xor reg32, reg32` zero materialization clobbers `condition_flags`, so it is
            // exposed as an opt-in alternative separate from flag-preserving `mov`.
            alternative(
                semantic,
                1,
                MachineAlternativeApplicability::OptimizationSelected {
                    optimization:
                        optimization_selections::Optimization::X86SelectXorZeroI64Materialization,
                },
                crate::encoder_resolved(2, Some(3)),
            )?,
        ],
        _ => vec![always(size(semantic))?],
    };
    Ok(MachineEffectDeclaration {
        semantic,
        constraint: keys
            .for_semantic(semantic)
            .ok_or(X86_64MachineEffectCatalogValidationError::TargetSemanticMismatch)?,
        memory: if matches!(semantic, Semantic::AtomicAccess(_)) {
            MachineMemoryEffect::AtomicPointerV1
        } else {
            MachineMemoryEffect::NoneV1
        },
        trap: if matches!(semantic, Semantic::TrappingInteger(_)) {
            MachineTrapBehavior::TrappingIntegerV1
        } else if matches!(semantic, Semantic::AtomicAccess(_)) {
            MachineTrapBehavior::MayArchitecturalFaultV1
        } else {
            MachineTrapBehavior::NeverV1
        },
        barrier: if matches!(
            semantic,
            Semantic::ConditionalBranchNonZero
                | Semantic::ConditionalBranchZero
                | Semantic::ConditionalBranchU64LessThan
                | Semantic::ConditionalBranchI64LessThan
                | Semantic::ConditionalBranchU64GreaterOrEqual
                | Semantic::ConditionalBranchI64GreaterOrEqual
                | Semantic::ConditionalBranchU64LessOrEqual
                | Semantic::ConditionalBranchU64GreaterThan
                | Semantic::ReturnScalar
                | Semantic::ReturnAggregate
                | Semantic::Jump
                | Semantic::ReturnUnit
        ) {
            MachineBarrier::ControlFlow
        } else if matches!(
            semantic,
            Semantic::TrappingInteger(_) | Semantic::AtomicAccess(_)
        ) {
            MachineBarrier::ExternalEffect
        } else {
            MachineBarrier::None
        },
        call: MachineCallEffect::NoneV1,
        cleanup: MachineCleanupEffect::NoneV1,
        alternatives: alternatives.into_iter().map(std::sync::Arc::new).collect(),
    })
}

// Two-address x86-64 ops (`sub`, `imul`) need four mutually exclusive aliasing
// tiers so the encoder can avoid clobbering a live input or emit a shorter form
// when `result` already aliases one or both operands.
fn binary_alias_ladder(
    semantic: Semantic,
    sizes: [Size; 4],
) -> Result<Vec<MachineAlternative>, X86_64MachineEffectCatalogValidationError> {
    Ok(vec![
        alternative(
            semantic,
            0,
            MachineAlternativeApplicability::ResultAliasesOperands {
                result: 2,
                left: 0,
                right: 1,
            },
            sizes[0],
        )?,
        alternative(
            semantic,
            1,
            MachineAlternativeApplicability::ResultAliasesOperandAndDistinctFromOperand {
                result: 2,
                aliased_operand: 0,
                distinct_operand: 1,
            },
            sizes[1],
        )?,
        alternative(
            semantic,
            2,
            MachineAlternativeApplicability::ResultAliasesOperandAndDistinctFromOperand {
                result: 2,
                aliased_operand: 1,
                distinct_operand: 0,
            },
            sizes[2],
        )?,
        alternative(
            semantic,
            3,
            MachineAlternativeApplicability::ResultDistinctFromOperands {
                result: 2,
                left: 0,
                right: 1,
            },
            sizes[3],
        )?,
    ])
}

fn alternative(
    semantic: Semantic,
    variant: u32,
    applicability: MachineAlternativeApplicability,
    size: Size,
) -> Result<MachineAlternative, X86_64MachineEffectCatalogValidationError> {
    Ok(MachineAlternative {
        key: MachineAlternativeKey {
            family: semantic.into(),
            variant,
        },
        applicability,
        size,
        latency: MachineLatencyKnowledge::StableBaselineUnavailable,
        encoded: encoded_effects(semantic, variant)?,
    })
}

/// Classifies operands and implicit effects together: a new semantic must choose both.
fn encoded_effects(
    semantic: Semantic,
    variant: u32,
) -> Result<MachineEncodedEffects, X86_64MachineEffectCatalogValidationError> {
    let cached = cached_units();
    let plain = MachineEncodedEffects::fallthrough_v1;
    let clobber_flags = |reads, writes| {
        let mut effects = plain(reads, writes);
        effects.implicit_unit_clobbers = cached.slice(cached.condition_flags).to_vec();
        effects
    };
    Ok(match semantic {
        Semantic::Crash => MachineEncodedEffects::crash_v1(cached.slice(cached.rip)),
        Semantic::PrivilegedCrash => MachineEncodedEffects::privileged_stop_v1(
            cached.slice(cached.rip),
            cached.slice(cached.control_flags),
        ),
        Semantic::TrappingInteger(form) => TrappingShape::of(form).encoded_effects(),
        Semantic::NearestIeeeFloatArithmetic(form) => {
            crate::form_effects::ieee_float_arithmetic::effects(form)
        }
        Semantic::ScalarFloatBinaryReg => {
            let mut effects = plain(vec![0, 1], vec![2]);
            effects.implicit_unit_uses = cached.slice(cached.mxcsr).to_vec();
            effects
        }
        Semantic::ScalarFloatUnaryReg => {
            let mut effects = plain(vec![0], vec![1]);
            effects.implicit_unit_uses = cached.slice(cached.mxcsr).to_vec();
            effects
        }
        Semantic::ScalarFloatCompareReg => {
            let mut effects = plain(vec![0, 1], vec![2]);
            effects.implicit_unit_uses = cached.slice(cached.mxcsr).to_vec();
            effects.implicit_unit_clobbers = cached.slice(cached.condition_flags).to_vec();
            effects
        }
        Semantic::MaterializeScalarFloatImmediate => plain(vec![], vec![0]),
        Semantic::ScalarFloatCompareFlags => {
            let mut effects = plain(vec![0, 1], vec![]);
            effects.implicit_unit_uses = cached.slice(cached.mxcsr).to_vec();
            effects.implicit_unit_defs = cached.slice(cached.condition_flags).to_vec();
            effects
        }
        Semantic::CopyFloat64 => plain(vec![0], vec![1]),
        Semantic::VZeroUpper => {
            let mut effects = plain(vec![], vec![]);
            effects.implicit_unit_clobbers = cached.slice(cached.ymm_high).to_vec();
            effects
        }
        Semantic::Vpternlogd128
        | Semantic::Vpternlogd256
        | Semantic::Vpternlogd512
        | Semantic::PackedFmaF32x16
        | Semantic::PackedUsdotAddU8I8x64ToI32x16
        | Semantic::PackedFmaF32x8Reg => plain(vec![0, 1, 2], vec![3]),
        Semantic::PackedAvxVnniDotAddU8I8x32Reg => plain(vec![0, 1, 2], vec![3]),
        Semantic::PackedSdotAddI8x32ToI32x8Reg | Semantic::PackedUsdotAddU8I8x32ToI32x8Reg => {
            plain(vec![0, 1, 2], vec![3, 4, 5])
        }
        Semantic::PackedConvertF16x8ToF32x8Reg | Semantic::PackedConvertF32x8ToF16x8Reg => {
            plain(vec![0], vec![1])
        }
        Semantic::PackedHsumF32x8ToF32Reg => {
            let mut effects = plain(vec![0], vec![1]);
            effects.implicit_unit_clobbers = cached.slice(cached.xmm0_1).to_vec();
            effects
        }
        Semantic::PackedConvertI32x8ToF32x8Reg => plain(vec![0], vec![1]),
        Semantic::PackedConvertF32x8ToI32x8SaturatingReg => {
            let mut effects = plain(vec![0], vec![1]);
            effects.implicit_unit_clobbers = cached.slice(cached.ymm0_3).to_vec();
            effects
        }
        Semantic::PackedMinF32x8Reg | Semantic::PackedMaxF32x8Reg => {
            let mut effects = plain(vec![0, 1], vec![2]);
            effects.implicit_unit_clobbers = cached.slice(cached.ymm0_3).to_vec();
            effects
        }
        Semantic::FloatResultPolicy(form) => {
            crate::form_effects::float_result_policy::effects(form)
        }
        Semantic::AtomicAccess(form) => crate::form_effects::atomic::effects(form),
        Semantic::InstalledInterruptCpuCheck
        | Semantic::InstalledInterruptTaskCommit
        | Semantic::InstalledInterruptTablePublication => {
            let form = crate::form_effects::installed_interrupt::Form::from_semantic(semantic)
                .ok_or(X86_64MachineEffectCatalogValidationError::TargetSemanticMismatch)?;
            crate::form_effects::installed_interrupt::effects(form)
        }
        Semantic::PortRegisterRead
        | Semantic::PortRegisterWrite
        | Semantic::ModelSpecificRead
        | Semantic::ModelSpecificWrite
        | Semantic::ProcessorHalt
        | Semantic::SwapGsBase
        | Semantic::CpuFeatureProbe
        | Semantic::TimeStampCounterRead
        | Semantic::SoftwareInterrupt
        | Semantic::InterruptControl
        | Semantic::ControlRegisterRead
        | Semantic::ControlRegisterWrite
        | Semantic::TaskRegisterActivate
        | Semantic::TaskRegisterRead
        | Semantic::CodeSegmentReload
        | Semantic::DataSegmentReload
        | Semantic::SegmentSelectorRead
        | Semantic::GlobalDescriptorTableLoad
        | Semantic::GlobalDescriptorTableStore
        | Semantic::FxStateSave
        | Semantic::FxStateRestore
        | Semantic::PrivilegeInterruptReturn
        | Semantic::PrivilegeInterruptReturnFullContext
        | Semantic::PrivilegeSystemReturn
        | Semantic::PrivilegeSystemReturnFullContext
        | Semantic::SystemRegisterRead
        | Semantic::SystemRegisterWrite => {
            let operation = crate::form_effects::register_access::operation(semantic)
                .ok_or(X86_64MachineEffectCatalogValidationError::TargetSemanticMismatch)?;
            crate::form_effects::register_access::effects(operation)
        }
        Semantic::PortWrite => crate::form_effects::port_write::effects(),
        Semantic::MemoryFence => MachineEncodedEffects::catalog_fence_v1(),
        Semantic::CpuPause => MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new()),
        Semantic::PrefetchRead => MachineEncodedEffects::fallthrough_v1(vec![0], Vec::new()),
        Semantic::AtomicFence => MachineEncodedEffects::atomic_fence_v1(),
        Semantic::CompareI64Zero | Semantic::CompareI64Immediate | Semantic::CompareI64 => {
            let reads = if semantic == Semantic::CompareI64 {
                vec![0, 1]
            } else {
                vec![0]
            };
            let mut effects = plain(reads, vec![]);
            effects.implicit_unit_defs = cached.slice(cached.condition_flags).to_vec();
            effects
        }
        Semantic::MaterializeBooleanEqual
        | Semantic::MaterializeBooleanNotEqual
        | Semantic::MaterializeBooleanU64LessThan
        | Semantic::MaterializeBooleanI64LessThan
        | Semantic::MaterializeBooleanU64LessOrEqual
        | Semantic::MaterializeBooleanI64LessOrEqual => {
            let mut effects = plain(vec![], vec![0]);
            effects.implicit_unit_uses = cached.slice(cached.condition_flags).to_vec();
            effects
        }
        Semantic::CountOnesU64 | Semantic::CountOnesU32 => {
            let mut effects = plain(vec![0], vec![1]);
            let mut clobbers = units("rax");
            clobbers.extend(units("rcx"));
            clobbers.extend(units("rdx"));
            clobbers.extend(cached.slice(cached.condition_flags).iter().copied());
            clobbers.sort_unstable();
            clobbers.dedup();
            effects.implicit_unit_clobbers = clobbers;
            effects
        }
        Semantic::ExtendIntegerWord
        | Semantic::Bmi1TrailingZerosU64
        | Semantic::Bmi1TrailingZerosU32
        | Semantic::Bmi1BlsrI64
        | Semantic::Sse42CountOnesU64
        | Semantic::Sse42CountOnesU32
        | Semantic::TrailingZerosU64
        | Semantic::TrailingZerosU32
        | Semantic::LeadingZerosU64
        | Semantic::LeadingZerosU32
        | Semantic::ShiftLeftI64Immediate
        | Semantic::ShiftRightU64Immediate
        | Semantic::ShiftRightI64Immediate
        | Semantic::RotateRightI64Immediate
        | Semantic::RotateRightI32Immediate
        | Semantic::BitwiseAndI64Mask
        | Semantic::ExactMultiplyI64Immediate
        | Semantic::WrappingMultiplyI64Immediate
        | Semantic::BitwiseAndI64Immediate
        | Semantic::BitwiseOrI64Immediate
        | Semantic::BitwiseXorI64Immediate => clobber_flags(vec![0], vec![1]),
        Semantic::MaterializeI64 if variant == 1 => clobber_flags(vec![], vec![0]),
        Semantic::MaterializeI64
        | Semantic::ImageAddress
        | Semantic::PackedMaterializeZero
        | Semantic::PackedMaterializeZero256
        | Semantic::PackedMaterializeZero512 => plain(vec![], vec![0]),
        Semantic::Float32ToBits
        | Semantic::Float64ToBits
        | Semantic::BitsToFloat32
        | Semantic::BitsToFloat64
        | Semantic::PackedCopy128Reg
        | Semantic::PackedIntegerUnary512
        | Semantic::PackedExtract256Of512Reg
        | Semantic::PackedWidenU8x32ToI16x32Reg
        | Semantic::PackedBroadcastGpr512
        | Semantic::PackedCopy512Reg
        | Semantic::PackedCopy256Reg
        | Semantic::PackedSplatF32x8Reg
        | Semantic::PackedSraI16x16Reg
        | Semantic::PackedSraI32x8Reg
        | Semantic::PackedSllI32x8Reg
        | Semantic::PackedSrlI32x8Reg
        | Semantic::PackedSllI16x16Reg
        | Semantic::PackedSrlI16x16Reg
        | Semantic::PackedSseUnary128Reg
        | Semantic::PackedAbsI8x32Reg
        | Semantic::PackedAbsI16x16Reg
        | Semantic::PackedAbsI32x8Reg
        | Semantic::PackedWidenU8x16ToI16x16Reg
        | Semantic::PackedWidenI16x8ToI32x8Reg
        | Semantic::PackedWidenU8x8ToI32x8Reg
        | Semantic::PackedWidenLowInLanesU8x32Reg
        | Semantic::PackedExtractLow128Of256Reg
        | Semantic::PackedExtractHigh128Of256Reg
        | Semantic::PackedWidenHighInLanesU8x32Reg
        | Semantic::PackedFromGpr64ZeroExtend
        | Semantic::PackedNarrowI32x4ToI16x4WrappingReg
        | Semantic::PackedBroadcastGpr
        | Semantic::PackedBroadcastGpr256
        | Semantic::PackedToGpr64
        | Semantic::PackedHighToGpr64
        | Semantic::PackedLaneToGpr
        | Semantic::PackedMovemaskU8x16Reg
        | Semantic::PackedMovemaskU8x32Reg
        | Semantic::PackedMovemaskU32x4Reg
        | Semantic::PackedMovemaskU64x2Reg
        | Semantic::PackedShiftRightArithmeticI16x8Reg
        | Semantic::PackedWidenU8x8ToI16x8Reg
        | Semantic::PackedNarrowI16x8ToU8x8SaturatingReg
        | Semantic::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg
        | Semantic::PackedAbsI16x8Reg
        | Semantic::PackedAbsI8x16Reg
        | Semantic::PackedAbsI32x4Reg
        | Semantic::PackedSqrtF32x4Reg
        | Semantic::PackedSqrtF64x2Reg
        | Semantic::PackedConvertI32x4ToF32x4Reg
        | Semantic::PackedConvertF16x4ToF32x4Reg
        | Semantic::PackedConvertF32x4ToF16x4Reg
        | Semantic::CopyI64
        | Semantic::ZeroExtendU8
        | Semantic::ZeroExtendU16
        | Semantic::SignExtendI8
        | Semantic::SignExtendI16
        | Semantic::SignExtendI32
        | Semantic::ZeroExtendU32
        | Semantic::BitwiseNotI64
        | Semantic::SwapBytesU64
        | Semantic::SwapBytesU32
        | Semantic::ExactAddI64Immediate
        | Semantic::ExactSubtractI64Immediate
        | Semantic::WrappingAddI64Immediate
        | Semantic::WrappingSubtractI64Immediate => plain(vec![0], vec![1]),
        Semantic::ByteViewAddress
        | Semantic::AddShiftedLeftI64
        | Semantic::WrappingAddI64
        | Semantic::ExactAddI64
        | Semantic::PackedFromGpr64Pair
        | Semantic::PackedAddI16x8Reg
        | Semantic::PackedSubI16x8Reg
        | Semantic::PackedShuffleI16x8Reg
        | Semantic::PackedAddU8x16Reg
        | Semantic::PackedUnpackLowBytesU8x16Reg
        | Semantic::PackedUnpackHighBytesU8x16Reg
        | Semantic::PackedMinI16x8Reg
        | Semantic::PackedCmpGtI16x8Reg
        | Semantic::PackedBitAndI16x8Reg
        | Semantic::PackedBitAndNotI16x8Reg
        | Semantic::PackedAddU32x4Reg
        | Semantic::PackedBitXorU64x2Reg
        | Semantic::PackedAddF32x4Reg
        | Semantic::PackedAlignRightBytesU8x32Reg
        | Semantic::PackedPermute2x128I16x16Reg
        | Semantic::PackedIntegerBinary512
        | Semantic::PackedInsertHigh256Of512Reg
        | Semantic::PackedVexShiftLeftUniformI16x8Reg
        | Semantic::PackedAddF32x16
        | Semantic::PackedMulF32x16
        | Semantic::PackedAddF32x8Reg
        | Semantic::PackedSubF32x8Reg
        | Semantic::PackedMulF32x8Reg
        | Semantic::PackedAddI16x16Reg
        | Semantic::PackedMinI16x16Reg
        | Semantic::PackedSadU8x32Reg
        | Semantic::PackedMinU16x16Reg
        | Semantic::PackedMaxU16x16Reg
        | Semantic::PackedMinU32x8Reg
        | Semantic::PackedMaxU32x8Reg
        | Semantic::PackedMaxI16x16Reg
        | Semantic::PackedCmpGtI16x16Reg
        | Semantic::PackedCmpF32x8Reg
        | Semantic::PackedAndNotU8x32Reg
        | Semantic::PackedSubI16x16Reg
        | Semantic::PackedMulI16x16Reg
        | Semantic::PackedMulHighI16x16Reg
        | Semantic::PackedMulAddBytesU8I8SatToI16x16Reg
        | Semantic::PackedUnpackLowBytesU8x32Reg
        | Semantic::PackedUnpackHighBytesU8x32Reg
        | Semantic::PackedMaddI16x16ToI32x8Reg
        | Semantic::PackedAddI32x8Reg
        | Semantic::PackedSubI32x8Reg
        | Semantic::PackedAddU8x32Reg
        | Semantic::PackedSubU8x32Reg
        | Semantic::PackedSaturatingAddU8x32Reg
        | Semantic::PackedSaturatingSubU8x32Reg
        | Semantic::PackedSaturatingAddI16x16Reg
        | Semantic::PackedSaturatingSubI16x16Reg
        | Semantic::PackedXorU8x32Reg
        | Semantic::PackedAndU8x32Reg
        | Semantic::PackedOrU8x32Reg
        | Semantic::PackedSaturatingAddI8x32Reg
        | Semantic::PackedSaturatingAddU16x16Reg
        | Semantic::PackedSaturatingSubU16x16Reg
        | Semantic::PackedCmpEqI16x16Reg
        | Semantic::PackedAddI64x4Reg
        | Semantic::PackedSubI64x4Reg
        | Semantic::PackedCmpEqI64x4Reg
        | Semantic::PackedCmpGtI64x4Reg
        | Semantic::PackedSaturatingSubI8x32Reg
        | Semantic::PackedMinI8x32Reg
        | Semantic::PackedMaxI8x32Reg
        | Semantic::PackedCmpGtI8x32Reg
        | Semantic::PackedMinU8x32Reg
        | Semantic::PackedShuffleBytesU8x32Reg
        | Semantic::PackedMaxU8x32Reg
        | Semantic::PackedEqualU8x32Reg
        | Semantic::PackedUnpackLowWordsI16x16Reg
        | Semantic::PackedUnpackHighWordsI16x16Reg
        | Semantic::PackedPackInLanesI32x8ToI16x16Reg
        | Semantic::PackedUnpackLowDoublewordsI16x16Reg
        | Semantic::PackedUnpackHighDoublewordsI16x16Reg
        | Semantic::PackedUnpackLowQuadwordsI16x16Reg
        | Semantic::PackedUnpackHighQuadwordsI16x16Reg
        | Semantic::PackedNarrowPairInLanesI16x16ToU8x32Reg
        | Semantic::PackedBlendHalvesI256Reg
        | Semantic::PackedInsertHigh128Of256Reg
        | Semantic::PackedMulI32x8Reg
        | Semantic::PackedMinI32x8Reg
        | Semantic::PackedMaxI32x8Reg
        | Semantic::PackedPermuteVarI32x8Reg
        | Semantic::PackedPackI32x8ToI16x16Reg
        | Semantic::PackedNarrowI16x16ToU8x32Reg
        | Semantic::PackedCmpEqU8x16Reg
        | Semantic::PackedCmpGtI8x16Reg
        | Semantic::PackedBitAndU8x16Reg
        | Semantic::PackedBitAndU32x4Reg
        | Semantic::PackedBitAndNotU32x4Reg
        | Semantic::PackedBitXorU32x4Reg
        | Semantic::PackedBitOrU32x4Reg
        | Semantic::PackedSubU8x16Reg
        | Semantic::PackedMinU8x16Reg
        | Semantic::PackedMaxU8x16Reg
        | Semantic::PackedCmpEqU32x4Reg
        | Semantic::PackedCmpGtI32x4Reg
        | Semantic::PackedDivF32x4Reg
        | Semantic::PackedAddF64x2Reg
        | Semantic::PackedSubF64x2Reg
        | Semantic::PackedMulF64x2Reg
        | Semantic::PackedDivF64x2Reg
        | Semantic::PackedCmpEqF32x4Reg
        | Semantic::PackedCmpLtF32x4Reg
        | Semantic::PackedCmpLeF32x4Reg
        | Semantic::PackedCmpEqF64x2Reg
        | Semantic::PackedCmpLtF64x2Reg
        | Semantic::PackedCmpLeF64x2Reg
        | Semantic::PackedMulHighI16x8Reg
        | Semantic::PackedAddU64x2Reg
        | Semantic::PackedSubU64x2Reg
        | Semantic::PackedMaxI16x8Reg
        | Semantic::PackedCmpEqI16x8Reg
        | Semantic::PackedSaturatingAddU8x16Reg
        | Semantic::PackedSaturatingSubU8x16Reg
        | Semantic::PackedSaturatingAddI8x16Reg
        | Semantic::PackedSaturatingSubI8x16Reg
        | Semantic::PackedSaturatingAddI16x8Reg
        | Semantic::PackedSaturatingSubI16x8Reg
        | Semantic::PackedSaturatingAddU16x8Reg
        | Semantic::PackedSaturatingSubU16x8Reg
        | Semantic::PackedMinI8x16Reg
        | Semantic::PackedMaxI8x16Reg
        | Semantic::PackedMinU16x8Reg
        | Semantic::PackedMaxU16x8Reg
        | Semantic::PackedMinI32x4Reg
        | Semantic::PackedMaxI32x4Reg
        | Semantic::PackedMinU32x4Reg
        | Semantic::PackedMaxU32x4Reg
        | Semantic::PackedAvgU8x16Reg
        | Semantic::PackedAvgU16x8Reg
        | Semantic::PackedMulHighU16x8Reg
        | Semantic::PackedMulAddWordsToI32x4Reg
        | Semantic::PackedMulAddBytesU8I8SatToI16x8Reg
        | Semantic::PackedCmpEqU64x2Reg
        | Semantic::PackedCmpGtI64x2Reg
        | Semantic::PackedSubF32x4Reg
        | Semantic::PackedMulF32x4Reg => plain(vec![0, 1], vec![2]),
        Semantic::PackedUdotU8x16ToU32x4Reg => {
            let mut effects = plain(vec![0, 1], vec![2]);
            effects.implicit_unit_clobbers = cached.slice(cached.xmm0_4).to_vec();
            effects
        }
        Semantic::PackedClmulStepU64x2Reg => {
            let mut effects = plain(vec![0, 1], vec![2]);
            effects.implicit_unit_clobbers = cached.slice(cached.xmm0_1).to_vec();
            effects
        }
        Semantic::PackedConcatU8x8Reg => plain(vec![0, 1], vec![2]),
        Semantic::PackedShuffleGeneralI16x8Reg => {
            let mut effects = plain(vec![0, 1], vec![2]);
            effects.implicit_unit_clobbers = cached.slice(cached.rax).to_vec();
            effects
        }
        Semantic::PackedClmulXorU64x2Reg
        | Semantic::PackedTableLookup2U8x16Reg
        | Semantic::PackedUdotAddU8x16ToU32x4Reg
        | Semantic::PackedSdotAddI8x16ToI32x4Reg
        | Semantic::PackedUsdotAddU8I8x16ToI32x4Reg => {
            let mut effects = plain(vec![0, 1, 2], vec![3]);
            effects.implicit_unit_clobbers = cached.slice(cached.xmm0_5).to_vec();
            effects
        }
        Semantic::PackedBitSelectI16x8Reg => {
            let mut effects = plain(vec![0, 1, 2], vec![3]);
            effects.implicit_unit_clobbers = cached.slice(cached.xmm0_4).to_vec();
            effects
        }
        Semantic::PackedFmaF32x4Reg
        | Semantic::PackedFmaF64x2Reg
        | Semantic::PackedMulSubI32x4Reg
        | Semantic::PackedMulAddI32x4Reg => plain(vec![0, 1, 2], vec![3]),
        Semantic::PackedMulAddI16x8Reg
        | Semantic::PackedMulSubI16x8Reg
        | Semantic::PackedWidenMulAddU8x8ToU16x8Reg => {
            let mut effects = plain(vec![0, 1, 2], vec![3]);
            effects.implicit_unit_clobbers = cached.slice(cached.xmm0_3).to_vec();
            effects
        }
        Semantic::PackedAbsDiffI16x8Reg
        | Semantic::PackedMulHighRoundScaleI16x8Reg
        | Semantic::PackedWidenAddU8x8ToI16x8Reg
        | Semantic::PackedWidenAddHighU8x16ToI16x8Reg
        | Semantic::PackedWidenMulU8x8ToU16x8Reg => {
            let mut effects = plain(vec![0, 1], vec![2]);
            effects.implicit_unit_clobbers = cached.slice(cached.xmm0_3).to_vec();
            effects
        }
        Semantic::PackedMulHighRoundScaleI16x16Reg | Semantic::PackedAbsDiffI16x16Reg => {
            let mut effects = plain(vec![0, 1], vec![2]);
            effects.implicit_unit_clobbers = cached.slice(cached.ymm0_3).to_vec();
            effects
        }
        Semantic::PackedMulI16x8Reg
        | Semantic::PackedTblU8x16Reg
        | Semantic::PackedTblU8x16RawReg
        | Semantic::PackedMulHighRoundScaleI16x8RawReg
        | Semantic::PackedMulHighRoundScaleI16x16RawReg
        | Semantic::PackedAlignRightBytesU8x16Reg
        | Semantic::PackedBitOrU8x16Reg
        | Semantic::PackedMulI32x4Reg
        | Semantic::PackedSubI32x4Reg
        | Semantic::PackedPackI32x4PairToI16x8SaturatingReg
        | Semantic::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg
        | Semantic::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg
        | Semantic::PackedNarrowPairI16x8ToU8x16SaturatingReg => plain(vec![0, 1], vec![2]),
        Semantic::PackedShiftRightArithmeticI32x4Reg
        | Semantic::PackedSanitizeTblIndicesU8x16Reg
        | Semantic::PackedShiftLeftU32x4Reg
        | Semantic::PackedShiftRightLogicalU32x4Reg
        | Semantic::PackedShiftLeftI16x8Reg
        | Semantic::PackedShiftRightLogicalI16x8Reg
        | Semantic::PackedShiftLeftU64x2Reg
        | Semantic::PackedShiftRightLogicalU64x2Reg
        | Semantic::PackedShiftLeftBytesU8x16Reg
        | Semantic::PackedShiftRightBytesU8x16Reg
        | Semantic::PackedShuffleU32x4Reg
        | Semantic::PackedWidenLowI16x8ToI32x4Reg
        | Semantic::PackedWidenHighI16x8ToI32x4Reg
        | Semantic::PackedWidenI16x4ToI32x4Reg
        | Semantic::PackedWidenDupU8x4ToI16x8Reg
        | Semantic::PackedNarrowI32x4ToI16x4SaturatingReg => plain(vec![0], vec![1]),
        Semantic::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg => {
            let mut effects = plain(vec![0, 1], vec![2]);
            effects.implicit_unit_clobbers = cached.slice(cached.xmm0_1).to_vec();
            effects
        }
        Semantic::PackedRoundingShiftRightArithmeticI32x4Reg | Semantic::PackedNegF32x4Reg => {
            let mut effects = plain(vec![0], vec![1]);
            effects.implicit_unit_clobbers = cached.slice(cached.xmm0_1).to_vec();
            effects
        }
        Semantic::PackedBitSelectF32x4Reg => {
            let mut effects = plain(vec![0, 1, 2], vec![3]);
            effects.implicit_unit_clobbers = cached.slice(cached.xmm0_1).to_vec();
            effects
        }
        Semantic::PackedConvertF32x4ToI32x4SaturatingReg
        | Semantic::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg
        | Semantic::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg
        | Semantic::PackedAbsF32x4Reg
        | Semantic::PackedAbsF64x2Reg
        | Semantic::PackedNegF64x2Reg
        | Semantic::PackedReduceIntReg
        | Semantic::PackedReduceFloatReg => {
            let mut effects = plain(vec![0], vec![1]);
            effects.implicit_unit_clobbers = cached.slice(cached.xmm0_3).to_vec();
            effects
        }
        Semantic::PackedMinF32x4Reg
        | Semantic::PackedMaxF32x4Reg
        | Semantic::PackedMinF64x2Reg
        | Semantic::PackedMaxF64x2Reg
        | Semantic::PackedCmpGeU16x8Reg
        | Semantic::PackedCmpGtU16x8Reg
        | Semantic::PackedSubHalvingU16x8Reg => {
            let mut effects = plain(vec![0, 1], vec![2]);
            effects.implicit_unit_clobbers = cached.slice(cached.xmm0_3).to_vec();
            effects
        }
        Semantic::PackedShiftLeftUniformI16x8Reg
        | Semantic::PackedSseBinary128Reg
        | Semantic::Bmi2WrappingShiftI64
        | Semantic::Bmi2ExactShiftI64 => plain(vec![0, 1], vec![2]),
        Semantic::PackedSseMaterializeZero => plain(vec![], vec![0]),
        Semantic::PackedShiftLanesI16x8Reg | Semantic::PackedShiftLanesU16x8Reg => {
            let mut effects = plain(vec![0, 1], vec![2]);
            effects.implicit_unit_clobbers = cached.slice(cached.xmm0_5).to_vec();
            effects
        }
        Semantic::ExactDivideU64 => {
            let mut effects = clobber_flags(vec![0, 1, 3], vec![2]);
            effects.implicit_unit_clobbers = cached.slice(cached.rdx_condition_flags).to_vec();
            effects.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
            effects
        }
        Semantic::MultiplyHighU64 | Semantic::MultiplyHighI64 => {
            clobber_flags(vec![0, 1], vec![2, 3])
        }
        Semantic::WrappingRemainderI64
        | Semantic::ExactRemainderU64
        | Semantic::WrappingDivideI64
        | Semantic::ExactDivideI64
        | Semantic::ExactRemainderI64 => {
            let mut effects = clobber_flags(vec![0, 1], vec![2, 3]);
            effects.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
            effects
        }
        Semantic::SaturatingAdd(carrier)
        | Semantic::SaturatingSubtract(carrier)
        | Semantic::SaturatingDivide(carrier)
        | Semantic::SaturatingRemainder(carrier)
        | Semantic::SaturatingMultiply(carrier) => {
            let (reads, writes) = saturating_form(semantic, carrier).operand_reads_and_writes();
            let mut effects = clobber_flags(reads, writes);
            if matches!(
                semantic,
                Semantic::SaturatingDivide(_) | Semantic::SaturatingRemainder(_)
            ) {
                effects.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
            }
            if matches!(semantic, Semantic::SaturatingDivide(_)) {
                effects.implicit_unit_clobbers = cached.slice(cached.rdx_condition_flags).to_vec();
            }
            effects
        }
        // Variant 0 (`result == left == right`) lowers `x - x` to `xor dst, dst`,
        // which has no true input dependency and only writes operand 2 while clobbering flags.
        Semantic::ExactSubtractI64 | Semantic::WrappingSubtractI64 if variant == 0 => {
            clobber_flags(vec![], vec![2])
        }
        Semantic::WrappingShiftLeftI64
        | Semantic::WrappingShiftRightI64
        | Semantic::WrappingShiftRightU64
        | Semantic::ExactShiftLeftI64
        | Semantic::ExactShiftRightI64
        | Semantic::ExactShiftRightU64
        | Semantic::Bmi1AndnI64
        | Semantic::Bmi2BzhiU64
        | Semantic::BitwiseAndI64
        | Semantic::BitwiseOrI64
        | Semantic::BitwiseXorI64
        | Semantic::ExactSubtractI64
        | Semantic::WrappingSubtractI64
        | Semantic::ExactMultiplyI64
        | Semantic::WrappingMultiplyI64 => clobber_flags(vec![0, 1], vec![2]),
        Semantic::Jump
        | Semantic::ConditionalBranchNonZero
        | Semantic::ConditionalBranchZero
        | Semantic::ConditionalBranchU64LessThan
        | Semantic::ConditionalBranchI64LessThan
        | Semantic::ConditionalBranchU64GreaterOrEqual
        | Semantic::ConditionalBranchI64GreaterOrEqual
        | Semantic::ConditionalBranchU64LessOrEqual
        | Semantic::ConditionalBranchU64GreaterThan => {
            let mut effects = plain(vec![], vec![]);
            effects.implicit_unit_uses = if semantic == Semantic::Jump {
                cached.slice(cached.rip).to_vec()
            } else {
                cached.slice(cached.condition_flags_rip).to_vec()
            };
            effects.implicit_unit_defs = cached.slice(cached.rip).to_vec();
            effects.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
            effects.control = if semantic == Semantic::Jump {
                MachineEncodedControlEffect::UnconditionalRelativeBranchV1
            } else {
                MachineEncodedControlEffect::ConditionalRelativeBranchV1
            };
            effects
        }
        Semantic::ReturnScalar | Semantic::ReturnAggregate | Semantic::ReturnUnit => {
            let stack_pointer = cached.rsp_view;
            let mut effects = plain(vec![], vec![]);
            effects.implicit_unit_uses = cached.slice(cached.rsp).to_vec();
            effects.implicit_unit_defs = cached.slice(cached.rsp_rip).to_vec();
            effects.memory = MachineEncodedMemoryEffect::ReadActivationStackV1 {
                stack_pointer,
                byte_count: 8,
            };
            effects.stack = MachineEncodedStackEffect::PopBytesV1 {
                stack_pointer,
                byte_count: 8,
            };
            effects.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
            effects.control = MachineEncodedControlEffect::ReturnFromActivationStackV1;
            effects
        }
        Semantic::SelectI64 => {
            let mut effects = plain(vec![0, 1], vec![2]);
            effects.implicit_unit_uses = cached.slice(cached.condition_flags).to_vec();
            effects
        }
        // These forms need their declaration's exact memory or call context.
        Semantic::CallScalar
        | Semantic::InvokeNoNormal
        | Semantic::TailCall
        | Semantic::CallAggregate
        | Semantic::NormalizedForeignCall
        | Semantic::HostedExitProcessI32
        | Semantic::SaveFloatingControl
        | Semantic::RestoreFloatingControl
        | Semantic::HostedWriteByteI32
        | Semantic::Float64ToVector128
        | Semantic::Vector128ToFloat64
        | Semantic::BranchIfNonZeroI64
        | Semantic::BranchIfZeroI64
        | Semantic::MultiplyAddI64
        | Semantic::CompareShiftedI64
        | Semantic::CompareShiftedI32
        | Semantic::TestShiftedI64
        | Semantic::TestShiftedI32
        | Semantic::ShiftedAluI32
        | Semantic::ShiftedAluI64
        | Semantic::ExtractBitsU64
        | Semantic::ConditionalCompareI64
        | Semantic::ConditionalCompareI64Immediate
        | Semantic::Load64Pair
        | Semantic::Store64Pair
        | Semantic::PackedLoad128Pair
        | Semantic::PackedStore128Pair
        | Semantic::PackedStore128Streaming
        | Semantic::PackedWidenHighU8x16ToI16x8Reg
        | Semantic::PackedWidenMulHighU8x16ToU16x8Reg
        | Semantic::PackedWidenMulAddHighU8x16ToU16x8Reg
        | Semantic::PackedWidenMulHighI16x8ToI32x4Reg
        | Semantic::PackedWidenMulAddHighI16x8ToI32x4Reg
        | Semantic::PackedWidenMulI16x4ToI32x4Reg
        | Semantic::PackedWidenMulAddI16x4ToI32x4Reg
        | Semantic::PackedWidenMulI32x2ToI64x2Reg
        | Semantic::PackedWidenMulHighI32x4ToI64x2Reg
        | Semantic::PackedWidenMulU32x2ToU64x2Reg
        | Semantic::PackedWidenMulHighU32x4ToU64x2Reg
        | Semantic::PackedWidenMulAddI32x2ToI64x2Reg
        | Semantic::PackedWidenMulAddHighI32x4ToI64x2Reg
        | Semantic::PackedWidenMulAddU32x2ToU64x2Reg
        | Semantic::PackedWidenMulAddHighU32x4ToU64x2Reg
        | Semantic::PackedDifferenceReg
        | Semantic::PackedLoad128FramePair
        | Semantic::PackedStore128FramePair
        | memory::declared_semantics!() => {
            return Err(X86_64MachineEffectCatalogValidationError::TargetSemanticMismatch);
        }
    })
}

fn saturating_form(semantic: Semantic, carrier: SaturatingCarrier) -> SaturatingForm {
    #[allow(clippy::wildcard_enum_match_arm)] // Subset dispatch over 600+ variant ISA catalog enum.
    let operation = match semantic {
        Semantic::SaturatingAdd(_) => SaturatingOperation::Add,
        Semantic::SaturatingSubtract(_) => SaturatingOperation::Subtract,
        Semantic::SaturatingDivide(_) => SaturatingOperation::Divide,
        Semantic::SaturatingRemainder(_) => SaturatingOperation::Remainder,
        Semantic::SaturatingMultiply(_) => SaturatingOperation::Multiply,
        _ => unreachable!("saturating semantics carry their operation"),
    };
    SaturatingForm::of(operation, carrier)
}

fn size(semantic: Semantic) -> Size {
    match semantic {
        Semantic::PortRegisterRead
        | Semantic::PortRegisterWrite
        | Semantic::ModelSpecificRead
        | Semantic::ModelSpecificWrite
        | Semantic::CpuFeatureProbe
        | Semantic::TimeStampCounterRead
        | Semantic::SystemRegisterRead
        | Semantic::SystemRegisterWrite
        | Semantic::ControlRegisterRead
        | Semantic::GlobalDescriptorTableLoad
        | Semantic::GlobalDescriptorTableStore
        | Semantic::FxStateSave
        | Semantic::FxStateRestore
        | Semantic::PrivilegeInterruptReturn
        | Semantic::PrivilegeSystemReturn
        | Semantic::ControlRegisterWrite => crate::encoder_resolved(1, Some(40)),
        Semantic::PrivilegeInterruptReturnFullContext
        | Semantic::PrivilegeSystemReturnFullContext => crate::encoder_resolved(1, Some(128)),
        Semantic::TaskRegisterActivate => crate::encoder_resolved(1, Some(512)),
        Semantic::TaskRegisterRead => crate::encoder_resolved(1, Some(8)),
        Semantic::InstalledInterruptCpuCheck
        | Semantic::InstalledInterruptTaskCommit
        | Semantic::InstalledInterruptTablePublication => crate::encoder_resolved(1, Some(2048)),
        Semantic::CodeSegmentReload | Semantic::DataSegmentReload => {
            crate::encoder_resolved(1, Some(512))
        }
        Semantic::SegmentSelectorRead => crate::encoder_resolved(1, Some(7)),
        Semantic::PortWrite => {
            Size::ExactBytes(crate::form_effects::port_write::IMMEDIATE_PORT_WRITE_WIDTH as u16)
        }
        Semantic::AtomicFence | Semantic::MemoryFence | Semantic::SwapGsBase => Size::ExactBytes(3),
        Semantic::CpuPause => Size::ExactBytes(2),
        Semantic::PrefetchRead => crate::encoder_resolved(3, Some(5)),
        Semantic::SoftwareInterrupt => Size::ExactBytes(2),
        Semantic::ProcessorHalt | Semantic::InterruptControl => Size::ExactBytes(1),
        Semantic::FloatResultPolicy(form) => crate::form_effects::float_result_policy::size(form),
        Semantic::AtomicAccess(_) => crate::encoder_resolved(1, None),
        Semantic::NearestIeeeFloatArithmetic(_) => {
            unreachable!("float arithmetic uses its dedicated declaration")
        }
        Semantic::ScalarFloatBinaryReg => crate::encoder_resolved(4, Some(5)),
        Semantic::ScalarFloatUnaryReg => crate::encoder_resolved(4, Some(5)),
        Semantic::ScalarFloatCompareReg => crate::encoder_resolved(9, Some(17)),
        Semantic::MaterializeScalarFloatImmediate | Semantic::ScalarFloatCompareFlags => {
            crate::encoder_resolved(4, Some(5))
        }
        Semantic::CopyFloat64 => crate::encoder_resolved(0, Some(5)),
        Semantic::Crash => Size::ExactBytes(2),
        Semantic::PrivilegedCrash => Size::ExactBytes(4),
        Semantic::MaterializeBooleanEqual
        | Semantic::MaterializeBooleanNotEqual
        | Semantic::MaterializeBooleanU64LessThan
        | Semantic::MaterializeBooleanI64LessThan
        | Semantic::MaterializeBooleanU64LessOrEqual
        | Semantic::MaterializeBooleanI64LessOrEqual => crate::encoder_resolved(6, Some(8)),
        Semantic::Jump => Size::ExactBytes(5),
        Semantic::CompareI64Zero | Semantic::CompareI64 => Size::ExactBytes(3),
        // A copy between the same register encodes to nothing.
        Semantic::CopyI64 => crate::encoder_resolved(0, Some(3)),
        Semantic::CompareI64Immediate => crate::encoder_resolved(3, Some(7)),
        Semantic::SelectI64 => crate::encoder_resolved(4, Some(7)),
        Semantic::Float32ToBits | Semantic::BitsToFloat32 => crate::encoder_resolved(4, Some(5)),
        Semantic::Float64ToBits | Semantic::BitsToFloat64 => Size::ExactBytes(5),
        Semantic::PackedMaterializeZero
        | Semantic::PackedMaterializeZero256
        | Semantic::PackedAddI16x8Reg
        | Semantic::PackedSubI16x8Reg
        | Semantic::PackedAddU8x16Reg
        | Semantic::PackedUnpackLowBytesU8x16Reg
        | Semantic::PackedUnpackHighBytesU8x16Reg
        | Semantic::PackedMinI16x8Reg
        | Semantic::PackedBitAndI16x8Reg
        | Semantic::PackedBitAndNotI16x8Reg
        | Semantic::PackedAddU32x4Reg
        | Semantic::PackedBitXorU64x2Reg
        | Semantic::PackedConcatU8x8Reg
        | Semantic::PackedAddF32x4Reg
        | Semantic::PackedAddF32x8Reg
        | Semantic::PackedSubF32x8Reg
        | Semantic::PackedMulF32x8Reg
        | Semantic::PackedAddI16x16Reg
        | Semantic::PackedMinI16x16Reg
        | Semantic::PackedSadU8x32Reg
        | Semantic::PackedMinU16x16Reg
        | Semantic::PackedMaxU16x16Reg
        | Semantic::PackedMinU32x8Reg
        | Semantic::PackedMaxU32x8Reg
        | Semantic::PackedMaxI16x16Reg
        | Semantic::PackedAndNotU8x32Reg
        | Semantic::PackedSubI16x16Reg
        | Semantic::PackedMulI16x16Reg
        | Semantic::PackedMulHighI16x16Reg
        | Semantic::PackedMulAddBytesU8I8SatToI16x16Reg
        | Semantic::PackedUnpackLowBytesU8x32Reg
        | Semantic::PackedUnpackHighBytesU8x32Reg
        | Semantic::PackedMaddI16x16ToI32x8Reg
        | Semantic::PackedAddI32x8Reg
        | Semantic::PackedSubI32x8Reg
        | Semantic::PackedAddU8x32Reg
        | Semantic::PackedSubU8x32Reg
        | Semantic::PackedSaturatingAddU8x32Reg
        | Semantic::PackedSaturatingSubU8x32Reg
        | Semantic::PackedSaturatingAddI16x16Reg
        | Semantic::PackedSaturatingSubI16x16Reg
        | Semantic::PackedXorU8x32Reg
        | Semantic::PackedAndU8x32Reg
        | Semantic::PackedOrU8x32Reg
        | Semantic::PackedSaturatingAddI8x32Reg
        | Semantic::PackedSaturatingAddU16x16Reg
        | Semantic::PackedSaturatingSubU16x16Reg
        | Semantic::PackedCmpEqI16x16Reg
        | Semantic::PackedAddI64x4Reg
        | Semantic::PackedSubI64x4Reg
        | Semantic::PackedCmpEqI64x4Reg
        | Semantic::PackedCmpGtI64x4Reg
        | Semantic::PackedSaturatingSubI8x32Reg
        | Semantic::PackedMinI8x32Reg
        | Semantic::PackedMaxI8x32Reg
        | Semantic::PackedCmpGtI8x32Reg
        | Semantic::PackedMinU8x32Reg
        | Semantic::PackedShuffleBytesU8x32Reg
        | Semantic::PackedMaxU8x32Reg
        | Semantic::PackedUnpackLowWordsI16x16Reg
        | Semantic::PackedUnpackHighWordsI16x16Reg
        | Semantic::PackedPackInLanesI32x8ToI16x16Reg
        | Semantic::PackedUnpackLowDoublewordsI16x16Reg
        | Semantic::PackedUnpackHighDoublewordsI16x16Reg
        | Semantic::PackedUnpackLowQuadwordsI16x16Reg
        | Semantic::PackedUnpackHighQuadwordsI16x16Reg
        | Semantic::PackedNarrowPairInLanesI16x16ToU8x32Reg
        | Semantic::PackedBitAndU8x16Reg
        | Semantic::PackedBitAndU32x4Reg
        | Semantic::PackedBitXorU32x4Reg
        | Semantic::PackedBitOrU32x4Reg
        | Semantic::PackedSubU8x16Reg
        | Semantic::PackedMinU8x16Reg
        | Semantic::PackedMaxU8x16Reg
        | Semantic::PackedDivF32x4Reg
        | Semantic::PackedAddF64x2Reg
        | Semantic::PackedSubF64x2Reg
        | Semantic::PackedMulF64x2Reg
        | Semantic::PackedDivF64x2Reg
        | Semantic::PackedMulHighI16x8Reg
        | Semantic::PackedAddU64x2Reg
        | Semantic::PackedSubU64x2Reg
        | Semantic::PackedMaxI16x8Reg
        | Semantic::PackedSaturatingAddU8x16Reg
        | Semantic::PackedSaturatingSubU8x16Reg
        | Semantic::PackedSaturatingAddI8x16Reg
        | Semantic::PackedSaturatingSubI8x16Reg
        | Semantic::PackedSaturatingAddI16x8Reg
        | Semantic::PackedSaturatingSubI16x8Reg
        | Semantic::PackedSaturatingAddU16x8Reg
        | Semantic::PackedSaturatingSubU16x8Reg
        | Semantic::PackedAvgU8x16Reg
        | Semantic::PackedAvgU16x8Reg
        | Semantic::PackedMulHighU16x8Reg
        | Semantic::PackedMulAddWordsToI32x4Reg
        | Semantic::PackedMulAddBytesU8I8SatToI16x8Reg
        | Semantic::PackedSubF32x4Reg
        | Semantic::PackedMulF32x4Reg => crate::encoder_resolved(4, Some(6)),
        Semantic::PackedNarrowI16x8ToU8x8SaturatingReg
        | Semantic::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg
        | Semantic::PackedCmpGtI16x8Reg
        | Semantic::PackedCmpGtI16x16Reg
        | Semantic::PackedEqualU8x32Reg
        | Semantic::PackedCmpEqU8x16Reg
        | Semantic::PackedCmpGtI8x16Reg
        | Semantic::PackedBitAndNotU32x4Reg
        | Semantic::PackedCmpEqU32x4Reg
        | Semantic::PackedCmpGtI32x4Reg
        | Semantic::PackedCmpEqI16x8Reg
        | Semantic::PackedSqrtF32x4Reg
        | Semantic::PackedSqrtF64x2Reg
        | Semantic::PackedConvertI32x4ToF32x4Reg => crate::encoder_resolved(4, Some(5)),
        Semantic::PackedConvertF16x4ToF32x4Reg => Size::ExactBytes(5),
        Semantic::PackedConvertF32x4ToF16x4Reg => Size::ExactBytes(6),
        Semantic::PackedConvertF32x4ToI32x4SaturatingReg => crate::encoder_resolved(26, Some(32)),
        Semantic::PackedMinF32x4Reg
        | Semantic::PackedMaxF32x4Reg
        | Semantic::PackedMinF64x2Reg
        | Semantic::PackedMaxF64x2Reg => crate::encoder_resolved(34, Some(48)),
        Semantic::PackedNegF32x4Reg => crate::encoder_resolved(12, Some(20)),
        Semantic::PackedBitSelectF32x4Reg => crate::encoder_resolved(4, Some(20)),
        Semantic::PackedCmpEqF32x4Reg
        | Semantic::PackedCmpLtF32x4Reg
        | Semantic::PackedCmpLeF32x4Reg
        | Semantic::PackedCmpEqF64x2Reg
        | Semantic::PackedCmpLtF64x2Reg
        | Semantic::PackedCmpLeF64x2Reg
        | Semantic::PackedCmpF32x8Reg => crate::encoder_resolved(5, Some(6)),
        Semantic::PackedFmaF32x4Reg
        | Semantic::PackedFmaF64x2Reg
        | Semantic::PackedMulSubI32x4Reg
        | Semantic::PackedMulAddI32x4Reg => crate::encoder_resolved(5, Some(10)),
        Semantic::PackedMulAddI16x8Reg | Semantic::PackedMulSubI16x8Reg => {
            crate::encoder_resolved(8, Some(12))
        }
        Semantic::PackedWidenMulAddU8x8ToU16x8Reg => crate::encoder_resolved(16, Some(26)),
        Semantic::PackedWidenAddU8x8ToI16x8Reg => crate::encoder_resolved(12, Some(18)),
        Semantic::PackedWidenMulU8x8ToU16x8Reg => crate::encoder_resolved(12, Some(22)),
        Semantic::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg
        | Semantic::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg => {
            crate::encoder_resolved(4, Some(48))
        }
        Semantic::PackedCmpGeU16x8Reg
        | Semantic::PackedCmpGtU16x8Reg
        | Semantic::PackedSubHalvingU16x8Reg => crate::encoder_resolved(12, Some(64)),
        Semantic::PackedShiftLeftUniformI16x8Reg => crate::encoder_resolved(4, Some(5)),
        Semantic::PackedSseBinary128Reg => crate::encoder_resolved(3, Some(6)),
        Semantic::PackedSseUnary128Reg => crate::encoder_resolved(4, Some(6)),
        Semantic::PackedSseMaterializeZero => crate::encoder_resolved(4, Some(5)),
        Semantic::PackedNarrowI32x4ToI16x4WrappingReg => crate::encoder_resolved(19, Some(23)),
        Semantic::PackedShiftLanesI16x8Reg | Semantic::PackedShiftLanesU16x8Reg => {
            crate::encoder_resolved(64, Some(320))
        }
        Semantic::PackedAbsF32x4Reg | Semantic::PackedAbsF64x2Reg | Semantic::PackedNegF64x2Reg => {
            crate::encoder_resolved(12, Some(32))
        }
        Semantic::PackedReduceIntReg => crate::encoder_resolved(20, Some(160)),
        Semantic::PackedReduceFloatReg => crate::encoder_resolved(8, Some(128)),
        Semantic::PackedWidenAddHighU8x16ToI16x8Reg => crate::encoder_resolved(20, Some(28)),
        Semantic::PackedAbsDiffI16x8Reg => crate::encoder_resolved(16, Some(18)),
        Semantic::PackedAbsDiffI16x16Reg => crate::encoder_resolved(12, Some(15)),
        Semantic::PackedMulHighRoundScaleI16x8Reg | Semantic::PackedMulHighRoundScaleI16x16Reg => {
            crate::encoder_resolved(22, Some(26))
        }
        Semantic::PackedBitSelectI16x8Reg => crate::encoder_resolved(12, Some(15)),
        Semantic::PackedClmulXorU64x2Reg => crate::encoder_resolved(20, Some(22)),
        Semantic::PackedTableLookup2U8x16Reg => crate::encoder_resolved(80, Some(120)),
        Semantic::PackedUdotAddU8x16ToU32x4Reg => crate::encoder_resolved(48, Some(72)),
        Semantic::PackedSdotAddI8x16ToI32x4Reg => crate::encoder_resolved(64, Some(96)),
        Semantic::PackedUsdotAddU8I8x16ToI32x4Reg => crate::encoder_resolved(36, Some(64)),
        Semantic::PackedShuffleGeneralI16x8Reg => crate::encoder_resolved(84, Some(101)),
        Semantic::PackedMulI16x8Reg
        | Semantic::PackedBitOrU8x16Reg
        | Semantic::PackedSubI32x4Reg => crate::encoder_resolved(4, Some(6)),
        Semantic::PackedMovemaskU8x16Reg
        | Semantic::PackedMovemaskU8x32Reg
        | Semantic::PackedMovemaskU32x4Reg
        | Semantic::PackedMovemaskU64x2Reg
        | Semantic::PackedPackI32x4PairToI16x8SaturatingReg
        | Semantic::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg
        | Semantic::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg
        | Semantic::PackedNarrowPairI16x8ToU8x16SaturatingReg => {
            crate::encoder_resolved(4, Some(5))
        }
        Semantic::PackedFromGpr64ZeroExtend
        | Semantic::PackedToGpr64
        | Semantic::PackedWidenU8x8ToI16x8Reg
        | Semantic::PackedAbsI16x8Reg
        | Semantic::PackedAbsI8x16Reg
        | Semantic::PackedAbsI32x4Reg => Size::ExactBytes(5),
        // x86-64 never selects `PackedLaneToGpr` and its encoder refuses it; the
        // declared size mirrors a VEX `vpextr*` so the catalog stays total.
        Semantic::PackedHighToGpr64 | Semantic::PackedLaneToGpr => Size::ExactBytes(6),
        Semantic::PackedFromGpr64Pair => Size::ExactBytes(11),
        Semantic::PackedBroadcastGpr => crate::encoder_resolved(9, Some(21)),
        Semantic::PackedBroadcastGpr256 => Size::ExactBytes(10),
        Semantic::PackedShiftRightArithmeticI32x4Reg | Semantic::PackedShiftLeftU32x4Reg => {
            crate::encoder_resolved(5, Some(11))
        }
        Semantic::PackedShiftRightArithmeticI16x8Reg
        | Semantic::PackedShiftRightLogicalU32x4Reg
        | Semantic::PackedShiftLeftI16x8Reg
        | Semantic::PackedShiftRightLogicalI16x8Reg
        | Semantic::PackedShiftLeftU64x2Reg
        | Semantic::PackedShiftRightLogicalU64x2Reg
        | Semantic::PackedShiftLeftBytesU8x16Reg
        | Semantic::PackedShiftRightBytesU8x16Reg
        | Semantic::PackedShuffleU32x4Reg => crate::encoder_resolved(5, Some(6)),
        Semantic::PackedWidenI16x4ToI32x4Reg => crate::encoder_resolved(5, Some(5)),
        Semantic::PackedWidenLowI16x8ToI32x4Reg => crate::encoder_resolved(5, Some(5)),
        Semantic::PackedWidenHighI16x8ToI32x4Reg => crate::encoder_resolved(9, Some(10)),
        Semantic::PackedWidenDupU8x4ToI16x8Reg => crate::encoder_resolved(9, Some(10)),
        Semantic::PackedNarrowI32x4ToI16x4SaturatingReg => crate::encoder_resolved(8, Some(10)),
        Semantic::PackedRoundingShiftRightArithmeticI32x4Reg => {
            crate::encoder_resolved(4, Some(23))
        }
        Semantic::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg => {
            crate::encoder_resolved(22, Some(33))
        }
        Semantic::PackedClmulStepU64x2Reg => crate::encoder_resolved(16, Some(17)),
        Semantic::PackedUdotU8x16ToU32x4Reg => crate::encoder_resolved(41, Some(45)),
        Semantic::PackedMulI32x4Reg
        | Semantic::PackedMinI8x16Reg
        | Semantic::PackedMaxI8x16Reg
        | Semantic::PackedMinU16x8Reg
        | Semantic::PackedMaxU16x8Reg
        | Semantic::PackedMinI32x4Reg
        | Semantic::PackedMaxI32x4Reg
        | Semantic::PackedMinU32x4Reg
        | Semantic::PackedMaxU32x4Reg => crate::encoder_resolved(5, Some(6)),
        Semantic::PackedCmpEqU64x2Reg | Semantic::PackedCmpGtI64x2Reg => {
            crate::encoder_resolved(5, Some(5))
        }
        Semantic::PackedTblU8x16Reg => crate::encoder_resolved(30, Some(36)),
        Semantic::PackedSanitizeTblIndicesU8x16Reg => crate::encoder_resolved(25, Some(31)),
        Semantic::PackedMulHighRoundScaleI16x16RawReg => crate::encoder_resolved(5, Some(6)),
        Semantic::PackedTblU8x16RawReg | Semantic::PackedMulHighRoundScaleI16x8RawReg => {
            crate::encoder_resolved(5, Some(5))
        }
        Semantic::PackedAlignRightBytesU8x16Reg => Size::ExactBytes(6),
        Semantic::PackedCopy128Reg | Semantic::PackedCopy256Reg => {
            crate::encoder_resolved(0, Some(6))
        }
        Semantic::VZeroUpper => Size::ExactBytes(3),
        Semantic::PackedMulI32x8Reg | Semantic::PackedMinI32x8Reg | Semantic::PackedMaxI32x8Reg => {
            crate::encoder_resolved(5, Some(6))
        }
        Semantic::PackedSplatF32x8Reg
        | Semantic::PackedPermuteVarI32x8Reg
        | Semantic::PackedWidenU8x16ToI16x16Reg
        | Semantic::PackedWidenI16x8ToI32x8Reg
        | Semantic::PackedWidenU8x8ToI32x8Reg => Size::ExactBytes(5),
        Semantic::PackedConvertI32x8ToF32x8Reg => crate::encoder_resolved(4, Some(5)),
        Semantic::PackedConvertF32x8ToI32x8SaturatingReg => crate::encoder_resolved(26, Some(34)),
        Semantic::PackedMinF32x8Reg | Semantic::PackedMaxF32x8Reg => {
            crate::encoder_resolved(34, Some(52))
        }
        Semantic::PackedSraI16x16Reg
        | Semantic::PackedSraI32x8Reg
        | Semantic::PackedSllI32x8Reg
        | Semantic::PackedSrlI32x8Reg
        | Semantic::PackedSllI16x16Reg
        | Semantic::PackedSrlI16x16Reg
        | Semantic::PackedAbsI8x32Reg
        | Semantic::PackedAbsI16x16Reg
        | Semantic::PackedAbsI32x8Reg => crate::encoder_resolved(5, Some(6)),
        Semantic::PackedBlendHalvesI256Reg
        | Semantic::PackedInsertHigh128Of256Reg
        | Semantic::PackedExtractHigh128Of256Reg
        | Semantic::PackedAlignRightBytesU8x32Reg
        | Semantic::PackedPermute2x128I16x16Reg => Size::ExactBytes(6),
        Semantic::PackedExtractLow128Of256Reg => crate::encoder_resolved(0, Some(5)),
        Semantic::PackedWidenLowInLanesU8x32Reg | Semantic::PackedWidenHighInLanesU8x32Reg => {
            crate::encoder_resolved(9, Some(11))
        }
        Semantic::PackedPackI32x8ToI16x16Reg | Semantic::PackedNarrowI16x16ToU8x32Reg => {
            crate::encoder_resolved(10, Some(11))
        }
        Semantic::PackedCopy512Reg => crate::encoder_resolved(0, Some(6)),
        Semantic::PackedIntegerUnary512 => crate::encoder_resolved(6, Some(7)),
        Semantic::PackedInsertHigh256Of512Reg => Size::ExactBytes(7),
        Semantic::PackedVexShiftLeftUniformI16x8Reg => crate::encoder_resolved(4, Some(5)),
        Semantic::PackedExtract256Of512Reg => crate::encoder_resolved(0, Some(13)),
        Semantic::PackedWidenU8x32ToI16x32Reg => Size::ExactBytes(6),
        Semantic::PackedIntegerBinary512
        | Semantic::PackedBroadcastGpr512
        | Semantic::PackedMaterializeZero512
        | Semantic::PackedFmaF32x16
        | Semantic::PackedUsdotAddU8I8x64ToI32x16
        | Semantic::PackedAddF32x16
        | Semantic::PackedMulF32x16 => Size::ExactBytes(6),
        Semantic::PackedFmaF32x8Reg => crate::encoder_resolved(5, Some(10)),
        Semantic::PackedAvxVnniDotAddU8I8x32Reg => crate::encoder_resolved(5, Some(6)),
        Semantic::PackedSdotAddI8x32ToI32x8Reg => crate::encoder_resolved(32, Some(62)),
        Semantic::PackedUsdotAddU8I8x32ToI32x8Reg => crate::encoder_resolved(52, Some(62)),
        Semantic::PackedConvertF16x8ToF32x8Reg => crate::encoder_resolved(5, Some(5)),
        Semantic::PackedConvertF32x8ToF16x8Reg => crate::encoder_resolved(6, Some(6)),
        Semantic::PackedHsumF32x8ToF32Reg => crate::encoder_resolved(18, Some(21)),
        Semantic::PackedShuffleI16x8Reg => crate::encoder_resolved(4, Some(10)),
        Semantic::ZeroExtendU8 | Semantic::ZeroExtendU16 => crate::encoder_resolved(3, Some(4)),
        Semantic::SignExtendI8 | Semantic::SignExtendI16 => Size::ExactBytes(4),
        Semantic::ExtendIntegerWord => crate::encoder_resolved(6, Some(11)),
        Semantic::ZeroExtendU32 => crate::encoder_resolved(2, Some(3)),
        Semantic::SignExtendI32 => Size::ExactBytes(3),
        Semantic::MaterializeI64 => Size::EncoderResolved {
            minimum_bytes: 5,
            maximum_bytes: Some(10),
        },
        Semantic::ImageAddress => Size::ExactBytes(7),
        Semantic::ExactDivideU64 => Size::ExactBytes(3),
        Semantic::WrappingRemainderI64 => Size::ExactBytes(16),
        Semantic::ExactRemainderU64 => Size::ExactBytes(8),
        Semantic::MultiplyHighU64 | Semantic::MultiplyHighI64 => Size::ExactBytes(3),
        Semantic::WrappingDivideI64 => Size::ExactBytes(16),
        Semantic::ExactDivideI64 => Size::ExactBytes(5),
        Semantic::ExactRemainderI64 => Size::ExactBytes(8),
        Semantic::SaturatingAdd(carrier)
        | Semantic::SaturatingSubtract(carrier)
        | Semantic::SaturatingDivide(carrier)
        | Semantic::SaturatingRemainder(carrier)
        | Semantic::SaturatingMultiply(carrier) => {
            Size::ExactBytes(saturating_form(semantic, carrier).byte_count())
        }
        Semantic::TrappingInteger(form) => Size::ExactBytes(TrappingShape::of(form).byte_count()),
        Semantic::Bmi1AndnI64 | Semantic::Bmi1BlsrI64 | Semantic::Bmi2BzhiU64 => {
            Size::ExactBytes(5)
        }
        Semantic::Vpternlogd128 => crate::encoder_resolved(7, Some(13)),
        Semantic::Vpternlogd256 | Semantic::Vpternlogd512 => Size::ExactBytes(7),
        Semantic::BitwiseAndI64
        | Semantic::BitwiseOrI64
        | Semantic::BitwiseNotI64
        | Semantic::SwapBytesU64
        | Semantic::BitwiseXorI64 => crate::encoder_resolved(3, Some(6)),
        Semantic::SwapBytesU32 => crate::encoder_resolved(2, Some(6)),
        // Baseline BSF/BSR + JNZ + MOV r32,imm32 (+ XOR r32,imm8 for leading zeros); the maxima add REX.B
        // on an extended destination (encode_trailing_zeros/ppend_baseline_bit_scan).
        Semantic::Bmi1TrailingZerosU64 | Semantic::Sse42CountOnesU64 => Size::ExactBytes(5),
        Semantic::Bmi1TrailingZerosU32 | Semantic::Sse42CountOnesU32 => {
            crate::encoder_resolved(4, Some(5))
        }
        Semantic::CountOnesU64 => crate::encoder_resolved(80, Some(104)),
        Semantic::CountOnesU32 => crate::encoder_resolved(40, Some(60)),
        Semantic::TrailingZerosU64 => crate::encoder_resolved(11, Some(12)),
        Semantic::TrailingZerosU32 => crate::encoder_resolved(10, Some(12)),
        Semantic::LeadingZerosU64 => crate::encoder_resolved(14, Some(16)),
        Semantic::LeadingZerosU32 => crate::encoder_resolved(13, Some(16)),
        Semantic::Bmi2WrappingShiftI64 | Semantic::Bmi2ExactShiftI64 => Size::ExactBytes(5),
        Semantic::ByteViewAddress
        | Semantic::AddShiftedLeftI64
        | Semantic::WrappingAddI64
        | Semantic::ExactAddI64 => crate::encoder_resolved(4, Some(5)),
        Semantic::ExactAddI64Immediate
        | Semantic::WrappingAddI64Immediate
        | Semantic::ExactSubtractI64Immediate
        | Semantic::WrappingSubtractI64Immediate => crate::encoder_resolved(4, Some(8)),
        // `shl dst, 1` is 3 bytes when `dst == src`; `lea dst, [0 + src*4|8]` is 8 bytes
        // when `dst != src` and `shift` is 2 or 3.
        Semantic::ShiftLeftI64Immediate => crate::encoder_resolved(3, Some(8)),
        Semantic::ShiftRightU64Immediate
        | Semantic::ShiftRightI64Immediate
        | Semantic::RotateRightI64Immediate => crate::encoder_resolved(3, Some(7)),
        Semantic::ExactMultiplyI64Immediate | Semantic::WrappingMultiplyI64Immediate => {
            crate::encoder_resolved(4, Some(7))
        }
        Semantic::RotateRightI32Immediate => crate::encoder_resolved(2, Some(7)),
        Semantic::BitwiseAndI64Mask | Semantic::BitwiseAndI64Immediate => {
            crate::encoder_resolved(3, Some(10))
        }
        Semantic::BitwiseOrI64Immediate | Semantic::BitwiseXorI64Immediate => {
            crate::encoder_resolved(4, Some(10))
        }
        Semantic::ConditionalBranchNonZero
        | Semantic::ConditionalBranchZero
        | Semantic::ConditionalBranchU64LessThan
        | Semantic::ConditionalBranchI64LessThan
        | Semantic::ConditionalBranchU64GreaterOrEqual
        | Semantic::ConditionalBranchI64GreaterOrEqual
        | Semantic::ConditionalBranchU64LessOrEqual
        | Semantic::ConditionalBranchU64GreaterThan => crate::encoder_resolved(2, Some(6)),
        Semantic::ReturnScalar | Semantic::ReturnAggregate | Semantic::ReturnUnit => {
            Size::ExactBytes(1)
        }
        Semantic::ExactSubtractI64
        | Semantic::WrappingSubtractI64
        | Semantic::ExactMultiplyI64
        | Semantic::WrappingMultiplyI64
        | Semantic::WrappingShiftLeftI64
        | Semantic::WrappingShiftRightI64
        | Semantic::WrappingShiftRightU64
        | Semantic::ExactShiftLeftI64
        | Semantic::ExactShiftRightI64
        | Semantic::ExactShiftRightU64 => {
            unreachable!("subtraction, multiplication, and shifts declare explicit alternatives")
        }
        Semantic::CallScalar
        | Semantic::InvokeNoNormal
        | Semantic::TailCall
        | Semantic::CallAggregate
        | Semantic::NormalizedForeignCall
        | Semantic::HostedExitProcessI32
        | Semantic::SaveFloatingControl
        | Semantic::RestoreFloatingControl
        | Semantic::HostedWriteByteI32
        | Semantic::Float64ToVector128
        | Semantic::Vector128ToFloat64
        | Semantic::BranchIfNonZeroI64
        | Semantic::BranchIfZeroI64
        | Semantic::MultiplyAddI64
        | Semantic::CompareShiftedI64
        | Semantic::CompareShiftedI32
        | Semantic::TestShiftedI64
        | Semantic::TestShiftedI32
        | Semantic::ShiftedAluI32
        | Semantic::ShiftedAluI64
        | Semantic::ExtractBitsU64
        | Semantic::ConditionalCompareI64
        | Semantic::ConditionalCompareI64Immediate
        | Semantic::Load64Pair
        | Semantic::Store64Pair
        | Semantic::PackedLoad128Pair
        | Semantic::PackedStore128Pair
        | Semantic::PackedStore128Streaming
        | Semantic::PackedWidenHighU8x16ToI16x8Reg
        | Semantic::PackedWidenMulHighU8x16ToU16x8Reg
        | Semantic::PackedWidenMulAddHighU8x16ToU16x8Reg
        | Semantic::PackedWidenMulHighI16x8ToI32x4Reg
        | Semantic::PackedWidenMulAddHighI16x8ToI32x4Reg
        | Semantic::PackedWidenMulI16x4ToI32x4Reg
        | Semantic::PackedWidenMulAddI16x4ToI32x4Reg
        | Semantic::PackedWidenMulI32x2ToI64x2Reg
        | Semantic::PackedWidenMulHighI32x4ToI64x2Reg
        | Semantic::PackedWidenMulU32x2ToU64x2Reg
        | Semantic::PackedWidenMulHighU32x4ToU64x2Reg
        | Semantic::PackedWidenMulAddI32x2ToI64x2Reg
        | Semantic::PackedWidenMulAddHighI32x4ToI64x2Reg
        | Semantic::PackedWidenMulAddU32x2ToU64x2Reg
        | Semantic::PackedWidenMulAddHighU32x4ToU64x2Reg
        | Semantic::PackedDifferenceReg
        | Semantic::PackedLoad128FramePair
        | Semantic::PackedStore128FramePair
        | memory::declared_semantics!() => {
            unreachable!("semantics with a dedicated declaration have no generic size")
        }
    }
}

#[cfg(test)]
mod tests;
