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
                if let Some(operation) = crate::form_effects::register_access::operation(semantic) {
                    return Ok(crate::form_effects::register_access::declaration(
                        operation, constraint,
                    ));
                }
                #[allow(clippy::wildcard_enum_match_arm)]
                // Subset dispatch for dedicated form_effects modules; remaining forms route to `memory` or `declaration`.
                match semantic {
                    Semantic::MemoryFence => {
                        Ok(crate::form_effects::memory_fence::declaration(constraint))
                    }
                    Semantic::PortWrite => {
                        Ok(crate::form_effects::port_write::declaration(constraint))
                    }
                    Semantic::AtomicFence => {
                        Ok(crate::form_effects::atomic_fence::declaration(constraint))
                    }
                    Semantic::PrivilegedCrash | Semantic::Crash => {
                        let row = constraints.catalog().constraint(constraint).ok_or(
                            X86_64MachineEffectCatalogValidationError::TargetSemanticMismatch,
                        )?;
                        Ok(if semantic == Semantic::PrivilegedCrash {
                            crate::form_effects::crash::privileged_declaration(row)
                        } else {
                            crate::form_effects::crash::declaration(row)
                        })
                    }
                    Semantic::FloatResultPolicy(form) => Ok(
                        crate::form_effects::float_result_policy::declaration(form, constraint),
                    ),
                    Semantic::NearestIeeeFloatArithmetic(form) => Ok(
                        crate::form_effects::ieee_float_arithmetic::declaration(form, constraint),
                    ),
                    Semantic::HostedExitProcessI32 => {
                        crate::form_effects::hosted_exit_process::declaration(target, constraint)
                            .map_err(|_| {
                                X86_64MachineEffectCatalogValidationError::TargetSemanticMismatch
                            })
                    }
                    Semantic::SaveFloatingControl | Semantic::RestoreFloatingControl => Ok(
                        crate::form_effects::floating_control::declaration(semantic, constraint),
                    ),
                    Semantic::HostedWriteByteI32 => Ok(
                        crate::form_effects::hosted_write_byte::declaration(target, constraint),
                    ),
                    _ => {
                        if let Some(result) =
                            memory::try_declaration(semantic, constraint, constraints)
                        {
                            return result;
                        }
                        match semantic {
                            Semantic::CallScalar
                            | Semantic::CallAggregate
                            | Semantic::InvokeNoNormal
                            | Semantic::TailCall
                            | Semantic::NormalizedForeignCall => {
                                Ok(scalar_call_declaration(semantic, constraint, constraints))
                            }
                            Semantic::ReturnAggregate | Semantic::ReturnScalar => {
                                let mut returned =
                                    declaration(Semantic::ReturnScalar, &selected_keys)?;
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
                            _ => declaration(semantic, &selected_keys),
                        }
                    }
                }
            })
            .collect::<Result<Vec<_>, _>>()?,
    })
}

pub(super) fn encoded_memory_summary(
    memory: MachineEncodedMemoryEffect,
) -> Result<MachineMemoryEffect, X86_64MachineEffectCatalogValidationError> {
    if matches!(
        memory,
        MachineEncodedMemoryEffect::ReadActivationStackV1 { .. }
            | MachineEncodedMemoryEffect::WriteReturnAddressBelowStackPointerV1 { .. }
    ) {
        return Ok(MachineMemoryEffect::NoneV1);
    }
    if matches!(memory, MachineEncodedMemoryEffect::AtomicPointerV1 { .. }) {
        return Ok(MachineMemoryEffect::AtomicPointerV1);
    }
    memory
        .summary_effect()
        .ok_or(X86_64MachineEffectCatalogValidationError::TargetSemanticMismatch)
}

fn declaration(
    semantic: Semantic,
    keys: &SelectedConstraintKeys,
) -> Result<MachineEffectDeclaration, X86_64MachineEffectCatalogValidationError> {
    let always = |width| alternative(semantic, 0, MachineAlternativeApplicability::Always, width);
    #[allow(clippy::wildcard_enum_match_arm)] // Subset dispatch over 600+ variant ISA catalog enum.
    let alternatives = match semantic {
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
        | Semantic::ConditionalBranchU64GreaterThan
        | Semantic::WrappingShiftLeftI64
        | Semantic::WrappingShiftRightI64
        | Semantic::WrappingShiftRightU64
        | Semantic::ExactShiftLeftI64
        | Semantic::ExactShiftRightI64
        | Semantic::ExactShiftRightU64 => vec![always(Size::ExactBytes(6))?],
        Semantic::MaterializeI64 => vec![
            always(size(semantic)?)?,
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
        _ => vec![always(size(semantic)?)?],
    };
    let primary = &alternatives[0].encoded;
    let memory = encoded_memory_summary(primary.memory)?;
    let trap = match primary.trap {
        MachineEncodedTrapBehavior::TrappingIntegerV1 => MachineTrapBehavior::TrappingIntegerV1,
        MachineEncodedTrapBehavior::MayArchitecturalFaultV1
            if memory == MachineMemoryEffect::AtomicPointerV1 =>
        {
            MachineTrapBehavior::MayArchitecturalFaultV1
        }
        MachineEncodedTrapBehavior::MayArchitecturalFaultV1
        | MachineEncodedTrapBehavior::NeverV1 => MachineTrapBehavior::NeverV1,
        MachineEncodedTrapBehavior::ExplicitCrashV1
        | MachineEncodedTrapBehavior::HostedExitReturnedV1
        | MachineEncodedTrapBehavior::HostedWriteFailureV1 => {
            return Err(X86_64MachineEffectCatalogValidationError::TargetSemanticMismatch);
        }
    };
    let barrier = match primary.control {
        MachineEncodedControlEffect::ConditionalRelativeBranchV1
        | MachineEncodedControlEffect::UnconditionalRelativeBranchV1
        | MachineEncodedControlEffect::ReturnFromActivationStackV1 => MachineBarrier::ControlFlow,
        MachineEncodedControlEffect::FallThroughOrTrapV1
        | MachineEncodedControlEffect::AtomicRetryUntilCommitV1 => MachineBarrier::ExternalEffect,
        MachineEncodedControlEffect::FallThroughV1 => {
            if memory == MachineMemoryEffect::AtomicPointerV1 {
                MachineBarrier::ExternalEffect
            } else {
                MachineBarrier::None
            }
        }
        MachineEncodedControlEffect::CrashV1
        | MachineEncodedControlEffect::FallThroughOrStopV1
        | MachineEncodedControlEffect::PrivilegedStopV1
        | MachineEncodedControlEffect::HostedExitOrTrapV1
        | MachineEncodedControlEffect::HostedWriteReturnOrTrapV1
        | MachineEncodedControlEffect::ReturnIndirectRegisterV1 { .. }
        | MachineEncodedControlEffect::DirectRelativeCallV1
        | MachineEncodedControlEffect::DirectRelativeTailCallV1
        | MachineEncodedControlEffect::IndirectExternalCallV1
        | MachineEncodedControlEffect::IndirectTableCallOrTrapV1
        | MachineEncodedControlEffect::SupervisorCallV1 => {
            return Err(X86_64MachineEffectCatalogValidationError::TargetSemanticMismatch);
        }
    };
    Ok(MachineEffectDeclaration {
        semantic,
        constraint: keys
            .for_semantic(semantic)
            .ok_or(X86_64MachineEffectCatalogValidationError::TargetSemanticMismatch)?,
        memory,
        trap,
        barrier,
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

/// Classifies operands, implicit effects, and byte sizes together in one table.
fn encoded_and_size(
    semantic: Semantic,
    variant: u32,
) -> Result<(MachineEncodedEffects, Option<Size>), X86_64MachineEffectCatalogValidationError> {
    let cached = cached_units();
    let plain = MachineEncodedEffects::fallthrough_v1;
    let clobber = |reads, writes, range| {
        let mut effects = plain(reads, writes);
        effects.implicit_unit_clobbers = cached.slice(range).to_vec();
        effects
    };
    let use_unit = |reads, writes, range| {
        let mut effects = plain(reads, writes);
        effects.implicit_unit_uses = cached.slice(range).to_vec();
        effects
    };
    let use_def = |reads, writes, uses, defs| {
        let mut effects = plain(reads, writes);
        effects.implicit_unit_uses = cached.slice(uses).to_vec();
        effects.implicit_unit_defs = cached.slice(defs).to_vec();
        effects
    };
    let use_clobber = |reads, writes, uses, clobbers| {
        let mut effects = plain(reads, writes);
        effects.implicit_unit_uses = cached.slice(uses).to_vec();
        effects.implicit_unit_clobbers = cached.slice(clobbers).to_vec();
        effects
    };
    let clobber_flags = |reads, writes| clobber(reads, writes, cached.condition_flags);
    let reg_access = |size| -> Result<_, X86_64MachineEffectCatalogValidationError> {
        let operation = crate::form_effects::register_access::operation(semantic)
            .ok_or(X86_64MachineEffectCatalogValidationError::TargetSemanticMismatch)?;
        Ok((
            crate::form_effects::register_access::effects(operation),
            Some(size),
        ))
    };
    let branch = |unconditional: bool| {
        let uses = if unconditional {
            cached.rip
        } else {
            cached.condition_flags_rip
        };
        let mut effects = use_def(vec![], vec![], uses, cached.rip);
        effects.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
        effects.control = if unconditional {
            MachineEncodedControlEffect::UnconditionalRelativeBranchV1
        } else {
            MachineEncodedControlEffect::ConditionalRelativeBranchV1
        };
        effects
    };
    let exact = |bytes| Some(Size::ExactBytes(bytes));
    let bound = |min, max| Some(crate::encoder_resolved(min, Some(max)));
    macro_rules! match_semantic {
        ($target:expr, $fallback:expr; $( [ $($name:ident),+ $(,)? ] => $body:expr; )+) => {
            match $target {
                $( $( Semantic::$name )|+ => $body, )+
                #[allow(clippy::wildcard_enum_match_arm)]
                // Subset dispatch over 600+ variant ISA catalog enum; fails closed on unhandled/dedicated forms.
                _ => $fallback,
            }
        };
    }
    #[allow(clippy::wildcard_enum_match_arm)]
    // Subset dispatch over 600+ variant ISA catalog enum; fails closed on unhandled/dedicated forms.
    Ok(match semantic {
        Semantic::TrappingInteger(form) => (
            TrappingShape::of(form).encoded_effects(),
            exact(TrappingShape::of(form).byte_count()),
        ),
        Semantic::NearestIeeeFloatArithmetic(form) => (
            crate::form_effects::ieee_float_arithmetic::effects(form),
            None,
        ),
        Semantic::FloatResultPolicy(form) => (
            crate::form_effects::float_result_policy::effects(form),
            Some(crate::form_effects::float_result_policy::size(form)),
        ),
        Semantic::AtomicAccess(form) => (
            crate::form_effects::atomic::effects(form),
            Some(crate::encoder_resolved(1, None)),
        ),
        Semantic::MaterializeI64 if variant == 1 => (clobber_flags(vec![], vec![0]), bound(5, 10)),
        Semantic::ExactSubtractI64 | Semantic::WrappingSubtractI64 if variant == 0 => {
            (clobber_flags(vec![], vec![2]), None)
        }
        Semantic::SaturatingAdd(carrier)
        | Semantic::SaturatingSubtract(carrier)
        | Semantic::SaturatingDivide(carrier)
        | Semantic::SaturatingRemainder(carrier)
        | Semantic::SaturatingMultiply(carrier) => {
            let form = saturating_form(semantic, carrier)?;
            let (reads, writes) = form.operand_reads_and_writes();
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
            (effects, exact(form.byte_count()))
        }
        _ => match_semantic! {
            semantic, return Err(X86_64MachineEffectCatalogValidationError::TargetSemanticMismatch);
            [ScalarFloatCompareReg] => (use_clobber(vec![0, 1], vec![2], cached.mxcsr, cached.condition_flags), bound(9, 17));
            [MaterializeScalarFloatImmediate, PackedSseMaterializeZero] => (plain(vec![], vec![0]), bound(4, 5));
            [ScalarFloatCompareFlags] => (use_def(vec![0, 1], vec![], cached.mxcsr, cached.condition_flags), bound(4, 5));
            [PackedSdotAddI8x32ToI32x8Reg] => (plain(vec![0, 1, 2], vec![3, 4, 5]), bound(32, 62));
            [PackedUsdotAddU8I8x32ToI32x8Reg] => (plain(vec![0, 1, 2], vec![3, 4, 5]), bound(52, 62));
            [PackedConvertF32x8ToI32x8SaturatingReg] => (clobber(vec![0], vec![1], cached.ymm0_3), bound(26, 34));
            [InstalledInterruptCpuCheck, InstalledInterruptTaskCommit, InstalledInterruptTablePublication] => {
                let form = crate::form_effects::installed_interrupt::Form::from_semantic(semantic)
                    .ok_or(X86_64MachineEffectCatalogValidationError::TargetSemanticMismatch)?;
                (crate::form_effects::installed_interrupt::effects(form), bound(1, 2048))
            };
            [PortRegisterRead, PortRegisterWrite, ModelSpecificRead, ModelSpecificWrite,
                CpuFeatureProbe, TimeStampCounterRead, ControlRegisterRead, ControlRegisterWrite,
                GlobalDescriptorTableLoad, GlobalDescriptorTableStore, FxStateSave, FxStateRestore,
                PrivilegeInterruptReturn, PrivilegeSystemReturn, SystemRegisterRead,
                SystemRegisterWrite] => reg_access(crate::encoder_resolved(1, Some(40)))?;
            [ProcessorHalt, InterruptControl] => reg_access(Size::ExactBytes(1))?;
            [SwapGsBase] => reg_access(Size::ExactBytes(3))?;
            [SoftwareInterrupt] => reg_access(Size::ExactBytes(2))?;
            [TaskRegisterActivate, CodeSegmentReload, DataSegmentReload] => reg_access(crate::encoder_resolved(1, Some(512)))?;
            [TaskRegisterRead] => reg_access(crate::encoder_resolved(1, Some(8)))?;
            [SegmentSelectorRead] => reg_access(crate::encoder_resolved(1, Some(7)))?;
            [PrivilegeInterruptReturnFullContext, PrivilegeSystemReturnFullContext] => reg_access(crate::encoder_resolved(1, Some(128)))?;
            [CompareI64Zero, CompareI64, CompareI64Immediate] => {
                let reads = if semantic == Semantic::CompareI64 { vec![0, 1] } else { vec![0] };
                let mut effects = plain(reads, vec![]);
                effects.implicit_unit_defs = cached.slice(cached.condition_flags).to_vec();
                let width = if semantic == Semantic::CompareI64Immediate { bound(3, 7) } else { exact(3) };
                (effects, width)
            };
            [MaterializeBooleanEqual, MaterializeBooleanNotEqual, MaterializeBooleanU64LessThan,
                MaterializeBooleanI64LessThan, MaterializeBooleanU64LessOrEqual,
                MaterializeBooleanI64LessOrEqual] => (use_unit(vec![], vec![0], cached.condition_flags), bound(6, 8));
            [CountOnesU64, CountOnesU32] => {
                let mut effects = plain(vec![0], vec![1]);
                effects.implicit_unit_clobbers = units_of(&["rax", "rcx", "rdx", "condition_flags"]);
                (effects, if semantic == Semantic::CountOnesU64 { bound(80, 104) } else { bound(40, 60) })
            };
            [PackedClmulProductU64x2Reg] => (plain(vec![0, 1], vec![2]), exact(6));
            [PackedUnaryRoundReg] => (plain(vec![0], vec![1]), bound(5, 6));
            [PackedBinaryRoundReg] => (plain(vec![0, 1], vec![2]), bound(4, 12));
            [PackedTernaryRoundReg] => (clobber(vec![0, 1, 2], vec![3], cached.xmm0_3), bound(10, 24));
            [PackedClmulStepU64x2Reg] => (clobber(vec![0, 1], vec![2], cached.xmm0_3), bound(16, 17));
            [PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg] => (clobber(vec![0, 1], vec![2], cached.xmm0_1), bound(22, 33));
            [PackedClmulXorU64x2Reg] => (clobber(vec![0, 1, 2], vec![3], cached.xmm0_5), bound(20, 22));
            [PackedTableLookup2U8x16Reg] => (clobber(vec![0, 1, 2], vec![3], cached.xmm0_5), bound(80, 120));
            [PackedUdotAddU8x16ToU32x4Reg] => (clobber(vec![0, 1, 2], vec![3], cached.xmm0_5), bound(48, 72));
            [PackedSdotAddI8x16ToI32x4Reg] => (clobber(vec![0, 1, 2], vec![3], cached.xmm0_5), bound(64, 96));
            [PackedUsdotAddU8I8x16ToI32x4Reg] => (clobber(vec![0, 1, 2], vec![3], cached.xmm0_5), bound(36, 64));
            [PackedMulAddI16x8Reg, PackedMulSubI16x8Reg] => (clobber(vec![0, 1, 2], vec![3], cached.xmm0_3), bound(8, 12));
            [PackedWidenMulAddU8x8ToU16x8Reg] => (clobber(vec![0, 1, 2], vec![3], cached.xmm0_3), bound(16, 26));
            [PackedShiftLanesI16x8Reg, PackedShiftLanesU16x8Reg] => (clobber(vec![0, 1], vec![2], cached.xmm0_5), bound(64, 320));
            [ExactDivideU64] => {
                let mut effects = clobber(vec![0, 1, 3], vec![2], cached.rdx_condition_flags);
                effects.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
                (effects, exact(3))
            };
            [MultiplyHighU64, MultiplyHighI64] => (clobber_flags(vec![0, 1], vec![2, 3]), exact(3));
            [WrappingRemainderI64, WrappingDivideI64, ExactRemainderU64, ExactRemainderI64,
                ExactDivideI64] => {
                let mut effects = clobber_flags(vec![0, 1], vec![2, 3]);
                effects.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
                let bytes = match semantic {
                    Semantic::WrappingRemainderI64 | Semantic::WrappingDivideI64 => 16,
                    Semantic::ExactDivideI64 => 5,
                    _ => 8,
                };
                (effects, exact(bytes))
            };
            [Jump] => (branch(true), exact(5));
            [ConditionalBranchNonZero, ConditionalBranchZero, ConditionalBranchU64LessThan,
                ConditionalBranchI64LessThan, ConditionalBranchU64GreaterOrEqual,
                ConditionalBranchI64GreaterOrEqual, ConditionalBranchU64LessOrEqual,
                ConditionalBranchU64GreaterThan] => (branch(false), bound(2, 6));
            [ReturnScalar, ReturnAggregate, ReturnUnit] => ({
                let stack_pointer = cached.rsp_view;
                let mut effects = use_def(vec![], vec![], cached.rsp, cached.rsp_rip);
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
            }, exact(1));
            [PackedAddI16x8Reg, PackedSubI16x8Reg, PackedAddU8x16Reg, PackedUnpackLowBytesU8x16Reg,
                PackedUnpackHighBytesU8x16Reg, PackedMinI16x8Reg, PackedBitAndI16x8Reg,
                PackedBitAndNotI16x8Reg, PackedAddU32x4Reg, PackedBitXorU64x2Reg, PackedAddF32x4Reg,
                PackedAddF32x8Reg, PackedSubF32x8Reg, PackedMulF32x8Reg, PackedAddI16x16Reg,
                PackedMinI16x16Reg, PackedSadU8x32Reg, PackedMinU16x16Reg, PackedMaxU16x16Reg,
                PackedMinU32x8Reg, PackedMaxU32x8Reg, PackedMaxI16x16Reg, PackedAndNotU8x32Reg,
                PackedSubI16x16Reg, PackedMulI16x16Reg, PackedMulHighI16x16Reg,
                PackedMulAddBytesU8I8SatToI16x16Reg, PackedUnpackLowBytesU8x32Reg,
                PackedUnpackHighBytesU8x32Reg, PackedMaddI16x16ToI32x8Reg, PackedAddI32x8Reg,
                PackedSubI32x8Reg, PackedAddU8x32Reg, PackedSubU8x32Reg, PackedSaturatingAddU8x32Reg,
                PackedSaturatingSubU8x32Reg, PackedSaturatingAddI16x16Reg,
                PackedSaturatingSubI16x16Reg, PackedXorU8x32Reg, PackedAndU8x32Reg, PackedOrU8x32Reg,
                PackedSaturatingAddI8x32Reg, PackedSaturatingAddU16x16Reg,
                PackedSaturatingSubU16x16Reg, PackedCmpEqI16x16Reg, PackedAddI64x4Reg,
                PackedSubI64x4Reg, PackedCmpEqI64x4Reg, PackedCmpGtI64x4Reg,
                PackedSaturatingSubI8x32Reg, PackedMinI8x32Reg, PackedMaxI8x32Reg,
                PackedCmpGtI8x32Reg, PackedMinU8x32Reg, PackedShuffleBytesU8x32Reg,
                PackedMaxU8x32Reg, PackedUnpackLowWordsI16x16Reg, PackedUnpackHighWordsI16x16Reg,
                PackedPackInLanesI32x8ToI16x16Reg, PackedUnpackLowDoublewordsI16x16Reg,
                PackedUnpackHighDoublewordsI16x16Reg, PackedUnpackLowQuadwordsI16x16Reg,
                PackedUnpackHighQuadwordsI16x16Reg, PackedNarrowPairInLanesI16x16ToU8x32Reg,
                PackedBitAndU8x16Reg, PackedBitAndU32x4Reg, PackedBitXorU32x4Reg,
                PackedBitOrU32x4Reg, PackedSubU8x16Reg, PackedMinU8x16Reg, PackedMaxU8x16Reg,
                PackedDivF32x4Reg, PackedAddF64x2Reg, PackedSubF64x2Reg, PackedMulF64x2Reg,
                PackedDivF64x2Reg, PackedMulHighI16x8Reg, PackedAddU64x2Reg, PackedSubU64x2Reg,
                PackedMaxI16x8Reg, PackedSaturatingAddU8x16Reg, PackedSaturatingSubU8x16Reg,
                PackedSaturatingAddI8x16Reg, PackedSaturatingSubI8x16Reg, PackedSaturatingAddI16x8Reg,
                PackedSaturatingSubI16x8Reg, PackedSaturatingAddU16x8Reg, PackedSaturatingSubU16x8Reg,
                PackedAvgU8x16Reg, PackedAvgU16x8Reg, PackedMulHighU16x8Reg,
                PackedMulAddWordsToI32x4Reg, PackedMulAddBytesU8I8SatToI16x8Reg, PackedSubF32x4Reg,
                PackedMulF32x4Reg, PackedConcatU8x8Reg, PackedMulI16x8Reg, PackedBitOrU8x16Reg,
                PackedSubI32x4Reg] => (plain(vec![0, 1], vec![2]), bound(4, 6));
            [PackedCmpF32x8Reg, PackedMulI32x8Reg, PackedMinI32x8Reg, PackedMaxI32x8Reg,
                PackedCmpEqF32x4Reg, PackedCmpLtF32x4Reg, PackedCmpLeF32x4Reg, PackedCmpEqF64x2Reg,
                PackedCmpLtF64x2Reg, PackedCmpLeF64x2Reg, PackedMinI8x16Reg, PackedMaxI8x16Reg,
                PackedMinU16x8Reg, PackedMaxU16x8Reg, PackedMinI32x4Reg, PackedMaxI32x4Reg,
                PackedMinU32x4Reg, PackedMaxU32x4Reg, PackedMulHighRoundScaleI16x16RawReg,
                PackedMulI32x4Reg] => (plain(vec![0, 1], vec![2]), bound(5, 6));
            [ByteViewAddress, AddShiftedLeftI64, WrappingAddI64, ExactAddI64, PackedCmpGtI16x8Reg,
                PackedVexShiftLeftUniformI16x8Reg, PackedCmpGtI16x16Reg, PackedEqualU8x32Reg,
                PackedCmpEqU8x16Reg, PackedCmpGtI8x16Reg, PackedBitAndNotU32x4Reg,
                PackedCmpEqU32x4Reg, PackedCmpGtI32x4Reg, PackedCmpEqI16x8Reg,
                PackedPackI32x4PairToI16x8SaturatingReg,
                PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg,
                PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg,
                PackedNarrowPairI16x8ToU8x16SaturatingReg,
                PackedShiftLeftUniformI16x8Reg] => (plain(vec![0, 1], vec![2]), bound(4, 5));
            [PackedSraI16x16Reg, PackedSraI32x8Reg, PackedSllI32x8Reg, PackedSrlI32x8Reg,
                PackedSllI16x16Reg, PackedSrlI16x16Reg, PackedAbsI8x32Reg, PackedAbsI16x16Reg,
                PackedAbsI32x8Reg, PackedShiftRightArithmeticI16x8Reg,
                PackedShiftRightLogicalU32x4Reg, PackedShiftLeftI16x8Reg,
                PackedShiftRightLogicalI16x8Reg, PackedShiftLeftU64x2Reg,
                PackedShiftRightLogicalU64x2Reg, PackedShiftLeftBytesU8x16Reg,
                PackedShiftRightBytesU8x16Reg, PackedShuffleU32x4Reg] => (plain(vec![0], vec![1]), bound(5, 6));
            [Float64ToBits, BitsToFloat64, PackedSplatF32x8Reg, PackedWidenU8x16ToI16x16Reg,
                PackedWidenI16x8ToI32x8Reg, PackedWidenU8x8ToI32x8Reg, PackedFromGpr64ZeroExtend,
                PackedToGpr64, PackedWidenU8x8ToI16x8Reg, PackedAbsI16x8Reg, PackedAbsI8x16Reg,
                PackedAbsI32x4Reg, PackedConvertF16x4ToF32x4Reg] => (plain(vec![0], vec![1]), exact(5));
            [PackedConvertI32x8ToF32x8Reg, Float32ToBits, BitsToFloat32, PackedMovemaskU8x16Reg,
                PackedMovemaskU8x32Reg, PackedMovemaskU32x4Reg, PackedMovemaskU64x2Reg,
                PackedNarrowI16x8ToU8x8SaturatingReg,
                PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg, PackedSqrtF32x4Reg,
                PackedSqrtF64x2Reg, PackedConvertI32x4ToF32x4Reg] => (plain(vec![0], vec![1]), bound(4, 5));
            [WrappingShiftLeftI64, WrappingShiftRightI64, WrappingShiftRightU64, ExactShiftLeftI64,
                ExactShiftRightI64, ExactShiftRightU64, ExactSubtractI64, WrappingSubtractI64,
                ExactMultiplyI64, WrappingMultiplyI64] => (clobber_flags(vec![0, 1], vec![2]), None);
            [PackedAlignRightBytesU8x32Reg, PackedPermute2x128I16x16Reg, PackedIntegerBinary512,
                PackedAddF32x16, PackedMulF32x16, PackedBlendHalvesI256Reg,
                PackedInsertHigh128Of256Reg, PackedAlignRightBytesU8x16Reg] => (plain(vec![0, 1], vec![2]), exact(6));
            [PackedWidenU8x32ToI16x32Reg, PackedBroadcastGpr512, PackedExtractHigh128Of256Reg,
                PackedHighToGpr64, PackedLaneToGpr, PackedConvertF32x4ToF16x4Reg] => (plain(vec![0], vec![1]), exact(6));
            [PackedFmaF32x8Reg, PackedFmaF32x4Reg, PackedFmaF64x2Reg, PackedMulSubI32x4Reg,
                PackedMulAddI32x4Reg] => (plain(vec![0, 1, 2], vec![3]), bound(5, 10));
            [ExactAddI64Immediate, ExactSubtractI64Immediate, WrappingAddI64Immediate,
                WrappingSubtractI64Immediate] => (plain(vec![0], vec![1]), bound(4, 8));
            [PackedCmpEqU64x2Reg, PackedCmpGtI64x2Reg, PackedTblU8x16RawReg,
                PackedMulHighRoundScaleI16x8RawReg] => (plain(vec![0, 1], vec![2]), bound(5, 5));
            [PackedMinF32x4Reg, PackedMaxF32x4Reg, PackedMinF64x2Reg, PackedMaxF64x2Reg] => (clobber(vec![0, 1], vec![2], cached.xmm0_3), bound(34, 48));
            [BitwiseAndI64, BitwiseOrI64, BitwiseXorI64] => (clobber_flags(vec![0, 1], vec![2]), bound(3, 6));
            [Bmi1TrailingZerosU64, LzcntU64, Bmi1BlsrI64, Sse42CountOnesU64] => (clobber_flags(vec![0], vec![1]), exact(5));
            [PackedAbsF32x4Reg, PackedAbsF64x2Reg, PackedNegF64x2Reg] => (clobber(vec![0], vec![1], cached.xmm0_3), bound(12, 32));
            [PackedCmpGeU16x8Reg, PackedCmpGtU16x8Reg, PackedSubHalvingU16x8Reg] => (clobber(vec![0, 1], vec![2], cached.xmm0_3), bound(12, 64));
            [PackedConvertF16x8ToF32x8Reg, PackedWidenLowI16x8ToI32x4Reg, PackedWidenI16x4ToI32x4Reg] => (plain(vec![0], vec![1]), bound(5, 5));
            [PackedCopy128Reg, PackedCopy512Reg, PackedCopy256Reg] => (plain(vec![0], vec![1]), bound(0, 6));
            [PackedPermuteVarI32x8Reg, Bmi2WrappingShiftI64, Bmi2ExactShiftI64] => (plain(vec![0, 1], vec![2]), exact(5));
            [ShiftRightU64Immediate, ShiftRightI64Immediate, RotateRightI64Immediate] => (clobber_flags(vec![0], vec![1]), bound(3, 7));
            [BitwiseAndI64Mask, BitwiseAndI64Immediate] => (clobber_flags(vec![0], vec![1]), bound(3, 10));
            [BitwiseNotI64, SwapBytesU64] => (plain(vec![0], vec![1]), bound(3, 6));
            [BitwiseOrI64Immediate, BitwiseXorI64Immediate] => (clobber_flags(vec![0], vec![1]), bound(4, 10));
            [Bmi1AndnI64, Bmi2BzhiU64] => (clobber_flags(vec![0, 1], vec![2]), exact(5));
            [Bmi1TrailingZerosU32, LzcntU32, Sse42CountOnesU32] => (clobber_flags(vec![0], vec![1]), bound(4, 5));
            [CopyFloat64, PackedExtractLow128Of256Reg] => (plain(vec![0], vec![1]), bound(0, 5));
            [ExactMultiplyI64Immediate, WrappingMultiplyI64Immediate] => (clobber_flags(vec![0], vec![1]), bound(4, 7));
            [PackedFmaF32x16, PackedUsdotAddU8I8x64ToI32x16] => (plain(vec![0, 1, 2], vec![3]), exact(6));
            [PackedMaterializeZero, PackedMaterializeZero256] => (plain(vec![], vec![0]), bound(4, 6));
            [PackedMinF32x8Reg, PackedMaxF32x8Reg] => (clobber(vec![0, 1], vec![2], cached.ymm0_3), bound(34, 52));
            [PackedPackI32x8ToI16x16Reg, PackedNarrowI16x16ToU8x32Reg] => (plain(vec![0, 1], vec![2]), bound(10, 11));
            [PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg,
                PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg] => (clobber(vec![0], vec![1], cached.xmm0_3), bound(4, 48));
            [PackedShiftRightArithmeticI32x4Reg, PackedShiftLeftU32x4Reg] => (plain(vec![0], vec![1]), bound(5, 11));
            [PackedWidenHighI16x8ToI32x4Reg, PackedWidenDupU8x4ToI16x8Reg] => (plain(vec![0], vec![1]), bound(9, 10));
            [PackedWidenLowInLanesU8x32Reg, PackedWidenHighInLanesU8x32Reg] => (plain(vec![0], vec![1]), bound(9, 11));
            [SignExtendI8, SignExtendI16] => (plain(vec![0], vec![1]), exact(4));
            [Vpternlogd256, Vpternlogd512] => (plain(vec![0, 1, 2], vec![3]), exact(7));
            [ZeroExtendU8, ZeroExtendU16] => (plain(vec![0], vec![1]), bound(3, 4));
            [AtomicFence] => (MachineEncodedEffects::atomic_fence_v1(), exact(3));
            [CopyI64] => (plain(vec![0], vec![1]), bound(0, 3));
            [CpuPause] => (plain(Vec::new(), Vec::new()), exact(2));
            [CpuNop] => (plain(Vec::new(), Vec::new()), exact(1));
            [Crash] => (MachineEncodedEffects::crash_v1(cached.slice(cached.rip)), exact(2));
            [ExtendIntegerWord] => (clobber_flags(vec![0], vec![1]), bound(6, 11));
            [ImageAddress] => (plain(vec![], vec![0]), exact(7));
            [TrailingZerosNonZeroU64] => (clobber_flags(vec![0], vec![1]), exact(4));
            [TrailingZerosNonZeroU32] => (clobber_flags(vec![0], vec![1]), bound(3, 4));
            [LeadingZerosNonZeroU64] => (clobber_flags(vec![0], vec![1]), bound(7, 8));
            [LeadingZerosNonZeroU32] => (clobber_flags(vec![0], vec![1]), bound(6, 8));
            [LeadingZerosU32] => (clobber_flags(vec![0], vec![1]), bound(13, 16));
            [LeadingZerosU64] => (clobber_flags(vec![0], vec![1]), bound(14, 16));
            [MaterializeI64] => (plain(vec![], vec![0]), bound(5, 10));
            [MemoryFence] => (MachineEncodedEffects::catalog_fence_v1(), exact(3));
            [PackedAbsDiffI16x16Reg] => (clobber(vec![0, 1], vec![2], cached.ymm0_3), bound(12, 15));
            [PackedAbsDiffI16x8Reg] => (clobber(vec![0, 1], vec![2], cached.xmm0_3), bound(16, 18));
            [PackedAvxVnniDotAddU8I8x32Reg] => (plain(vec![0, 1, 2], vec![3]), bound(5, 6));
            [PackedBitSelectF32x4Reg] => (clobber(vec![0, 1, 2], vec![3], cached.xmm0_1), bound(4, 20));
            [PackedBitSelectI16x8Reg] => (clobber(vec![0, 1, 2], vec![3], cached.xmm0_4), bound(12, 15));
            [PackedBroadcastGpr] => (plain(vec![0], vec![1]), bound(9, 21));
            [PackedBroadcastGpr256] => (plain(vec![0], vec![1]), exact(10));
            [PackedConvertF32x4ToI32x4SaturatingReg] => (clobber(vec![0], vec![1], cached.xmm0_3), bound(26, 32));
            [PackedConvertF32x8ToF16x8Reg] => (plain(vec![0], vec![1]), bound(6, 6));
            [PackedExtract256Of512Reg] => (plain(vec![0], vec![1]), bound(0, 13));
            [PackedFromGpr64Pair] => (plain(vec![0, 1], vec![2]), exact(11));
            [PackedHsumF32x8ToF32Reg] => (clobber(vec![0], vec![1], cached.xmm0_1), bound(18, 21));
            [PackedInsertHigh256Of512Reg] => (plain(vec![0, 1], vec![2]), exact(7));
            [PackedIntegerUnary512] => (plain(vec![0], vec![1]), bound(6, 7));
            [PackedMaterializeZero512] => (plain(vec![], vec![0]), exact(6));
            [PackedMulHighRoundScaleI16x16Reg] => (clobber(vec![0, 1], vec![2], cached.ymm0_3), bound(22, 26));
            [PackedMulHighRoundScaleI16x8Reg] => (clobber(vec![0, 1], vec![2], cached.xmm0_3), bound(22, 26));
            [PackedNarrowI32x4ToI16x4SaturatingReg] => (plain(vec![0], vec![1]), bound(8, 10));
            [PackedNarrowI32x4ToI16x4WrappingReg] => (plain(vec![0], vec![1]), bound(19, 23));
            [PackedNegF32x4Reg] => (clobber(vec![0], vec![1], cached.xmm0_1), bound(12, 20));
            [PackedReduceFloatReg] => (clobber(vec![0], vec![1], cached.xmm0_3), bound(8, 128));
            [PackedReduceIntReg] => (clobber(vec![0], vec![1], cached.xmm0_3), bound(20, 160));
            [PackedRoundingShiftRightArithmeticI32x4Reg] => (clobber(vec![0], vec![1], cached.xmm0_1), bound(4, 23));
            [PackedSanitizeTblIndicesU8x16Reg] => (plain(vec![0], vec![1]), bound(25, 31));
            [PackedShuffleGeneralI16x8Reg] => (clobber(vec![0, 1], vec![2], cached.rax), bound(84, 101));
            [PackedShuffleI16x8Reg] => (plain(vec![0, 1], vec![2]), bound(4, 10));
            [PackedSseBinary128Reg] => (plain(vec![0, 1], vec![2]), bound(3, 6));
            [PackedSseUnary128Reg] => (plain(vec![0], vec![1]), bound(4, 6));
            [PackedTblU8x16Reg] => (plain(vec![0, 1], vec![2]), bound(30, 36));
            [PackedUdotU8x16ToU32x4Reg] => (clobber(vec![0, 1], vec![2], cached.xmm0_4), bound(41, 45));
            [PackedWidenAddHighU8x16ToI16x8Reg] => (clobber(vec![0, 1], vec![2], cached.xmm0_3), bound(20, 28));
            [PackedWidenAddU8x8ToI16x8Reg] => (clobber(vec![0, 1], vec![2], cached.xmm0_3), bound(12, 18));
            [PackedWidenMulU8x8ToU16x8Reg] => (clobber(vec![0, 1], vec![2], cached.xmm0_3), bound(12, 22));
            [PortWrite] => (
                crate::form_effects::port_write::effects(),
                exact(crate::form_effects::port_write::IMMEDIATE_PORT_WRITE_WIDTH as u16),
            );
            [PrefetchRead] => (plain(vec![0], Vec::new()), bound(3, 5));
            [PrivilegedCrash] => (
                MachineEncodedEffects::privileged_stop_v1(
                    cached.slice(cached.rip),
                    cached.slice(cached.control_flags),
                ),
                exact(4),
            );
            [RotateRightI32Immediate] => (clobber_flags(vec![0], vec![1]), bound(2, 7));
            [ScalarFloatBinaryReg] => (use_unit(vec![0, 1], vec![2], cached.mxcsr), bound(4, 5));
            [ScalarFloatUnaryReg] => (use_unit(vec![0], vec![1], cached.mxcsr), bound(4, 5));
            [SelectI64] => (use_unit(vec![0, 1], vec![2], cached.condition_flags), bound(4, 7));
            [ShiftLeftI64Immediate] => (clobber_flags(vec![0], vec![1]), bound(3, 8));
            [SignExtendI32] => (plain(vec![0], vec![1]), exact(3));
            [SwapBytesU32] => (plain(vec![0], vec![1]), bound(2, 6));
            [TrailingZerosU32] => (clobber_flags(vec![0], vec![1]), bound(10, 12));
            [TrailingZerosU64] => (clobber_flags(vec![0], vec![1]), bound(11, 12));
            [VZeroUpper] => (clobber(vec![], vec![], cached.ymm_high), exact(3));
            [Vpternlogd128] => (plain(vec![0, 1, 2], vec![3]), bound(7, 13));
            [ZeroExtendU32] => (plain(vec![0], vec![1]), bound(2, 3));
        },
    })
}

fn encoded_effects(
    semantic: Semantic,
    variant: u32,
) -> Result<MachineEncodedEffects, X86_64MachineEffectCatalogValidationError> {
    encoded_and_size(semantic, variant).map(|(effects, _)| effects)
}

fn size(semantic: Semantic) -> Result<Size, X86_64MachineEffectCatalogValidationError> {
    encoded_and_size(semantic, 0)?
        .1
        .ok_or(X86_64MachineEffectCatalogValidationError::TargetSemanticMismatch)
}

fn saturating_form(
    semantic: Semantic,
    carrier: SaturatingCarrier,
) -> Result<SaturatingForm, X86_64MachineEffectCatalogValidationError> {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Subset dispatch over 600+ variant ISA catalog enum; fails closed.
    let operation = match semantic {
        Semantic::SaturatingAdd(_) => SaturatingOperation::Add,
        Semantic::SaturatingSubtract(_) => SaturatingOperation::Subtract,
        Semantic::SaturatingDivide(_) => SaturatingOperation::Divide,
        Semantic::SaturatingRemainder(_) => SaturatingOperation::Remainder,
        Semantic::SaturatingMultiply(_) => SaturatingOperation::Multiply,
        _ => return Err(X86_64MachineEffectCatalogValidationError::TargetSemanticMismatch),
    };
    Ok(SaturatingForm::of(operation, carrier))
}

#[cfg(test)]
mod tests;
