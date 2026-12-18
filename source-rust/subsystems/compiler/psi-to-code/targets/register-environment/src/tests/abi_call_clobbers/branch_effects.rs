/*
We verify that the machine-effect catalog declares the exact condition-code
custody, control-flow barrier class, and encoded branch/jump shape for every
selected conditional and unconditional branch rule across all supported targets,
and rejects per-fact corruptions.
*/

use super::{
    Architecture, EffectRejection, RegisterConstraintKey, abi_case_context, assert_faulting_trap,
    assert_storage_free, baseline_target_register_environment, binds_catalog_provenance,
    declaration_mut, declared_pairs, encoded_mut, flags_view, named_view, produced_effects,
    row_and_declaration, scalar_abi_cases, sole_alternative, sorted_unique, stack_pointer_view,
    validate_effects,
};
use selected_instructions::{
    MachineAlternativeApplicability, MachineBarrier, MachineCallEffect, MachineCleanupEffect,
    MachineEffectCatalogValidationError, MachineEncodedControlEffect, MachineEncodedMemoryEffect,
    MachineEncodedStackEffect, MachineEncodedTrapBehavior, MachineMemoryEffect,
    MachineSemanticKind, MachineSizeKnowledge, MachineTrapBehavior,
};

fn selected_branch_rules(
    environment: &crate::ValidatedTargetRegisterEnvironment,
) -> Vec<(RegisterConstraintKey, MachineSemanticKind)> {
    let keys = environment.selected_keys();
    let mut rules: Vec<_> = [
        MachineSemanticKind::ConditionalBranchNonZero,
        MachineSemanticKind::ConditionalBranchZero,
        MachineSemanticKind::ConditionalBranchU64LessThan,
        MachineSemanticKind::ConditionalBranchI64LessThan,
        MachineSemanticKind::ConditionalBranchU64GreaterOrEqual,
        MachineSemanticKind::ConditionalBranchI64GreaterOrEqual,
        MachineSemanticKind::ConditionalBranchU64LessOrEqual,
        MachineSemanticKind::ConditionalBranchU64GreaterThan,
    ]
    .into_iter()
    .map(|semantic| (keys.conditional_branch, semantic))
    .chain(std::iter::once((keys.jump, MachineSemanticKind::Jump)))
    .collect();
    if let Some(branch_if_zero) = keys.branch_if_zero {
        rules.push((branch_if_zero, MachineSemanticKind::BranchIfNonZeroI64));
        rules.push((branch_if_zero, MachineSemanticKind::BranchIfZeroI64));
    }
    rules
}

struct BranchContract {
    conditional: bool,
    reads_flags: bool,
    operand_reads: &'static [u16],
    control: MachineEncodedControlEffect,
}

fn branch_contract(semantic: MachineSemanticKind) -> BranchContract {
    use MachineSemanticKind::*;
    match semantic {
        ConditionalBranchNonZero
        | ConditionalBranchZero
        | ConditionalBranchU64LessThan
        | ConditionalBranchI64LessThan
        | ConditionalBranchU64GreaterOrEqual
        | ConditionalBranchI64GreaterOrEqual
        | ConditionalBranchU64LessOrEqual
        | ConditionalBranchU64GreaterThan => BranchContract {
            conditional: true,
            reads_flags: true,
            operand_reads: &[],
            control: MachineEncodedControlEffect::ConditionalRelativeBranchV1,
        },
        BranchIfNonZeroI64 | BranchIfZeroI64 => BranchContract {
            conditional: true,
            reads_flags: false,
            operand_reads: &[0],
            control: MachineEncodedControlEffect::ConditionalRelativeBranchV1,
        },
        Jump => BranchContract {
            conditional: false,
            reads_flags: false,
            operand_reads: &[],
            control: MachineEncodedControlEffect::UnconditionalRelativeBranchV1,
        },
        other => panic!("{other:?} is not a selected branch rule"),
    }
}

fn expected_size(
    semantic: MachineSemanticKind,
    architecture: Architecture,
) -> MachineSizeKnowledge {
    use MachineSemanticKind::*;
    match architecture {
        Architecture::X86_64 => match semantic {
            ConditionalBranchNonZero | ConditionalBranchZero => {
                MachineSizeKnowledge::EncoderResolved {
                    minimum_bytes: 2,
                    maximum_bytes: Some(6),
                }
            }
            ConditionalBranchU64LessThan
            | ConditionalBranchI64LessThan
            | ConditionalBranchU64GreaterOrEqual
            | ConditionalBranchI64GreaterOrEqual
            | ConditionalBranchU64LessOrEqual
            | ConditionalBranchU64GreaterThan => MachineSizeKnowledge::ExactBytes(6),
            Jump => MachineSizeKnowledge::ExactBytes(5),
            other => panic!("{other:?} is not a selected branch rule"),
        },
        Architecture::Aarch64 => match semantic {
            ConditionalBranchNonZero
            | ConditionalBranchZero
            | BranchIfNonZeroI64
            | BranchIfZeroI64
            | ConditionalBranchU64LessThan
            | ConditionalBranchI64LessThan
            | ConditionalBranchU64GreaterOrEqual
            | ConditionalBranchI64GreaterOrEqual
            | ConditionalBranchU64LessOrEqual
            | ConditionalBranchU64GreaterThan => MachineSizeKnowledge::EncoderResolved {
                minimum_bytes: 4,
                maximum_bytes: Some(8),
            },
            Jump => MachineSizeKnowledge::ExactBytes(4),
            other => panic!("{other:?} is not a selected branch rule"),
        },
        Architecture::Wasm32
        | Architecture::Wasm64
        | Architecture::Alpha
        | Architecture::Riscv64 => unreachable!(),
    }
}

#[test]
fn every_selected_branch_rule_binds_the_declared_abi_control_contract() {
    for case in scalar_abi_cases() {
        let environment = baseline_target_register_environment(case.target).unwrap();
        let (model, convention, catalog, keys) = abi_case_context(&environment, case);
        let branch_rules = selected_branch_rules(&environment);
        let expected_count = if keys.branch_if_zero.is_some() { 11 } else { 9 };
        assert_eq!(
            branch_rules.len(),
            expected_count,
            "{} selects an unexpected branch roster",
            case.convention
        );

        let declared = declared_pairs(&catalog, |declaration| {
            matches!(
                declaration.semantic,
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
                    | MachineSemanticKind::Jump
            )
        });
        assert_eq!(
            declared,
            sorted_unique(branch_rules.iter().copied()),
            "{}",
            case.convention
        );
        let encoded = declared_pairs(&catalog, |declaration| {
            declaration.alternatives.iter().any(|alternative| {
                matches!(
                    alternative.encoded.control,
                    MachineEncodedControlEffect::ConditionalRelativeBranchV1
                        | MachineEncodedControlEffect::UnconditionalRelativeBranchV1
                )
            })
        });
        assert_eq!(
            encoded,
            sorted_unique(branch_rules.iter().copied()),
            "{}",
            case.convention
        );

        binds_catalog_provenance(&catalog, case, &environment, keys);

        let flags = flags_view(model, case);
        let program_counter = named_view(
            model,
            case.target,
            "rip",
            "pc",
            "branch matrix names a program-counter view",
        );
        assert!(
            program_counter
                .units
                .iter()
                .all(|unit| convention.fixed.contains(unit)),
            "{} must fix the program counter",
            case.convention
        );
        assert!(
            flags.units.iter().all(|unit| {
                convention.caller_saved.contains(unit)
                    && !convention.callee_saved.contains(unit)
                    && !convention.fixed.contains(unit)
            }),
            "{} must keep the condition codes volatile",
            case.convention
        );

        for (key, semantic) in &branch_rules {
            let contract = branch_contract(*semantic);
            let (row, declaration) = row_and_declaration(&environment, &catalog, *key, *semantic);
            assert_eq!(declaration.semantic, *semantic, "{key:?}");
            assert_eq!(declaration.barrier, MachineBarrier::ControlFlow, "{key:?}");
            assert_eq!(declaration.call, MachineCallEffect::NoneV1, "{key:?}");
            assert_eq!(declaration.cleanup, MachineCleanupEffect::NoneV1, "{key:?}");
            assert_eq!(declaration.memory, MachineMemoryEffect::NoneV1, "{key:?}");
            assert_eq!(declaration.trap, MachineTrapBehavior::NeverV1, "{key:?}");

            assert_eq!(row.operands.len(), contract.operand_reads.len(), "{key:?}");
            assert_eq!(
                row.implicit_uses,
                if contract.reads_flags {
                    sorted_unique(
                        flags
                            .units
                            .iter()
                            .chain(program_counter.units.iter())
                            .copied(),
                    )
                } else {
                    program_counter.units.clone()
                },
                "{key:?}"
            );
            assert_eq!(row.implicit_defs, program_counter.units, "{key:?}");
            assert!(row.clobbers.is_empty(), "{key:?}");
            assert!(
                row.implicit_uses
                    .iter()
                    .chain(&row.implicit_defs)
                    .all(|unit| !convention.callee_saved.contains(unit)),
                "{key:?} implicit state must not include callee-saved units"
            );

            let alternative = sole_alternative(declaration, *semantic, *key);
            assert_eq!(
                alternative.size,
                expected_size(*semantic, case.target.architecture),
                "{key:?}"
            );
            let encoded = &alternative.encoded;
            assert_eq!(
                encoded.external_operand_reads.as_slice(),
                contract.operand_reads,
                "{key:?}"
            );
            assert!(encoded.external_operand_writes.is_empty(), "{key:?}");
            assert_eq!(encoded.implicit_unit_uses, row.implicit_uses, "{key:?}");
            assert_eq!(encoded.implicit_unit_defs, row.implicit_defs, "{key:?}");
            assert_eq!(encoded.implicit_unit_clobbers, row.clobbers, "{key:?}");
            assert_storage_free(encoded, *key);
            assert_faulting_trap(encoded, *key);
            assert_eq!(encoded.control, contract.control, "{key:?}");
        }
    }
}

#[test]
fn every_selected_branch_rule_rejects_encoded_control_forgery_on_every_target() {
    for case in scalar_abi_cases() {
        let environment = baseline_target_register_environment(case.target).unwrap();
        let model = environment.physical().model();
        let catalog = produced_effects(case, environment.constraints());
        let stack_pointer = stack_pointer_view(model, case);
        let flags = flags_view(model, case);
        let program_counter =
            named_view(model, case.target, "rip", "pc", "target names no such view");
        for (key, semantic) in selected_branch_rules(&environment) {
            let contract = branch_contract(semantic);
            macro_rules! reject_encoded {
                ($corrupted:expr, $message:literal $(, $arg:expr)*) => {
                    assert_eq!(
                        validate_effects(case, environment.constraints(), $corrupted),
                        Err(EffectRejection::Structural(
                            MachineEffectCatalogValidationError::InvalidEncodedEffects(semantic)
                        )),
                        $message $(, $arg)*
                    );
                };
            }

            let mut corrupted = catalog.clone();
            encoded_mut(&mut corrupted, key, semantic, 0).control = if contract.conditional {
                MachineEncodedControlEffect::UnconditionalRelativeBranchV1
            } else {
                MachineEncodedControlEffect::ConditionalRelativeBranchV1
            };
            reject_encoded!(
                corrupted,
                "{key:?} borrowed sibling control shape must reject"
            );

            let mut corrupted = catalog.clone();
            encoded_mut(&mut corrupted, key, semantic, 0).control =
                MachineEncodedControlEffect::ReturnFromActivationStackV1;
            reject_encoded!(
                corrupted,
                "{key:?} borrowed return control shape must reject"
            );

            for control in [
                MachineEncodedControlEffect::FallThroughV1,
                MachineEncodedControlEffect::DirectRelativeCallV1,
                MachineEncodedControlEffect::HostedExitOrTrapV1,
            ] {
                let mut corrupted = catalog.clone();
                encoded_mut(&mut corrupted, key, semantic, 0).control = control;
                reject_encoded!(
                    corrupted,
                    "{key:?} foreign control shape {control:?} must reject"
                );
            }

            let mut corrupted = catalog.clone();
            encoded_mut(&mut corrupted, key, semantic, 0).trap =
                MachineEncodedTrapBehavior::NeverV1;
            assert_eq!(
                validate_effects(case, environment.constraints(), corrupted),
                Err(EffectRejection::SemanticMismatch),
                "{key:?} understated encoded trap must reject"
            );

            let mut corrupted = catalog.clone();
            encoded_mut(&mut corrupted, key, semantic, 0).trap =
                MachineEncodedTrapBehavior::HostedWriteFailureV1;
            reject_encoded!(corrupted, "{key:?} hosted trap shape must reject");

            let mut corrupted = catalog.clone();
            encoded_mut(&mut corrupted, key, semantic, 0).memory =
                MachineEncodedMemoryEffect::ReadPointerV1 {
                    pointer_operand: 0,
                    byte_count: 8,
                };
            reject_encoded!(corrupted, "{key:?} forged memory footprint must reject");
            let mut corrupted = catalog.clone();
            encoded_mut(&mut corrupted, key, semantic, 0).stack =
                MachineEncodedStackEffect::PopBytesV1 {
                    stack_pointer: stack_pointer.id,
                    byte_count: 8,
                };
            reject_encoded!(corrupted, "{key:?} forged stack lifecycle must reject");

            let mut corrupted = catalog.clone();
            encoded_mut(&mut corrupted, key, semantic, 0)
                .external_operand_reads
                .push(1);
            reject_encoded!(corrupted, "{key:?} forged operand read must reject");
            let mut corrupted = catalog.clone();
            encoded_mut(&mut corrupted, key, semantic, 0)
                .external_operand_writes
                .push(0);
            reject_encoded!(corrupted, "{key:?} forged operand write must reject");

            if contract.reads_flags {
                let mut corrupted = catalog.clone();
                encoded_mut(&mut corrupted, key, semantic, 0)
                    .implicit_unit_uses
                    .retain(|unit| !flags.units.contains(unit));
                reject_encoded!(corrupted, "{key:?} lost condition-code use must reject");
            }
            let mut corrupted = catalog.clone();
            encoded_mut(&mut corrupted, key, semantic, 0)
                .implicit_unit_uses
                .retain(|unit| !program_counter.units.contains(unit));
            reject_encoded!(corrupted, "{key:?} lost program-counter use must reject");
            let mut corrupted = catalog.clone();
            encoded_mut(&mut corrupted, key, semantic, 0)
                .implicit_unit_defs
                .retain(|unit| !program_counter.units.contains(unit));
            reject_encoded!(
                corrupted,
                "{key:?} lost program-counter definition must reject"
            );

            let mut corrupted = catalog.clone();
            encoded_mut(&mut corrupted, key, semantic, 0)
                .implicit_unit_uses
                .push(stack_pointer.units[0]);
            reject_encoded!(corrupted, "{key:?} forged stack-pointer use must reject");
            let mut corrupted = catalog.clone();
            encoded_mut(&mut corrupted, key, semantic, 0)
                .implicit_unit_defs
                .push(stack_pointer.units[0]);
            reject_encoded!(
                corrupted,
                "{key:?} forged stack-pointer definition must reject"
            );
            let mut corrupted = catalog.clone();
            encoded_mut(&mut corrupted, key, semantic, 0)
                .implicit_unit_clobbers
                .push(flags.units[0]);
            reject_encoded!(corrupted, "{key:?} forged clobber must reject");

            let mut corrupted = catalog.clone();
            declaration_mut(&mut corrupted, key, semantic).edit_alternatives(|alts| {
                alts[0].key.family = if contract.conditional {
                    MachineSemanticKind::Jump.into()
                } else {
                    MachineSemanticKind::ConditionalBranchNonZero.into()
                };
            });
            assert_eq!(
                validate_effects(case, environment.constraints(), corrupted),
                Err(EffectRejection::Structural(
                    MachineEffectCatalogValidationError::AlternativeFamilyMismatch(semantic)
                )),
                "{key:?} borrowed alternative family must reject"
            );
            let mut corrupted = catalog.clone();
            declaration_mut(&mut corrupted, key, semantic).edit_alternatives(|alts| {
                alts[0].applicability = MachineAlternativeApplicability::ResultAliasesOperand {
                    result: 0,
                    operand: 0,
                };
            });
            assert_eq!(
                validate_effects(case, environment.constraints(), corrupted),
                Err(EffectRejection::Structural(
                    MachineEffectCatalogValidationError::InvalidAlternativeApplicability(semantic)
                )),
                "{key:?} operand-shaped applicability must reject"
            );
            let mut corrupted = catalog.clone();
            declaration_mut(&mut corrupted, key, semantic).edit_alternatives(Vec::clear);
            assert_eq!(
                validate_effects(case, environment.constraints(), corrupted),
                Err(EffectRejection::Structural(
                    MachineEffectCatalogValidationError::EmptyAlternatives(semantic)
                )),
                "{key:?} empty alternatives must reject"
            );
            let mut corrupted = catalog.clone();
            declaration_mut(&mut corrupted, key, semantic).edit_alternatives(|alts| {
                alts[0].key.variant = 1;
            });
            assert_eq!(
                validate_effects(case, environment.constraints(), corrupted),
                Err(EffectRejection::SemanticMismatch),
                "{key:?} variant drift must reject"
            );
            let mut corrupted = catalog.clone();
            declaration_mut(&mut corrupted, key, semantic).edit_alternatives(|alts| {
                alts[0].size = MachineSizeKnowledge::ExactBytes(997);
            });
            assert_eq!(
                validate_effects(case, environment.constraints(), corrupted),
                Err(EffectRejection::SemanticMismatch),
                "{key:?} size drift must reject"
            );
        }
    }
}
