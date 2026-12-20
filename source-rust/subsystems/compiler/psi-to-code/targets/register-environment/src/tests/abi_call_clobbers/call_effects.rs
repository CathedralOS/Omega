// Tests verifying ABI argument/result custody, caller-saved clobbers, stack alignment,
// and control/memory effects for every selected call rule across supported targets.

use super::{
    Architecture, RegisterConstraintKey, assert_faulting_trap, assert_storage_free,
    baseline_target_register_environment, convention_for, declared_pairs, encoded_mut,
    produced_effects, row_and_declaration, scalar_abi_cases, sorted_unique, stack_pointer_view,
    validated_effects,
};
use register_model::RegisterOperandAccess;
use selected_instructions::MachineEffectCatalogValidationError::InvalidEncodedEffects;
use selected_instructions::validate_machine_effect_catalog;
use selected_instructions::{
    MachineBarrier, MachineCallEffect, MachineCleanupEffect, MachineEncodedControlEffect,
    MachineEncodedMemoryEffect, MachineEncodedStackEffect, MachineMemoryEffect,
    MachineSemanticKind, MachineTrapBehavior,
};

fn selected_call_rules(
    environment: &crate::ValidatedTargetRegisterEnvironment,
) -> Vec<(RegisterConstraintKey, MachineSemanticKind)> {
    let keys = environment.selected_keys();
    keys.call_unit
        .iter()
        .chain(&keys.call_unit_mixed)
        .flat_map(|key| {
            [
                (*key, MachineSemanticKind::CallUnit),
                (*key, MachineSemanticKind::TailCall),
            ]
        })
        .chain(
            keys.call_scalar
                .iter()
                .map(|key| (*key, MachineSemanticKind::CallScalar)),
        )
        .chain(
            keys.call_aggregate
                .iter()
                .map(|key| (*key, MachineSemanticKind::CallAggregate)),
        )
        .chain(
            keys.call_normalized_foreign
                .iter()
                .map(|key| (*key, MachineSemanticKind::NormalizedForeignCall)),
        )
        .chain(
            keys.invoke_no_normal
                .iter()
                .map(|key| (*key, MachineSemanticKind::InvokeNoNormal)),
        )
        .collect()
}

#[test]
fn every_selected_call_rule_binds_the_declared_abi_call_contract() {
    for case in scalar_abi_cases() {
        let environment = baseline_target_register_environment(case.target).unwrap();
        let model = environment.physical().model();
        let convention = convention_for(case, environment.physical());
        let catalog = validated_effects(case, environment.constraints());
        let call_rules = selected_call_rules(&environment);
        assert!(
            !call_rules.is_empty(),
            "{} selects no call rules",
            case.convention
        );

        let declared = declared_pairs(&catalog, |declaration| {
            declaration.call != MachineCallEffect::NoneV1
        });
        assert_eq!(
            declared,
            sorted_unique(call_rules.iter().copied()),
            "{}",
            case.convention
        );

        let stack_pointer = stack_pointer_view(model, case);

        for (key, semantic) in &call_rules {
            let convention = if case.target == target::NativeTarget::windows_x64()
                && target_x86_64::x86_64_call_bank(target_x86_64::X86_64SelectedAbi::SystemV)
                    .invoke_no_normal
                    .contains(key)
            {
                model.convention_named("system-v-amd64").unwrap()
            } else {
                convention
            };
            let supervisor = key.family == register_model::RegisterConstraintFamily::SystemCall;
            let (row, declaration) = row_and_declaration(&environment, &catalog, *key, *semantic);
            assert_eq!(declaration.semantic, *semantic, "{key:?}");
            assert_eq!(declaration.barrier, MachineBarrier::Call, "{key:?}");
            let expected_call = if supervisor {
                MachineCallEffect::SupervisorNormalReturnV1
            } else if *semantic == MachineSemanticKind::NormalizedForeignCall {
                MachineCallEffect::ExternalNormalReturnV1 {
                    pre_call_stack_alignment: convention.stack_alignment,
                }
            } else if matches!(
                *semantic,
                MachineSemanticKind::InvokeNoNormal | MachineSemanticKind::TailCall
            ) {
                MachineCallEffect::InternalNoNormalV1 {
                    pre_call_stack_alignment: convention.stack_alignment,
                }
            } else {
                MachineCallEffect::InternalNormalReturnV1 {
                    pre_call_stack_alignment: convention.stack_alignment,
                }
            };
            assert_eq!(
                declaration.call, expected_call,
                "{key:?} must honor the {} call alignment",
                convention.name
            );
            assert_eq!(declaration.cleanup, MachineCleanupEffect::NoneV1, "{key:?}");
            assert_eq!(declaration.trap, MachineTrapBehavior::NeverV1, "{key:?}");
            assert_eq!(declaration.memory, MachineMemoryEffect::NoneV1, "{key:?}");

            let arity = row
                .operands
                .iter()
                .take_while(|operand| operand.access == RegisterOperandAccess::Use)
                .count();
            let (arguments, results) = row.operands.split_at(arity);
            match semantic {
                MachineSemanticKind::CallUnit | MachineSemanticKind::TailCall => {
                    assert!(results.is_empty(), "{key:?}")
                }
                MachineSemanticKind::CallScalar => {
                    assert_eq!(results.len(), 1, "{key:?}")
                }
                MachineSemanticKind::CallAggregate | MachineSemanticKind::InvokeNoNormal => {
                    assert!(results.len() <= 2, "{key:?}")
                }
                MachineSemanticKind::NormalizedForeignCall => {
                    assert!(results.len() <= 1, "{key:?}")
                }
                _ => unreachable!("the call sweep only contains call semantics"),
            }
            for (position, operand) in row.operands.iter().enumerate() {
                assert_eq!(operand.operand as usize, position, "{key:?}");
                assert!(!operand.early_clobber, "{key:?}");
                assert!(operand.tied_to.is_none(), "{key:?}");
                let view = operand
                    .fixed_view
                    .and_then(|id| model.view(id))
                    .unwrap_or_else(|| panic!("{key:?} operand {position} pins no ABI view"));
                assert_eq!(view.class, operand.class, "{key:?}");
                assert!(
                    view.units
                        .iter()
                        .all(|unit| convention.caller_saved.contains(unit)),
                    "{key:?} operand {position} travels through a non-volatile view {}",
                    view.name
                );
            }

            assert_eq!(
                stack_pointer
                    .units
                    .iter()
                    .all(|unit| row.implicit_uses.contains(unit)),
                !supervisor,
                "{key:?} only a user-space call consumes the stack pointer"
            );
            assert!(
                row.implicit_uses
                    .iter()
                    .chain(&row.implicit_defs)
                    .all(|unit| !convention.callee_saved.contains(unit)),
                "{key:?} implicit state must not include callee-saved units"
            );
            assert!(!row.clobbers.is_empty(), "{key:?}");
            assert!(
                row.clobbers
                    .iter()
                    .all(|unit| convention.caller_saved.contains(unit)),
                "{key:?} clobbers must stay inside the caller-saved set"
            );
            for result in results {
                let view = model
                    .views
                    .iter()
                    .find(|view| Some(view.id) == result.fixed_view)
                    .unwrap();
                assert!(
                    view.write_units
                        .iter()
                        .all(|unit| !row.clobbers.contains(unit)),
                    "{key:?} result {} must not also be clobbered",
                    view.name
                );
            }

            for alternative in declaration.alternatives.iter() {
                assert_eq!(alternative.key.family, (*semantic).into(), "{key:?}");
                let encoded = &alternative.encoded;
                assert_eq!(
                    encoded.external_operand_reads,
                    arguments
                        .iter()
                        .map(|operand| operand.operand)
                        .collect::<Vec<_>>(),
                    "{key:?}"
                );
                assert_eq!(
                    encoded.external_operand_writes,
                    results
                        .iter()
                        .map(|operand| operand.operand)
                        .collect::<Vec<_>>(),
                    "{key:?}"
                );
                assert_eq!(encoded.implicit_unit_uses, row.implicit_uses, "{key:?}");
                assert_eq!(encoded.implicit_unit_defs, row.implicit_defs, "{key:?}");
                assert_eq!(encoded.implicit_unit_clobbers, row.clobbers, "{key:?}");
                assert_faulting_trap(encoded, *key);
                assert_eq!(
                    encoded.control,
                    if supervisor {
                        MachineEncodedControlEffect::SupervisorCallV1
                    } else if *semantic == MachineSemanticKind::TailCall {
                        MachineEncodedControlEffect::DirectRelativeTailCallV1
                    } else {
                        MachineEncodedControlEffect::DirectRelativeCallV1
                    },
                    "{key:?}"
                );
                match (
                    case.target.architecture,
                    supervisor || *semantic == MachineSemanticKind::TailCall,
                ) {
                    (Architecture::X86_64, false) => {
                        assert_eq!(
                            encoded.memory,
                            MachineEncodedMemoryEffect::WriteReturnAddressBelowStackPointerV1 {
                                stack_pointer: stack_pointer.id,
                                byte_count: 8,
                            },
                            "{key:?}"
                        );
                        assert_eq!(
                            encoded.stack,
                            MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
                                stack_pointer: stack_pointer.id,
                                return_address_byte_count: 8,
                            },
                            "{key:?}"
                        );
                    }
                    (Architecture::Aarch64, _) | (Architecture::X86_64, true) => {
                        assert_storage_free(encoded, *key);
                    }
                    (
                        Architecture::Wasm32
                        | Architecture::Wasm64
                        | Architecture::Alpha
                        | Architecture::Riscv64,
                        _,
                    ) => {
                        unreachable!()
                    }
                }
            }
        }
    }
}

#[test]
fn every_selected_call_rule_rejects_encoded_clobber_loss_on_every_target() {
    for case in scalar_abi_cases() {
        let environment = baseline_target_register_environment(case.target).unwrap();
        let catalog = produced_effects(case, environment.constraints());
        for (key, semantic) in selected_call_rules(&environment) {
            let mut corrupted = catalog.clone();
            let encoded = encoded_mut(&mut corrupted, key, semantic, 0);
            assert!(
                !encoded.implicit_unit_clobbers.is_empty(),
                "{key:?} declares no caller-saved clobbers"
            );
            encoded.implicit_unit_clobbers.remove(0);
            assert_eq!(
                validate_machine_effect_catalog(environment.constraints(), corrupted),
                Err(InvalidEncodedEffects(semantic)),
                "{key:?} lost encoded clobber must reject"
            );
        }
    }
}
