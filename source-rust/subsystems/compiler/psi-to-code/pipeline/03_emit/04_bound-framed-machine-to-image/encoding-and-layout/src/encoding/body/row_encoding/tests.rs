// Unit tests for row routing, indirect callable encoding, narrow loads across
// four targets, and tamper rejection in both `encode_row` and `encoding_admission::validate_row`.

use machine_code::{
    ResolvedPhysicalAddress, SelectedFormEncodedRowStore, SelectedFormEncodingRow,
    SelectedFormEncodingState, SelectedFormMachineDisposition,
};
use post_allocation_machine::editable::{EditableBlock, EditableFunction, EditableInstruction};
use post_allocation_machine::{MachineRows, PhysicalAddressOperation, PhysicalOperandFootprint};
use register_model::{
    RegisterConstraintFamily, RegisterConstraintKey, RegisterOperandAccess, RegisterUnitId,
    ValidatedPhysicalRegisterModel,
};
use selected_instructions::{
    MachineAlternative, MachineAlternativeApplicability, MachineAlternativeFamily,
    MachineAlternativeKey, MachineEncodedEffects, MachineLatencyKnowledge, MachineSemanticKind,
    MachineSizeKnowledge, SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, SelectedOperand, VirtualRegisterId,
};
use semantic_vocabulary::{IntegerValue, MachineId};
use target::{Architecture, NativeTarget};

use super::{Error, encode_row};

fn fixture() -> (
    &'static ValidatedPhysicalRegisterModel,
    SelectedInstruction,
    EditableInstruction,
) {
    let physical = isa_x86_64::validated_x86_64_physical_register_model();
    let rax = physical.model().view_named("rax").unwrap();
    let instruction = SelectedInstructionId(1);
    let virtual_register = VirtualRegisterId(1);
    let selected = SelectedInstruction {
        id: instruction,
        kind: SelectedInstructionKind::MaterializeI64 {
            value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                IntegerValue::Unsigned(0x1122_3344_5566_7788_u64.into()),
            )
            .expect("selected immediate fits 64 bits"),
        },
        constraint: RegisterConstraintKey {
            family: RegisterConstraintFamily::Instruction,
            variant: 0,
        },
        operands: (vec![SelectedOperand {
            operand: 0,
            virtual_register,
            access: RegisterOperandAccess::Def,
            class: rax.class,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }])
        .into(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let machine = EditableInstruction {
        instruction,
        address: None,
        alternative: std::sync::Arc::new(MachineAlternative {
            key: MachineAlternativeKey {
                family: MachineAlternativeFamily::MaterializeI64,
                variant: 0,
            },
            applicability: MachineAlternativeApplicability::Always,
            size: MachineSizeKnowledge::ExactBytes(10),
            latency: MachineLatencyKnowledge::StableBaselineUnavailable,
            encoded: MachineEncodedEffects::fallthrough_v1(vec![], vec![0]),
        }),
        operands: vec![PhysicalOperandFootprint {
            operand: 0,
            virtual_register,
            class: rax.class,
            view: rax.id,
            access: RegisterOperandAccess::Def,
            storage_units: rax.units.as_slice().into(),
            read_units: Vec::new().into(),
            write_units: rax.write_units.as_slice().into(),
            write_semantics: Some(rax.write_semantics),
        }],
        implicit_unit_uses: Vec::new().into(),
        implicit_unit_defs: Vec::new().into(),
        implicit_unit_clobbers: Vec::new().into(),
        unit_uses: Vec::new().into(),
        unit_defs: rax.write_units.as_slice().into(),
        unit_clobbers: Vec::new().into(),
    };
    (physical, selected, machine)
}

fn make_jump_fixture(
    selected: &mut SelectedInstruction,
    machine: &mut EditableInstruction,
    physical: &ValidatedPhysicalRegisterModel,
) {
    selected.kind = SelectedInstructionKind::Jump;
    selected.constraint = isa_x86_64::X86_64_JUMP;
    selected.operands.clear();
    machine.operands.clear();
    machine.unit_defs = Vec::new().into();
    let alternative = std::sync::Arc::make_mut(&mut machine.alternative);
    alternative.key = MachineAlternativeKey {
        family: MachineAlternativeFamily::Jump,
        variant: 0,
    };
    alternative.size = MachineSizeKnowledge::ExactBytes(5);
    alternative.encoded =
        isa_x86_64::encode_x86_64_selected_jump_form(physical, alternative.key, 0)
            .unwrap()
            .footprint()
            .encoded
            .clone();
}

fn selected_function() -> selected_instructions::SelectedFunction {
    selected_instructions::SelectedFunction {
        contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
            payloads: Default::default(),
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: Vec::new(),
        }),
        entry_block: selected_instructions::SelectedBlockId(0),
        blocks: (Vec::new()).into(),
    }
}

fn encode_fixture_row(
    target: NativeTarget,
    selected: &SelectedInstruction,
    machine: &EditableInstruction,
    physical: &ValidatedPhysicalRegisterModel,
    address: Option<ResolvedPhysicalAddress>,
    encoded: &mut SelectedFormEncodedRowStore,
) -> Result<SelectedFormEncodingRow, Error> {
    let machine_view = machine.view();
    let foreign_calls = &selected_function().normalized_foreign_calls;
    let mut control_forms = super::ControlFormTable::new();
    let mut x86_64_scratch = isa_x86_64::X86_64SelectedFormScratch::new();
    encode_row(
        &super::RowEncodingInputs {
            payloads: &Default::default(),
            target,
            selected,
            machine: &machine_view,
            physical,
            foreign_calls,
            address,
        },
        &mut super::RowEncodingScratch {
            encoded,
            control_forms: &mut control_forms,
            x86_64_scratch: &mut x86_64_scratch,
        },
    )
}

fn replay_fixture_row(
    target: NativeTarget,
    selected: &SelectedInstruction,
    machine: &EditableInstruction,
    physical: &ValidatedPhysicalRegisterModel,
    row: &SelectedFormEncodingRow,
    encoded: &SelectedFormEncodedRowStore,
) -> Result<(), Error> {
    encoding_admission::validate_row(
        target,
        &selected_function(),
        selected,
        &machine.view(),
        physical,
        row,
        encoded,
    )
}

#[test]
fn current_machine_encoding_preserves_ordinary_bytes_and_rejects_retired_dispositions() {
    let mut encoded = SelectedFormEncodedRowStore::new();
    let (physical, selected, machine) = fixture();
    let target = NativeTarget::linux_x64();
    let row =
        encode_fixture_row(target, &selected, &machine, physical, None, &mut encoded).unwrap();
    assert!(matches!(row.state, SelectedFormEncodingState::Encoded));
    assert_eq!(
        encoded.bytes(row.code),
        &[0x48, 0xb8, 0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11]
    );
    replay_fixture_row(target, &selected, &machine, physical, &row, &encoded).unwrap();
    let mut changed = row.clone();
    changed.machine_disposition = SelectedFormMachineDisposition::Aarch64ElidedSameViewCopyI64V1 {
        consumer: SelectedInstructionId(2),
    };
    assert!(replay_fixture_row(target, &selected, &machine, physical, &changed, &encoded).is_err());
    let changed = row;
    encoded.bytes_mut(changed.code)[0] ^= 1;
    assert!(replay_fixture_row(target, &selected, &machine, physical, &changed, &encoded).is_err());
}

#[test]
fn callable_rows_use_indirect_encoding_and_reject_missing_pointer_or_changed_bytes() {
    check_callable_rows(false);
    check_callable_rows(true);
}

fn check_callable_rows(lends_owner: bool) {
    let target = NativeTarget::macos_arm64();
    let physical = isa_aarch64::validated_aarch64_physical_register_model();
    let constraints = isa_aarch64::validate_aarch64_register_constraint_catalog(
        isa_aarch64::aarch64_register_constraint_catalog(physical),
        physical,
    )
    .unwrap();
    let catalog = isa_aarch64::validate_aarch64_machine_effect_catalog(
        target,
        &constraints,
        isa_aarch64::aarch64_machine_effect_catalog(target, &constraints).unwrap(),
    )
    .unwrap();
    let key = isa_aarch64::aarch64_darwin_register_call_keys()[0];
    let base = constraints.constraint(key).unwrap();
    let constraint =
        selected_instructions::calls::dynamic::instantiate_constraint(base, physical).unwrap();
    let declaration = catalog
        .catalog()
        .declarations
        .iter()
        .find(|row| row.constraint == key && row.semantic == MachineSemanticKind::CallScalar)
        .expect("the ordinary zero-argument scalar call has its actual catalog row");
    let mut declaration = selected_instructions::calls::dynamic::instantiate_declaration(
        declaration,
        &constraint,
        physical,
    )
    .unwrap();
    let constraint = if lends_owner {
        use selected_instructions::calls::private_inputs;
        let mut alternatives: Vec<_> = declaration.alternatives.iter().cloned().collect();
        for alternative in &mut alternatives {
            let inner = std::sync::Arc::make_mut(alternative);
            inner.encoded = private_inputs::with_owner_effects(&inner.encoded).unwrap();
        }
        declaration.alternatives = alternatives.into();
        private_inputs::add(
            &constraint,
            private_inputs::execution_owner(physical).unwrap(),
            physical,
        )
        .unwrap()
    } else {
        constraint
    };
    let callable = selected_instructions::SelectedCallTarget::Callable {
        contract: semantic_vocabulary::CallableContractId::new(1).unwrap(),
    };
    let mut selected = SelectedInstruction {
        id: SelectedInstructionId(1),
        kind: SelectedInstructionKind::CallScalar { target: callable },
        constraint: constraint.key,
        operands: Default::default(),
        implicit_uses: (constraint.implicit_uses.as_slice()).into(),
        implicit_defs: (constraint.implicit_defs.as_slice()).into(),
        clobbers: (constraint.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let mut operands = Vec::new();
    let mut unit_uses = constraint.implicit_uses.clone();
    let mut unit_defs = constraint.implicit_defs.clone();
    for expected in &constraint.operands {
        let view = physical.model().view(expected.fixed_view.unwrap()).unwrap();
        let virtual_register = VirtualRegisterId(u32::from(expected.operand));
        let reads = expected.access == RegisterOperandAccess::Use;
        assert!(reads || expected.access == RegisterOperandAccess::Def);
        selected.operands.push(SelectedOperand {
            operand: expected.operand,
            virtual_register,
            access: expected.access,
            class: expected.class,
            fixed_view: expected.fixed_view,
            tied_to: expected.tied_to,
            early_clobber: expected.early_clobber,
        });
        operands.push(PhysicalOperandFootprint {
            operand: expected.operand,
            virtual_register,
            class: view.class,
            view: view.id,
            access: expected.access,
            storage_units: view.units.as_slice().into(),
            read_units: if reads {
                view.units.as_slice().into()
            } else {
                Vec::new().into()
            },
            write_units: if reads {
                Vec::new().into()
            } else {
                view.write_units.as_slice().into()
            },
            write_semantics: (!reads).then_some(view.write_semantics),
        });
        if reads {
            unit_uses.extend_from_slice(&view.units);
        } else {
            unit_defs.extend_from_slice(&view.write_units);
        }
    }
    unit_uses.sort_unstable();
    unit_uses.dedup();
    unit_defs.sort_unstable();
    unit_defs.dedup();
    let machine = EditableInstruction {
        instruction: selected.id,
        address: None,
        alternative: declaration.alternatives[0].clone(),
        operands,
        implicit_unit_uses: constraint.implicit_uses.as_slice().into(),
        implicit_unit_defs: constraint.implicit_defs.as_slice().into(),
        implicit_unit_clobbers: constraint.clobbers.as_slice().into(),
        unit_uses: unit_uses.into(),
        unit_defs: unit_defs.into(),
        unit_clobbers: constraint.clobbers.as_slice().into(),
    };

    // Exercise the real row router and independent receiver rather than an ISA
    // helper.
    selected.kind = SelectedInstructionKind::CallScalar { target: callable };
    let mut encoded = SelectedFormEncodedRowStore::new();
    let row = encode_fixture_row(target, &selected, &machine, physical, None, &mut encoded)
        .expect("the indirect target keeps its actual pointer operand");
    assert!(matches!(row.state, SelectedFormEncodingState::Encoded));
    replay_fixture_row(target, &selected, &machine, physical, &row, &encoded)
        .expect("independent admission receives the same indirect call");

    let mut missing = machine.clone();
    let selector = physical.model().view_named("x16").unwrap().id;
    missing.operands.retain(|operand| operand.view != selector);
    assert!(matches!(
        encode_fixture_row(
            target,
            &selected,
            &missing,
            physical,
            None,
            &mut SelectedFormEncodedRowStore::new()
        ),
        Err(Error::Aarch64ScalarCall(
            isa_aarch64::Aarch64ScalarCallTemplateError::OperandViewMismatch
        ))
    ));
    assert!(matches!(
        replay_fixture_row(target, &selected, &missing, physical, &row, &encoded),
        Err(Error::Aarch64ScalarCall(
            isa_aarch64::Aarch64ScalarCallTemplateError::OperandViewMismatch
        ))
    ));
    encoded.bytes_mut(row.code)[0] ^= 1;
    assert!(matches!(
        replay_fixture_row(target, &selected, &machine, physical, &row, &encoded),
        Err(Error::ArtifactMismatch)
    ));
}

#[test]
fn system_call_encoding_rejects_a_detached_selected_custody_roster() {
    let mut encoded = SelectedFormEncodedRowStore::new();
    let (physical, mut selected, machine) = fixture();
    let target = NativeTarget::linux_x64();
    let ordinary =
        encode_fixture_row(target, &selected, &machine, physical, None, &mut encoded).unwrap();
    selected.kind = SelectedInstructionKind::NormalizedForeignCall {
        boundary: semantic_vocabulary::BoundaryMachineId::new(3).unwrap(),
        ordinal: 0,
    };
    selected.constraint = isa_x86_64::x86_64_linux_system_call_keys()[0];
    assert!(encode_fixture_row(target, &selected, &machine, physical, None, &mut encoded).is_err());
    assert!(
        replay_fixture_row(target, &selected, &machine, physical, &ordinary, &encoded).is_err()
    );
}

fn unrouted_address_refuses_in_producer_and_replay(kind: Option<SelectedInstructionKind>) {
    let mut encoded = SelectedFormEncodedRowStore::new();
    let (physical, mut selected, mut machine) = fixture();
    let deferred = kind.is_some();
    if let Some(kind) = kind {
        assert_eq!(kind, SelectedInstructionKind::Jump);
        make_jump_fixture(&mut selected, &mut machine, physical);
    }
    let target = NativeTarget::linux_x64();
    let unrouted = Some(ResolvedPhysicalAddress {
        symbolic: PhysicalAddressOperation::Load {
            byte_size: 8,
            base_operand: 0,
            byte_offset: 0,
        },
        frame_alignment_bytes: 1,
        displacement: 0,
    });
    assert!(matches!(
        encode_fixture_row(
            target,
            &selected,
            &machine,
            physical,
            unrouted,
            &mut encoded
        ),
        Err(Error::ArtifactMismatch)
    ));
    let row =
        encode_fixture_row(target, &selected, &machine, physical, None, &mut encoded).unwrap();
    if deferred {
        assert!(matches!(
            row.state,
            SelectedFormEncodingState::DeferredControl { .. }
        ));
        replay_fixture_row(target, &selected, &machine, physical, &row, &encoded).unwrap();
    }
    let mut changed = row;
    changed.address = unrouted
        .map(|value| encoded.push_address(value))
        .unwrap_or_default();
    assert!(replay_fixture_row(target, &selected, &machine, physical, &changed, &encoded).is_err());
}

#[test]
fn unrouted_address_on_ordinary_kind_rejects_in_producer_and_replay() {
    unrouted_address_refuses_in_producer_and_replay(None);
}

#[test]
fn unrouted_address_on_deferred_control_rejects_in_producer_and_replay() {
    unrouted_address_refuses_in_producer_and_replay(Some(SelectedInstructionKind::Jump));
}

#[test]
fn narrow_loads_join_catalog_address_encoder_and_receiving_replay_on_four_targets() {
    for target in [
        NativeTarget::linux_x64(),
        NativeTarget::windows_x64(),
        NativeTarget::linux_arm64(),
        NativeTarget::macos_arm64(),
    ] {
        let x86 = target.architecture == Architecture::X86_64;
        let physical = if x86 {
            isa_x86_64::validated_x86_64_physical_register_model()
        } else {
            isa_aarch64::validated_aarch64_physical_register_model()
        };
        let constraints = if x86 {
            isa_x86_64::validate_x86_64_register_constraint_catalog(
                isa_x86_64::x86_64_register_constraint_catalog(physical),
                physical,
            )
            .unwrap()
        } else {
            isa_aarch64::validate_aarch64_register_constraint_catalog(
                isa_aarch64::aarch64_register_constraint_catalog(physical),
                physical,
            )
            .unwrap()
        };
        let catalog = if x86 {
            isa_x86_64::x86_64_machine_effect_catalog(target, &constraints).unwrap()
        } else {
            isa_aarch64::aarch64_machine_effect_catalog(target, &constraints).unwrap()
        };
        let catalog = if x86 {
            isa_x86_64::validate_x86_64_machine_effect_catalog(target, &constraints, catalog)
                .unwrap()
        } else {
            isa_aarch64::validate_aarch64_machine_effect_catalog(target, &constraints, catalog)
                .unwrap()
        };
        for (semantic, kind, address, width) in [
            (
                MachineSemanticKind::Load8,
                SelectedInstructionKind::Load8 { byte_offset: 2 },
                PhysicalAddressOperation::Load {
                    byte_size: 1,
                    base_operand: 0,
                    byte_offset: 2,
                },
                1,
            ),
            (
                MachineSemanticKind::Load16,
                SelectedInstructionKind::Load16 { byte_offset: 2 },
                PhysicalAddressOperation::Load {
                    byte_size: 2,
                    base_operand: 0,
                    byte_offset: 2,
                },
                2,
            ),
        ] {
            let declaration = catalog.catalog().declaration_by_semantic(semantic).unwrap();
            let mut selected = SelectedInstruction {
                id: SelectedInstructionId(1),
                kind,
                constraint: declaration.constraint,
                operands: Default::default(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            };
            let mut operands = Vec::new();
            let mut unit_uses = Vec::new();
            let mut unit_defs = Vec::new();
            for (operand, name, access) in [
                (
                    0,
                    if x86 { "r12" } else { "x1" },
                    RegisterOperandAccess::Use,
                ),
                (
                    1,
                    if x86 { "r11" } else { "x2" },
                    RegisterOperandAccess::Def,
                ),
            ] {
                let view = physical.model().view_named(name).unwrap();
                let virtual_register = VirtualRegisterId(u32::from(operand));
                let reads = access == RegisterOperandAccess::Use;
                selected.operands.push(SelectedOperand {
                    operand,
                    virtual_register,
                    access,
                    class: view.class,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                });
                operands.push(PhysicalOperandFootprint {
                    operand,
                    virtual_register,
                    class: view.class,
                    view: view.id,
                    access,
                    storage_units: view.units.as_slice().into(),
                    read_units: if reads {
                        view.units.as_slice().into()
                    } else {
                        Vec::new().into()
                    },
                    write_units: if reads {
                        Vec::new().into()
                    } else {
                        view.write_units.as_slice().into()
                    },
                    write_semantics: (!reads).then_some(view.write_semantics),
                });
                if reads {
                    unit_uses.extend_from_slice(&view.units);
                } else {
                    unit_defs.extend_from_slice(&view.write_units);
                }
            }
            let machine = EditableInstruction {
                instruction: selected.id,
                alternative: declaration.alternatives[0].clone(),
                operands,
                address: Some(address),
                implicit_unit_uses: Vec::new().into(),
                implicit_unit_defs: Vec::new().into(),
                implicit_unit_clobbers: Vec::new().into(),
                unit_uses: unit_uses.into(),
                unit_defs: unit_defs.into(),
                unit_clobbers: Vec::new().into(),
            };
            let function_rows = MachineRows::from_editable(&[EditableFunction {
                machine: MachineId::new(1).unwrap(),
                outgoing_arguments: Vec::new(),
                local_storage_slots: Vec::new(),
                blocks: Vec::new(),
            }]);
            let function = function_rows.functions().at(0);
            let resolved =
                encoding_admission::frame_address::resolve(&function, None, &machine.view())
                    .unwrap();
            encoding_admission::frame_address::validate_address(
                &function,
                None,
                &machine.view(),
                resolved,
            )
            .unwrap();
            let mut encoded = SelectedFormEncodedRowStore::new();
            let row = encode_fixture_row(
                target,
                &selected,
                &machine,
                physical,
                resolved,
                &mut encoded,
            )
            .unwrap();
            replay_fixture_row(target, &selected, &machine, physical, &row, &encoded).unwrap();
            assert_eq!(
                machine.alternative.encoded.memory,
                selected_instructions::MachineEncodedMemoryEffect::ReadPointerV1 {
                    pointer_operand: 0,
                    byte_count: width,
                }
            );
            for mutation in 0..5 {
                let mut changed_machine = machine.clone();
                let changed_row = row.clone();
                let mut changed_encoded = encoded.clone();
                match mutation {
                    0 => {
                        std::sync::Arc::make_mut(&mut changed_machine.alternative)
                            .encoded
                            .memory =
                            selected_instructions::MachineEncodedMemoryEffect::ReadPointerV1 {
                                pointer_operand: 0,
                                byte_count: 8,
                            }
                    }
                    1 => {
                        changed_encoded
                            .address_mut(changed_row.address)
                            .unwrap()
                            .displacement = 4
                    }
                    2 => changed_machine.operands[0].view = machine.operands[1].view,
                    3 => {
                        assert!(matches!(
                            changed_row.state,
                            SelectedFormEncodingState::Encoded
                        ));
                        changed_encoded.bytes_mut(changed_row.code)[0] ^= 1;
                    }
                    _ => {
                        std::sync::Arc::make_mut(&mut changed_machine.alternative)
                            .key
                            .family = selected_instructions::MachineAlternativeFamily::Load64
                    }
                }
                assert!(
                    replay_fixture_row(
                        target,
                        &selected,
                        &changed_machine,
                        physical,
                        &changed_row,
                        &changed_encoded
                    )
                    .is_err(),
                    "{target:?} {kind:?} mutation {mutation}"
                );
            }
            let mut changed = resolved.unwrap();
            changed.symbolic = PhysicalAddressOperation::Load {
                byte_size: 8,
                base_operand: 0,
                byte_offset: 2,
            };
            assert!(
                encoding_admission::frame_address::validate_address(
                    &function,
                    None,
                    &machine.view(),
                    Some(changed)
                )
                .is_err()
            );
            let mut foreign_machine = machine.clone();
            foreign_machine.address = Some(PhysicalAddressOperation::Load {
                byte_size: 8,
                base_operand: 0,
                byte_offset: 2,
            });
            let foreign = encoding_admission::frame_address::resolve(
                &function,
                None,
                &foreign_machine.view(),
            )
            .unwrap();
            assert!(matches!(
                encode_fixture_row(
                    target,
                    &selected,
                    &foreign_machine,
                    physical,
                    foreign,
                    &mut encoded.clone()
                ),
                Err(Error::ArtifactMismatch)
            ));
            let mut changed_row = row.clone();
            let mut changed_encoded = encoded.clone();
            changed_row.address = foreign
                .map(|value| changed_encoded.push_address(value))
                .unwrap_or_default();
            assert!(
                replay_fixture_row(
                    target,
                    &selected,
                    &foreign_machine,
                    physical,
                    &changed_row,
                    &changed_encoded
                )
                .is_err()
            );
        }
    }
}

#[test]
fn implicit_effect_drift_rejects_in_producer_and_replay() {
    let mut encoded = SelectedFormEncodedRowStore::new();
    let (physical, selected, mut machine) = fixture();
    std::sync::Arc::make_mut(&mut machine.alternative)
        .encoded
        .implicit_unit_defs
        .push(RegisterUnitId(0xdead));
    assert!(matches!(
        encode_fixture_row(NativeTarget::linux_x64(), &selected, &machine, physical, None, &mut encoded),
        Err(Error::ImplicitFootprintMismatch(
            instruction
        )) if instruction == SelectedInstructionId(1)
    ));
    let (physical, selected, machine) = fixture();
    let mut mutated = machine.clone();
    std::sync::Arc::make_mut(&mut mutated.alternative)
        .encoded
        .implicit_unit_defs
        .push(RegisterUnitId(0xdead));
    let row = encode_fixture_row(
        NativeTarget::linux_x64(),
        &selected,
        &machine,
        physical,
        None,
        &mut encoded,
    )
    .unwrap();
    assert!(matches!(
        replay_fixture_row(NativeTarget::linux_x64(), &selected, &mutated, physical, &row, &encoded),
        Err(Error::ImplicitFootprintMismatch(
            instruction
        )) if instruction == SelectedInstructionId(1)
    ));
}

#[test]
fn unresolvable_external_operand_rejects_in_producer_and_replay() {
    let mut encoded = SelectedFormEncodedRowStore::new();
    let (physical, selected, mut machine) = fixture();
    machine.operands[0].operand = 9;
    assert!(matches!(
        encode_fixture_row(NativeTarget::linux_x64(), &selected, &machine, physical, None, &mut encoded),
        Err(Error::OperandFootprintMismatch(
            instruction
        )) if instruction == SelectedInstructionId(1)
    ));
    let (physical, selected, machine) = fixture();
    let mut mutated = machine.clone();
    mutated.operands[0].operand = 9;
    let row = encode_fixture_row(
        NativeTarget::linux_x64(),
        &selected,
        &machine,
        physical,
        None,
        &mut encoded,
    )
    .unwrap();
    assert!(matches!(
        replay_fixture_row(NativeTarget::linux_x64(), &selected, &mutated, physical, &row, &encoded),
        Err(Error::OperandFootprintMismatch(
            instruction
        )) if instruction == SelectedInstructionId(1)
    ));
}

#[test]
fn declared_size_drift_rejects_in_producer_and_replay() {
    let mut encoded = SelectedFormEncodedRowStore::new();
    let target = NativeTarget::linux_x64();
    for knowledge in [
        MachineSizeKnowledge::ExactBytes(9),
        MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 11,
            maximum_bytes: None,
        },
        MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 0,
            maximum_bytes: Some(9),
        },
    ] {
        let (physical, selected, mut machine) = fixture();
        std::sync::Arc::make_mut(&mut machine.alternative).size = knowledge;
        assert!(matches!(
            encode_fixture_row(target, &selected, &machine, physical, None, &mut encoded),
            Err(Error::SizeDeclarationMismatch(
                instruction
            )) if instruction == SelectedInstructionId(1)
        ));
        let (physical, selected, machine) = fixture();
        let mut mutated = machine.clone();
        std::sync::Arc::make_mut(&mut mutated.alternative).size = knowledge;
        let row =
            encode_fixture_row(target, &selected, &machine, physical, None, &mut encoded).unwrap();
        assert!(matches!(
            replay_fixture_row(target, &selected, &mutated, physical, &row, &encoded),
            Err(Error::SizeDeclarationMismatch(
                instruction
            )) if instruction == SelectedInstructionId(1)
        ));
    }
    let (physical, selected, mut machine) = fixture();
    std::sync::Arc::make_mut(&mut machine.alternative).size =
        MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 1,
            maximum_bytes: Some(15),
        };
    let row =
        encode_fixture_row(target, &selected, &machine, physical, None, &mut encoded).unwrap();
    replay_fixture_row(target, &selected, &machine, physical, &row, &encoded).unwrap();
}

#[test]
fn stored_footprint_drift_rejects_in_replay() {
    let mut encoded = SelectedFormEncodedRowStore::new();
    let (physical, selected, machine) = fixture();
    let target = NativeTarget::linux_x64();
    let row =
        encode_fixture_row(target, &selected, &machine, physical, None, &mut encoded).unwrap();
    assert!(matches!(row.state, SelectedFormEncodingState::Encoded));
    let footprint = encoded.footprint_mut(row.footprint).unwrap();
    footprint.register_reads.push(footprint.register_writes[0]);
    assert!(matches!(
        replay_fixture_row(target, &selected, &machine, physical, &row, &encoded),
        Err(Error::ArtifactMismatch)
    ));
}

#[test]
fn row_header_substitutions_reject_in_replay() {
    let mut encoded = SelectedFormEncodedRowStore::new();
    let (physical, selected, machine) = fixture();
    let target = NativeTarget::linux_x64();
    let row =
        encode_fixture_row(target, &selected, &machine, physical, None, &mut encoded).unwrap();
    let mut changed = row.clone();
    changed.instruction = SelectedInstructionId(77);
    assert!(matches!(
        replay_fixture_row(target, &selected, &machine, physical, &changed, &encoded),
        Err(Error::ArtifactMismatch)
    ));
    let mut changed = row.clone();
    changed.alternative.variant = 7;
    assert!(matches!(
        replay_fixture_row(target, &selected, &machine, physical, &changed, &encoded),
        Err(Error::ArtifactMismatch)
    ));
}

#[test]
fn encoded_state_on_deferred_control_kind_rejects_in_replay() {
    let mut encoded = SelectedFormEncodedRowStore::new();
    let (physical, mut selected, mut machine) = fixture();
    let target = NativeTarget::linux_x64();
    let ordinary_row =
        encode_fixture_row(target, &selected, &machine, physical, None, &mut encoded).unwrap();
    make_jump_fixture(&mut selected, &mut machine, physical);
    let mut row =
        encode_fixture_row(target, &selected, &machine, physical, None, &mut encoded).unwrap();
    assert!(matches!(
        row.state,
        SelectedFormEncodingState::DeferredControl { .. }
    ));
    row.state = ordinary_row.state;
    row.code = ordinary_row.code;
    row.footprint = ordinary_row.footprint;
    assert!(matches!(
        replay_fixture_row(target, &selected, &machine, physical, &row, &encoded),
        Err(Error::ArtifactMismatch)
    ));
}

const IMMEDIATE_BASE: u64 = 0x1122_3344_5566_7788;

fn emission_fixture(
    function_count: usize,
    row_count: usize,
) -> (
    selected_instructions::SelectedFunctions,
    std::sync::Arc<post_allocation_machine::PostAllocationMachinePlan>,
) {
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunctions, SelectedSuccessor,
        SelectedSuccessorRole, SelectedTerminator,
    };
    use std::sync::Arc;
    let (physical, selected, machine) = fixture();
    let mut plan = post_allocation_machine::test_support::placeholder_plan();
    let mut functions = SelectedFunctions::default();
    let mut editable_functions = Vec::with_capacity(function_count);
    for position in 0..function_count {
        let mut function = selected_function();
        let identity = MachineId::new(position as u64 + 1).unwrap();
        Arc::make_mut(&mut function.contracts).machine = identity;
        let mut instructions = Vec::with_capacity(row_count - 1);
        let mut allocated = Vec::with_capacity(row_count);
        for index in 0..row_count {
            let mut operation = selected.clone();
            let mut physical_row = machine.clone();
            operation.id = SelectedInstructionId(index as u32);
            physical_row.instruction = operation.id;
            if index + 1 == row_count {
                make_jump_fixture(&mut operation, &mut physical_row, physical);
                let source = semantic_vocabulary::BlockId::new(1).unwrap();
                function.blocks = vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(source),
                    instructions: std::mem::take(&mut instructions),
                    terminator: SelectedTerminator::Jump {
                        instruction: operation,
                        successor: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(semantic_vocabulary::EdgeId::new(1).unwrap()),
                            block: SelectedBlockId(0),
                            source_target: source,
                            bindings: vec![],
                            structural_bindings: vec![],
                            structural_case: None,
                            work: vec![],
                        },
                    },
                }]
                .into();
            } else {
                operation.kind = SelectedInstructionKind::MaterializeI64 {
                    value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                        IntegerValue::Unsigned(
                            (IMMEDIATE_BASE + (position * row_count + index) as u64).into(),
                        ),
                    )
                    .expect("selected immediate fits 64 bits"),
                };
                instructions.push(operation);
            }
            allocated.push(physical_row);
        }
        functions.push(function);
        editable_functions.push(EditableFunction {
            machine: identity,
            outgoing_arguments: vec![],
            local_storage_slots: vec![],
            blocks: vec![EditableBlock {
                block: SelectedBlockId(0),
                instructions: allocated,
            }],
        });
    }
    Arc::get_mut(&mut plan).unwrap().rows = MachineRows::from_editable(&editable_functions);
    (functions, plan)
}

#[test]
fn batched_emission_preserves_rows_and_rejects_missing_instructions_in_order() {
    use std::sync::Arc;
    let physical = isa_x86_64::validated_x86_64_physical_register_model();
    let (functions, plan) = emission_fixture(65, 8);
    let frame = Arc::new(machine_code::test_support::placeholder_frame_plan(vec![]));
    let mut worker = super::super::batch_encoder::WorkerBatchState::new(8);
    let snapshots: Vec<_> = functions
        .iter()
        .zip(plan.functions().iter())
        .map(|(function, machine)| {
            let counts = worker
                .encode_single_function(
                    plan.target,
                    true,
                    false,
                    function,
                    &machine,
                    None,
                    physical,
                )
                .unwrap();
            (counts, worker.snapshot_function_encoding())
        })
        .collect();
    assert_eq!(snapshots.len(), functions.len());
    let mut encoding = Arc::new(
        crate::streaming::assemble_audit_encoding(
            &plan,
            &frame,
            snapshots
                .iter()
                .map(|(counts, (rows, store))| (*counts, rows.as_slice(), store)),
        )
        .unwrap(),
    );
    let input = machine_code::layout_requirements::EncodedLayoutRequirements {
        machine: encoding.machine.clone(),
        selected: selected_instructions::SelectedInstructionPlanHandle::of(&plan.selected),
        target: plan.target,
        functions: functions
            .iter()
            .map(encoding_admission::layout_requirements::prepare_function_control)
            .collect(),
        alternatives: plan
            .functions()
            .iter()
            .map(|function| {
                encoding_admission::layout_requirements::prepare_function_alternatives(&function)
            })
            .collect(),
    };
    let resolve = || crate::compute(&input, physical, &encoding);
    let _layout = resolve().unwrap();
    let rows = &mut Arc::make_mut(&mut encoding).rows;
    rows.truncate(64 * 8 + 3);
    let missing = || crate::compute(&input, physical, &encoding).unwrap_err();
    assert_eq!(
        missing(),
        crate::OptimizedResolvedSelectedFormLayoutError::MissingInstruction(SelectedInstructionId(
            3
        ))
    );
    Arc::make_mut(&mut encoding).rows[10].instruction = SelectedInstructionId(99);
    let first = || crate::compute(&input, physical, &encoding).unwrap_err();
    assert_eq!(
        first(),
        crate::OptimizedResolvedSelectedFormLayoutError::MissingInstruction(SelectedInstructionId(
            2
        ))
    );
}

#[test]
fn variable_tiles_match_rows_for_every_allocatable_gpr_tuple() {
    use super::super::batch_encoder::WorkerBatchState;
    use selected_instructions::{
        MachineAlternativeFamily as Family, SelectI64Condition as Condition,
        SelectedInstructionKind as Kind, SelectedInt64Immediate,
    };
    let (physical, mut selected, mut machine) = fixture();
    let target = NativeTarget::linux_x64();
    let registers = [
        "rax", "rcx", "rdx", "rbx", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13",
        "r14", "r15",
    ]
    .map(|name| physical.model().view_named(name).unwrap().id);
    let payloads = selected_instructions::SelectedPayloads::default();
    let foreign = selected_function();
    let mut scratch = isa_x86_64::X86_64SelectedFormScratch::new();
    let mut controls = super::ControlFormTable::new();
    let mut compare = |kind: Kind,
                       family: Family,
                       arity: usize,
                       call: Option<(
        RegisterConstraintKey,
        MachineEncodedEffects,
        Vec<register_model::RegisterViewId>,
    )>| {
        selected.kind = kind;
        let address = PhysicalAddressOperation::resolve(kind)
            .unwrap()
            .map(|symbolic| ResolvedPhysicalAddress {
                symbolic,
                displacement: i64::from(kind.indexed_memory().unwrap().byte_offset),
                frame_alignment_bytes: 0,
            });
        let key = MachineAlternativeKey {
            family,
            variant: u32::from(
                kind.call_target()
                    .is_some_and(|callee| callee.indirect_code_offset().is_some()),
            ),
        };
        let mut combinations = 1;
        let mut views = registers[..arity].to_vec();
        let effects = if let Some((constraint, effects, fixed)) = call {
            selected.constraint = constraint;

            views = fixed;
            effects
        } else {
            combinations = registers.len().pow(arity as u32);
            if let Some(resolved) = address {
                isa_x86_64::encode_x86_64_selected_memory_form_into(
                    physical,
                    kind,
                    key,
                    &views,
                    resolved.displacement,
                    &mut scratch,
                )
            } else {
                isa_x86_64::encode_x86_64_selected_form_into(
                    physical,
                    kind,
                    key,
                    &views,
                    &mut scratch,
                )
            }
            .unwrap();
            scratch.encoded().clone()
        };
        let alternative = std::sync::Arc::make_mut(&mut machine.alternative);
        alternative.key = key;
        alternative.encoded = effects;
        alternative.size = MachineSizeKnowledge::EncoderResolved {
            minimum_bytes: 1,
            maximum_bytes: Some(24),
        };
        machine.address = address.map(|resolved| resolved.symbolic);
        machine.operands.resize(arity, machine.operands[0]);
        let mut worker = WorkerBatchState::new(combinations);
        let mut expected = SelectedFormEncodedRowStore::new();
        let mut rows = Vec::with_capacity(combinations);
        for combination in 0..combinations {
            let mut ordinal = combination;
            for (position, operand) in machine.operands.iter_mut().enumerate() {
                operand.operand = position as u16;
                operand.view = if combinations == 1 {
                    views[position]
                } else {
                    registers[ordinal % registers.len()]
                };
                ordinal /= registers.len();
            }
            selected.id = SelectedInstructionId(combination as u32);
            machine.instruction = selected.id;
            let view = machine.view();
            let row = encode_row(
                &super::RowEncodingInputs {
                    payloads: &payloads,
                    target,
                    selected: &selected,
                    machine: &view,
                    physical,
                    foreign_calls: &foreign.normalized_foreign_calls,
                    address,
                },
                &mut super::RowEncodingScratch {
                    encoded: &mut expected,
                    control_forms: &mut controls,
                    x86_64_scratch: &mut scratch,
                },
            )
            .unwrap();
            assert!(
                worker
                    .try_bin_x86_64_row(&payloads, target, &selected, &view, physical, address)
                    .unwrap(),
                "{kind:?}"
            );
            rows.push(row);
        }
        worker.flush_all().unwrap();
        assert_eq!(rows.len(), worker.rows().len());
        for (reference, actual) in rows.iter().zip(worker.rows()) {
            assert_eq!(
                expected.bytes(reference.code),
                worker.encoded().bytes(actual.code),
                "{kind:?} {:?}",
                reference.instruction
            );
            assert_eq!(
                expected.footprint(reference.footprint),
                worker.encoded().footprint(actual.footprint)
            );
            assert_eq!(
                expected.address(reference.address),
                worker.encoded().address(actual.address)
            );
            assert_eq!(reference, actual);
        }
    };
    let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
    let accepted_fact = selected_instructions::SelectedPayloads::default()
        .exact_facts
        .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]));
    compare(
        Kind::ExactAddI64 {
            obligation,
            accepted_fact,
        },
        Family::ExactAddI64,
        3,
        None,
    );
    compare(Kind::WrappingAddI64, Family::WrappingAddI64, 3, None);
    compare(Kind::BitwiseAndI64, Family::BitwiseAndI64, 3, None);
    compare(Kind::BitwiseOrI64, Family::BitwiseOrI64, 3, None);
    compare(Kind::BitwiseXorI64, Family::BitwiseXorI64, 3, None);
    compare(Kind::ZeroExtendU8, Family::ZeroExtendU8, 2, None);
    compare(Kind::ZeroExtendU16, Family::ZeroExtendU16, 2, None);
    compare(Kind::ZeroExtendU32, Family::ZeroExtendU32, 2, None);
    compare(Kind::SignExtendI8, Family::SignExtendI8, 2, None);
    compare(Kind::SignExtendI16, Family::SignExtendI16, 2, None);
    compare(Kind::SignExtendI32, Family::SignExtendI32, 2, None);
    for kind in [
        Kind::Load8Indexed,
        Kind::Load16Indexed,
        Kind::Load32Indexed,
        Kind::Load64Indexed,
    ] {
        compare(kind, kind.indexed_memory().unwrap().family, 3, None);
    }
    for condition in [
        Condition::Equal,
        Condition::NotEqual,
        Condition::U64LessThan,
        Condition::U64GreaterOrEqual,
        Condition::U64LessOrEqual,
        Condition::U64GreaterThan,
        Condition::I64LessThan,
        Condition::I64GreaterOrEqual,
        Condition::I64LessOrEqual,
        Condition::I64GreaterThan,
    ] {
        compare(Kind::SelectI64 { condition }, Family::SelectI64, 3, None);
    }
    for shift in 1..=63 {
        compare(
            Kind::ShiftLeftI64Immediate { shift },
            Family::ShiftLeftI64Immediate,
            2,
            None,
        );
        compare(
            Kind::ShiftRightU64Immediate { shift },
            Family::ShiftRightU64Immediate,
            2,
            None,
        );
        compare(
            Kind::ShiftRightI64Immediate { shift },
            Family::ShiftRightI64Immediate,
            2,
            None,
        );
    }
    for width in 1..=31 {
        compare(
            Kind::BitwiseAndI64Mask { width },
            Family::BitwiseAndI64Mask,
            2,
            None,
        );
    }
    for offset in [i32::MIN, -129, -128, -1, 0, 1, 127, 128, i32::MAX] {
        compare(
            Kind::WrappingAddI64Immediate { offset },
            Family::WrappingAddI64Immediate,
            2,
            None,
        );
        if offset >= 0 {
            compare(
                Kind::ExactAddI64Immediate {
                    obligation,
                    accepted_fact,
                    immediate: SelectedInt64Immediate::unsigned(offset as u64),
                },
                Family::ExactAddI64Immediate,
                2,
                None,
            );
        }
        let mask = offset as u64;
        compare(
            Kind::BitwiseAndI64Immediate { mask },
            Family::BitwiseAndI64Immediate,
            2,
            None,
        );
        compare(
            Kind::BitwiseOrI64Immediate { mask },
            Family::BitwiseOrI64Immediate,
            2,
            None,
        );
        compare(
            Kind::BitwiseXorI64Immediate { mask },
            Family::BitwiseXorI64Immediate,
            2,
            None,
        );
        for scale in [1, 2, 4, 8] {
            for byte_size in [1, 2, 4, 8] {
                for signed in [true, false] {
                    if signed && byte_size == 8 {
                        continue;
                    }
                    let kind = Kind::LoadIndexed {
                        byte_offset: offset,
                        byte_size,
                        scale,
                        signed,
                    };
                    compare(kind, kind.indexed_memory().unwrap().family, 3, None);
                }
                compare(
                    Kind::StoreIndexed {
                        byte_offset: offset,
                        byte_size,
                        scale,
                    },
                    Family::StoreIndexed,
                    3,
                    None,
                );
            }
        }
    }
    let catalog = isa_x86_64::x86_64_register_constraint_catalog(physical);
    for &constraint in isa_x86_64::x86_64_system_v_register_call_keys().iter() {
        let row = catalog
            .constraints
            .iter()
            .find(|row| row.key == constraint)
            .unwrap();
        let views: Vec<_> = row
            .operands
            .iter()
            .map(|operand| operand.fixed_view.unwrap())
            .collect();
        let effects = target_x86_64::machine_effects::user_direct_call_effects(
            row,
            physical.model().view_named("rsp").unwrap().id,
        );
        if views.len() <= 7 {
            let dynamic =
                selected_instructions::calls::dynamic::instantiate_constraint(row, physical)
                    .unwrap();
            let dynamic_views: Vec<_> = dynamic
                .operands
                .iter()
                .map(|operand| operand.fixed_view.unwrap())
                .collect();
            let dynamic_effects = selected_instructions::calls::dynamic::encoded_effects(
                &effects,
                Architecture::X86_64,
            )
            .unwrap();
            let kind = Kind::CallScalar {
                target: selected_instructions::SelectedCallTarget::Callable {
                    contract: semantic_vocabulary::CallableContractId::new(1).unwrap(),
                },
            };
            compare(
                kind,
                kind.call_alternative_key().family,
                dynamic_views.len(),
                Some((dynamic.key, dynamic_effects, dynamic_views)),
            );
        }
        let kind = Kind::CallScalar {
            target: selected_instructions::SelectedCallTarget::Machine(MachineId::new(12).unwrap()),
        };
        compare(
            kind,
            kind.call_alternative_key().family,
            views.len(),
            Some((constraint, effects, views)),
        );
    }
}
