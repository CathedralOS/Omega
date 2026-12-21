// Unit tests for row routing, indirect callable encoding, narrow loads across
// four targets, and tamper rejection in both `encode_row` and `encoding_admission::validate_row`.

use machine_code::{
    ResolvedPhysicalAddress, SelectedFormEncodedRowStore, SelectedFormEncodingRow,
    SelectedFormEncodingState, SelectedFormMachineDisposition,
};
use post_allocation_machine::{
    PhysicalAddressOperation, PhysicalOperandFootprint, PostAllocationMachineFunction,
    PostAllocationMachineInstruction,
};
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
    PostAllocationMachineInstruction,
) {
    let physical = isa_x86_64::validated_x86_64_physical_register_model();
    let rax = physical.model().view_named("rax").unwrap();
    let instruction = SelectedInstructionId(1);
    let virtual_register = VirtualRegisterId(1);
    let selected = SelectedInstruction {
        id: instruction,
        kind: SelectedInstructionKind::MaterializeI64 {
            value: IntegerValue::Unsigned(0x1122_3344_5566_7788_u64.into()),
        },
        constraint: RegisterConstraintKey {
            family: RegisterConstraintFamily::Instruction,
            variant: 0,
        },
        operands: vec![SelectedOperand {
            operand: 0,
            virtual_register,
            access: RegisterOperandAccess::Def,
            class: rax.class,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }],
        implicit_uses: vec![],
        implicit_defs: vec![],
        clobbers: vec![],
        provenance: SelectedInstructionProvenance::default(),
    };
    let machine = PostAllocationMachineInstruction {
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
        }]
        .into_boxed_slice(),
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
    machine: &mut PostAllocationMachineInstruction,
    physical: &ValidatedPhysicalRegisterModel,
) {
    selected.kind = SelectedInstructionKind::Jump;
    selected.constraint = isa_x86_64::X86_64_JUMP;
    selected.operands.clear();
    machine.operands = Box::default();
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
    machine: &PostAllocationMachineInstruction,
    physical: &ValidatedPhysicalRegisterModel,
    address: Option<ResolvedPhysicalAddress>,
    encoded: &mut SelectedFormEncodedRowStore,
) -> Result<SelectedFormEncodingRow, Error> {
    encode_row(
        target,
        selected,
        machine,
        physical,
        &selected_function().normalized_foreign_calls,
        address,
        encoded,
    )
}

fn replay_fixture_row(
    target: NativeTarget,
    selected: &SelectedInstruction,
    machine: &PostAllocationMachineInstruction,
    physical: &ValidatedPhysicalRegisterModel,
    row: &SelectedFormEncodingRow,
    encoded: &SelectedFormEncodedRowStore,
) -> Result<(), Error> {
    encoding_admission::validate_row(
        target,
        &selected_function(),
        selected,
        machine,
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
        operands: Vec::new(),
        implicit_uses: constraint.implicit_uses.clone(),
        implicit_defs: constraint.implicit_defs.clone(),
        clobbers: constraint.clobbers.clone(),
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
    let machine = PostAllocationMachineInstruction {
        instruction: selected.id,
        address: None,
        alternative: declaration.alternatives[0].clone(),
        operands: operands.into_boxed_slice(),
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
    missing.operands = missing
        .operands
        .iter()
        .filter(|operand| operand.view != selector)
        .cloned()
        .collect::<Vec<_>>()
        .into_boxed_slice();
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
    changed.address = unrouted.map(Box::new);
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
                operands: Vec::new(),
                implicit_uses: Vec::new(),
                implicit_defs: Vec::new(),
                clobbers: Vec::new(),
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
            let machine = PostAllocationMachineInstruction {
                instruction: selected.id,
                alternative: declaration.alternatives[0].clone(),
                operands: operands.into_boxed_slice(),
                address: Some(Box::new(address)),
                implicit_unit_uses: Vec::new().into(),
                implicit_unit_defs: Vec::new().into(),
                implicit_unit_clobbers: Vec::new().into(),
                unit_uses: unit_uses.into(),
                unit_defs: unit_defs.into(),
                unit_clobbers: Vec::new().into(),
            };
            let function = PostAllocationMachineFunction {
                machine: MachineId::new(1).unwrap(),
                outgoing_arguments: Vec::new(),
                local_storage_slots: Vec::new(),
                blocks: Vec::new(),
            };
            let resolved =
                encoding_admission::frame_address::resolve(&function, None, &machine).unwrap();
            encoding_admission::frame_address::validate_address(
                &function, None, &machine, resolved,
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
                let mut changed_row = row.clone();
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
                    1 => changed_row.address.as_mut().unwrap().displacement = 4,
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
                    &machine,
                    Some(changed)
                )
                .is_err()
            );
            let mut foreign_machine = machine.clone();
            foreign_machine.address = Some(Box::new(PhysicalAddressOperation::Load {
                byte_size: 8,
                base_operand: 0,
                byte_offset: 2,
            }));
            let foreign =
                encoding_admission::frame_address::resolve(&function, None, &foreign_machine)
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
            changed_row.address = foreign.map(Box::new);
            assert!(
                replay_fixture_row(
                    target,
                    &selected,
                    &foreign_machine,
                    physical,
                    &changed_row,
                    &encoded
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
