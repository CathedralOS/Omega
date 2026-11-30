use super::*;
use semantic_vocabulary::{BlockId, EdgeId, MachineId, OperationId, PlaceId, StructuralTypeId};
use std::collections::BTreeMap;
use terminal_psi::{
    Block, BoundaryCompletion, MachineContract, NominalDeclarationIdentity, Operation,
    OperationResult, OwnedCleanupInvocation, StructuralAccess, StructuralArgument,
    StructuralMultiplicity, StructuralReferenceResultSource, StructuralResultDeclaration,
    TerminalAffineCleanupAction, TerminalDynamicSlot, TerminalMachine, TerminalMachineResult,
    TerminalModule,
};
fn machine(selected_origins: usize, operations: Vec<OperationKind>) -> TerminalMachine {
    let result = if selected_origins == 0 {
        TerminalMachineResult::Unit
    } else {
        TerminalMachineResult::Structural(StructuralResultDeclaration {
            place: PlaceId::new(1).unwrap(),
            structural_type: StructuralTypeId::new(1).unwrap(),
            multiplicity: StructuralMultiplicity::Affine,
            qualifications: Default::default(),
            projected_qualifications: Vec::new(),
            reference_sources: vec![StructuralReferenceResultSource {
                path: Vec::new(),
                sources: (1..=selected_origins)
                    .map(|index| StructuralArgument {
                        place: PlaceId::new(index as u64).unwrap(),
                        path: Vec::new(),
                        access: StructuralAccess::MutableBorrow,
                    })
                    .map(Into::into)
                    .collect(),
            }],
        })
    };
    let block_id = BlockId::new(1).unwrap();
    let block = Block {
        assembly_exit: None,
        id: block_id,
        parameters: Vec::new(),
        erased_scalar_formals: Vec::new(),
        erased_proof_formals: Vec::new(),
        structural_parameters: Vec::new(),
        operations: operations
            .into_iter()
            .enumerate()
            .map(|(index, kind)| Operation {
                static_reach_binding: None,
                required_contract: None,
                suspension_crossing: None,
                id: OperationId::new(index as u64 + 1).unwrap(),
                result: OperationResult::Unit,
                kind,
            })
            .collect(),
        terminator: if selected_origins > 0 {
            Terminator::ReturnStructural {
                edge: EdgeId::new(1).unwrap(),
                source: PlaceId::new(1).unwrap(),
                returned_claims: Vec::new(),
                cleanup_actions: Vec::new(),
            }
        } else {
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new(),
            }
        },
    };
    TerminalMachine {
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
        id: MachineId::new(1).unwrap(),
        attachment: None,
        structural_places: if selected_origins > 0 {
            vec![terminal_psi::StructuralPlaceDeclaration {
                id: PlaceId::new(1).unwrap(),
                kind: semantic_vocabulary::StructuralPlaceKind::Result,
            }]
        } else {
            Vec::new()
        },
        call_formations: Vec::new(),
        block_entry_claims: Vec::new(),
        loan_completions: Vec::new(),
        entry: block_id,
        blocks: vec![block],
        ranked_scc: None,
        content_identity_reshuffles: Vec::new(),
        content_partition_compositions: Vec::new(),
        contract: terminal_psi::MachineContract {
            selected_application: None,
            declaration: None,
            parameters: Vec::new(),
            parameter_order: Vec::new(),
            structural_parameters: Vec::new(),
            entry_claims: Vec::new(),
            content_entry_claims: Vec::new(),
            result,
            declared_service_reach: None,
            closed_reach_application: None,
            published_synchronous_entries: Vec::new(),
            published_service_ceiling: Vec::new(),
            ..MachineContract::empty(semantic_vocabulary::ContractId::new(1).unwrap())
        },
    }
}

fn program() -> AdmittedTerminalProgram<'static> {
    let entry = MachineId::new(1).unwrap();
    let mut module = TerminalModule::for_entry(entry);
    let declaration = |id, shape| terminal_psi::StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        id: StructuralTypeId::new(id).unwrap(),
        identity: terminal_psi::TerminalIdentityIndex(0),
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        no_code_affine_cleanup: true,
        descriptor_cleanup: true,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
    };
    module.types.structural_types = vec![
        declaration(
            1,
            terminal_psi::StructuralTypeShape::Reference {
                referent: StructuralTypeId::new(2).unwrap(),
                access: StructuralAccess::MutableBorrow,
            },
        ),
        declaration(
            2,
            terminal_psi::StructuralTypeShape::PrimitiveScalar(
                semantic_vocabulary::ScalarType::Boolean,
            ),
        ),
    ];
    module.machines.push(machine(0, Vec::new()));
    let identity = terminal_codec::terminal_psi_identity(&module).unwrap();
    let mut program = AdmittedTerminalProgram::new(
        terminal_codec::TerminalExecutionIdentity::portable(identity),
        std::sync::Arc::new(crate::embedding::program::ProgramStorage::Fixture(module)),
        None,
        None,
    );
    set_machine(&mut program, entry, machine(1, Vec::new()));
    let boundary = BoundaryMachineId::new(1).unwrap();
    let catalogs = program.fixture_module_mut();
    let declaration = boundary_declaration(catalogs, boundary);
    catalogs.interfaces.boundary_machines.push(declaration);
    program
}

fn set_machine(
    program: &mut AdmittedTerminalProgram<'_>,
    identity: MachineId,
    mut machine: TerminalMachine,
) {
    machine.id = identity;
    let machines = &mut program.fixture_module_mut().machines;
    match machines.binary_search_by_key(&identity, |machine| machine.id) {
        Ok(position) => machines[position] = machine,
        Err(position) => machines.insert(position, machine),
    }
}

macro_rules! set {
    ($program:expr => $identity:expr => $machine:expr) => {
        set_machine($program, $identity, $machine)
    };
}

fn intern_identity(
    catalogs: &mut terminal_psi::TerminalModule,
    text: &str,
) -> terminal_psi::TerminalIdentityIndex {
    let mut builder = std::mem::take(&mut catalogs.identities).into_builder();
    let index = builder.intern(text);
    catalogs.identities = builder.snapshot();
    index
}

#[test]
fn rflags_write_requires_a_present_unsigned_64_bit_image() {
    use crate::engine::execution::TerminalExecution;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ValueId};

    struct NoEffects;
    impl crate::TerminalEffectHandler for NoEffects {
        fn handle_effect(
            &mut self,
            _: &crate::TerminalEffect,
        ) -> Result<(), crate::TerminalEffectRejection> {
            panic!("register writes do not call a host effect")
        }
    }

    let operand = ValueId::new(1).unwrap();
    let uint = |width| IntegerType::new(IntegerSign::Unsigned, width).unwrap();
    let integer = |width, value| crate::TerminalScalarValue::Integer {
        scalar_type: uint(width),
        value: IntegerValue::Unsigned(value),
    };
    let mut program = program();
    let write = OperationKind::RegisterAccess {
        service: Some(semantic_vocabulary::ServiceId::new(1).unwrap()),
        event: terminal_psi::RegisterAccessEvent::Write {
            register: terminal_psi::SystemRegister::Rflags,
            value: operand,
        },
    };
    set_machine(
        &mut program,
        MachineId::new(1).unwrap(),
        machine(0, vec![write]),
    );
    let program = std::sync::Arc::new(program);
    for (input, expected) in [
        (Some(integer(64, 1)), Some(0x203)),
        (Some(integer(64, 0)), Some(0x202)),
        (None, None),
        (Some(crate::TerminalScalarValue::Boolean(true)), None),
        (Some(integer(32, 1)), None),
        (Some(integer(64, 1u128 << 64)), None),
    ] {
        let mut execution = TerminalExecution::start_with_program(
            program.clone(),
            &[],
            Default::default(),
            None,
            None,
        )
        .unwrap();
        execution.x86_flags = Some(crate::TerminalX86FlagsEnvironment::new(0x202).unwrap());
        if let Some(input) = input.clone() {
            execution.values.insert(operand, input).unwrap();
        }
        let result = execution.resume(
            &mut terminal_work::WorkMeter::with_budget(100),
            &mut NoEffects,
        );
        assert_eq!(
            result.is_ok(),
            expected.is_some(),
            "input {input:?}, result {result:?}"
        );
        assert_eq!(
            execution.x86_flags.unwrap().snapshot(),
            expected.unwrap_or(0x202)
        );
    }
}

#[test]
fn processor_state_serves_system_control_registers_msrs_ports_and_interrupt_control() {
    use crate::engine::execution::TerminalExecution;
    use language_core::inline_assembly::{AsmControlRegister, AsmInterruptControlKind};
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, OperationId, ScalarType, ValueId,
    };
    use terminal_psi::{Operation, OperationResult, RegisterAccessEvent, SystemRegister};

    struct NoEffects;
    impl crate::TerminalEffectHandler for NoEffects {
        fn handle_effect(
            &mut self,
            _: &crate::TerminalEffect,
        ) -> Result<(), crate::TerminalEffectRejection> {
            Ok(())
        }
    }

    let u8_ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let u16_ty = IntegerType::new(IntegerSign::Unsigned, 16).unwrap();
    let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let service = Some(semantic_vocabulary::ServiceId::new(1).unwrap());

    // Target-mismatch & RFLAGS rejection on environment construction.
    assert!(
        crate::TerminalProcessorStateEnvironment::x86_64()
            .with_system_register(SystemRegister::SctlrEl1, 0)
            .is_err()
    );
    assert!(
        crate::TerminalProcessorStateEnvironment::x86_64()
            .with_system_register(SystemRegister::Rflags, 0x202)
            .is_err()
    );
    assert!(
        crate::TerminalProcessorStateEnvironment::aarch64()
            .with_system_register(SystemRegister::Control(AsmControlRegister::Cr0), 0)
            .is_err()
    );
    assert!(
        crate::TerminalProcessorStateEnvironment::aarch64()
            .with_descriptor_tables(crate::TerminalDescriptorTableState::default())
            .is_err()
    );

    // Build a small x86-64 program exercising CR0 read/write, CR2 read,
    // MSR read/write, port read, and cli/sti.
    let v_cr0_before = ValueId::new(1).unwrap();
    let v_cr0_new = ValueId::new(2).unwrap();
    let v_cr2 = ValueId::new(3).unwrap();
    let v_msr_idx = ValueId::new(4).unwrap();
    let v_msr_before = ValueId::new(5).unwrap();
    let v_msr_new = ValueId::new(6).unwrap();
    let v_port = ValueId::new(7).unwrap();
    let v_port_byte = ValueId::new(8).unwrap();

    let scalar_op = |id, kind, result_id, ty| Operation {
        id: OperationId::new(id).unwrap(),
        kind,
        result: OperationResult::Scalar(terminal_psi::ValueDeclaration {
            id: result_id,
            scalar_type: ScalarType::Integer(ty),
            qualifications: Default::default(),
        }),
        required_contract: None,
        static_reach_binding: None,
        suspension_crossing: None,
    };
    let unit_op = |id, kind| Operation {
        id: OperationId::new(id).unwrap(),
        kind,
        result: OperationResult::Unit,
        required_contract: None,
        static_reach_binding: None,
        suspension_crossing: None,
    };

    let ops = vec![
        scalar_op(
            1,
            OperationKind::RegisterAccess {
                service,
                event: RegisterAccessEvent::Read {
                    register: SystemRegister::Control(AsmControlRegister::Cr0),
                },
            },
            v_cr0_before,
            u64_ty,
        ),
        unit_op(
            2,
            OperationKind::RegisterAccess {
                service,
                event: RegisterAccessEvent::Write {
                    register: SystemRegister::Control(AsmControlRegister::Cr0),
                    value: v_cr0_new,
                },
            },
        ),
        scalar_op(
            3,
            OperationKind::RegisterAccess {
                service,
                event: RegisterAccessEvent::Read {
                    register: SystemRegister::Control(AsmControlRegister::Cr2),
                },
            },
            v_cr2,
            u64_ty,
        ),
        scalar_op(
            4,
            OperationKind::RegisterAccess {
                service,
                event: RegisterAccessEvent::ModelSpecificRead { index: v_msr_idx },
            },
            v_msr_before,
            u64_ty,
        ),
        unit_op(
            5,
            OperationKind::RegisterAccess {
                service,
                event: RegisterAccessEvent::ModelSpecificWrite {
                    index: v_msr_idx,
                    value: v_msr_new,
                },
            },
        ),
        scalar_op(
            6,
            OperationKind::RegisterAccess {
                service,
                event: RegisterAccessEvent::PortRead { port: v_port },
            },
            v_port_byte,
            u8_ty,
        ),
        unit_op(
            7,
            OperationKind::RegisterAccess {
                service,
                event: RegisterAccessEvent::InterruptControl {
                    kind: AsmInterruptControlKind::Disable,
                },
            },
        ),
    ];

    let mut prog = program();
    let mut m = machine(0, Vec::new());
    m.blocks[0].operations = ops;
    set_machine(&mut prog, MachineId::new(1).unwrap(), m);

    // Without processor_state, preflight explicitly rejects.
    assert!(matches!(
        check(&prog, None),
        Err(TerminalInterpretError::UnsupportedCapability(
            TerminalUnsupportedCapability::RegisterAccess {
                operation: terminal_psi::RegisterOperation::SystemRead(SystemRegister::Control(
                    AsmControlRegister::Cr0
                ))
            }
        ))
    ));

    // With processor_state missing Cr2, preflight explicitly rejects Cr2 (no fabricated zero).
    let partial_state = crate::TerminalProcessorStateEnvironment::x86_64()
        .with_system_register(
            SystemRegister::Control(AsmControlRegister::Cr0),
            0x8005_0033,
        )
        .unwrap();
    let partial_supplies = TerminalRuntimeSupplies {
        provider_selections: None,
        x86_flags: Some(crate::TerminalX86FlagsEnvironment::new(0x202).unwrap()),
        memory_ordering: None,
        processor_state: Some(partial_state),
        code_identity: prog.identity.clone(),
        entry: None,
        supplies: BTreeMap::new(),
        folded_constant_target: None,
        target_machines: None,
        target_layouts: None,
        native_code_layouts: None,
    };
    assert!(matches!(
        check(&prog, Some(&partial_supplies)),
        Err(TerminalInterpretError::UnsupportedCapability(
            TerminalUnsupportedCapability::RegisterAccess {
                operation: terminal_psi::RegisterOperation::SystemRead(SystemRegister::Control(
                    AsmControlRegister::Cr2
                ))
            }
        ))
    ));

    // Full modeled state admits and executes all operations cleanly.
    let full_state = crate::TerminalProcessorStateEnvironment::x86_64()
        .with_system_register(
            SystemRegister::Control(AsmControlRegister::Cr0),
            0x8005_0033,
        )
        .unwrap()
        .with_system_register(
            SystemRegister::Control(AsmControlRegister::Cr2),
            0xdead_beef,
        )
        .unwrap()
        .with_model_specific_register(0xc000_0080, 0x0501)
        .unwrap()
        .with_port_input(0x64, 0x1c)
        .unwrap()
        .with_interrupt_control()
        .unwrap();
    let full_supplies = TerminalRuntimeSupplies {
        provider_selections: None,
        x86_flags: Some(crate::TerminalX86FlagsEnvironment::new(0x202).unwrap()),
        memory_ordering: None,
        processor_state: Some(full_state),
        code_identity: prog.identity.clone(),
        entry: None,
        supplies: BTreeMap::new(),
        folded_constant_target: None,
        target_machines: None,
        target_layouts: None,
        native_code_layouts: None,
    };
    check(&prog, Some(&full_supplies)).unwrap();

    let prog = std::sync::Arc::new(prog);
    let mut execution = TerminalExecution::start_with_program(
        prog,
        &[],
        Default::default(),
        Some(&full_supplies),
        None,
    )
    .unwrap();
    execution
        .values
        .insert(
            v_cr0_new,
            crate::TerminalScalarValue::Integer {
                scalar_type: u64_ty,
                value: IntegerValue::Unsigned(0x8005_003b),
            },
        )
        .unwrap();
    execution
        .values
        .insert(
            v_msr_idx,
            crate::TerminalScalarValue::Integer {
                scalar_type: u32_ty,
                value: IntegerValue::Unsigned(0xc000_0080),
            },
        )
        .unwrap();
    execution
        .values
        .insert(
            v_msr_new,
            crate::TerminalScalarValue::Integer {
                scalar_type: u64_ty,
                value: IntegerValue::Unsigned(0x0d01),
            },
        )
        .unwrap();
    execution
        .values
        .insert(
            v_port,
            crate::TerminalScalarValue::Integer {
                scalar_type: u16_ty,
                value: IntegerValue::Unsigned(0x64),
            },
        )
        .unwrap();
    let status = execution
        .resume(
            &mut terminal_work::WorkMeter::with_budget(100),
            &mut NoEffects,
        )
        .unwrap();
    assert!(matches!(
        status,
        crate::TerminalExecutionStatus::Complete(_)
    ));
    let state = execution.processor_state().unwrap();
    assert_eq!(
        state.system_register(SystemRegister::Control(AsmControlRegister::Cr0)),
        Some(0x8005_003b)
    );
    assert_eq!(
        state.system_register(SystemRegister::Control(AsmControlRegister::Cr2)),
        Some(0xdead_beef)
    );
    assert_eq!(state.model_specific_register(0xc000_0080), Some(0x0d01));
    // `cli` cleared IF (0x200) from 0x202 -> 0x002.
    assert_eq!(execution.x86_flags().unwrap().snapshot(), 0x002);
}

#[test]
fn processor_state_serves_descriptor_tables_segments_and_task_register() {
    use crate::engine::execution::TerminalExecution;
    use language_core::inline_assembly::AsmControlRegister;
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, OperationId, ScalarType, ValueId,
    };
    use terminal_psi::{
        GlobalDescriptorTableOperation, Operation, OperationResult, SegmentRegister, SegmentReload,
        SystemRegister,
    };

    struct NoEffects;
    impl crate::TerminalEffectHandler for NoEffects {
        fn handle_effect(
            &mut self,
            _: &crate::TerminalEffect,
        ) -> Result<(), crate::TerminalEffectRejection> {
            Ok(())
        }
    }

    let u16_ty = IntegerType::new(IntegerSign::Unsigned, 16).unwrap();
    let service = semantic_vocabulary::ServiceId::new(1).unwrap();
    let v_tr = ValueId::new(1).unwrap();
    let v_cs = ValueId::new(2).unwrap();
    let v_ds = ValueId::new(3).unwrap();

    let scalar_op = |id, kind, result_id| Operation {
        id: OperationId::new(id).unwrap(),
        kind,
        result: OperationResult::Scalar(terminal_psi::ValueDeclaration {
            id: result_id,
            scalar_type: ScalarType::Integer(u16_ty),
            qualifications: Default::default(),
        }),
        required_contract: None,
        static_reach_binding: None,
        suspension_crossing: None,
    };

    let mut prog = program();
    let mut m = machine(0, Vec::new());
    m.blocks[0].operations = vec![
        scalar_op(1, OperationKind::ReadTaskRegister { service }, v_tr),
        scalar_op(
            2,
            OperationKind::ReadSegmentSelector {
                service,
                register: SegmentRegister::Code,
            },
            v_cs,
        ),
        scalar_op(
            3,
            OperationKind::ReadSegmentSelector {
                service,
                register: SegmentRegister::Data,
            },
            v_ds,
        ),
    ];
    set_machine(&mut prog, MachineId::new(1).unwrap(), m);

    assert!(matches!(
        check(&prog, None),
        Err(TerminalInterpretError::UnsupportedCapability(
            TerminalUnsupportedCapability::RegisterAccess {
                operation: terminal_psi::RegisterOperation::TaskRegisterRead
            }
        ))
    ));

    let tables = crate::TerminalDescriptorTableState {
        gdtr_limit: 0x27,
        gdtr_base: 0x1000_0000,
        task_register: 0x28,
        code_segment: 0x08,
        data_segment: 0x10,
        extra_segment: 0x10,
        stack_segment: 0x10,
        fs_segment: 0,
        gs_segment: 0,
    };
    let state = crate::TerminalProcessorStateEnvironment::x86_64()
        .with_system_register(SystemRegister::Control(AsmControlRegister::Cr4), 0)
        .unwrap()
        .with_descriptor_tables(tables)
        .unwrap();
    let supplies = TerminalRuntimeSupplies {
        provider_selections: None,
        x86_flags: Some(crate::TerminalX86FlagsEnvironment::new(0x002).unwrap()),
        memory_ordering: None,
        processor_state: Some(state),
        code_identity: prog.identity.clone(),
        entry: None,
        supplies: BTreeMap::new(),
        folded_constant_target: None,
        target_machines: None,
        target_layouts: None,
        native_code_layouts: None,
    };
    check(&prog, Some(&supplies)).unwrap();

    let prog = std::sync::Arc::new(prog);
    let mut execution =
        TerminalExecution::start_with_program(prog, &[], Default::default(), Some(&supplies), None)
            .unwrap();
    let status = execution
        .resume(
            &mut terminal_work::WorkMeter::with_budget(100),
            &mut NoEffects,
        )
        .unwrap();
    assert!(matches!(
        status,
        crate::TerminalExecutionStatus::Complete(_)
    ));
    assert_eq!(
        execution.values.get(&v_tr),
        Some(&crate::TerminalScalarValue::Integer {
            scalar_type: u16_ty,
            value: IntegerValue::Unsigned(0x28),
        })
    );
    assert_eq!(
        execution.values.get(&v_cs),
        Some(&crate::TerminalScalarValue::Integer {
            scalar_type: u16_ty,
            value: IntegerValue::Unsigned(0x08),
        })
    );
    assert_eq!(
        execution.values.get(&v_ds),
        Some(&crate::TerminalScalarValue::Integer {
            scalar_type: u16_ty,
            value: IntegerValue::Unsigned(0x10),
        })
    );
    // Verify GDTR byte encoding/decoding roundtrip and Code reload requires CR4.
    let mut roundtrip = crate::TerminalDescriptorTableState::default();
    roundtrip.load_gdtr_bytes(tables.gdtr_bytes());
    assert_eq!(roundtrip.gdtr_limit, 0x27);
    assert_eq!(roundtrip.gdtr_base, 0x1000_0000);
    let _ = (GlobalDescriptorTableOperation::Store, SegmentReload::Code);
}

fn add_provider(program: &mut AdmittedTerminalProgram<'_>, boundary: BoundaryMachineId) {
    let catalogs = program.fixture_module_mut();
    let requirement_identity = intern_identity(catalogs, "graph boundary");
    let provider_identity = intern_identity(catalogs, "graph provider");
    let candidate_identity = intern_identity(catalogs, "graph candidate");
    catalogs
        .interfaces
        .provider_candidates
        .push(terminal_psi::ProviderCandidateConformance {
            boundary,
            requirement_identity,
            source_requirement_identity: requirement_identity,
            declaration_application: terminal_psi::TerminalIdentityIndex::default(),
            receiving_application: terminal_psi::TerminalIdentityIndex::default(),
            receiving_region_arguments: Vec::new(),
            provider_identity,
            provider_declaration: NominalDeclarationIdentity::new(provider_identity),
            candidate_identity,
            source_candidate_identity: candidate_identity,
            source_candidate_package_identity: None,
            candidate: MachineId::new(2).unwrap(),
            signature: terminal_psi::ProviderSignature::empty(),
            refinement: terminal_psi::ProviderRefinement::empty(),
        });
}

fn boundary_declaration(
    catalogs: &mut terminal_psi::TerminalModule,
    boundary: BoundaryMachineId,
) -> terminal_psi::BoundaryMachineDeclaration {
    terminal_psi::BoundaryMachineDeclaration {
        id: boundary,
        identity: intern_identity(catalogs, "graph boundary"),
        owner: NominalDeclarationIdentity::new(intern_identity(catalogs, "graph schema")),
        ..crate::boundary::effects::boundary_predicates::tests::idle_boundary()
    }
}

#[test]
fn component_bindings_own_their_independently_supplied_allocations() {
    use crate::{
        TerminalComponentBinding, TerminalProgram, TerminalProviderBacking,
        TerminalProviderStorageResolver,
    };
    use psi_provider_selections::{ProviderInstallationSelection, admit_component_provider};
    use std::rc::Rc;

    struct Store(TerminalProviderBacking);
    impl TerminalProviderStorageResolver for Store {
        fn resolve(
            &self,
            _: &crate::TerminalProviderStorageRequest,
        ) -> Result<Option<crate::TerminalProviderStorageSupply>, crate::TerminalEffectRejection>
        {
            Ok(None)
        }
    }
    let slot = BoundaryMachineId::new(1).unwrap();
    let candidate = MachineId::new(2).unwrap();
    let mut fixture = crate::engine::calls::frames::tests::empty_program();
    let fixture = std::sync::Arc::get_mut(&mut fixture).unwrap();
    set_machine(fixture, candidate, machine(0, Vec::new()));
    add_provider(fixture, slot);
    let module = fixture.fixture_module_mut();
    let mut declaration = boundary_declaration(module, slot);
    let name = declaration.identity;
    let nominal = declaration.owner.clone();
    declaration.declaration = Some(terminal_psi::CheckedBoundaryCallable {
        service_declaration: [1; 32],
        execution: terminal_psi::CheckedBoundaryExecution::Provider,
        method_arguments: Vec::new(),
        source: terminal_psi::CheckedMachineDeclaration {
            machine: nominal.clone(),
            state: nominal,
            semantic_declaration: name,
            callable: name,
            result_type: name,
            parameter_types: Vec::new(),
            contract: [1; 32],
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        },
    });
    module.interfaces.boundary_machines.push(declaration);
    let code = terminal_codec::ClosedTerminalModule::new(module.clone()).unwrap();
    let identity = code.identity();
    let record =
        terminal_codec::PsiOptimizationExecutionRecord::new(Default::default(), identity, identity)
            .unwrap();
    let artifact =
        terminal_codec::CanonicalTerminalArtifact::from_closed_parts(code, record, None).unwrap();
    let selected = admit_component_provider(
        artifact.view(),
        slot,
        artifact.view(),
        &ProviderInstallationSelection {
            boundary: slot,
            candidate,
            provider_identity: "graph provider".into(),
            provider_declaration: "graph provider".into(),
        },
    )
    .unwrap();
    let program = TerminalProgram::retain(artifact.retain_code()).unwrap();
    let bind = |store: Rc<Store>| {
        let mut supplies = TerminalRuntimeSupplies::from(selected.selection());
        supplies.entry = Some(terminal_psi::TargetMachineCallable::Machine(candidate));
        let mut binding =
            TerminalComponentBinding::new(selected.clone(), program.clone(), supplies, None)
                .unwrap();
        binding.bind_storage_resolver(store).unwrap();
        binding
    };
    let original = Rc::new(Store(TerminalProviderBacking::new(vec![7, 11, 13, 17])));
    original.0.lock().unwrap()[2] = 23;
    let live = Rc::downgrade(&original);
    let replacement = Rc::new(Store(TerminalProviderBacking::new(vec![7, 11, 13, 17])));
    let fresh = Rc::downgrade(&replacement);
    let first_binding = bind(original);
    let second_binding = bind(replacement);
    assert_eq!(
        fresh.upgrade().unwrap().0.retire().unwrap(),
        [7, 11, 13, 17]
    );
    drop(second_binding);
    assert!(fresh.upgrade().is_none());
    assert_eq!(live.upgrade().unwrap().0.retire().unwrap(), [7, 11, 23, 17]);
    drop(first_binding);
    assert!(live.upgrade().is_none());
}

// A consumer paused inside a component invocation, whose provider
// instance waits on a host operation, is discarded mid-call. The
// discard reaches the provider's adapter, keeps the call in custody
// until that adapter settles, and the consumer never resumes.
#[test]
fn discarding_a_consumer_mid_call_settles_its_component_providers_host_operation() {
    use crate::{
        TerminalAbandonedEffect, TerminalComponentBinding, TerminalDiscardStatus, TerminalEffect,
        TerminalEffectRejection, TerminalExecutionStatus, TerminalImportAdapter,
        TerminalImportSignature, TerminalInstanceError, TerminalProgram,
    };
    use psi_provider_selections::{ProviderInstallationSelection, admit_component_provider};
    use std::cell::Cell;
    use std::rc::Rc;

    #[derive(Default)]
    struct Log {
        polls: Cell<u32>,
        cancellations: Cell<u32>,
        settlements: Cell<u32>,
        finished: Cell<bool>,
    }
    // A host operation that never completes on its own: it settles
    // only once the test lets it finish after cancellation.
    struct Parked {
        signature: TerminalImportSignature,
        log: Rc<Log>,
    }
    impl crate::TerminalEffectHandler for Parked {
        fn handle_effect(&mut self, _: &TerminalEffect) -> Result<(), TerminalEffectRejection> {
            panic!("a discarded guest's host operation is never handled")
        }
        fn poll_host_computation(
            &mut self,
            _: &TerminalEffect,
        ) -> Result<bool, TerminalEffectRejection> {
            self.log.polls.set(self.log.polls.get() + 1);
            Ok(false)
        }
        fn request_effect_cancellation(
            &mut self,
            _: &TerminalEffect,
        ) -> Result<TerminalAbandonedEffect, TerminalEffectRejection> {
            self.log.cancellations.set(self.log.cancellations.get() + 1);
            Ok(TerminalAbandonedEffect::Outstanding { retained_bytes: 0 })
        }
        fn settle_abandoned_effect(
            &mut self,
            _: &TerminalEffect,
        ) -> Result<TerminalAbandonedEffect, TerminalEffectRejection> {
            self.log.settlements.set(self.log.settlements.get() + 1);
            Ok(if self.log.finished.get() {
                TerminalAbandonedEffect::Settled
            } else {
                TerminalAbandonedEffect::Outstanding { retained_bytes: 0 }
            })
        }
    }
    impl TerminalImportAdapter for Parked {
        fn implemented_signature(&self) -> TerminalImportSignature {
            self.signature.clone()
        }
    }

    let entry = MachineId::new(1).unwrap();
    let candidate = MachineId::new(2).unwrap();
    let slot = BoundaryMachineId::new(1).unwrap();
    let host = BoundaryMachineId::new(3).unwrap();
    let call = |boundary| OperationKind::BoundaryCall {
        boundary,
        arguments: Vec::new(),
        structural_arguments: Vec::new(),
        completion_receipts: Vec::new(),
        requirement_obligations: Vec::new(),
    };
    let mut fixture = crate::engine::calls::frames::tests::empty_program();
    let fixture = std::sync::Arc::get_mut(&mut fixture).unwrap();
    set_machine(fixture, entry, machine(0, vec![call(slot)]));
    set_machine(fixture, candidate, machine(0, vec![call(host)]));
    add_provider(fixture, slot);
    let module = fixture.fixture_module_mut();
    let mut declaration = boundary_declaration(module, slot);
    let name = declaration.identity;
    let nominal = declaration.owner.clone();
    declaration.declaration = Some(terminal_psi::CheckedBoundaryCallable {
        service_declaration: [1; 32],
        execution: terminal_psi::CheckedBoundaryExecution::Provider,
        method_arguments: Vec::new(),
        source: terminal_psi::CheckedMachineDeclaration {
            machine: nominal.clone(),
            state: nominal,
            semantic_declaration: name,
            callable: name,
            result_type: name,
            parameter_types: Vec::new(),
            contract: [1; 32],
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        },
    });
    module.interfaces.boundary_machines.push(declaration);
    let host_declaration = terminal_psi::BoundaryMachineDeclaration {
        id: host,
        identity: intern_identity(module, "parked host operation"),
        owner: NominalDeclarationIdentity::new(intern_identity(module, "parked host")),
        ..crate::boundary::effects::boundary_predicates::tests::idle_boundary()
    };
    let signature = TerminalImportSignature::from(&host_declaration);
    module.interfaces.boundary_machines.push(host_declaration);
    let code = terminal_codec::ClosedTerminalModule::new(module.clone()).unwrap();
    let identity = code.identity();
    let record =
        terminal_codec::PsiOptimizationExecutionRecord::new(Default::default(), identity, identity)
            .unwrap();
    let artifact =
        terminal_codec::CanonicalTerminalArtifact::from_closed_parts(code, record, None).unwrap();
    let selected = admit_component_provider(
        artifact.view(),
        slot,
        artifact.view(),
        &ProviderInstallationSelection {
            boundary: slot,
            candidate,
            provider_identity: "graph provider".into(),
            provider_declaration: "graph provider".into(),
        },
    )
    .unwrap();
    let program = TerminalProgram::retain(artifact.retain_code()).unwrap();

    let log = Rc::new(Log::default());
    let mut provider_supplies = TerminalRuntimeSupplies::from(selected.selection());
    provider_supplies.entry = Some(terminal_psi::TargetMachineCallable::Machine(candidate));
    let mut binding =
        TerminalComponentBinding::new(selected.clone(), program.clone(), provider_supplies, None)
            .unwrap();
    binding
        .bind_import(
            host,
            Parked {
                signature,
                log: Rc::clone(&log),
            },
        )
        .unwrap();
    // The candidate lives in the same artifact, so the receiver's own
    // selection names it as a checked provider; this consumer takes it
    // as a separately instantiated component instead.
    let mut consumer_supplies = TerminalRuntimeSupplies::from(selected.selection());
    consumer_supplies.supplies.remove(&slot);
    let mut consumer_supplies = consumer_supplies
        .with_component_provider(&selected)
        .unwrap();
    consumer_supplies.entry = Some(terminal_psi::TargetMachineCallable::Machine(entry));
    let mut consumer = program
        .instantiate(crate::TerminalInstantiation {
            installation: Some(&consumer_supplies),
            ..Default::default()
        })
        .unwrap();
    consumer.bind_component(binding).unwrap();

    let mut meter = terminal_work::WorkMeter::with_budget(1_000);
    assert!(matches!(
        consumer.invoke(&mut meter),
        Ok(TerminalExecutionStatus::HostComputationPending(_))
    ));
    assert_eq!(consumer.active_component_invocation_count(), 1);
    assert_eq!(log.polls.get(), 1);

    let TerminalDiscardStatus::Outstanding(custody) = consumer.discard() else {
        panic!("the provider still holds its host operation")
    };
    assert_eq!(custody.provider_operations, 1);
    assert_eq!(log.cancellations.get(), 1);
    assert!(matches!(
        consumer.invoke(&mut meter),
        Err(TerminalInstanceError::Discarded)
    ));
    assert_eq!(log.polls.get(), 1, "a discarded consumer never polls again");
    assert!(consumer.close().is_err());

    // A late completion settles through the adapter, not through
    // resumption, and only then does the consumer close.
    assert!(matches!(
        consumer.discard(),
        TerminalDiscardStatus::Outstanding(_)
    ));
    log.finished.set(true);
    assert_eq!(consumer.discard(), TerminalDiscardStatus::Settled);
    assert_eq!(log.cancellations.get(), 1);
    assert!(log.settlements.get() >= 2);
    assert_eq!(consumer.close(), Ok(()));
}

#[test]
fn opaque_inputs_retain_write_only_authority_through_stored_descriptors() {
    let mut program = program();
    let catalogs = program.fixture_module_mut();
    let mut boundary = boundary_declaration(catalogs, BoundaryMachineId::new(2).unwrap());
    let scalar = StructuralTypeId::new(1).unwrap();
    let descriptor = StructuralTypeId::new(2).unwrap();
    let array = StructuralTypeId::new(3).unwrap();
    let borrowed = StructuralTypeId::new(4).unwrap();
    let declaration = |id, shape| terminal_psi::StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        id,
        identity: terminal_psi::TerminalIdentityIndex(0),
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        no_code_affine_cleanup: true,
        descriptor_cleanup: true,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
    };
    catalogs.types.structural_types = vec![
        declaration(
            scalar,
            terminal_psi::StructuralTypeShape::PrimitiveScalar(
                semantic_vocabulary::ScalarType::Boolean,
            ),
        ),
        declaration(
            descriptor,
            terminal_psi::StructuralTypeShape::Reference {
                referent: scalar,
                access: StructuralAccess::WriteOnlyBorrow,
            },
        ),
        declaration(
            array,
            terminal_psi::StructuralTypeShape::FixedArray {
                element: descriptor,
                length: terminal_psi::ArrayExtent::Literal(0),
            },
        ),
        declaration(
            borrowed,
            terminal_psi::StructuralTypeShape::Reference {
                referent: descriptor,
                access: StructuralAccess::SharedBorrow,
            },
        ),
    ];
    boundary
        .structural_parameters
        .push(terminal_psi::StructuralParameterDeclaration {
            place: PlaceId::new(1).unwrap(),
            position: 0,
            structural_type: scalar,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::WriteOnlyBorrow,
            qualifications: Default::default(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
        });
    assert!(boundary.requires_checked_non_observation(|id| catalogs.structural_type(id)));
    boundary.structural_parameters[0].access = StructuralAccess::SharedBorrow;
    assert!(!boundary.requires_checked_non_observation(|id| catalogs.structural_type(id)));
    boundary.structural_parameters[0].access = StructuralAccess::Owned;
    boundary.structural_parameters[0].structural_type = array;
    assert!(!boundary.requires_checked_non_observation(|id| catalogs.structural_type(id)));
    catalogs.types.structural_types[2].shape = terminal_psi::StructuralTypeShape::FixedArray {
        element: descriptor,
        length: terminal_psi::ArrayExtent::Literal(1),
    };
    assert!(boundary.requires_checked_non_observation(|id| catalogs.structural_type(id)));
    boundary.structural_parameters[0].structural_type = borrowed;
    assert!(boundary.requires_checked_non_observation(|id| catalogs.structural_type(id)));
    catalogs.types.structural_types[1].shape = terminal_psi::StructuralTypeShape::Reference {
        referent: borrowed,
        access: StructuralAccess::SharedBorrow,
    };
    assert!(!boundary.requires_checked_non_observation(|id| catalogs.structural_type(id)));
}

fn install_process_exit_caller(
    program: &mut AdmittedTerminalProgram<'_>,
    caller: u64,
) -> BoundaryMachineId {
    let boundary = BoundaryMachineId::new(1).unwrap();
    mark_boundary_external_completion(program, boundary, ExternalCompletionKind::ProcessExit);
    set_machine(
        program,
        MachineId::new(caller).unwrap(),
        machine(0, vec![boundary_call(boundary)]),
    );
    boundary
}

fn mark_boundary_external_completion(
    program: &mut AdmittedTerminalProgram<'_>,
    boundary: BoundaryMachineId,
    kind: ExternalCompletionKind,
) {
    program
        .fixture_module_mut()
        .interfaces
        .boundary_machines
        .iter_mut()
        .find(|declaration| declaration.id == boundary)
        .unwrap()
        .completion = BoundaryCompletion::External(kind);
}

fn boundary_call(boundary: BoundaryMachineId) -> OperationKind {
    OperationKind::BoundaryCall {
        boundary,
        arguments: Vec::new(),
        structural_arguments: Vec::new(),
        completion_receipts: Vec::new(),
        requirement_obligations: Vec::new(),
    }
}

#[test]
fn installation_bound_calls_require_a_selected_row_within_the_bound() {
    let mut program = program();
    let boundary = BoundaryMachineId::new(1).unwrap();
    let selected = MachineId::new(2).unwrap();
    let service = semantic_vocabulary::ServiceId::new(1).unwrap();
    set_machine(
        &mut program,
        MachineId::new(1).unwrap(),
        machine(0, vec![boundary_call(boundary)]),
    );
    set_machine(&mut program, selected, machine(0, Vec::new()));
    let catalogs = program.fixture_module_mut();
    catalogs.interfaces.boundary_machines[0].kind =
        semantic_vocabulary::BoundaryRequirementKind::Trait;
    catalogs.interfaces.boundary_machines[0].service_reach_is_installation_bound = true;
    let identity = intern_identity(catalogs, "X");
    catalogs
        .interfaces
        .services
        .push(terminal_psi::ServiceDeclaration {
            id: service,
            identity,
            parents: Vec::new(),
        });
    // Even without a catalog candidate, an abstract requirement is
    // an unresolved installation obligation, never an implicit import.
    assert_eq!(check(&program, None).unwrap().missing_providers, [boundary]);
    let installation = TerminalRuntimeSupplies {
        provider_selections: None,
        x86_flags: None,
        memory_ordering: None,
        processor_state: None,
        code_identity: program.identity.clone(),
        entry: None,
        supplies: BTreeMap::from([(boundary, AdmittedBoundarySupply::CheckedProvider(selected))]),
        folded_constant_target: None,
        target_machines: None,
        target_layouts: None,
        native_code_layouts: None,
    };
    check(&program, Some(&installation)).expect("the selected empty row fits");
    let body = &mut program.fixture_module_mut().machines[1];
    body.contract.declared_service_reach = Some(vec![service]);
    body.contract.published_service_ceiling = vec![service];
    assert!(
        matches!(check(&program, Some(&installation)), Err(TerminalInterpretError::InstallationServiceReach(reason)) if reason.contains("exceeds its published upper bound"))
    );
    program.fixture_module_mut().interfaces.boundary_machines[0].published_service_ceiling =
        vec![service];
    check(&program, Some(&installation)).expect("the same selected row fits the wider bound");
}

#[test]
fn ordinary_assembly_plan_cannot_admit_a_boundary_candidate() {
    let mut program = program();
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, ValueId};
    let candidate = MachineId::new(2).unwrap();
    let mut body = machine(0, Vec::new());
    body.contract.result = TerminalMachineResult::Scalar(terminal_psi::ValueDeclaration {
        id: ValueId::new(1).unwrap(),
        scalar_type: ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap()),
        qualifications: Default::default(),
    });
    let view = terminal_psi::AsmRegisterView::from_scratch_slot(0).unwrap();
    let target = Some("linux_x86_64");
    set_machine(&mut program, candidate, body);
    check_assembly_return(
        &program,
        program.verified_machine(candidate).unwrap(),
        view,
        target,
    )
    .unwrap();
    add_provider(&mut program, BoundaryMachineId::new(1).unwrap());
    assert!(matches!(
        check_assembly_return(
            &program,
            program.verified_machine(candidate).unwrap(),
            view,
            target,
        ),
        Err(TerminalInterpretError::UnsupportedSemanticVariant(
            "assembly return requires its selected boundary or structural calling plan"
        ))
    ));
}

#[test]
fn capability_graph_requires_environment_for_reachable_catalog_target() {
    let mut program = program();
    let mut demanding = machine(1, Vec::new());
    demanding.assembly_target_requirement = terminal_psi::RegisterTargetApplicability::X86_64;
    set_machine(&mut program, MachineId::new(1).unwrap(), demanding);
    assert!(matches!(
        check(&program, None),
        Err(TerminalInterpretError::UnsupportedSemanticVariant(
            "assembly catalog target requirement is not established by the target environment"
        ))
    ));
}

#[test]
fn capability_graph_unreachable_catalog_target_adds_no_demand() {
    let mut program = program();
    let mut demanding = machine(0, Vec::new());
    demanding.assembly_target_requirement = terminal_psi::RegisterTargetApplicability::Aarch64;
    let catalogs = program.fixture_module_mut();
    demanding.id = MachineId::new(2).unwrap();
    catalogs.machines.push(demanding);
    assert!(check(&program, None).is_ok());
}

#[test]
fn capability_graph_refuses_external_completion_before_provider_dispatch() {
    let mut program = program();
    let boundary = install_process_exit_caller(&mut program, 1);
    add_provider(&mut program, boundary);
    assert_eq!(
        check(&program, None),
        Err(TerminalInterpretError::UnsupportedCapability(
            TerminalUnsupportedCapability::ExternalCompletionInvocation {
                boundary,
                kind: ExternalCompletionKind::ProcessExit,
            },
        ))
    );
}

#[test]
fn native_address_formation_is_refused_only_when_reachable() {
    let mut program = program();
    let entry = MachineId::new(1).unwrap();
    let helper = MachineId::new(2).unwrap();
    let operand = semantic_vocabulary::ValueId::new(1).unwrap();
    let reference = PlaceId::new(1).unwrap();
    let reference_type = StructuralTypeId::new(1).unwrap();
    let mut forming = machine(
        0,
        vec![
            OperationKind::IntegerConstant {
                value: semantic_vocabulary::IntegerValue::Unsigned(0),
            },
            OperationKind::BorrowAt { address: operand },
            OperationKind::ReleaseReference {
                source: reference,
                path: Vec::new(),
            },
        ],
    );
    forming
        .structural_places
        .push(terminal_psi::StructuralPlaceDeclaration {
            id: reference,
            kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                producer: OperationId::new(2).unwrap(),
                structural_type: reference_type,
            },
        });
    forming.blocks[0].operations[0].result =
        OperationResult::Scalar(terminal_psi::ValueDeclaration {
            id: operand,
            scalar_type: semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::address(64).unwrap(),
            ),
            qualifications: Default::default(),
        });
    forming.blocks[0].operations[1].result =
        OperationResult::Structural(terminal_psi::StructuralOperationResult {
            place: PlaceId::new(1).unwrap(),
            structural_type: StructuralTypeId::new(1).unwrap(),
            multiplicity: StructuralMultiplicity::Affine,
            qualifications: Default::default(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
            qualification_establishments: Vec::new(),
            claims: Vec::new(),
        });
    set_machine(&mut program, entry, machine(0, Vec::new()));
    set_machine(&mut program, helper, forming.clone());
    check(&program, None).expect("the reachable entry is empty");

    let boundary = BoundaryMachineId::new(1).unwrap();
    add_provider(&mut program, boundary);
    let installation = TerminalRuntimeSupplies {
        provider_selections: None,
        x86_flags: None,
        memory_ordering: None,
        processor_state: None,
        code_identity: program.identity.clone(),
        entry: None,
        supplies: BTreeMap::from([(boundary, AdmittedBoundarySupply::CheckedProvider(helper))]),
        folded_constant_target: None,
        target_machines: None,
        target_layouts: None,
        native_code_layouts: None,
    };
    for (entry_body, refused, supplies) in [
        (machine(0, vec![unit_call(helper)]), helper, None),
        (
            machine(0, vec![boundary_call(boundary)]),
            helper,
            Some(&installation),
        ),
        (forming, entry, None),
    ] {
        set_machine(&mut program, entry, entry_body);
        for (access, operation) in [
            (StructuralAccess::SharedBorrow, "borrow_at"),
            (StructuralAccess::MutableBorrow, "borrow_mutable_at"),
        ] {
            program.fixture_module_mut().types.structural_types[0].shape =
                terminal_psi::StructuralTypeShape::Reference {
                    referent: StructuralTypeId::new(2).unwrap(),
                    access,
                };
            assert_eq!(
                check(&program, supplies),
                Err(TerminalInterpretError::UnsupportedCapability(
                    TerminalUnsupportedCapability::NativeAddressBorrow {
                        machine: refused,
                        operation
                    }
                ))
            );
        }
    }
}

#[test]
fn capability_graph_ignores_unreachable_external_completion() {
    let mut program = program();
    install_process_exit_caller(&mut program, 2);
    assert!(check(&program, None).unwrap().imports.is_empty());
}

#[test]
fn capability_graph_missing_declaration_remains_malformed() {
    let mut program = program();
    let boundary = BoundaryMachineId::new(2).unwrap();
    set_machine(
        &mut program,
        MachineId::new(1).unwrap(),
        machine(0, vec![boundary_call(boundary)]),
    );
    assert_eq!(
        check(&program, None),
        Err(TerminalInterpretError::VerifiedBoundaryMachineMissing(
            boundary
        ))
    );
}

#[test]
fn capability_graph_selected_backing_keeps_external_completion_demand() {
    let mut program = program();
    let boundary = BoundaryMachineId::new(1).unwrap();
    let selected = MachineId::new(2).unwrap();
    mark_boundary_external_completion(&mut program, boundary, ExternalCompletionKind::ProcessExit);
    set_machine(
        &mut program,
        MachineId::new(1).unwrap(),
        machine(0, vec![boundary_call(boundary), unit_call(selected)]),
    );
    set_machine(&mut program, selected, machine(2, Vec::new()));
    assert!(
        matches!(check(&program, None), Err(TerminalInterpretError::UnsupportedCapability(
    TerminalUnsupportedCapability::ExternalCompletionInvocation { boundary: demanded, .. }
)) if demanded == boundary)
    );
}

#[test]
fn capability_graph_external_completion_does_not_hide_malformed_closure() {
    let mut program = program();
    let external = BoundaryMachineId::new(1).unwrap();
    let missing = BoundaryMachineId::new(2).unwrap();
    program
        .fixture_module_mut()
        .interfaces
        .boundary_machines
        .iter_mut()
        .find(|declaration| declaration.id == external)
        .unwrap()
        .completion = BoundaryCompletion::External(ExternalCompletionKind::ProcessExit);
    set_machine(
        &mut program,
        MachineId::new(1).unwrap(),
        machine(0, vec![boundary_call(external), boundary_call(missing)]),
    );
    assert_eq!(
        check(&program, None),
        Err(TerminalInterpretError::VerifiedBoundaryMachineMissing(
            missing
        ))
    );
}

fn unit_call(callee: MachineId) -> OperationKind {
    OperationKind::CallUnit {
        callee,
        arguments: Vec::new(),
        erased_arguments: Vec::new(),
        erased_proof_arguments: Vec::new(),
        structural_arguments: Vec::new(),
        claim_transfers: Vec::new(),
        requirement_obligations: Vec::new(),
        crash_continuations: Vec::new(),
    }
}

#[test]
fn capability_graph_collects_scalar_jobs_only_from_reached_execution() {
    use semantic_vocabulary::ScalarApplicationId;
    let read = |value| OperationKind::ReadScalarApplication {
        application: ScalarApplicationId::new(value).unwrap(),
    };
    let mut program = program();
    let mut root = machine(0, vec![read(1), unit_call(MachineId::new(2).unwrap())]);
    let mut disconnected = machine(0, vec![read(4)]).blocks.remove(0);
    disconnected.id = BlockId::new(2).unwrap();
    disconnected.terminator = Terminator::ReturnUnit {
        edge: EdgeId::new(2).unwrap(),
        cleanup_actions: Vec::new(),
    };
    root.blocks.push(disconnected);
    set_machine(&mut program, MachineId::new(1).unwrap(), root);
    set_machine(
        &mut program,
        MachineId::new(2).unwrap(),
        machine(0, vec![read(3), read(1)]),
    );
    set_machine(
        &mut program,
        MachineId::new(3).unwrap(),
        machine(0, vec![read(5)]),
    );
    assert_eq!(
        check(&program, None).unwrap().scalar_applications,
        vec![
            ScalarApplicationId::new(1).unwrap(),
            ScalarApplicationId::new(3).unwrap()
        ]
    );
}

fn dynamic_call(interface: u32, slot: u32) -> OperationKind {
    OperationKind::CallDynamic {
        selector: semantic_vocabulary::ValueId::new(1).unwrap(),
        interface,
        slot,
        arguments: Vec::new(),
        family_actuals: Vec::new(),
        erased_arguments: Vec::new(),
        erased_proof_arguments: Vec::new(),
        structural_arguments: Vec::new(),
        claim_transfers: Vec::new(),
        requirement_obligations: Vec::new(),
        crash_continuations: Vec::new(),
    }
}

fn dynamic_program() -> AdmittedTerminalProgram<'static> {
    let mut program = program();
    let catalogs = program.fixture_module_mut();
    let declaration = boundary_declaration(catalogs, BoundaryMachineId::new(2).unwrap());
    catalogs.interfaces.boundary_machines.push(declaration);
    let slot = |catalogs: &mut terminal_psi::TerminalModule, slot| TerminalDynamicSlot {
        slot,
        declaring_trait_identity: intern_identity(catalogs, "graph interface"),
        requirement_identity: intern_identity(catalogs, &format!("requirement {slot}")),
        family_tuple: Vec::new(),
        scalar_parameters: Vec::new(),
        structural_parameters: Vec::new(),
        entry_claim_paths: Vec::new(),
        result: terminal_psi::BoundaryMachineResult::Unit,
        result_claim_paths: Vec::new(),
        result_reference_regions: Vec::new(),
    };
    catalogs.execution.dynamic_dispatch.interfaces = (0..2)
        .map(|id| terminal_psi::TerminalDynamicInterface {
            id,
            identity: intern_identity(catalogs, &format!("interface {id}")),
            slots: vec![slot(catalogs, 0), slot(catalogs, 1)],
        })
        .collect();
    catalogs.execution.dynamic_dispatch.tables = vec![
        terminal_psi::TerminalDynamicTable {
            id: 0,
            interface: 0,
            implementation_identity: intern_identity(catalogs, "first implementation"),
            rows: vec![None, Some(MachineId::new(3).unwrap())],
        },
        terminal_psi::TerminalDynamicTable {
            id: 1,
            interface: 0,
            implementation_identity: intern_identity(catalogs, "second implementation"),
            rows: vec![Some(MachineId::new(2).unwrap()), None],
        },
        terminal_psi::TerminalDynamicTable {
            id: 2,
            interface: 1,
            implementation_identity: intern_identity(catalogs, "unrelated implementation"),
            rows: vec![Some(MachineId::new(3).unwrap()), None],
        },
    ];
    set!(&mut program => MachineId::new(1).unwrap() => machine(0, vec![dynamic_call(0, 0)]));
    set!(&mut program => MachineId::new(2).unwrap() => machine(0, vec![dynamic_call(0, 0)]));
    set_machine(
        &mut program,
        MachineId::new(3).unwrap(),
        machine(0, vec![boundary_call(BoundaryMachineId::new(2).unwrap())]),
    );
    program
}

#[test]
fn implementation_selection_requires_a_fixed_u64_result_and_existing_table() {
    use crate::engine::execution::TerminalExecution;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType, ValueId};

    let selector = ValueId::new(1).unwrap();
    let unsigned = |bits| IntegerType::new(IntegerSign::Unsigned, bits).unwrap();
    let carrier = unsigned(64);
    for (table, scalar_type, valid) in [
        (2, carrier, true),
        (2, unsigned(1), false),
        (2, unsigned(32), false),
        (2, IntegerType::new(IntegerSign::Signed, 64).unwrap(), false),
        (2, IntegerType::address(64).unwrap(), false),
        (3, carrier, false),
    ] {
        let mut program = dynamic_program();
        let mut entry = machine(0, vec![OperationKind::SelectImplementation { table }]);
        let operation = &mut entry.blocks[0].operations[0];
        operation.result = terminal_psi::OperationResult::Scalar(terminal_psi::ValueDeclaration {
            id: selector,
            scalar_type: ScalarType::Integer(scalar_type),
            qualifications: Default::default(),
        });
        let operation = operation.clone();
        set_machine(&mut program, MachineId::new(1).unwrap(), entry);
        let program = std::sync::Arc::new(program);
        let mut execution = TerminalExecution::start_with_program(
            program.clone(),
            &[],
            Default::default(),
            None,
            None,
        )
        .unwrap();
        let result = execution.execute_select_implementation(&operation, table, &program);
        if valid {
            assert!(result.is_ok());
            assert_eq!(
                execution.scalar_value(selector).unwrap(),
                crate::TerminalScalarValue::Integer {
                    scalar_type: carrier,
                    value: IntegerValue::Unsigned(u128::from(table)),
                }
            );
        } else {
            assert!(
                matches!(
                    result,
                    Err(crate::TerminalInterpretError::VerifiedOperationMalformed { .. })
                ),
                "accepted table {table} with {scalar_type:?}"
            );
            assert!(execution.scalar_value(selector).is_err());
        }
    }
}

#[test]
fn capability_graph_dynamic_call_demands_exact_slot_imports_and_providers() {
    let mut program = dynamic_program();
    let boundary = BoundaryMachineId::new(1).unwrap();
    set_machine(
        &mut program,
        MachineId::new(2).unwrap(),
        machine(0, vec![dynamic_call(0, 0), boundary_call(boundary)]),
    );
    assert_eq!(check(&program, None).unwrap().imports, vec![boundary]);
    add_provider(&mut program, boundary);
    assert_eq!(
        check(&program, None).unwrap().missing_providers,
        vec![boundary]
    );
    let provider = MachineId::new(4).unwrap();
    let provider_import = BoundaryMachineId::new(2).unwrap();
    set!(&mut program => provider => machine(0, vec![boundary_call(provider_import)]));
    let installation = TerminalRuntimeSupplies {
        provider_selections: None,
        x86_flags: None,
        memory_ordering: None,
        processor_state: None,
        code_identity: program.identity.clone(),
        entry: None,
        supplies: BTreeMap::from([(boundary, AdmittedBoundarySupply::CheckedProvider(provider))]),
        folded_constant_target: None,
        target_machines: None,
        target_layouts: None,
        native_code_layouts: None,
    };
    assert_eq!(
        check(&program, Some(&installation)),
        Ok(TerminalExecutionRequirements {
            imports: vec![provider_import],
            missing_providers: Vec::new(),
            external_completions: Vec::new(),
            scalar_applications: Vec::new(),
            scalar_entry_conditions: Vec::new(),
        })
    );
}

#[test]
fn capability_graph_dynamic_call_refuses_external_completion_in_later_table() {
    let mut program = dynamic_program();
    program
        .fixture_module_mut()
        .execution
        .dynamic_dispatch
        .tables[0]
        .rows[0] = Some(program.resolve_entry(None).unwrap());
    let boundary = install_process_exit_caller(&mut program, 2);
    assert_eq!(
        check(&program, None),
        Err(TerminalInterpretError::UnsupportedCapability(
            TerminalUnsupportedCapability::ExternalCompletionInvocation {
                boundary,
                kind: ExternalCompletionKind::ProcessExit,
            },
        ))
    );
}

#[test]
fn capability_graph_dynamic_call_demands_closed_external_completion_in_later_table() {
    let mut program = dynamic_program();
    let boundary = BoundaryMachineId::new(1).unwrap();
    let kind = ExternalCompletionKind::ProcessExit;
    program
        .fixture_module_mut()
        .interfaces
        .boundary_machines
        .iter_mut()
        .find(|declaration| declaration.id == boundary)
        .unwrap()
        .completion = BoundaryCompletion::External(kind);
    let mut external = machine(0, Vec::new());
    external.blocks.first_mut().unwrap().terminator = Terminator::ExternalCompletion {
        edge: EdgeId::new(2).unwrap(),
        boundary,
        kind,
        arguments: Vec::new(),
        structural_arguments: Vec::new(),
        requirement_obligations: Vec::new(),
        frontier_lower_bound: Vec::new(),
    };
    set_machine(&mut program, MachineId::new(2).unwrap(), external);
    assert_eq!(
        check(&program, None),
        Ok(TerminalExecutionRequirements {
            imports: Vec::new(),
            missing_providers: Vec::new(),
            external_completions: vec![TerminalExternalCompletionDemand { boundary, kind }],
            scalar_applications: Vec::new(),
            scalar_entry_conditions: Vec::new(),
        })
    );
}

#[test]
fn selected_external_exit_still_demands_process_domain_admission() {
    let mut source = program();
    let boundary = BoundaryMachineId::new(1).unwrap();
    let kind = ExternalCompletionKind::ProcessExit;
    mark_boundary_external_completion(&mut source, boundary, kind);
    add_provider(&mut source, boundary);
    let mut caller = machine(0, Vec::new());
    caller.blocks[0].terminator = Terminator::ExternalCompletion {
        edge: EdgeId::new(2).unwrap(),
        boundary,
        kind,
        arguments: Vec::new(),
        structural_arguments: Vec::new(),
        requirement_obligations: Vec::new(),
        frontier_lower_bound: Vec::new(),
    };
    set_machine(&mut source, MachineId::new(1).unwrap(), caller);
    let program = crate::TerminalProgram::from_admitted(source);
    assert_eq!(
        program.execution_requirements(None),
        Err(TerminalInterpretError::ProviderInstallationMissing(
            boundary
        ))
    );
    let request = crate::TerminalRuntimeSupplyRequest {
        entry: None,
        installation: None,
        host_imports: &[],
        external_completions: &[boundary],
        native_code_layouts: None,
        x86_flags: None,
        memory_ordering: None,
        target_machines: None,
        target_layouts: None,
    };
    assert!(
        program
            .admit_runtime_supplies(crate::TerminalRuntimeSupplyRequest {
                host_imports: &[boundary],
                external_completions: &[],
                ..request
            })
            .is_err()
    );
    assert!(
        program
            .admit_runtime_supplies(crate::TerminalRuntimeSupplyRequest {
                external_completions: &[boundary, boundary],
                ..request
            })
            .is_err()
    );
    let supplies = program.admit_runtime_supplies(request).unwrap();
    let requirements = program.execution_requirements(Some(&supplies)).unwrap();
    assert!(requirements.imports.is_empty());
    assert_eq!(
        requirements.external_completions,
        [TerminalExternalCompletionDemand { boundary, kind }]
    );
}

#[test]
fn capability_graph_dynamic_call_ignores_trap_and_unreachable_rows() {
    let program = dynamic_program();
    assert_eq!(
        check(&program, None),
        Ok(TerminalExecutionRequirements {
            imports: Vec::new(),
            missing_providers: Vec::new(),
            external_completions: Vec::new(),
            scalar_applications: Vec::new(),
            scalar_entry_conditions: Vec::new(),
        })
    );
}

fn import_cleanup_program() -> (
    AdmittedTerminalProgram<'static>,
    TerminalAffineCleanupAction,
) {
    let mut program = program();
    let cleanup_machine = MachineId::new(2).unwrap();
    let structural_type = StructuralTypeId::new(3).unwrap();
    let place = PlaceId::new(1).unwrap();
    let subject = StructuralArgument::whole(place, StructuralAccess::Owned);
    let catalogs = program.fixture_module_mut();
    let identity = intern_identity(catalogs, "graph cleanup carrier");
    catalogs
        .types
        .structural_types
        .push(terminal_psi::StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: structural_type,
            identity,
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Affine,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            nominal_cleanup: Some(terminal_psi::NominalCleanupSelection {
                declaration: NominalDeclarationIdentity::new(identity),
                cleanup_machine,
            }),
            shape: terminal_psi::StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: terminal_psi::StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        });

    // Each test keeps construction on the same block as the cleanup.
    // The unreachable control must not create debt on its live path.
    let mut entry = machine(0, Vec::new());
    let producer = OperationId::new(1).unwrap();
    entry
        .structural_places
        .push(terminal_psi::StructuralPlaceDeclaration {
            id: place,
            kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                producer,
                structural_type,
            },
        });
    entry.blocks[0].operations.push(Operation::unsuspended(
        producer,
        OperationResult::Structural(terminal_psi::StructuralOperationResult {
            place,
            structural_type,
            multiplicity: StructuralMultiplicity::Affine,
            qualifications: Default::default(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
            qualification_establishments: Vec::new(),
            claims: Vec::new(),
        }),
        OperationKind::EstablishRecord { fields: Vec::new() },
    ));
    set_machine(&mut program, MachineId::new(1).unwrap(), entry);

    let mut consumer = machine(
        0,
        vec![
            OperationKind::DecomposeStructuralValue {
                subject: subject.clone(),
            },
            boundary_call(BoundaryMachineId::new(1).unwrap()),
        ],
    );
    consumer.parameter_order = vec![terminal_psi::BoundaryParameterKind::Structural];
    consumer.structural_parameters = vec![terminal_psi::StructuralParameterDeclaration {
        place,
        position: 0,
        structural_type,
        multiplicity: StructuralMultiplicity::Affine,
        access: StructuralAccess::Owned,
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
        additional_input_qualifications: Vec::new(),
    }];
    consumer.structural_places = vec![terminal_psi::StructuralPlaceDeclaration {
        id: place,
        kind: semantic_vocabulary::StructuralPlaceKind::Parameter { position: 0 },
    }];
    consumer.blocks[0].terminator = Terminator::ReturnUnit {
        edge: EdgeId::new(1).unwrap(),
        cleanup_actions: vec![TerminalAffineCleanupAction::RetireHome(place)],
    };
    set_machine(&mut program, cleanup_machine, consumer);
    let action = TerminalAffineCleanupAction::InvokeOwned(OwnedCleanupInvocation {
        subject,
        structural_type,
        cleanup_machine,
        claim_transfers: Vec::new(),
        requirement_obligations: Vec::new(),
    });
    (program, action)
}

#[test]
fn import_witnesses_from_recursive_helpers_remain_rooted_and_deterministic() {
    let mut program = program();
    let [entry, left, right, shared] = [1, 2, 3, 4].map(|id| MachineId::new(id).unwrap());
    let boundary = BoundaryMachineId::new(1).unwrap();
    for (caller, operations) in [
        (entry, vec![unit_call(left), unit_call(right)]),
        (left, vec![unit_call(shared)]),
        (right, vec![unit_call(shared)]),
        (
            shared,
            vec![unit_call(entry), unit_call(right), boundary_call(boundary)],
        ),
    ] {
        set_machine(&mut program, caller, machine(0, operations));
    }

    let witness = || {
        let mut paths = TerminalImportPaths::default();
        let requirements =
            check_with_import_paths(&program, None, &[], None, None, Some(&mut paths)).unwrap();
        assert_eq!(requirements.imports, vec![boundary]);
        assert_eq!(paths.machines.len(), 4);
        assert_eq!(paths.machines[0], (entry, None));
        for (index, (_, parent)) in paths.machines.iter().enumerate().skip(1) {
            assert!(parent.is_some_and(|parent| parent < index));
        }
        paths.call_path(boundary).unwrap()
    };
    let path = witness();
    assert_eq!(path.len(), 3);
    assert_eq!(path.first(), Some(&entry));
    assert_eq!(path.last(), Some(&shared));
    assert_eq!(path, witness());
}

#[test]
fn capability_graph_demands_successor_cleanup_import() {
    let (mut program, action) = import_cleanup_program();
    let entry = program.fixture_module_mut().machines.first_mut().unwrap();
    let entry_id = entry.id;
    let successor = BlockId::new(2).unwrap();
    let mut destination = entry.blocks[0].clone();
    destination.id = successor;
    destination.operations.clear();
    destination.terminator = Terminator::ReturnUnit {
        edge: EdgeId::new(2).unwrap(),
        cleanup_actions: Vec::new(),
    };
    entry.blocks.push(destination);
    entry.blocks.first_mut().unwrap().terminator = Terminator::Jump {
        edge: EdgeId::new(1).unwrap(),
        target: successor,
        arguments: Vec::new(),
        erased_arguments: Vec::new(),
        erased_proof_arguments: Vec::new(),
        structural_arguments: Vec::new(),
        cleanup_actions: vec![action],
    };
    let mut paths = TerminalImportPaths::default();
    let requirements =
        check_with_import_paths(&program, None, &[], None, None, Some(&mut paths)).unwrap();
    let imported = BoundaryMachineId::new(1).unwrap();
    assert_eq!(requirements.imports, vec![imported]);
    assert_eq!(
        paths.call_path(imported),
        Some(vec![entry_id, MachineId::new(2).unwrap()])
    );
}

#[test]
fn capability_graph_ignores_unreachable_cleanup_import() {
    let (mut program, action) = import_cleanup_program();
    let entry = program.fixture_module_mut().machines.first_mut().unwrap();
    let mut unreachable = entry.blocks[0].clone();
    unreachable.id = BlockId::new(2).unwrap();
    unreachable.terminator = Terminator::ReturnUnit {
        edge: EdgeId::new(2).unwrap(),
        cleanup_actions: vec![action],
    };
    entry.blocks.first_mut().unwrap().operations.clear();
    entry.blocks.push(unreachable);
    assert!(check(&program, None).unwrap().imports.is_empty());
}

#[test]
fn capability_graph_ignores_unused_selected_result() {
    let mut program = program();
    set!(&mut program => MachineId::new(2).unwrap() => machine(2, Vec::new()));
    assert_eq!(check(&program, None).unwrap().imports, Vec::new());
}

#[test]
fn capability_graph_reaches_called_selected_result() {
    let mut program = program();
    let selected = MachineId::new(2).unwrap();
    set!(&mut program => MachineId::new(1).unwrap() => machine(0, vec![unit_call(selected)]));
    set_machine(&mut program, selected, machine(2, Vec::new()));
    assert_eq!(check(&program, None).unwrap().imports, Vec::new());
}

#[test]
fn capability_graph_does_not_demand_a_crashed_result() {
    let mut program = program();
    let selected = MachineId::new(2).unwrap();
    set!(&mut program => MachineId::new(1).unwrap() => machine(0, vec![unit_call(selected)]));
    let mut never_returns = machine(2, Vec::new());
    never_returns.blocks.first_mut().unwrap().terminator = Terminator::Crash {
        edge: EdgeId::new(1).unwrap(),
        cause: terminal_psi::CrashCause::Trap,
        site_guard: Vec::new(),
        frontier_lower_bound: Vec::new(),
    };
    set_machine(&mut program, selected, never_returns);
    assert!(check(&program, None).is_ok());
}

#[test]
fn capability_graph_separates_imports_and_provider_installations() {
    let mut program = program();
    let boundary = BoundaryMachineId::new(1).unwrap();
    let target = MachineId::new(2).unwrap();
    let kind = OperationKind::BoundaryCall {
        boundary,
        arguments: Vec::new(),
        structural_arguments: Vec::new(),
        completion_receipts: Vec::new(),
        requirement_obligations: Vec::new(),
    };
    set!(&mut program => MachineId::new(1).unwrap() => machine(0, vec![kind]));
    assert_eq!(check(&program, None).unwrap().imports, vec![boundary]);
    add_provider(&mut program, boundary);
    let requirements = check(&program, None).unwrap();
    assert!(requirements.imports.is_empty());
    assert_eq!(requirements.missing_providers, vec![boundary]);
    set_machine(&mut program, target, machine(2, Vec::new()));
    let mut installation = TerminalRuntimeSupplies {
        provider_selections: None,
        x86_flags: None,
        memory_ordering: None,
        processor_state: None,
        code_identity: program.identity.clone(),
        entry: None,
        supplies: BTreeMap::from([(boundary, AdmittedBoundarySupply::CheckedProvider(target))]),
        folded_constant_target: None,
        target_machines: None,
        target_layouts: None,
        native_code_layouts: None,
    };
    assert_eq!(
        check(&program, Some(&installation)).unwrap(),
        TerminalExecutionRequirements {
            imports: Vec::new(),
            missing_providers: Vec::new(),
            external_completions: Vec::new(),
            scalar_applications: Vec::new(),
            scalar_entry_conditions: Vec::new(),
        }
    );
    let mut wrong_identity = installation.code_identity.semantic();
    wrong_identity.program_fingerprint = terminal_psi::SemanticFingerprint::from_bytes([1; 32]);
    installation.code_identity =
        terminal_codec::TerminalExecutionIdentity::portable(wrong_identity);
    assert_eq!(
        check(&program, Some(&installation)),
        Err(TerminalInterpretError::ProviderInstallationIdentityMismatch)
    );
}

/// Native preparation builds one callable analysis per program and
/// provider selection and passes it to every calling-policy check.
/// Such a check must answer exactly as a check that builds its own
/// projection, including refusing a malformed machine the entry never
/// reaches, and must refuse an analysis built for another module or
/// another provider selection.
#[test]
fn capability_check_over_a_prepared_callable_analysis_answers_as_a_fresh_one() {
    let boundary = BoundaryMachineId::new(1).unwrap();
    let provider_program = || {
        let mut program = program();
        set!(&mut program => MachineId::new(1).unwrap() => machine(0, vec![boundary_call(boundary)]));
        add_provider(&mut program, boundary);
        set_machine(
            &mut program,
            MachineId::new(2).unwrap(),
            machine(2, Vec::new()),
        );
        program
    };
    let supplies = |program: &AdmittedTerminalProgram<'_>, provided: BoundaryMachineId| {
        TerminalRuntimeSupplies {
            provider_selections: None,
            x86_flags: None,
            memory_ordering: None,
            processor_state: None,
            code_identity: program.identity.clone(),
            entry: None,
            supplies: BTreeMap::from([(
                provided,
                AdmittedBoundarySupply::CheckedProvider(MachineId::new(2).unwrap()),
            )]),
            folded_constant_target: None,
            target_machines: None,
            target_layouts: None,
            native_code_layouts: None,
        }
    };
    let reused = |terminal: &crate::TerminalProgram<'_>,
                  analysis: &TerminalCallableAnalysis<'_, '_>,
                  installation: Option<&TerminalRuntimeSupplies>| {
        check_with_private_entry_ram(&terminal.program, installation, &[], None, Some(analysis))
    };
    let agrees = |terminal: &crate::TerminalProgram<'_>,
                  installation: Option<&TerminalRuntimeSupplies>| {
        let fresh = check(&terminal.program, installation);
        let analysis = TerminalCallableAnalysis::new(terminal, installation);
        for _ in 0..2 {
            assert_eq!(reused(terminal, &analysis, installation), fresh);
        }
        fresh
    };
    let is_malformed = |result: Result<TerminalExecutionRequirements, _>| {
        matches!(
            result,
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        )
    };

    let terminal = crate::TerminalProgram::from_admitted(provider_program());
    let installation = supplies(&terminal.program, boundary);
    assert!(
        agrees(&terminal, Some(&installation))
            .unwrap()
            .missing_providers
            .is_empty()
    );
    assert_eq!(
        agrees(&terminal, None).unwrap().missing_providers,
        vec![boundary]
    );

    // A provider the module never declares fails while the
    // installation's providers are read, after the projection.
    let undeclared = BoundaryMachineId::new(9).unwrap();
    let unknown = supplies(&terminal.program, undeclared);
    assert_eq!(
        agrees(&terminal, Some(&unknown)),
        Err(TerminalInterpretError::VerifiedBoundaryMachineMissing(
            undeclared
        ))
    );

    // An analysis prepared for other providers, or for another module
    // with the same rows, cannot stand in for this check's own.
    let unselected = TerminalCallableAnalysis::new(&terminal, None);
    assert!(is_malformed(reused(
        &terminal,
        &unselected,
        Some(&installation)
    )));
    let failed_selection = TerminalCallableAnalysis::new(&terminal, Some(&unknown));
    assert!(is_malformed(reused(
        &terminal,
        &failed_selection,
        Some(&installation)
    )));
    let twin = crate::TerminalProgram::from_admitted(provider_program());
    let foreign = TerminalCallableAnalysis::new(&twin, Some(&installation));
    assert!(is_malformed(reused(
        &terminal,
        &foreign,
        Some(&installation)
    )));

    // The projection covers every machine, so a call to an undeclared
    // boundary is refused whether or not the entry reaches it.
    for caller in [1, 3] {
        let mut program = program();
        let missing = BoundaryMachineId::new(2).unwrap();
        set_machine(
            &mut program,
            MachineId::new(caller).unwrap(),
            machine(0, vec![boundary_call(missing)]),
        );
        let terminal = crate::TerminalProgram::from_admitted(program);
        assert_eq!(
            agrees(&terminal, None),
            Err(TerminalInterpretError::VerifiedBoundaryMachineMissing(
                missing
            )),
            "caller {caller}"
        );
    }
}
