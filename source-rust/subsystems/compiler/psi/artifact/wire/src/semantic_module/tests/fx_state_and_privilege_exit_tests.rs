// Tests wire round-trips and receiving-side validation for `FxState`, `PrivilegeExit`, sealed MSR writes, and hardware entry/exit constraints.

use super::entry_tests::{identity_table, unit_machine};
use crate::{decode_module, encode_module};
use semantic_vocabulary::{
    EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId, OperationId, PlaceId, ScalarType,
    ServiceId, StructuralPlaceKind, StructuralTypeId, ValueId,
};
use terminal_psi::*;

fn fx_state_module(operation: FxStateOperation) -> TerminalModule {
    let machine_id = MachineId::new(1).unwrap();
    let mut module = TerminalModule::for_entry(machine_id);
    module.identities = identity_table(3);
    let carrier = StructuralTypeId::new(1).unwrap();
    module
        .types
        .structural_types
        .push(StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            id: carrier,
            identity: TerminalIdentityIndex(3),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Affine,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView {
                capacity: 512,
                access: Some(StructuralAccess::MutableBorrow),
            }),
        });
    let place = PlaceId::new(1).unwrap();
    let mut machine = unit_machine(machine_id);
    machine.declaration.as_mut().unwrap().parameter_types = vec![TerminalIdentityIndex(3)];
    machine
        .parameter_order
        .push(BoundaryParameterKind::Structural);
    machine
        .structural_parameters
        .push(StructuralParameterDeclaration {
            place,
            position: 0,
            structural_type: carrier,
            multiplicity: StructuralMultiplicity::Affine,
            access: StructuralAccess::MutableBorrow,
            qualifications: vec![],
            projected_qualifications: vec![],
            additional_input_qualifications: Vec::new(),
        });
    machine.structural_places.push(StructuralPlaceDeclaration {
        id: place,
        kind: StructuralPlaceKind::Parameter { position: 0 },
    });
    machine.blocks[0].operations.push(Operation::unsuspended(
        OperationId::new(1).unwrap(),
        OperationResult::Unit,
        OperationKind::FxState {
            operation,
            source: StructuralArgument::whole(place, StructuralAccess::MutableBorrow),
        },
    ));
    module.machines.push(machine);
    module
}

fn privilege_exit_module(kind: PrivilegeExitKind) -> TerminalModule {
    let machine_id = MachineId::new(1).unwrap();
    let mut module = TerminalModule::for_entry(machine_id);
    module.identities = identity_table(5);
    let machine_control = ServiceId::new(1).unwrap();
    let interrupt_control = ServiceId::new(2).unwrap();
    module.interfaces.services.push(ServiceDeclaration {
        id: machine_control,
        identity: TerminalIdentityIndex(4),
        parents: vec![],
    });
    module.interfaces.services.push(ServiceDeclaration {
        id: interrupt_control,
        identity: TerminalIdentityIndex(5),
        parents: vec![],
    });
    let mut machine = unit_machine(machine_id);
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let restored_registers = if kind.restores_register_block() {
        let elem = StructuralTypeId::new(1).unwrap();
        let carrier = StructuralTypeId::new(2).unwrap();
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                id: elem,
                identity: TerminalIdentityIndex(2),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                shape: StructuralTypeShape::PrimitiveScalar(u64_ty),
            });
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                id: carrier,
                identity: TerminalIdentityIndex(3),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                shape: StructuralTypeShape::FixedArray {
                    element: elem,
                    length: ArrayExtent::Literal(15),
                },
            });
        let place = PlaceId::new(1).unwrap();
        machine.declaration.as_mut().unwrap().parameter_types = vec![TerminalIdentityIndex(3)];
        machine
            .parameter_order
            .push(BoundaryParameterKind::Structural);
        machine
            .structural_parameters
            .push(StructuralParameterDeclaration {
                place,
                position: 0,
                structural_type: carrier,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::SharedBorrow,
                qualifications: vec![],
                projected_qualifications: vec![],
                additional_input_qualifications: Vec::new(),
            });
        machine.structural_places.push(StructuralPlaceDeclaration {
            id: place,
            kind: StructuralPlaceKind::Parameter { position: 0 },
        });
        Some(StructuralArgument::whole(
            place,
            StructuralAccess::SharedBorrow,
        ))
    } else {
        None
    };
    let mut operands = Vec::new();
    for idx in 1..=kind.input_count() as u64 {
        let value = ValueId::new(idx).unwrap();
        machine.blocks[0].operations.push(Operation::unsuspended(
            OperationId::new(idx).unwrap(),
            OperationResult::Scalar(ValueDeclaration {
                id: value,
                scalar_type: u64_ty,
                qualifications: Default::default(),
            }),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(idx as u128),
            },
        ));
        operands.push(value);
    }
    machine.blocks[0].terminator = Terminator::PrivilegeExit {
        edge: EdgeId::new(1).unwrap(),
        machine_control,
        interrupt_control,
        kind,
        operands,
        restored_registers,
    };
    machine.declared_service_reach = Some(vec![machine_control, interrupt_control]);
    machine.published_service_ceiling = vec![machine_control, interrupt_control];
    module.machines.push(machine);
    module
}

fn refusal(module: &TerminalModule) -> String {
    let encoded = encode_module(module).expect("encode forged retained input");
    format!(
        "{:?}",
        decode_module(&encoded).expect_err("receiving validation must refuse")
    )
}

#[test]
fn fx_state_directions_round_trip_with_exact_512_byte_buffer() {
    for operation in [FxStateOperation::Save, FxStateOperation::Restore] {
        let module = fx_state_module(operation);
        let bytes = encode_module(&module).unwrap();
        assert_eq!(decode_module(&bytes).unwrap(), module);
    }
}

#[test]
fn fx_state_receiving_rejects_wrong_extent_and_wrong_access() {
    let mut short = fx_state_module(FxStateOperation::Save);
    short.types.structural_types[0].shape =
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView {
            capacity: 511,
            access: Some(StructuralAccess::MutableBorrow),
        });
    assert!(refusal(&short).contains("exact unqualified"));

    let mut shared = fx_state_module(FxStateOperation::Save);
    shared.types.structural_types[0].shape =
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView {
            capacity: 512,
            access: Some(StructuralAccess::SharedBorrow),
        });
    assert!(refusal(&shared).contains("byte borrow exceeds its source access"));

    let mut write_only_restore = fx_state_module(FxStateOperation::Restore);
    if let OperationKind::FxState { source, .. } =
        &mut write_only_restore.machines[0].blocks[0].operations[0].kind
    {
        source.access = StructuralAccess::WriteOnlyBorrow;
    }
    assert!(refusal(&write_only_restore).contains("512-byte buffer borrow"));
}

#[test]
fn privilege_exit_terminators_round_trip_with_exact_u64_operands() {
    for kind in [
        PrivilegeExitKind::InterruptReturn,
        PrivilegeExitKind::SystemReturn,
        PrivilegeExitKind::InterruptReturnFullContext,
        PrivilegeExitKind::SystemReturnFullContext,
    ] {
        let module = privilege_exit_module(kind);
        let bytes = encode_module(&module).unwrap();
        assert_eq!(decode_module(&bytes).unwrap(), module);
    }
}

#[test]
fn privilege_exit_full_context_receiving_rejects_missing_or_wrong_register_block() {
    let mut missing_regs = privilege_exit_module(PrivilegeExitKind::InterruptReturnFullContext);
    if let Terminator::PrivilegeExit {
        restored_registers, ..
    } = &mut missing_regs.machines[0].blocks[0].terminator
    {
        *restored_registers = None;
    }
    assert!(refusal(&missing_regs).contains("requires a borrowed [u64; 15] register block"));

    let mut unexpected_regs = privilege_exit_module(PrivilegeExitKind::SystemReturn);
    let full = privilege_exit_module(PrivilegeExitKind::SystemReturnFullContext);
    unexpected_regs.types = full.types.clone();
    unexpected_regs.machines[0].declaration = full.machines[0].declaration.clone();
    unexpected_regs.machines[0].parameter_order = full.machines[0].parameter_order.clone();
    unexpected_regs.machines[0].structural_parameters =
        full.machines[0].structural_parameters.clone();
    unexpected_regs.machines[0].structural_places = full.machines[0].structural_places.clone();
    if let Terminator::PrivilegeExit {
        restored_registers, ..
    } = &mut unexpected_regs.machines[0].blocks[0].terminator
    {
        *restored_registers = Some(StructuralArgument::whole(
            PlaceId::new(1).unwrap(),
            StructuralAccess::SharedBorrow,
        ));
    }
    assert!(refusal(&unexpected_regs).contains("must not carry a register-block borrow"));

    let mut short_regs = privilege_exit_module(PrivilegeExitKind::SystemReturnFullContext);
    if let StructuralTypeShape::FixedArray { length, .. } =
        &mut short_regs.types.structural_types[1].shape
    {
        *length = ArrayExtent::Literal(14);
    }
    assert!(refusal(&short_regs).contains("exact unqualified"));

    let mut write_only = privilege_exit_module(PrivilegeExitKind::InterruptReturnFullContext);
    if let Terminator::PrivilegeExit {
        restored_registers: Some(arg),
        ..
    } = &mut write_only.machines[0].blocks[0].terminator
    {
        arg.access = StructuralAccess::WriteOnlyBorrow;
    }
    assert!(refusal(&write_only).contains("requires a readable borrow"));
}

#[test]
fn privilege_exit_receiving_rejects_wrong_arity_type_or_missing_service() {
    let mut wrong_arity = privilege_exit_module(PrivilegeExitKind::InterruptReturn);
    if let Terminator::PrivilegeExit { operands, .. } =
        &mut wrong_arity.machines[0].blocks[0].terminator
    {
        operands.pop();
    }
    assert!(refusal(&wrong_arity).contains("operand count disagrees"));

    let mut wrong_type = privilege_exit_module(PrivilegeExitKind::SystemReturn);
    let u32_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    if let OperationResult::Scalar(decl) =
        &mut wrong_type.machines[0].blocks[0].operations[0].result
    {
        decl.scalar_type = u32_ty;
    }
    assert!(refusal(&wrong_type).contains("u64 scalars"));

    let mut unknown_service = privilege_exit_module(PrivilegeExitKind::SystemReturn);
    if let Terminator::PrivilegeExit {
        interrupt_control, ..
    } = &mut unknown_service.machines[0].blocks[0].terminator
    {
        *interrupt_control = ServiceId::new(99).unwrap();
    }
    assert!(refusal(&unknown_service).contains("MachineControl and InterruptControl"));
}

#[test]
fn sealed_msr_entry_write_round_trips_and_rejects_unknown_target_machine() {
    let mut module = privilege_exit_module(PrivilegeExitKind::SystemReturn);
    let u32_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    let index_val = ValueId::new(10).unwrap();
    module.machines[0].blocks[0].operations = vec![
        Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Scalar(ValueDeclaration {
                id: index_val,
                scalar_type: u32_ty,
                qualifications: Default::default(),
            }),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(3221225602),
            },
        ),
        Operation::unsuspended(
            OperationId::new(2).unwrap(),
            OperationResult::Unit,
            OperationKind::RegisterAccess {
                service: Some(ServiceId::new(1).unwrap()),
                event: RegisterAccessEvent::ModelSpecificEntryWrite {
                    index: index_val,
                    target: MachineId::new(1).unwrap(),
                },
            },
        ),
    ]
    .into();
    module.machines[0].blocks[0].terminator = unit_machine(MachineId::new(1).unwrap()).blocks[0]
        .terminator
        .clone();
    let bytes = encode_module(&module).unwrap();
    assert_eq!(decode_module(&bytes).unwrap(), module);

    let mut missing_target = module;
    if let OperationKind::RegisterAccess {
        event: RegisterAccessEvent::ModelSpecificEntryWrite { target, .. },
        ..
    } = &mut missing_target.machines[0].blocks[0].operations[1].kind
    {
        *target = MachineId::new(99).unwrap();
    }
    assert!(refusal(&missing_target).contains("sealed MSR entry write names no machine"));
}

#[test]
fn hardware_entry_exit_round_trips_and_rejects_mismatched_target_terminator_or_frame() {
    use terminal_psi::{
        AssemblyExitConstraint, AssemblyHardwareEntry, RegisterTargetApplicability,
    };

    let mut idt_module = privilege_exit_module(PrivilegeExitKind::InterruptReturn);
    idt_module.machines[0].assembly_target_requirement = RegisterTargetApplicability::X86_64;
    idt_module.machines[0].blocks[0].assembly_exit = Some(
        AssemblyExitConstraint::HardwareEntryExit(AssemblyHardwareEntry::IdtNoErrorCode),
    );
    let bytes = encode_module(&idt_module).unwrap();
    assert_eq!(decode_module(&bytes).unwrap(), idt_module);

    // Negative twin 1: non-x86_64 target requirement must reject.
    let mut wrong_target = idt_module.clone();
    wrong_target.machines[0].assembly_target_requirement = RegisterTargetApplicability::Aarch64;
    assert!(refusal(&wrong_target).contains("x86-64 target"));

    // Negative twin 2: IdtErrorCode without a borrowed `[u64; 6]` arrival frame must reject.
    let mut missing_error_frame = idt_module.clone();
    missing_error_frame.machines[0].blocks[0].assembly_exit = Some(
        AssemblyExitConstraint::HardwareEntryExit(AssemblyHardwareEntry::IdtErrorCode),
    );
    assert!(refusal(&missing_error_frame).contains("[u64; 6]"));

    // Negative twin 3: ordinary return terminator with HardwareEntryExit must reject.
    let mut non_priv_exit = idt_module;
    non_priv_exit.machines[0].blocks[0].terminator = unit_machine(MachineId::new(1).unwrap())
        .blocks[0]
        .terminator
        .clone();
    assert!(refusal(&non_priv_exit).contains("privilege-exit terminator"));

    // Positive twin: Syscall hardware entry with `(user_rip, user_rflags, user_rsp)` u64 params.
    let mut syscall_module = privilege_exit_module(PrivilegeExitKind::SystemReturn);
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    syscall_module.machines[0].assembly_target_requirement = RegisterTargetApplicability::X86_64;
    syscall_module.machines[0].contract.parameters = [101u64, 102, 103]
        .into_iter()
        .map(|raw| ValueDeclaration {
            id: ValueId::new(raw).unwrap(),
            scalar_type: u64_ty,
            qualifications: Default::default(),
        })
        .collect();
    syscall_module.machines[0].contract.parameter_order =
        vec![terminal_psi::BoundaryParameterKind::Scalar; 3];
    syscall_module.machines[0].blocks[0].assembly_exit = Some(
        AssemblyExitConstraint::HardwareEntryExit(AssemblyHardwareEntry::Syscall),
    );
    let bytes = encode_module(&syscall_module).unwrap();
    assert_eq!(decode_module(&bytes).unwrap(), syscall_module);

    // Negative twin 4: Syscall with 2 scalar parameters (wrong arrival count) must reject.
    let mut bad_syscall = syscall_module;
    bad_syscall.machines[0].contract.parameters.pop();
    bad_syscall.machines[0].contract.parameter_order.pop();
    assert!(refusal(&bad_syscall).contains("SYSCALL exact-control hardware-entry"));
}
