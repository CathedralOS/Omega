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
    module.identities = identity_table(7);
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
    let scalar_count = match kind {
        PrivilegeExitKind::InterruptReturn => 5,
        PrivilegeExitKind::SystemReturn => 2,
        PrivilegeExitKind::InterruptReturnWithRegisters => 5,
    };
    let mut operands = Vec::new();
    for idx in 1..=scalar_count as u64 {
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
    if kind == PrivilegeExitKind::InterruptReturnWithRegisters {
        let element = StructuralTypeId::new(1).unwrap();
        let regs_ty = StructuralTypeId::new(2).unwrap();
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                id: element,
                identity: TerminalIdentityIndex(6),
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
                id: regs_ty,
                identity: TerminalIdentityIndex(7),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                shape: StructuralTypeShape::FixedArray {
                    element,
                    length: ArrayExtent::Literal(15),
                },
            });
        let regs_place = PlaceId::new(1).unwrap();
        machine.declaration.as_mut().unwrap().parameter_types = vec![TerminalIdentityIndex(7)];
        machine
            .parameter_order
            .push(BoundaryParameterKind::Structural);
        machine
            .structural_parameters
            .push(StructuralParameterDeclaration {
                place: regs_place,
                position: 0,
                structural_type: regs_ty,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::SharedBorrow,
                qualifications: vec![],
                projected_qualifications: vec![],
                additional_input_qualifications: Vec::new(),
            });
        machine.structural_places.push(StructuralPlaceDeclaration {
            id: regs_place,
            kind: StructuralPlaceKind::Parameter { position: 0 },
        });
        let addr_ty = ScalarType::Integer(IntegerType::address(64).unwrap());
        let addr_value = ValueId::new(6).unwrap();
        machine.blocks[0].operations.push(Operation::unsuspended(
            OperationId::new(6).unwrap(),
            OperationResult::Scalar(ValueDeclaration {
                id: addr_value,
                scalar_type: addr_ty,
                qualifications: Default::default(),
            }),
            OperationKind::StorageAddress {
                source: StructuralArgument::whole(regs_place, StructuralAccess::SharedBorrow),
            },
        ));
        operands.push(addr_value);
    }
    machine.blocks[0].terminator = Terminator::PrivilegeExit {
        edge: EdgeId::new(1).unwrap(),
        machine_control,
        interrupt_control,
        kind,
        operands,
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
        PrivilegeExitKind::InterruptReturnWithRegisters,
    ] {
        let module = privilege_exit_module(kind);
        let bytes = encode_module(&module).unwrap();
        assert_eq!(decode_module(&bytes).unwrap(), module);
    }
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

    let mut wrong_regs_arity =
        privilege_exit_module(PrivilegeExitKind::InterruptReturnWithRegisters);
    if let Terminator::PrivilegeExit { operands, .. } =
        &mut wrong_regs_arity.machines[0].blocks[0].terminator
    {
        operands.pop();
    }
    assert!(refusal(&wrong_regs_arity).contains("operand count disagrees"));

    let mut wrong_regs_extent =
        privilege_exit_module(PrivilegeExitKind::InterruptReturnWithRegisters);
    wrong_regs_extent.types.structural_types[1].shape = StructuralTypeShape::FixedArray {
        element: StructuralTypeId::new(1).unwrap(),
        length: ArrayExtent::Literal(14),
    };
    assert!(refusal(&wrong_regs_extent).contains("exact unqualified"));

    let mut forged_regs_const =
        privilege_exit_module(PrivilegeExitKind::InterruptReturnWithRegisters);
    forged_regs_const.machines[0].blocks[0].operations[5].kind = OperationKind::IntegerConstant {
        value: IntegerValue::Unsigned(0x1000),
    };
    assert!(refusal(&forged_regs_const).contains("readable [u64; 15] storage address"));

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
