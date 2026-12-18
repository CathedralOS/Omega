// Tests wire round-trips and receiving-side operand/result validation for task-register and segment-descriptor operations.

use super::entry_tests::{identity_table, unit_machine};
use crate::{decode_module, encode_module};
use semantic_vocabulary::{
    IntegerSign, IntegerType, MachineId, OperationId, PlaceId, ScalarType, ServiceId,
    StructuralPlaceKind, StructuralTypeId, ValueId,
};
use terminal_psi::*;

fn unsigned(bits: u16) -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap())
}

fn task_module() -> TerminalModule {
    let machine_id = MachineId::new(1).unwrap();
    let mut module = TerminalModule::for_entry(machine_id);
    module.identities = identity_table(8);
    let service = ServiceId::new(1).unwrap();
    module.interfaces.services.push(ServiceDeclaration {
        id: service,
        identity: TerminalIdentityIndex(8),
        parents: vec![],
    });
    let shapes = [
        StructuralTypeShape::FixedArray {
            element: StructuralTypeId::new(4).unwrap(),
            length: ArrayExtent::Literal(5),
        },
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView {
            capacity: 104,
            access: Some(StructuralAccess::SharedBorrow),
        }),
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView {
            capacity: 10,
            access: Some(StructuralAccess::MutableBorrow),
        }),
        StructuralTypeShape::PrimitiveScalar(unsigned(64)),
    ];
    for (index, shape) in shapes.into_iter().enumerate() {
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                id: StructuralTypeId::new(index as u64 + 1).unwrap(),
                identity: TerminalIdentityIndex(index as u32 + 3),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Affine,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                shape,
            });
    }
    let mut machine = unit_machine(machine_id);
    machine.declaration.as_mut().unwrap().parameter_types =
        (3..7).map(TerminalIdentityIndex).collect();
    for (position, access) in [
        StructuralAccess::MutableBorrow,
        StructuralAccess::SharedBorrow,
        StructuralAccess::MutableBorrow,
    ]
    .into_iter()
    .enumerate()
    {
        let place = PlaceId::new(position as u64 + 1).unwrap();
        machine
            .parameter_order
            .push(BoundaryParameterKind::Structural);
        machine
            .structural_parameters
            .push(StructuralParameterDeclaration {
                place,
                position: position as u32,
                structural_type: StructuralTypeId::new(position as u64 + 1).unwrap(),
                multiplicity: StructuralMultiplicity::Affine,
                access,
                qualifications: vec![],
                projected_qualifications: vec![],
                additional_input_qualifications: Vec::new(),
            });
        machine.structural_places.push(StructuralPlaceDeclaration {
            id: place,
            kind: StructuralPlaceKind::Parameter {
                position: position as u32,
            },
        });
    }
    let selector = ValueId::new(1).unwrap();
    machine.parameters.push(ValueDeclaration {
        id: selector,
        scalar_type: unsigned(16),
        qualifications: Default::default(),
    });
    machine.parameter_order.push(BoundaryParameterKind::Scalar);
    machine
        .declared_service_reach
        .get_or_insert_with(Vec::new)
        .push(service);
    machine.blocks[0].operations.push(Operation::unsuspended(
        OperationId::new(1).unwrap(),
        OperationResult::Scalar(ValueDeclaration {
            id: ValueId::new(2).unwrap(),
            scalar_type: unsigned(8),
            qualifications: Default::default(),
        }),
        OperationKind::ActivateTaskRegister {
            service,
            entries: 5,
            selector,
            gdt: StructuralArgument::whole(
                PlaceId::new(1).unwrap(),
                StructuralAccess::MutableBorrow,
            ),
            task_state: StructuralArgument::whole(
                PlaceId::new(2).unwrap(),
                StructuralAccess::SharedBorrow,
            ),
            scratch: StructuralArgument::whole(
                PlaceId::new(3).unwrap(),
                StructuralAccess::MutableBorrow,
            ),
        },
    ));
    machine.blocks[0].operations.push(Operation::unsuspended(
        OperationId::new(2).unwrap(),
        OperationResult::Scalar(ValueDeclaration {
            id: ValueId::new(3).unwrap(),
            scalar_type: unsigned(16),
            qualifications: Default::default(),
        }),
        OperationKind::ReadTaskRegister { service },
    ));
    // Task-register and segment fixtures inherit one explicit service
    // ceiling, so publication must agree with its authored contract.
    machine.published_service_ceiling.push(service);
    module.machines.push(machine);
    module
}

fn refusal(module: &TerminalModule) -> String {
    let bytes = encode_module(module).expect("encode deliberately malformed retained input");
    format!(
        "{:?}",
        decode_module(&bytes).expect_err("receiving must refuse the changed obligation")
    )
}

#[test]
fn task_register_operations_round_trip_with_exact_loans() {
    let module = task_module();
    let bytes = encode_module(&module).unwrap();
    assert_eq!(decode_module(&bytes).unwrap(), module);
}

#[test]
fn task_register_receiving_rejects_forged_operands_and_result() {
    let mut shared = task_module();
    if let OperationKind::ActivateTaskRegister { gdt, .. } =
        &mut shared.machines[0].blocks[0].operations[0].kind
    {
        gdt.access = StructuralAccess::SharedBorrow;
    }
    assert!(refusal(&shared).contains("mutable GDT"));
    let mut short = task_module();
    short.types.structural_types[1].shape =
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView {
            capacity: 103,
            access: Some(StructuralAccess::SharedBorrow),
        });
    assert!(refusal(&short).contains("exact unqualified"));
    let mut extent = task_module();
    if let OperationKind::ActivateTaskRegister { entries, .. } =
        &mut extent.machines[0].blocks[0].operations[0].kind
    {
        *entries = 6;
    }
    assert!(refusal(&extent).contains("exact unqualified"));
    let mut narrow = task_module();
    narrow.types.structural_types[3].shape = StructuralTypeShape::PrimitiveScalar(unsigned(32));
    assert!(refusal(&narrow).contains("declared element width"));
    let mut result = task_module();
    if let OperationResult::Scalar(result) = &mut result.machines[0].blocks[0].operations[1].result
    {
        result.scalar_type = unsigned(8);
    }
    assert!(refusal(&result).contains("exact unsigned result"));
    let mut selector = task_module();
    selector.machines[0].parameters[0].scalar_type = unsigned(32);
    assert!(refusal(&selector).contains("u16 selector"));
}

fn segment_module(kind: SegmentReload) -> TerminalModule {
    let mut module = task_module();
    let operations = &mut module.machines[0].blocks[0].operations;
    let OperationKind::ActivateTaskRegister {
        service,
        entries,
        gdt,
        selector,
        scratch,
        ..
    } = operations[0].kind.clone()
    else {
        unreachable!()
    };
    operations[0].kind = OperationKind::ReloadSegmentDescriptors {
        service,
        entries,
        gdt,
        selector,
        scratch,
        kind,
    };
    operations[1].kind = OperationKind::ReadSegmentSelector {
        service,
        register: SegmentRegister::Code,
    };
    module
}

#[test]
fn segment_operations_round_trip_with_exact_loans_and_selectors() {
    for kind in [SegmentReload::Code, SegmentReload::Data] {
        for register in [
            SegmentRegister::Code,
            SegmentRegister::Data,
            SegmentRegister::Extra,
            SegmentRegister::Stack,
            SegmentRegister::Fs,
            SegmentRegister::Gs,
        ] {
            let mut module = segment_module(kind);
            if let OperationKind::ReadSegmentSelector {
                register: selected, ..
            } = &mut module.machines[0].blocks[0].operations[1].kind
            {
                *selected = register;
            }
            assert_eq!(
                decode_module(&encode_module(&module).unwrap()).unwrap(),
                module
            );
        }
    }
}

#[test]
fn segment_receiving_rejects_lost_table_scratch_selector_and_result_obligations() {
    for kind in [SegmentReload::Code, SegmentReload::Data] {
        let mut shared = segment_module(kind);
        if let OperationKind::ReloadSegmentDescriptors { gdt, .. } =
            &mut shared.machines[0].blocks[0].operations[0].kind
        {
            gdt.access = StructuralAccess::SharedBorrow;
        }
        assert!(refusal(&shared).contains("mutable GDT"));
        let mut extent = segment_module(kind);
        if let OperationKind::ReloadSegmentDescriptors { entries, .. } =
            &mut extent.machines[0].blocks[0].operations[0].kind
        {
            *entries = 6;
        }
        assert!(refusal(&extent).contains("exact unqualified"));
        let mut scratch = segment_module(kind);
        scratch.types.structural_types[2].shape =
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView {
                capacity: 9,
                access: Some(StructuralAccess::MutableBorrow),
            });
        assert!(refusal(&scratch).contains("exact unqualified"));
        let mut selector = segment_module(kind);
        selector.machines[0].parameters[0].scalar_type = unsigned(32);
        assert!(refusal(&selector).contains("u16 selector"));
        let mut result = segment_module(kind);
        if let OperationResult::Scalar(result) =
            &mut result.machines[0].blocks[0].operations[1].result
        {
            result.scalar_type = unsigned(8);
        }
        assert!(refusal(&result).contains("exact unsigned result"));
    }
}
