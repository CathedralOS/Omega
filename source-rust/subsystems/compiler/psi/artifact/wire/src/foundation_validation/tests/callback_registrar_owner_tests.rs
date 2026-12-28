// Unit tests verifying that callback registrars stay scoped to their owning machine when
// local operation IDs repeat across machines.

use super::super::*;
use semantic_vocabulary::{MachineId, OperationId};
use terminal_psi::{Operation, OperationKind, OperationResult, TerminalCallbackApplication};

#[test]
fn callback_registrar_is_scoped_to_its_machine_even_when_operation_ids_repeat() {
    let owner = MachineId::new(1).unwrap();
    let other = MachineId::new(2).unwrap();
    let operation = OperationId::new(1).unwrap();
    let mut module = TerminalModule::declarations();
    let mut registrar = crate::semantic_module::entry_tests::unit_machine(owner);
    registrar.blocks[0].operations.push(Operation::unsuspended(
        operation,
        OperationResult::Unit,
        OperationKind::BoundaryCall {
            boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
            arguments: Vec::new().into(),
            structural_arguments: Vec::new().into(),
            completion_receipts: Vec::new().into(),
            requirement_obligations: Vec::new().into(),
        },
    ));
    let mut unrelated = crate::semantic_module::entry_tests::unit_machine(other);
    unrelated.blocks[0].operations.push(Operation::unsuspended(
        operation,
        OperationResult::Unit,
        OperationKind::BooleanConstant { value: true },
    ));
    module
        .interfaces
        .callback_applications
        .push(TerminalCallbackApplication {
            application_index: 0,
            registrar_machine: owner,
            registrar: operation,
            static_machine_ordinal: 0,
            requirement: "Callback::call".into(),
            calling_owner_application: "Callback".into(),
            boundary: None,
            published_contract: [1; 32],
            entry_admitted: false,
            body: registrar.contract.declaration.clone().unwrap(),
        });
    module.machines.extend([registrar, unrelated]);
    assert!(validate_callback_registrars(&module).is_ok());
    module.interfaces.callback_applications[0].registrar_machine = other;
    assert!(
        validate_callback_registrars(&module).is_err(),
        "another machine's boundary call cannot supply the registrar"
    );
    module.machines[1].blocks[0].operations[0].kind =
        module.machines[0].blocks[0].operations[0].kind.clone();
    let mut first = module.interfaces.callback_applications[0].clone();
    first.application_index = 1;
    first.registrar_machine = owner;
    module.interfaces.callback_applications.push(first);
    assert!(
        validate_callback_registrars(&module).is_ok(),
        "equal local operation ids in different machines are distinct registrar sites"
    );
}
