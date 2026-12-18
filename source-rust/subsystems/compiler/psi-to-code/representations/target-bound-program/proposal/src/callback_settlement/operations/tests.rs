// Role: verifies that `CallbackTerminalOperations` keys lookups by `(MachineId, OperationId)` and rejects missing or duplicate registrar sites.

use super::*;
use terminal_psi::{OperationKind, OperationResult};

#[test]
fn registrar_lookup_distinguishes_equal_local_operation_ids() {
    let owner = MachineId::new(1).unwrap();
    let other = MachineId::new(2).unwrap();
    let id = OperationId::new(1).unwrap();
    let first = Operation::unsuspended(
        id,
        OperationResult::Unit,
        OperationKind::BooleanConstant { value: true },
    );
    let second = Operation::unsuspended(
        id,
        OperationResult::Unit,
        OperationKind::BooleanConstant { value: false },
    );
    let operations = CallbackTerminalOperations::new(
        [(owner, id), (other, id)].into_iter(),
        [(owner, &first), (other, &second)].into_iter(),
    );
    assert_eq!(operations.find((owner, id)), Ok(&first));
    assert_eq!(operations.find((other, id)), Ok(&second));
    assert_eq!(operations.find((MachineId::new(3).unwrap(), id)), Err(0));
    let duplicate = CallbackTerminalOperations::new(
        [(owner, id)].into_iter(),
        [(owner, &first), (owner, &second)].into_iter(),
    );
    assert_eq!(duplicate.find((owner, id)), Err(2));
}
