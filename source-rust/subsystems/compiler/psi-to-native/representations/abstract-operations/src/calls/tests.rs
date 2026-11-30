use super::AbstractCallTarget;
use semantic_vocabulary::{CallableContractId, MachineId, ValueId};

#[test]
fn callable_target_identity_keeps_code_and_contract() {
    let callee = ValueId::new(1).unwrap();
    let contract = CallableContractId::new(1).unwrap();
    let callable = AbstractCallTarget::Callable { callee, contract };
    // These coordinates can have the same payload bytes across target kinds.
    // Reusing an identity must never change a code value into a table slot.
    let dynamic = AbstractCallTarget::Dynamic {
        selector: callee,
        interface: 1,
        slot: 0,
    };
    let direct = AbstractCallTarget::Machine(MachineId::new(1).unwrap());
    assert_ne!(callable.canonical_bytes(), dynamic.canonical_bytes());
    assert_ne!(callable.canonical_bytes(), direct.canonical_bytes());
    assert_ne!(
        callable.canonical_bytes(),
        AbstractCallTarget::Callable {
            callee: ValueId::new(2).unwrap(),
            contract,
        }
        .canonical_bytes()
    );
    assert_ne!(
        callable.canonical_bytes(),
        AbstractCallTarget::Callable {
            callee,
            contract: CallableContractId::new(2).unwrap(),
        }
        .canonical_bytes()
    );
}
