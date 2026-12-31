// Wire decoding tests verifying that scalar leaf operations resolve operand declarations and check their declared result types even when unused.

use super::entry_tests::unit_machine;
use super::module_wire::encode_raw;
use crate::{decode_module, encode_module};
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, MachineId, OperationId, ScalarQualificationSetId,
    ScalarType, ValueId,
};
use terminal_psi::{Operation, OperationKind, OperationResult, TerminalModule, ValueDeclaration};

fn result(identity: u64, scalar_type: ScalarType) -> OperationResult {
    OperationResult::Scalar(ValueDeclaration {
        id: ValueId::new(identity).unwrap(),
        scalar_type,
        qualifications: ScalarQualificationSetId::ZERO,
        secrecy: Default::default(),
    })
}

#[test]
fn scalar_leaf_rows_resolve_operands_and_check_the_declared_result() {
    let machine_id = MachineId::new(1).unwrap();
    let mut module = TerminalModule::for_entry(machine_id);
    let mut machine = unit_machine(machine_id);
    let operations = &mut machine.blocks[0].operations;
    let signed = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());
    let one_bit = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 1).unwrap());
    let left = ValueId::new(1).unwrap();
    let right = ValueId::new(2).unwrap();
    *operations = vec![
        Operation::unsuspended(
            OperationId::new(1).unwrap(),
            result(1, signed),
            OperationKind::IntegerConstant {
                value: IntegerValue::Signed(-1),
            },
        ),
        Operation::unsuspended(
            OperationId::new(2).unwrap(),
            result(2, one_bit),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(1),
            },
        ),
        Operation::unsuspended(
            OperationId::new(3).unwrap(),
            result(
                3,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
            OperationKind::IntegerEqual { left, right },
        ),
        Operation::unsuspended(
            OperationId::new(4).unwrap(),
            result(4, one_bit),
            OperationKind::WrappingIntegerAdd { left: right, right },
        ),
    ]
    .into();
    module.machines.push(machine);
    assert_eq!(
        decode_module(&encode_module(&module).unwrap()).unwrap(),
        module
    );

    // Leave the result unused: a return-type check cannot catch these changes.
    for (kind, declared_result, reason) in [
        (
            OperationKind::IntegerEqual {
                left,
                right: ValueId::new(99).unwrap(),
            },
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            "no unique declared value",
        ),
        (
            OperationKind::IntegerEqual { left, right },
            one_bit,
            "result type",
        ),
        (
            OperationKind::WrappingIntegerAdd { left, right },
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            "result type",
        ),
        (
            OperationKind::WrappingIntegerAdd { left, right },
            one_bit,
            "operand types",
        ),
        (
            OperationKind::BooleanEqual { left, right },
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            "operand types",
        ),
    ] {
        let mut changed = module.clone();
        let operation = &mut changed.machines[0].blocks[0].operations[2];
        operation.kind = kind;
        operation.result = result(3, declared_result);
        let error = decode_module(&encode_raw(&changed).unwrap())
            .unwrap_err()
            .to_string();
        assert!(error.contains(reason), "{error}");
    }
}
