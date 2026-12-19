// Unit tests for `load_forwarding::index`: verifies that constant byte-sequence
// subscripts require a unique, un-redefined literal carrier.
use super::*;
use crate::selected_rewrites::call_inlining::tests::caller_and_callee;
use optimization_core::{AcceptedObligationFactIdentity, OptimizationWorkBudget};
use register_environment::baseline_target_register_environment;
use selected_instruction_analyses::rewriting::instruction;
use selected_instructions::{
    SelectedInstructionKind, SelectedMemoryAccess, SelectedMemoryAccessOrigin, SelectedTerminator,
    SelectedValueBinding, VirtualRegisterId,
};
use semantic_vocabulary::{IntegerValue, ObligationId, OperationId, PlaceId};

#[test]
fn indexed_subscript_requires_one_unchanged_literal_carrier() {
    let environment =
        baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys();
    let mut function = caller_and_callee(&environment).caller;
    let value = ValueId::new(9).unwrap();
    let carrier = VirtualRegisterId(1);
    let literal_id = SelectedInstructionId(0);
    let literal = instruction(
        literal_id,
        SelectedInstructionKind::MaterializeI64 {
            value: IntegerValue::Unsigned(7),
        },
        environment.constraint(keys.materialize_i64).unwrap(),
        &[carrier],
    );
    let saved_entry_fixed_view = function.virtual_registers[1].entry_fixed_view;
    function.virtual_registers[1].origin = VirtualRegisterOrigin::InstructionResult {
        instruction: literal_id,
        source_value: value,
    };
    function.virtual_registers[1].entry_fixed_view = None;
    let load_id = SelectedInstructionId(10);
    let output = VirtualRegisterId(function.virtual_registers.len() as u32);
    let mut register = function.virtual_registers[1].clone();
    register.id = output;
    register.origin = VirtualRegisterOrigin::InstructionResult {
        instruction: load_id,
        source_value: ValueId::new(10).unwrap(),
    };
    function.virtual_registers.push(register);
    let load = instruction(
        load_id,
        SelectedInstructionKind::Load8Indexed,
        environment.constraint(keys.load8_indexed.unwrap()).unwrap(),
        &[VirtualRegisterId(0), carrier, output],
    );
    function.blocks[0].instructions = vec![literal.clone(), load];
    function.memory_accesses.push(SelectedMemoryAccess {
        instruction: load_id,
        origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(10).unwrap()),
        place: PlaceId::new(1).unwrap(),
        byte_offset: 0,
        byte_count: 1,
        role: SelectedMemoryAccessRole::ReadByteSequence {
            index: value,
            length: ValueId::new(4).unwrap(),
            obligation: ObligationId::new(1).unwrap(),
            accepted_fact: AcceptedObligationFactIdentity::from_bytes([3; 32]),
        },
    });
    let resolve = |function: &SelectedFunction| {
        let mut work =
            ForwardingWork::new(OptimizationWorkBudget::new(1, 1, 10_000, 1, 1).unwrap());
        ForwardingIndex::build(function, &mut work)
            .unwrap()
            .constant(value)
    };
    assert_eq!(resolve(&function), Some(7));

    if saved_entry_fixed_view.is_some() {
        function.virtual_registers[1].entry_fixed_view = saved_entry_fixed_view;
        assert_eq!(resolve(&function), None);
        function.virtual_registers[1].entry_fixed_view = None;
    }

    let mut duplicate = literal;
    duplicate.id = SelectedInstructionId(12);
    function.blocks[0].instructions.push(duplicate);
    assert_eq!(resolve(&function), None);
    function.blocks[0].instructions.pop();

    let origin = function.virtual_registers[0].origin;
    function.virtual_registers[0].origin = function.virtual_registers[1].origin;
    assert_eq!(resolve(&function), None);
    function.virtual_registers[0].origin = VirtualRegisterOrigin::EntryParameter {
        source_value: value,
        parameter_index: 0,
    };
    assert_eq!(resolve(&function), None);
    function.virtual_registers[0].origin = origin;

    let scalar_type = function.virtual_registers[1].scalar_type;
    let SelectedTerminator::Jump { successor, .. } = &mut function.blocks[0].terminator else {
        unreachable!()
    };
    successor.bindings.push(SelectedValueBinding {
        semantic: operation_operands::values::ValueBinding {
            parameter: value,
            argument: ValueId::new(1).unwrap(),
            scalar_type,
        },
        transport: SelectedValueTransport::Registers {
            parameter: carrier,
            argument: VirtualRegisterId(0),
        },
    });
    assert_eq!(resolve(&function), None);
}
