// Unit tests for `pressure_order::feedback`: verifies three-block loop XOR
// feedback swaps and rejects shared partials, clobbered inputs, or shallow callees.
use super::*;
use crate::pressure_order::tests::example;
use crate::selected_rewrites::caller_and_callee;
use operation_operands::values::ValueBinding;
use register_environment::baseline_target_register_environment;
use selected_instructions::{SelectedBlockId, SelectedInstructionId, SelectedValueBinding};
use semantic_vocabulary::ValueId;
use target::NativeTarget;

// Model the three-block loop around a scalar call. The transfer sends
// its return back to register 3. Register 7 is the independent loop input.
fn loop_and_leaf(target: NativeTarget) -> [SelectedFunction; 2] {
    let environment = baseline_target_register_environment(target).unwrap();
    let template = caller_and_callee(&environment);
    let mut caller = example(target, [0, 1, 2, 3]);
    let mut leaf = caller.clone();
    let mut header = template.caller.blocks[0].clone();
    let mut call = header.instructions.remove(0);
    let mut body = header.clone();
    let mut edge = header.clone();
    body.id = SelectedBlockId(1);
    edge.id = SelectedBlockId(2);
    let SelectedTerminator::Jump { successor, .. } = &mut body.terminator else {
        unreachable!()
    };
    successor.block = edge.id;
    let SelectedTerminator::Jump { successor, .. } = &mut edge.terminator else {
        unreachable!()
    };
    successor.block = header.id;
    successor.bindings.push(SelectedValueBinding {
        semantic: ValueBinding {
            argument: ValueId::new(2).unwrap(),
            parameter: ValueId::new(3).unwrap(),
            scalar_type: caller.virtual_registers[3].scalar_type,
        },
        transport: SelectedValueTransport::Registers {
            argument: VirtualRegisterId(0),
            parameter: VirtualRegisterId(3),
        },
    });
    for (parameter_index, index) in [3, 7].into_iter().enumerate() {
        caller.virtual_registers[index].origin = VirtualRegisterOrigin::BlockParameter {
            source_value: ValueId::new(index as u64).unwrap(),
            block: header.id,
            parameter_index,
        };
    }
    call.id = SelectedInstructionId(11);
    call.operands[0].virtual_register = VirtualRegisterId(10);
    call.operands[1].virtual_register = VirtualRegisterId(0);
    body.instructions = caller.blocks[0].instructions[8..].to_vec();
    body.instructions.push(call);
    caller.blocks = vec![header, body, edge].into();
    caller.calls = template.caller.calls.clone();
    caller.calls[0].instruction = SelectedInstructionId(11);
    leaf.machine = template.callee.machine;
    leaf.calls.clear();
    leaf.virtual_registers[1].origin = template.caller.virtual_registers[0].origin;
    leaf.virtual_registers[1].entry_fixed_view =
        template.caller.virtual_registers[0].entry_fixed_view;
    leaf.blocks[0].instructions.drain(..8);
    for row in &mut leaf.blocks[0].instructions {
        row.kind = Kind::BitwiseOrI64;
    }
    [caller, leaf]
}

#[test]
fn moves_only_feedback_and_preserves_the_xor_result() {
    for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
        let mut functions = loop_and_leaf(target);
        let mut expected = functions[0].clone();
        let rows = &mut expected.blocks[1].instructions;
        rows[0].operands[1].virtual_register = VirtualRegisterId(7);
        rows[2].operands[1].virtual_register = VirtualRegisterId(3);
        let mode = super::super::Mode::parse("algebra").unwrap();
        let budget = optimization_core::OptimizationWorkBudget::new(4096, 8, 4096, 8, 1).unwrap();
        assert_eq!(super::super::apply(&mut functions, mode, budget), 1);
        assert_eq!(functions[0], expected);
        assert_eq!(super::super::apply(&mut functions, mode, budget), 0);
    }
}

#[test]
fn keeps_shared_partials_and_unproven_feedback_unchanged() {
    let original = loop_and_leaf(NativeTarget::linux_x64());
    for mutation in 0..7 {
        let mut functions = original.clone();
        let [caller, leaf] = &mut functions;
        let rows = &mut caller.blocks[1].instructions;
        match mutation {
            0 => rows[1].kind = Kind::BitwiseOrI64,
            1 => rows[0].operands[1].tied_to = Some(2),
            2 => rows[2].operands[1].virtual_register = VirtualRegisterId(8),
            3 => rows[3].operands[1].virtual_register = VirtualRegisterId(4),
            4 => {
                let SelectedTerminator::Jump { successor, .. } = &mut caller.blocks[2].terminator
                else {
                    unreachable!()
                };
                let mut extra = successor.bindings[0].clone();
                extra.transport = SelectedValueTransport::Registers {
                    argument: VirtualRegisterId(8),
                    parameter: VirtualRegisterId(7),
                };
                successor.bindings.push(extra);
            }
            5 => {
                // Only the final OR uses this parameter.
                leaf.virtual_registers.swap(1, 7);
                leaf.virtual_registers[1].id = VirtualRegisterId(1);
                leaf.virtual_registers[7].id = VirtualRegisterId(7);
            }
            _ => rows[1].operands[2].virtual_register = VirtualRegisterId(7),
        }
        assert!(
            plan(&functions[0], &functions).is_none(),
            "mutation {mutation}"
        );
    }
}
