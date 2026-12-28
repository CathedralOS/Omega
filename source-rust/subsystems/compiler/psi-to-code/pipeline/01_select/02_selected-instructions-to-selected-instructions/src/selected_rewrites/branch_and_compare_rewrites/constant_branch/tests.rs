use super::*;
use crate::selected_rewrites::SelectedProgramRef;
use crate::selected_rewrites::analyses::prepared_machine_effect_catalog;
use crate::selected_rewrites::rewrites::dead_compare::{DeadCompareError, remove_dead_compare};
use crate::selected_rewrites::test_support::caller_and_callee;
use register_environment::baseline_target_register_environment;
use selected_instruction_analyses::rewriting::instruction;
use selected_instructions::value_ranges::ValueOrder;
use selected_instructions::{
    SelectI64Condition, SelectedBlockId, SelectedInstructionKind as Kind, SelectedProgram,
    SelectedTerminator, SelectedValueOrder, SelectedValueRanges, VirtualRegisterId,
    VirtualRegisterOrigin, verify_selected_function_invariants,
};
use semantic_vocabulary::{EdgeId, IntegerSign, IntegerType, ScalarType, ValueId};

#[test]
fn block_order_decides_branch_and_select_without_losing_register_facts() {
    for target in [
        target::NativeTarget::linux_x64(),
        target::NativeTarget::linux_arm64(),
    ] {
        let environment = baseline_target_register_environment(target).unwrap();
        let catalog = prepared_machine_effect_catalog(target, environment.constraints()).unwrap();
        let keys = environment.selected_keys();
        let budget = OptimizationWorkBudget::new(1, 1, 10_000, 1, 1).unwrap();
        let [left, right, destination] = [0, 1, 2].map(VirtualRegisterId);
        let [compare, select, branch] = [3, 4, 5].map(SelectedInstructionId);
        let mut function = caller_and_callee(&environment).caller;
        function.calls.clear();
        function.virtual_registers[1].origin = VirtualRegisterOrigin::EntryParameter {
            source_value: ValueId::new(2).unwrap(),
            parameter_index: 1,
        };
        let mut result = function.virtual_registers[1].clone();
        result.id = destination;
        result.origin = VirtualRegisterOrigin::InstructionScratch {
            instruction: select,
            operand: 2,
        };
        function.virtual_registers.push(result);
        function.blocks[0].instructions = vec![
            instruction(
                compare,
                Kind::CompareI64,
                environment.constraint(keys.compare_i64).unwrap(),
                &[left, right],
            ),
            instruction(
                select,
                Kind::SelectI64 {
                    condition: SelectI64Condition::I64LessThan,
                },
                environment.constraint(keys.select_i64.unwrap()).unwrap(),
                &[left, right, destination],
            ),
        ];
        let SelectedTerminator::Jump { successor, .. } = &function.blocks[0].terminator else {
            unreachable!()
        };
        let mut when_less = successor.clone();
        when_less.psi_edge = EdgeId::new(102);
        function.blocks[0].terminator = SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
            instruction: instruction(
                branch,
                Kind::ConditionalBranchI64GreaterOrEqual,
                environment.constraint(keys.conditional_branch).unwrap(),
                &[],
            ),
            when_not_less: successor.clone(),
            when_less,
        };
        let SelectedTerminator::Return {
            instruction: returned,
            ..
        } = &mut function.blocks[1].terminator
        else {
            unreachable!()
        };
        returned.operands[0].virtual_register = destination;
        for (scope, order, sign, expected) in [
            (0, ValueOrder::LESS, IntegerSign::Signed, Some((102, left))),
            (
                0,
                ValueOrder::LESS_OR_EQUAL.reversed(),
                IntegerSign::Signed,
                Some((101, right)),
            ),
            (
                0,
                ValueOrder::EQUAL,
                IntegerSign::Signed,
                Some((101, right)),
            ),
            (1, ValueOrder::LESS, IntegerSign::Signed, None),
            (0, ValueOrder::LESS_OR_EQUAL, IntegerSign::Signed, None),
            (0, ValueOrder::LESS, IntegerSign::Unsigned, None),
        ] {
            let mut ranges = SelectedValueRanges {
                register_ranges: Arc::default(),
                block_offsets: [0, 0, 0].into(),
                block_entries: Arc::default(),
            };
            ranges.set_order(SelectedValueOrder::from_entries([(
                SelectedBlockId(scope),
                right,
                left,
                order.reversed(),
            )]));
            let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
            plan.target = target;
            for register in &mut function.virtual_registers {
                register.scalar_type = ScalarType::Integer(IntegerType::new(sign, 64).unwrap());
            }
            plan.contracts = Arc::new(
                (*plan.contracts)
                    .clone()
                    .with_selected_value_ranges(vec![(function.machine, Arc::new(ranges))]),
            );
            plan.functions = vec![function.clone()].into();
            let program = SelectedProgram {
                work_schedule: plan.work_schedule,
                plan: Arc::new(plan),
                optimization_unit: OptimizationUnitIdentity::from_bytes([1; 32]),
            };
            let source = SelectedProgramRef::new(&program);
            // The branch still needs the flags, even if the select is decidable.
            assert_eq!(
                remove_dead_compare(&source, 0, compare, &environment, budget),
                Err(DeadCompareError::UnsupportedUse)
            );
            let (fold, _) =
                fold_selected_constant_branch(&source, 0, branch, &environment, &catalog, budget);
            let Some((edge, chosen)) = expected else {
                assert!(fold.is_err());
                continue;
            };
            let folded = fold.unwrap();
            let removal = remove_dead_compare(&folded, 0, compare, &environment, budget).unwrap();
            let transformed = removal.transformed();
            let changed = &transformed.functions[0];
            verify_selected_function_invariants(changed).unwrap();
            assert!(Arc::ptr_eq(&program.plan.contracts, &transformed.contracts));
            let SelectedTerminator::Jump { successor, .. } = &changed.blocks[0].terminator else {
                panic!("proved order must fold the branch")
            };
            assert_eq!(successor.psi_edge, EdgeId::new(edge));
            let [copy] = changed.blocks[0].instructions.as_slice() else {
                panic!("expected only the selected copy")
            };
            assert_eq!(copy.kind, Kind::CopyI64);
            assert_eq!(copy.operands[0].virtual_register, chosen);
            assert_eq!(
                changed.virtual_registers[2].origin,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: select,
                    operand: 1
                }
            );
        }
    }
}
