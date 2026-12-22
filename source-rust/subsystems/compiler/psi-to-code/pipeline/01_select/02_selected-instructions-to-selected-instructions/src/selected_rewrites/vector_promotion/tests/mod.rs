// Test harness and shared fixture builders for `vector_promotion`.
//
// Each submodule builds minimal `SelectedFunction` graphs and runs them through
// `validate_selected_program`, which executes `SelectedPackedVectorPromotion`,
// verifies structural-rewrite custody, and checks liveness and live-range
// invariants on the rewritten program.

use super::*;
use register_model::{RegisterInstructionConstraint, RegisterOperandAccess};
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedBlock, SelectedBlockId, SelectedBlockOrigin,
    SelectedFunction, SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, SelectedInstructionProvenance, SelectedLocalStorageSlot,
    SelectedOperand, SelectedTerminator, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::{
    BlockId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId, ScalarType, ValueId,
};
use std::sync::Arc;
use target::NativeTarget;
use target_vocabulary::TerminalPsiProvenance;

use crate::machine_fixture::{machine_contracts, native_contracts};

fn i64_ty() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap())
}

fn op_from(
    row: &RegisterInstructionConstraint,
    idx: usize,
    vreg: VirtualRegisterId,
) -> SelectedOperand {
    let c = &row.operands[idx];
    SelectedOperand {
        operand: c.operand,
        virtual_register: vreg,
        access: c.access,
        class: c.class,
        fixed_view: c.fixed_view,
        tied_to: c.tied_to,
        early_clobber: c.early_clobber,
    }
}

fn base_function(
    slots: Vec<SelectedLocalStorageSlot>,
    vregs: Vec<VirtualRegister>,
    insts: Vec<SelectedInstruction>,
    term_id: SelectedInstructionId,
    ret_key: register_model::RegisterConstraintKey,
) -> SelectedFunction {
    SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: vec![],
                edges: vec![],
            },
            structural: None,
            local_storage_slots: slots,
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: vec![],
            virtual_registers: vregs,
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: insts,
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: term_id,
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        }]
        .into(),
    }
}

fn make_vreg(
    id: VirtualRegisterId,
    class: register_model::RegisterClassId,
    inst_id: SelectedInstructionId,
    operand: u16,
) -> VirtualRegister {
    VirtualRegister {
        id,
        scalar_type: i64_ty(),
        class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: inst_id,
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    }
}

fn validate_selected_program(
    env: &register_environment::ValidatedTargetRegisterEnvironment,
    target: NativeTarget,
    func: SelectedFunction,
) -> SelectedFunction {
    let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
    plan.target = target;
    plan.entry = func.machine;
    plan.contracts = Arc::new(native_contracts(target, func.machine));
    plan.functions = vec![func].into();
    let program = selected_instructions::SelectedProgram {
        work_schedule: plan.work_schedule,
        plan: Arc::new(plan),
        optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([2; 32]),
    };
    let custody = selected_instructions::StagedOptimizedCustodyCore {
        psi: program.plan.psi,
        target: program.plan.target,
        entry: program.plan.entry,
        selection: optimization_core::OptimizationSelectionIdentity::from_bytes([3; 32]),
        budget_per_pass: optimization_core::OptimizationWorkBudget::new(1, 1, 1, 1, 1).unwrap(),
        optimization_unit: program.optimization_unit,
        work_schedule: program.work_schedule,
        register_environment: env.identity(),
    };
    let selected = optimization_core::OptimizationSelections::new([
        optimization_core::Optimization::SelectedPackedVectorPromotion,
    ])
    .unwrap();
    let run = crate::selected_rewrites::structural_rewrites::checks::run_structural_rewrites(
        &program, custody, env, &selected,
    )
    .unwrap()
    .unwrap();
    crate::selected_rewrites::structural_rewrites::checks::validate_structural_rewrites(&run)
        .unwrap();
    let rewritten = run.output_program(&program);
    let live = selected_instruction_analyses::liveness::analyze_liveness(&rewritten).unwrap();
    selected_instruction_analyses::live_ranges::analyze_live_ranges(&rewritten, &live).unwrap();
    rewritten.plan.functions[0].clone()
}

fn make_test_return_operands(
    ret_row: &RegisterInstructionConstraint,
    ret_vreg: VirtualRegisterId,
) -> Vec<SelectedOperand> {
    ret_row
        .operands
        .iter()
        .map(|c| SelectedOperand {
            operand: c.operand,
            virtual_register: ret_vreg,
            access: c.access,
            class: c.class,
            fixed_view: c.fixed_view,
            tied_to: c.tied_to,
            early_clobber: c.early_clobber,
        })
        .collect()
}

mod aarch64_and_if_convert;
mod aarch64_bitops_pack;
mod byte_store_fusion;
mod dce_and_gpr_pairs;
mod interleave_and_shuffle;
mod licm_tests;
mod origin_preservation;
mod packed_promotion;
mod slp_tests;
mod vec256_and_scalar_float;
mod x86_forms;
mod zmm;

#[test]
fn encoded_scalar_and_late_vzeroupper_are_deterministic_across_worker_counts() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = environment.selected_keys();
    let row = environment.constraint(keys.materialize_i64).unwrap();
    let class = row.operands[0].class;
    let mut functions = Vec::new();
    for index in 1..=32 {
        let mut registers = Vec::new();
        let mut rows = Vec::new();
        for position in 0..64 {
            let id = SelectedInstructionId(position);
            let register = VirtualRegisterId(position);
            registers.push(make_vreg(register, class, id, 0));
            rows.push(SelectedInstruction {
                id,
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(u128::from(position)),
                },
                constraint: row.key,
                operands: vec![op_from(row, 0, register)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            });
        }
        let mut function = base_function(
            Vec::new(),
            registers,
            rows,
            SelectedInstructionId(64),
            keys.return_unit,
        );
        function.machine = MachineId::new(index).unwrap();
        functions.push(function);
    }
    functions[0].blocks[0].instructions[0].kind = SelectedInstructionKind::StoreEncodedScalar;
    functions[1].blocks[0].instructions[0].kind = SelectedInstructionKind::VectorZeroBytes;
    let contracts = native_contracts(environment.target(), functions[0].machine);
    let run_with_workers = |workers| {
        let mut copy = functions.clone();
        worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(|| {
                encoded_scalar_specialization::specialize_encoded_scalar_codecs(
                    &mut copy,
                    Some(&contracts),
                    &environment,
                    &keys,
                    class,
                );
                let facts: Vec<PromotionFacts> =
                    (0..copy.len()).map(|_| PromotionFacts::default()).collect();
                insert_module_late_vzeroupper(
                    &mut copy,
                    &facts,
                    Some(&contracts),
                    &environment,
                    &keys,
                );
            });
        copy
    };
    let serial = run_with_workers(1);
    let parallel = run_with_workers(16);
    assert!(
        serial[1].blocks[0]
            .instructions
            .iter()
            .any(|inst| inst.kind == SelectedInstructionKind::VZeroUpper)
    );
    assert_eq!(serial, parallel);
}
