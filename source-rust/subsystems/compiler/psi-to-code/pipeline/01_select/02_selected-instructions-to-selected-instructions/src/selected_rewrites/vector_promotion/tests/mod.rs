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
    operand_index: usize,
    virtual_register: VirtualRegisterId,
) -> SelectedOperand {
    let c = &row.operands[operand_index];
    SelectedOperand {
        operand: c.operand,
        virtual_register,
        access: c.access,
        class: c.class,
        fixed_view: c.fixed_view,
        tied_to: c.tied_to,
        early_clobber: c.early_clobber,
    }
}

// Some tests supply only the operands they exercise. Keep that construction
// distinct from full rows, where make_operands also checks the arity.
fn register_instruction(
    id: u32,
    kind: SelectedInstructionKind,
    constraint: register_model::RegisterConstraintKey,
    row: &RegisterInstructionConstraint,
    registers: &[VirtualRegisterId],
) -> SelectedInstruction {
    let operands = registers
        .iter()
        .enumerate()
        .map(|(index, &register)| op_from(row, index, register))
        .collect();
    super::fixtures::instruction_from_constraint_row(
        SelectedInstructionId(id),
        kind,
        constraint,
        operands,
        row,
    )
}

fn full_row_instruction(
    id: u32,
    kind: SelectedInstructionKind,
    constraint: register_model::RegisterConstraintKey,
    row: &RegisterInstructionConstraint,
    registers: &[VirtualRegisterId],
) -> SelectedInstruction {
    let operands = make_operands(row, registers).into();
    super::fixtures::instruction_from_constraint_row(
        SelectedInstructionId(id),
        kind,
        constraint,
        operands,
        row,
    )
}

fn scalar_return(
    id: u32,
    constraint: register_model::RegisterConstraintKey,
    row: &RegisterInstructionConstraint,
    register: VirtualRegisterId,
    edge: u64,
) -> SelectedTerminator {
    let instruction = register_instruction(
        id,
        SelectedInstructionKind::ReturnScalar,
        constraint,
        row,
        &[register],
    );
    super::fixtures::return_terminator(instruction, edge)
}

fn full_row_return(
    id: u32,
    constraint: register_model::RegisterConstraintKey,
    row: &RegisterInstructionConstraint,
    register: VirtualRegisterId,
    edge: u64,
) -> SelectedTerminator {
    let instruction = full_row_instruction(
        id,
        SelectedInstructionKind::ReturnScalar,
        constraint,
        row,
        &[register],
    );
    super::fixtures::return_terminator(instruction, edge)
}

fn base_function(
    slots: Vec<SelectedLocalStorageSlot>,
    virtual_registers: Vec<VirtualRegister>,
    instructions: Vec<SelectedInstruction>,
    term_id: SelectedInstructionId,
    ret_key: register_model::RegisterConstraintKey,
) -> SelectedFunction {
    SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: std::sync::Arc::from([]),
                edges: std::sync::Arc::from([]),
            },
            structural: None,
            local_storage_slots: slots,
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: vec![],
            virtual_registers,
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions,
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: term_id,
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: Default::default(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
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
    instruction_id: SelectedInstructionId,
    operand: u16,
) -> VirtualRegister {
    VirtualRegister {
        id,
        scalar_type: i64_ty(),
        class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: instruction_id,
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    }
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
mod licm_tests;
mod origin_preservation;
mod slp_tests;
mod structure_transpose;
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
                operands: (vec![op_from(row, 0, register)]).into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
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
