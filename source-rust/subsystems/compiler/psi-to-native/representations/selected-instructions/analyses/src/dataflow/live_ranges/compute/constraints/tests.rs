use super::*;
use arena::{Arena, HandleSpan};
use register_model::RegisterClassId;
use selected_instructions::{
    BlockLiveness, FunctionLiveness, InstructionLiveness, LivenessPosition, OperandPosition,
    SelectedBlockId, SelectedInstructionId, VirtualRegisterId,
};
use semantic_vocabulary::{BlockId, MachineId};

fn operands(
    arena: &mut Arena<OperandPosition>,
    position: u32,
    instruction: u32,
    base: u32,
) -> HandleSpan<OperandPosition> {
    arena.insert_many((0..3).map(|ordinal| OperandPosition {
        position: LivenessPosition(position),
        instruction: SelectedInstructionId(instruction),
        operand: ordinal as u16,
        virtual_register: VirtualRegisterId(base + ordinal),
        class: RegisterClassId(0),
        access: if ordinal == 2 {
            RegisterOperandAccess::Def
        } else {
            RegisterOperandAccess::Use
        },
        tied_to: (ordinal == 2).then_some(0),
        early_clobber: ordinal == 2,
        ..OperandPosition::default()
    }))
}
fn block(
    block: u32,
    position: u32,
    instruction: u32,
    operands: HandleSpan<OperandPosition>,
) -> BlockLiveness {
    BlockLiveness {
        block: SelectedBlockId(block),
        source_block: BlockId::new(u64::from(block) + 1).unwrap(),
        virtual_live_in: vec![],
        virtual_live_out: vec![],
        unit_live_in: vec![],
        unit_live_out: vec![],
        successors: vec![],
        instructions: vec![InstructionLiveness {
            position: LivenessPosition(position),
            instruction: SelectedInstructionId(instruction),
            operands,
            virtual_uses: vec![],
            virtual_defs: vec![],
            unit_uses: vec![],
            unit_defs: vec![],
            unit_clobbers: vec![],
            unit_live_in: vec![],
            unit_live_out: vec![],
        }],
    }
}
fn function() -> FunctionLiveness {
    let mut arena = Arena::new();
    let second = operands(&mut arena, 1, 17, 20);
    let first = operands(&mut arena, 0, 900, 10);
    FunctionLiveness {
        machine: MachineId::new(1).unwrap(),
        entry_definitions: vec![],
        operand_positions: arena,
        blocks: vec![block(100, 0, 900, first), block(200, 1, 17, second)],
    }
}
#[test]
fn constraints_follow_instruction_spans_and_owning_blocks() {
    let function = function();
    let ties = derive_tied_pairs(0, &function).unwrap();
    let early = derive_early_clobbers(0, &function).unwrap();
    assert_eq!(
        ties.iter()
            .map(|tie| (
                tie.block.0,
                tie.instruction.0,
                tie.use_virtual_register.0,
                tie.def_virtual_register.0
            ))
            .collect::<Vec<_>>(),
        [(100, 900, 10, 12), (200, 17, 20, 22)]
    );
    assert_eq!(
        early
            .iter()
            .map(|row| (
                row.block.0,
                row.instruction.0,
                row.uses[0].virtual_register.0
            ))
            .collect::<Vec<_>>(),
        [(100, 900, 11), (200, 17, 21)]
    );
}
#[test]
fn a_tie_in_another_instruction_connects_early_clobbers() {
    let mut function = function();
    let bridge = operands(&mut function.operand_positions, 2, 901, 12);
    let bridge_def = function.operand_positions.get_mut(bridge.handle_at(2));
    bridge_def.virtual_register = VirtualRegisterId(20);
    bridge_def.early_clobber = false;
    function.blocks.push(block(300, 2, 901, bridge));

    assert_eq!(
        derive_early_clobbers(3, &function),
        Err(LiveRangeError::UnsupportedEarlyClobber {
            function: 3,
            instruction: 900,
            operand: 2,
        })
    );
}
#[test]
fn missing_tie_operand_still_refuses() {
    let mut function = function();
    let definition = function.blocks[0].instructions[0].operands.handle_at(2);
    function.operand_positions.get_mut(definition).tied_to = Some(77);
    assert_eq!(
        derive_tied_pairs(3, &function),
        Err(LiveRangeError::UnsupportedTiedOperand {
            function: 3,
            instruction: 900,
            operand: 2
        })
    );
}

#[test]
fn repeated_reads_preserve_both_early_clobber_constraints() {
    let mut function = function();
    let operands = function.blocks[0].instructions[0].operands;
    let input = function
        .operand_positions
        .get(operands.handle_at(0))
        .virtual_register;
    function
        .operand_positions
        .get_mut(operands.handle_at(1))
        .virtual_register = input;
    function
        .operand_positions
        .get_mut(operands.handle_at(2))
        .tied_to = None;
    let rows = derive_early_clobbers(0, &function).unwrap();
    let reads: Vec<_> = rows[0]
        .uses
        .iter()
        .map(|read| (read.operand, read.virtual_register))
        .collect();
    assert_eq!(reads, [(0, input), (1, input)]);

    // An output tied to the repeated input would overwrite the other use.
    function
        .operand_positions
        .get_mut(operands.handle_at(2))
        .tied_to = Some(0);
    assert!(matches!(
        derive_early_clobbers(0, &function),
        Err(LiveRangeError::UnsupportedEarlyClobber { .. })
    ));

    let output = function.operand_positions.get_mut(operands.handle_at(2));
    output.tied_to = None;
    output.virtual_register = input;
    assert!(matches!(
        derive_early_clobbers(0, &function),
        Err(LiveRangeError::UnsupportedEarlyClobber { .. })
    ));
}
