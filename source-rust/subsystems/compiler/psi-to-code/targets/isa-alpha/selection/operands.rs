//! Describe the selected instructions to shared register placement. Fixed
//! scratch and ABI registers live outside the allocation window. A parallel
//! move into another block binds its parameters there, never in the sender.

use super::{FIRST_STAGING, Fixed, Instruction, Label, Register, Value, ValueId};
use abstract_operations::{AbstractBlock, AbstractFunction};
use allocation::{ScalarBlock, ScalarInstruction};

impl Register {
    fn virtual_value(self) -> Option<ValueId> {
        match self {
            Fixed(_) => None,
            Value(id) => Some(id),
        }
    }
}

pub(super) fn block(
    function: &AbstractFunction,
    block: &AbstractBlock,
    code: &[Instruction],
) -> ScalarBlock {
    let mut parameters = Vec::new();
    if block.block == function.entry {
        parameters.extend(function.parameters.iter().map(|parameter| parameter.value));
    }
    parameters.extend(block.parameters.iter().map(|parameter| parameter.value));

    let mut successors = Vec::new();
    let mut instructions = Vec::new();
    for &instruction in code {
        let mut reads = Vec::new();
        let write = match instruction {
            Instruction::Imm(destination, _) => destination.virtual_value(),
            Instruction::Mov(Value(_), Fixed(source)) if source >= FIRST_STAGING => None,
            Instruction::Mov(destination, source) | Instruction::Load(destination, source) => {
                reads.extend(source.virtual_value());
                destination.virtual_value()
            }
            Instruction::Add(destination, source)
            | Instruction::Sub(destination, source)
            | Instruction::Mul(destination, source)
            | Instruction::Div(destination, source)
            | Instruction::Mod(destination, source) => {
                reads.extend(destination.virtual_value());
                reads.extend(source.virtual_value());
                destination.virtual_value()
            }
            Instruction::Store(left, right)
            | Instruction::JumpLess(left, right, _)
            | Instruction::JumpEqual(left, right, _) => {
                reads.extend(left.virtual_value());
                reads.extend(right.virtual_value());
                None
            }
            Instruction::JumpZero(condition, _) | Instruction::Halt(condition) => {
                reads.extend(condition.virtual_value());
                None
            }
            Instruction::Jump(Label::Block(_, target)) => {
                successors.push(target);
                None
            }
            Instruction::Jump(_)
            | Instruction::Label(_)
            | Instruction::Call(_)
            | Instruction::SaveCaller
            | Instruction::RestoreCaller
            | Instruction::Return
            | Instruction::Trap => None,
        };
        if !reads.is_empty() || write.is_some() {
            instructions.push(ScalarInstruction { reads, write });
        }
    }
    ScalarBlock {
        source: block.block,
        parameters,
        instructions,
        successors,
    }
}
