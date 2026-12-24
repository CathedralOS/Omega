// Extracts virtual-value reads, writes, and CFG successors from selected Alpha
// instructions for shared register allocation; fixed scratch/staging registers
// stay outside the allocation window.

use super::{FIRST_STAGING, Fixed, Instruction, Label, Register, Value, ValueId};
use allocation::{ScalarBlock, ScalarInstruction};
use semantic_vocabulary::BlockId;

impl Register {
    fn virtual_value(self) -> Option<ValueId> {
        match self {
            Fixed(_) => None,
            Value(id) => Some(id),
        }
    }
}

pub(super) fn block(
    source: BlockId,
    parameters: Vec<ValueId>,
    code: &[Instruction],
) -> ScalarBlock {
    let mut successors = Vec::new();
    let mut instructions = Vec::new();
    for &instruction in code {
        let mut reads = Vec::new();
        let write = match instruction {
            Instruction::Imm(destination, _) | Instruction::LiteralAddress(destination) => {
                destination.virtual_value()
            }
            Instruction::LiteralBytes { .. } => None,
            // A parallel move from staging into a target block's parameter
            // binds that value at the receiver's entry, not in the sender block.
            Instruction::Mov(Value(_), Fixed(source)) if source >= FIRST_STAGING => None,
            Instruction::Mov(destination, source)
            | Instruction::LoadByte(destination, source)
            | Instruction::Load(destination, source) => {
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
            Instruction::StoreByte(left, right)
            | Instruction::Store(left, right)
            | Instruction::JumpLess(left, right, _)
            | Instruction::JumpEqual(left, right, _) => {
                reads.extend(left.virtual_value());
                reads.extend(right.virtual_value());
                None
            }
            Instruction::JumpZero(condition, _)
            | Instruction::Write(condition)
            | Instruction::Halt(condition) => {
                reads.extend(condition.virtual_value());
                None
            }
            Instruction::Read(destination) => destination.virtual_value(),
            Instruction::Jump(Label::Block(_, target)) => {
                successors.push(target);
                None
            }
            Instruction::Jump(_)
            | Instruction::Label(_)
            | Instruction::Call(_)
            | Instruction::EnterFrame
            | Instruction::LeaveFrame
            | Instruction::LocalAddress(_)
            | Instruction::IncomingStackAddress(_)
            | Instruction::Return
            | Instruction::Trap => None,
        };
        // Out-of-line runtime helpers only touch scratch registers (`R3..R5`,
        // `R9..R15`, `R128..`) and preserve `R0..R2` and `R16..R31`, so they do
        // not introduce call clobbers for scalar register allocation.
        let call = matches!(
            instruction,
            Instruction::Call(Label::Function(_) | Label::IndirectDispatch)
        );
        if call || !reads.is_empty() || write.is_some() {
            instructions.push(ScalarInstruction { reads, write, call });
        }
    }
    ScalarBlock {
        source,
        parameters,
        instructions,
        successors,
    }
}
