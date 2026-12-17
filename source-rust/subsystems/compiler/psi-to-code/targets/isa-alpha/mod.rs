//! AlphaBootstrapV5 is a register ISA with absolute byte offsets on a raw tape.
//! Selection keeps SSA operands symbolic. Only after shared register placement
//! do we know which callee registers to preserve or where a block will land.

mod binding;
mod encoding;
mod selection;

#[cfg(test)]
mod tests;

use calling_conventions::ALPHA_ARGUMENT_REGISTERS;
use legalized_operations::LegalizedOperationPlan;
use semantic_vocabulary::{BlockId, MachineId, ValueId};

use Register::Fixed;
pub(crate) use binding::bind;
pub(crate) use encoding::Tape;
pub(crate) use selection::{SelectedFunction, select};

// R0 carries scalar results. The seed's hidden return stack descends from
// 0x10000000, so our activation records grow upwards from the same boundary.
const RESULT: Register = Fixed(0);
const FRAME: Register = Fixed(1);
const STRIDE: Register = Fixed(2);
const STACK_ORIGIN: u64 = 0x1000_0000;
const WORD_BYTES: u64 = 8;
const FIRST_STAGING: u8 = 128;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Register {
    Fixed(u8),
    Value(ValueId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Label {
    Function(MachineId),
    Block(MachineId, BlockId),
    Local(MachineId, usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Instruction {
    Label(Label),
    Imm(Register, u64),
    Mov(Register, Register),
    Add(Register, Register),
    Sub(Register, Register),
    Mul(Register, Register),
    Div(Register, Register),
    Mod(Register, Register),
    LoadByte(Register, Register),
    StoreByte(Register, Register),
    Load(Register, Register),
    Store(Register, Register),
    Jump(Label),
    JumpZero(Register, Label),
    JumpLess(Register, Register, Label),
    JumpEqual(Register, Register, Label),
    Call(Label),
    Return,
    Write(Register),
    Halt(Register),
    Trap,
    // Expanded after placement, once per distinct allocated carrier.
    EnterFrame,
    LeaveFrame,
    LocalAddress(usize),
    IncomingStackAddress(u64),
}

impl Tape {
    pub(crate) fn begin(plan: &LegalizedOperationPlan) -> Result<Self, String> {
        let entry = plan
            .scalar_functions
            .iter()
            .find(|function| function.machine == plan.entry)
            .ok_or("missing Alpha program entry")?;
        if !entry.parameters.is_empty() || entry.call_plan.result.is_some() {
            return Err("Alpha requires a parameterless unit program entry".into());
        }

        let mut tape = encoding::Tape::default();
        tape.append(&[
            Instruction::Imm(FRAME, STACK_ORIGIN),
            Instruction::Imm(STRIDE, WORD_BYTES),
            Instruction::Call(Label::Function(plan.entry)),
            Instruction::Halt(RESULT),
        ])?;
        Ok(tape)
    }
}
