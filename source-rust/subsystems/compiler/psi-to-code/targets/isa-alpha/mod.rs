//! AlphaBootstrapV5 is a register ISA with absolute byte offsets on a raw tape.
//! Selection keeps SSA operands symbolic. Only after shared register placement
//! do we know which caller registers to preserve or where a block will land.

mod encoding;
mod selection;

#[cfg(test)]
mod tests;

use abstract_operations::{AbstractFunctionResult, AbstractOperationPlan};
use calling_conventions::ALPHA_ARGUMENT_REGISTERS;
use semantic_vocabulary::{BlockId, MachineId, ValueId};

use Register::Fixed;
pub(crate) use encoding::Tape;
pub(crate) use selection::select;

// R0 carries scalar results. The seed's hidden return stack descends from
// 0x10000000, so our activation records grow upwards from the same boundary.
const RESULT: Register = Fixed(0);
const FRAME: Register = Fixed(1);
const STRIDE: Register = Fixed(2);
const STACK_ORIGIN: u64 = 0x1000_0000;
const WORD_BYTES: u64 = 8;
const FIRST_ARGUMENT: u8 = ALPHA_ARGUMENT_REGISTERS.start;
const FIRST_STAGING: u8 = ALPHA_ARGUMENT_REGISTERS.end;
const REGISTER_COUNT: usize = (FIRST_STAGING - FIRST_ARGUMENT) as usize;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Register {
    Fixed(u8),
    Value(ValueId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Label {
    Function(MachineId),
    Block(MachineId, BlockId),
    Local(MachineId, usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Instruction {
    Label(Label),
    Imm(Register, u64),
    Mov(Register, Register),
    Add(Register, Register),
    Sub(Register, Register),
    Mul(Register, Register),
    Div(Register, Register),
    Mod(Register, Register),
    Load(Register, Register),
    Store(Register, Register),
    Jump(Label),
    JumpZero(Register, Label),
    JumpLess(Register, Register, Label),
    JumpEqual(Register, Register, Label),
    Call(Label),
    Return,
    Halt(Register),
    Trap,
    // Expanded after placement, once per distinct allocated carrier.
    SaveCaller,
    RestoreCaller,
}

impl Tape {
    pub(crate) fn begin(plan: &AbstractOperationPlan) -> Result<Self, String> {
        let entry = plan
            .function(plan.entry)
            .ok_or("missing Alpha program entry")?;
        if !entry.parameters.is_empty()
            || !entry.structural_parameters.is_empty()
            || entry.result != AbstractFunctionResult::Unit
        {
            return Err("Alpha requires a parameterless unit program entry".into());
        }

        let mut tape = encoding::Tape::default();
        tape.append(
            &[
                Instruction::Imm(FRAME, STACK_ORIGIN),
                Instruction::Imm(STRIDE, WORD_BYTES),
                Instruction::Call(Label::Function(plan.entry)),
                Instruction::Halt(RESULT),
            ],
            &[],
        )?;
        Ok(tape)
    }

    pub(crate) fn encode(
        &mut self,
        selected: &selection::SelectedFunction,
        homes: &[(ValueId, u8)],
    ) -> Result<(), String> {
        self.append(&selected.code, homes)
    }
}
