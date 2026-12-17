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
pub(crate) use selection::{SelectedFunction, select_with_descriptors};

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
    IndirectDispatch,
    IndirectDispatchNode(usize),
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

/// Emit a closed-world binary-search dispatch stub for indirect Alpha calls.
/// The caller places the target `MachineId` in `AUXILIARY` (`R5`) and reaches
/// `Label::IndirectDispatch` via `CALL`, leaving its return address on the
/// hardware stack so the dispatched callee returns directly to the call site.
/// Only `SCRATCH` (`R3`) is clobbered; `R0`, `R1`, `R2`, `R16..R23`, and
/// `R24..R31` remain untouched.
pub(crate) fn indirect_dispatch_code(targets: &[MachineId]) -> Vec<Instruction> {
    fn emit_subtree(targets: &[MachineId], next_node: &mut usize, out: &mut Vec<Instruction>) {
        if targets.is_empty() {
            out.push(Instruction::Trap);
            return;
        }
        if targets.len() == 1 {
            out.extend([
                Instruction::Imm(selection::SCRATCH, targets[0].get()),
                Instruction::JumpEqual(
                    selection::AUXILIARY,
                    selection::SCRATCH,
                    Label::Function(targets[0]),
                ),
                Instruction::Trap,
            ]);
            return;
        }
        let mid = targets.len() / 2;
        let pivot = targets[mid];
        let left = &targets[..mid];
        let right = &targets[mid + 1..];
        let left_label = Label::IndirectDispatchNode(*next_node);
        *next_node += 1;
        out.extend([
            Instruction::Imm(selection::SCRATCH, pivot.get()),
            Instruction::JumpEqual(
                selection::AUXILIARY,
                selection::SCRATCH,
                Label::Function(pivot),
            ),
            Instruction::JumpLess(selection::AUXILIARY, selection::SCRATCH, left_label),
        ]);
        emit_subtree(right, next_node, out);
        out.push(Instruction::Label(left_label));
        emit_subtree(left, next_node, out);
    }

    let mut out = Vec::with_capacity(targets.len().saturating_mul(4) + 2);
    out.push(Instruction::Label(Label::IndirectDispatch));
    let mut next_node = 0usize;
    emit_subtree(targets, &mut next_node, &mut out);
    out
}
