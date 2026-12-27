// Entry point for the `AlphaBootstrapV5` target backend: symbolic instruction
// selection, physical register/frame binding, and raw-tape byte encoding.
//
// Lowering runs in three linear passes:
// 1. `selection::select_with_descriptors` lowers a `LegalizedScalarFunction`
//    into symbolic `Instruction`s where SSA values remain `Register::Value`
//    and frame operations stay abstract (`EnterFrame`, `LeaveFrame`,
//    `LocalAddress`, `IncomingStackAddress`).
// 2. Shared register placement assigns each `ValueId` a physical register or
//    spill slot, and `binding::bind` rewrites symbolic operands and frame ops
//    against an upward-growing callee frame whose top stays in `R1` (`FRAME`).
// 3. `encoding::Tape` emits raw instruction bytes (no container or length
//    prefix) and patches 64-bit absolute byte-offset fixups for branches/calls.
//
// Register and stack layout: `R0` (`RESULT`) carries scalar returns (and the
// incoming `sret` pointer), `R1` (`FRAME`) starts at `STACK_ORIGIN`
// (`0x1000_0000`, right above the seed's descending hidden return stack) and
// grows upward, `R2` (`STRIDE`) holds the constant `8`, and `R128..R255`
// (`FIRST_STAGING..`) act as parallel-copy staging registers.
//
// Provenance: ISA wire semantics live in `bootstrap/alpha/SEMANTICS.md`; unit
// tests live in sibling `tests.rs`.

mod binding;
mod encoding;
mod helpers;
#[path = "selection/selection.rs"]
mod selection;

#[cfg(test)]
mod tests;

use calling_conventions::ALPHA_ARGUMENT_REGISTERS;
use legalized_operations::LegalizedOperationPlan;
use semantic_vocabulary::{BlockId, MachineId, ValueId};

use Register::Fixed;
#[cfg(test)]
pub(crate) use binding::bind;
pub(crate) use binding::{BindingScratch, bind_into};
pub(crate) use encoding::Tape;
pub(crate) use helpers::{AlphaRuntimeHelper, collect_used_helpers, runtime_helpers_code};
pub(crate) use selection::{SelectedFunction, select_with_descriptors};

// R0 carries scalar results. The seed's hidden return stack descends from
// 0x10000000, so our activation records grow upwards from the same boundary.
const RESULT: Register = Fixed(0); // Scalar return value and incoming sret pointer.
const FRAME: Register = Fixed(1); // Top of the upward-growing callee activation frame.
const STRIDE: Register = Fixed(2); // Constant 8 (`WORD_BYTES`), kept live across all calls.
const STACK_ORIGIN: u64 = allocation::ScalarFrame::ALPHA_STACK_ORIGIN; // Base of upward-growing frames, above the seed's descending return stack.
const WORD_BYTES: u64 = 8;
const FIRST_STAGING: u8 = 128; // First high register reserved for cycle-safe parallel copies (`R128..R255`).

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
    RuntimeHelper(AlphaRuntimeHelper),
    RuntimeHelperLocal(AlphaRuntimeHelper, usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Instruction {
    Label(Label),
    Imm(Register, u64),
    // The address is relative to the final image until encoding. Literal
    // payloads travel with the selected code through binding and compaction.
    LiteralAddress(Register),
    LiteralBytes { bytes: [u8; 16], used: u8 },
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
    Read(Register),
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

        Self::begin_entry_with_constants(plan.entry, &[])
    }

    pub(crate) fn begin_entry_with_constants(
        entry: MachineId,
        constant_inits: &[Instruction],
    ) -> Result<Self, String> {
        let mut tape = encoding::Tape::default();
        tape.append(&[
            Instruction::Imm(FRAME, STACK_ORIGIN),
            Instruction::Imm(STRIDE, WORD_BYTES),
        ])?;
        tape.append(constant_inits)?;
        tape.append(&[
            Instruction::Call(Label::Function(entry)),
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
