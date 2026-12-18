//! Scalar RV64GC. Selection names values and block edges. Shared allocation
//! determines the saved registers and spills, then binding expands the frame
//! and encoding resolves PC-relative offsets. Every instruction is 32 bits.
mod binding;
mod encoding;
mod selection;

pub(crate) use binding::bind;
pub(crate) use encoding::encode;
pub(crate) use selection::select;
use semantic_vocabulary::{BlockId, MachineId, ValueId};

const ZERO: u8 = 0;
const RA: u8 = 1;
const SP: u8 = 2;
const FP: u8 = 8;
const A0: u8 = 10;
const A7: u8 = 17;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Label {
    Function(MachineId),
    Block(MachineId, BlockId),
    Local(MachineId, usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Register {
    Fixed(u8),
    Value(ValueId),
    // The successor defines these simultaneously, even on backedges.
    Parameter(ValueId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Alu {
    Add,
    Sub,
    Mul,
    Div,
    Divu,
    Rem,
    Remu,
    And,
    Or,
    Xor,
    Sll,
    Srl,
    Sra,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Condition {
    Equal,
    NotEqual,
    Less,
    GreaterEqual,
    LessUnsigned,
    GreaterEqualUnsigned,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Access {
    Byte,
    Double,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Operation {
    Label(Label),
    Enter,
    Leave,
    Return,
    Constant(i64),
    AddImmediate(i64),
    XorImmediate(i16),
    AndImmediate(i16),
    ShiftLeft(u8),
    ShiftRight(u8, bool),
    Binary(Alu),
    Load(Access, i64),
    Store(Access, i64),
    LoadLocal(usize),
    StoreLocal(usize),
    AddressLocal(usize),
    Jump(Label),
    Call(MachineId),
    Branch(Condition, Label),
    Ecall,
    Trap,
}

/// x0 fills unused operand slots. Spilled sources are reloaded before any
/// destination is overwritten, including when a dying input shares its home.
#[derive(Clone, Copy, Debug)]
struct Instruction<Operand> {
    operation: Operation,
    destination: Operand,
    left: Operand,
    right: Operand,
}

type Selected = Instruction<Register>;
type Bound = Instruction<u8>;

struct Block {
    allocation: allocation::ScalarBlock,
    code: Vec<Selected>,
}

struct Function {
    machine: MachineId,
    locals: usize,
    prologue: Vec<Selected>,
    blocks: Vec<Block>,
}

pub(crate) struct Program {
    entry: MachineId,
    functions: Vec<Function>,
}

pub(crate) struct FramedProgram {
    entry: MachineId,
    code: Vec<Bound>,
}

impl Program {
    fn count(&self) -> u64 {
        self.functions
            .iter()
            .map(|function| {
                function.prologue.len()
                    + function
                        .blocks
                        .iter()
                        .map(|block| block.code.len())
                        .sum::<usize>()
            })
            .sum::<usize>() as u64
    }

    pub(crate) fn optimize(mut self) -> (Self, u64) {
        // Retain the edge in the allocation graph even when it falls through.
        for function in &mut self.functions {
            let mut next = None;
            for block in function.blocks.iter_mut().rev() {
                if let Some(Instruction {
                    operation: Operation::Jump(label),
                    ..
                }) = block.code.last()
                    && Some(*label) == next
                {
                    block.code.pop();
                }
                next = Some(Label::Block(function.machine, block.allocation.source));
            }
        }
        let count = self.count();
        (self, count)
    }
}
