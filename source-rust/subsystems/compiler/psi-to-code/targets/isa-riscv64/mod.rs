//! RV64GC scalar, F/D floating-point, and aggregate/slice backend. Selection
//! names values, storage slots, and block edges. Shared allocation assigns
//! preserved integer (`s1..s11`) and float (`fs0..fs11`) registers and spills,
//! then binding expands frames and encoding resolves PC-relative offsets.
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

const FA0: u8 = 10;
const FT0: u8 = 0;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Label {
    Function(MachineId),
    Block(MachineId, BlockId),
    Local(MachineId, usize),
    Data(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Register {
    Fixed(u8),
    FixedFloat(u8),
    Value(ValueId),
    // The successor defines these simultaneously, even on backedges.
    Parameter(ValueId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Alu {
    Add,
    Sub,
    Mul,
    Mulh,
    Mulhu,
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
    ByteSigned,
    Half,
    HalfSigned,
    Word,
    WordSigned,
    Double,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FloatPrecision {
    Single,
    Double,
}

impl FloatPrecision {
    const fn fmt_bits(self) -> u32 {
        match self {
            Self::Single => 0,
            Self::Double => 1,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(dead_code)]
enum RoundingMode {
    NearestEven = 0,
    TowardZero = 1,
    Down = 2,
    Up = 3,
    NearestMaxMagnitude = 4,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(dead_code)]
enum FloatBinaryOp {
    Add,
    Sub,
    Mul,
    Div,
    SignInject,
    SignInjectNegate,
    SignInjectXor,
    Min,
    Max,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FloatCompareOp {
    Equal,
    Less,
    LessOrEqual,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(dead_code)]
enum FloatConvertOp {
    SingleFromDouble,
    DoubleFromSingle,
    WordFromSingle,
    UnsignedWordFromSingle,
    LongFromSingle,
    UnsignedLongFromSingle,
    WordFromDouble,
    UnsignedWordFromDouble,
    LongFromDouble,
    UnsignedLongFromDouble,
    SingleFromWord,
    SingleFromUnsignedWord,
    SingleFromLong,
    SingleFromUnsignedLong,
    DoubleFromWord,
    DoubleFromUnsignedWord,
    DoubleFromLong,
    DoubleFromUnsignedLong,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FloatMoveOp {
    IntFromSingle,
    SingleFromInt,
    IntFromDouble,
    DoubleFromInt,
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
    FloatLoad(FloatPrecision, i64),
    FloatStore(FloatPrecision, i64),
    FloatBinary(FloatPrecision, FloatBinaryOp, RoundingMode),
    FloatSqrt(FloatPrecision, RoundingMode),
    FloatFma(FloatPrecision, RoundingMode),
    FloatCompare(FloatPrecision, FloatCompareOp),
    FloatClassify(FloatPrecision),
    FloatConvert(FloatConvertOp, RoundingMode),
    FloatMove(FloatMoveOp),
    LoadLocal(usize),
    StoreLocal(usize),
    LoadFloatLocal(usize),
    StoreFloatLocal(usize),
    AddressLocal(usize),
    AddressData(usize),
    Jump(Label),
    Call(MachineId),
    Branch(Condition, Label),
    Ecall,
    Trap,
}

/// x0 / f0 fill unused operand slots. Spilled sources are reloaded before any
/// destination is overwritten, including when a dying input shares its home.
#[derive(Clone, Copy, Debug)]
struct Instruction<Operand> {
    operation: Operation,
    destination: Operand,
    left: Operand,
    right: Operand,
    third: Operand,
}

type Selected = Instruction<Register>;
type Bound = Instruction<u8>;

struct Block {
    int_allocation: allocation::ScalarBlock,
    float_allocation: allocation::ScalarBlock,
    code: Vec<Selected>,
}

struct Function {
    machine: MachineId,
    /// `(byte_size, alignment)` for each local frame slot (user locals + parallel staging slots).
    local_layouts: Vec<(u64, u64)>,
    /// Sorted list of `ValueId`s whose home belongs to the floating-point register bank (`fpr64`).
    float_values: Vec<ValueId>,
    prologue: Vec<Selected>,
    blocks: Vec<Block>,
}

pub(crate) struct Program {
    entry: MachineId,
    functions: Vec<Function>,
    /// Read-only byte blobs addressed by `Label::Data(index)`.
    data: Vec<Vec<u8>>,
}

pub(crate) struct FramedProgram {
    entry: MachineId,
    code: Vec<Bound>,
    data: Vec<Vec<u8>>,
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
        let mut count = 0usize;
        for function in &mut self.functions {
            count += function.prologue.len();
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
                count += block.code.len();
                next = Some(Label::Block(function.machine, block.int_allocation.source));
            }
        }
        (self, count as u64)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn empty_block(id: u64, code: Vec<Selected>) -> Block {
        let block = allocation::ScalarBlock {
            source: BlockId::new(id).unwrap(),
            parameters: Vec::new(),
            instructions: Vec::new(),
            successors: Vec::new(),
        };
        Block {
            int_allocation: block.clone(),
            float_allocation: block,
            code,
        }
    }

    fn simple(operation: Operation) -> Selected {
        Instruction {
            operation,
            destination: Register::Fixed(ZERO),
            left: Register::Fixed(ZERO),
            right: Register::Fixed(ZERO),
            third: Register::Fixed(ZERO),
        }
    }

    #[test]
    fn optimize_elides_fallthrough_jumps_and_returns_exact_instruction_count() {
        let machine = MachineId::new(7).unwrap();
        let b1 = BlockId::new(1).unwrap();
        let b2 = BlockId::new(2).unwrap();
        let program = Program {
            entry: machine,
            functions: vec![Function {
                machine,
                local_layouts: Vec::new(),
                float_values: Vec::new(),
                prologue: vec![simple(Operation::Enter)],
                blocks: vec![
                    empty_block(
                        1,
                        vec![
                            simple(Operation::Constant(1)),
                            simple(Operation::Jump(Label::Block(machine, b2))),
                        ],
                    ),
                    empty_block(
                        2,
                        vec![
                            simple(Operation::Constant(2)),
                            simple(Operation::Jump(Label::Block(machine, b1))),
                        ],
                    ),
                    empty_block(3, vec![simple(Operation::Leave), simple(Operation::Return)]),
                ],
            }],
            data: Vec::new(),
        };
        let (optimized, count) = program.optimize();
        assert_eq!(count, optimized.count());
        assert_eq!(count, 6);
        assert_eq!(optimized.functions[0].blocks[0].code.len(), 1);
        assert_eq!(optimized.functions[0].blocks[1].code.len(), 2);
        assert_eq!(optimized.functions[0].blocks[2].code.len(), 2);
    }
}
