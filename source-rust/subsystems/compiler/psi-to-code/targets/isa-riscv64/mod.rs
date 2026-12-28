// RV64GC scalar, F/D floating-point, and aggregate/slice backend.
//
// Compilation flows through four linear stages inside this module:
//   1. `selection::Selector::function` lowers legalized machines into virtual-register
//      `Selected` instructions while recording separate integer (`x`) and
//      float (`f`) `ScalarBlock` interference graphs and local slot layouts.
//   2. `Function::optimize` elides trailing jumps that fall through to the
//      immediately following block without removing the CFG edge from the
//      allocation graphs, so liveness across fallthroughs stays exact.
//   3. `binding::bind` runs shared two-class register allocation over the
//      callee-saved banks (`s1..s11`, `fs0..fs11`), plans an `s0`-anchored
//      frame, and rewrites virtual operands, spills, and frame ops into
//      physical-register `Bound` instructions.
//   4. `encoding::merge` emits 32-bit RV64GC instruction words, appends
//      8-byte-aligned read-only data blobs, and patches all PC-relative
//      branch, jump, call, and data-address relocations.

// Scope boundary: this module emits a self-contained flat text+rodata byte
// image prefixed with a Linux `exit_group(a0)` entry stub and no external
// dynamic relocations. ELF headers, sections, and file layout belong to the
// outer image emitter.

mod binding;
mod encoding;
mod selection;

use crate::driver::observations::{NativePipelineObservation, NativePipelineStage};
use crate::driver::register::compile_body::{FunctionEmitter, stream_functions};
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
    FixedVector(u8),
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
enum VectorElementWidth {
    E8,
    E16,
    E32,
    E64,
}

impl VectorElementWidth {
    const fn vsew_bits(self) -> u32 {
        match self {
            Self::E8 => 0,
            Self::E16 => 1,
            Self::E32 => 2,
            Self::E64 => 3,
        }
    }

    const fn load_store_width(self) -> u32 {
        match self {
            Self::E8 => 0,
            Self::E16 => 5,
            Self::E32 => 6,
            Self::E64 => 7,
        }
    }

    const fn byte_shift(self) -> u8 {
        match self {
            Self::E8 => 0,
            Self::E16 => 1,
            Self::E32 => 2,
            Self::E64 => 3,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum VectorTailPolicy {
    Undisturbed,
    Agnostic,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum VectorBinaryOp {
    Add,
    Sub,
    And,
    Or,
    Xor,
    Mul,
    /// `vmacc.vv vd, vs1, vs2`: `vd[i] = (vs1[i] * vs2[i]) + vd[i]`.
    MultiplyAccumulate,
    /// `vredsum.vs vd, vs2, vs1`: `vd[0] = vs1[0] + sum(vs2[0..vl-1])`.
    ReduceSum,
    FloatAdd,
    FloatSub,
    FloatMul,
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
    VectorSetLength(VectorElementWidth, VectorTailPolicy),
    VectorLoad(VectorElementWidth),
    VectorStore(VectorElementWidth),
    VectorBroadcastInt,
    VectorBroadcastFloat,
    VectorMoveFromScalar,
    VectorMoveToScalar,
    VectorBinary(VectorBinaryOp),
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
    destination: Operand, // Target register, or `x0`/`f0` when the op produces no register result.
    left: Operand,        // First source (rs1 / base pointer for loads and stores).
    right: Operand,       // Second source (rs2 / stored value for stores).
    third: Operand,       // Third source (rs3), used only by `FloatFma`.
}

type Selected = Instruction<Register>;
type Bound = Instruction<u8>;

struct Block {
    int_allocation: allocation::ScalarBlock, // Integer-bank live-range view for register allocation.
    float_allocation: allocation::ScalarBlock, // Float-bank live-range view (`fpr64`).
    code: Vec<Selected>,
}

struct Function {
    machine: MachineId,
    /// `(byte_size, alignment)` for each local frame slot (user locals + parallel staging slots).
    local_layouts: Vec<(u64, u64)>,
    /// Sorted list of `ValueId`s whose home belongs to the floating-point register bank (`fpr64`).
    float_values: Vec<ValueId>,
    prologue: Vec<Selected>, // Runs before block 0 (frame entry + parameter unpacking).
    blocks: Vec<Block>,
}

type Publication = Option<std::sync::Arc<target_vocabulary::publication::SemanticEmissionFacts>>;
#[derive(Default)]
struct RiscvRange {
    scratch: Vec<Bound>,
    text: encoding::Text,
    data: Vec<Vec<u8>>,
}

impl Function {
    fn optimize(&mut self) {
        // Retain the edge in the allocation graph even when it falls through.
        let mut next = None;
        for block in self.blocks.iter_mut().rev() {
            if let Some(Instruction {
                operation: Operation::Jump(label),
                ..
            }) = block.code.last()
                && Some(*label) == next
            {
                block.code.pop();
            }

            next = Some(Label::Block(self.machine, block.int_allocation.source));
        }
    }
}

impl FunctionEmitter for RiscvRange {
    type Selected = Function;
    fn select(
        &mut self,
        source: &legalized_operations::LegalizedScalarFunction,
    ) -> Result<Function, String> {
        selection::Selector::function(source, &mut self.data)
    }
    fn count(function: &Function) -> u64 {
        (function.prologue.len()
            + function
                .blocks
                .iter()
                .map(|block| block.code.len())
                .sum::<usize>()) as u64
    }
    fn optimize(function: &mut Function) {
        function.optimize();
    }
    fn allocate(&mut self, function: Function) -> Result<u64, String> {
        self.scratch.clear();
        self.scratch.shrink_to((256 * 1024) / size_of::<Bound>());
        binding::bind(function, &mut self.scratch)?;
        Ok(self.scratch.len() as u64)
    }
    fn encode(&mut self) -> Result<(), String> {
        for instruction in self.scratch.drain(..) {
            self.text.emit(instruction)?;
        }
        Ok(())
    }
}

pub(crate) fn compile(
    body: native_body_plan::NativeBodyPlan,
    observation: &NativePipelineObservation,
) -> Result<(Vec<u8>, Publication), String> {
    observation.enter(NativePipelineStage::InstructionSelection);
    let (selection, facts, _) = body.into_selection();
    let plan = selection.plan.plan();
    selection::validate(plan)?;
    let entry = plan.entry;
    let mut ranges = stream_functions(selection.plan, observation, RiscvRange::default)?;
    for range in &mut ranges {
        if let Some(reason) = range.allocation_error.take() {
            return Err(reason);
        }
    }
    observation.enter(NativePipelineStage::SelectedFormEncoding);
    let mut parts = Vec::with_capacity(ranges.len());
    for range in ranges {
        if let Some(reason) = range.encoding_error {
            return Err(reason);
        }
        parts.push(range.output);
    }
    let publication = facts
        .retains_stage_inputs()
        .then(|| std::sync::Arc::new(facts));
    Ok((encoding::merge(entry, parts)?, publication))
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
        let block_1 = BlockId::new(1).unwrap();
        let block_2 = BlockId::new(2).unwrap();
        let mut function = Function {
            machine,
            local_layouts: Vec::new(),
            float_values: Vec::new(),
            prologue: vec![simple(Operation::Enter)],
            blocks: vec![
                empty_block(
                    1,
                    vec![
                        simple(Operation::Constant(1)),
                        simple(Operation::Jump(Label::Block(machine, block_2))),
                    ],
                ),
                empty_block(
                    2,
                    vec![
                        simple(Operation::Constant(2)),
                        simple(Operation::Jump(Label::Block(machine, block_1))),
                    ],
                ),
                empty_block(3, vec![simple(Operation::Leave), simple(Operation::Return)]),
            ],
        };
        function.optimize();
        assert_eq!(RiscvRange::count(&function), 6);
        assert_eq!(function.blocks[0].code.len(), 1);
        assert_eq!(function.blocks[1].code.len(), 2);
        assert_eq!(function.blocks[2].code.len(), 2);
    }
}
