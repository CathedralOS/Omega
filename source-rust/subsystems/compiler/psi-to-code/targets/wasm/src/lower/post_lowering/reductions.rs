// Post-lowering pass that rewrites straight-line single-use `i64` reduction chains into balanced trees, doubled mirrored square columns, or packed `v128` SIMD loads on private memory.
use self::Instruction::*;
use crate::wasm::codec::{DefinedFunction, FuncType, Instruction, MemArg, ValType};
use crate::wasm::simd::{
    SUBOP_I64X2_ADD, SUBOP_I64X2_EXTRACT_LANE, SUBOP_V128_AND, SUBOP_V128_OR, SUBOP_V128_XOR,
    simd_lane_op, simd_op, v128_load,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Input {
    Local(u32),
    Word(u32, MemArg),
}

impl Input {
    fn emit(self, output: &mut Vec<Instruction>) {
        match self {
            Self::Local(index) => output.push(LocalGet(index)),
            Self::Word(base, address) => output.extend([LocalGet(base), I64Load(address)]),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Term {
    Plain(Input),
    Product(Input, Input),
    Pair(u32, u64),
}

impl Term {
    fn emit(self, output: &mut Vec<Instruction>) {
        match self {
            Self::Plain(input) => input.emit(output),
            Self::Product(left, right) => {
                left.emit(output);
                right.emit(output);
                output.push(I64Mul);
            }
            Self::Pair(base, offset) => output.extend([LocalGet(base), v128_load(offset)]),
        }
    }
}

// A balanced tree shortens the dependency chain without changing leaf order.
// All arithmetic here is associative modulo 2^64 or lane-wise bitwise logic.
// Stop growing a tree at 64 terms to bound operand-stack depth.
const MAX_TERMS: usize = 64;

fn tree(terms: &[Term], operation: &Instruction, output: &mut Vec<Instruction>) {
    if terms.len() == 1 {
        terms[0].emit(output);
    } else {
        let (left, right) = terms.split_at(terms.len() / 2);
        tree(left, operation, output);
        tree(right, operation, output);
        output.push(operation.clone());
    }
}

const fn vector_opcode(operation: &Instruction) -> Option<u32> {
    match operation {
        I64Add => Some(SUBOP_I64X2_ADD),
        I64Xor => Some(SUBOP_V128_XOR),
        I64Or => Some(SUBOP_V128_OR),
        I64And => Some(SUBOP_V128_AND),
        Unreachable
        | Nop
        | Block(_)
        | Loop(_)
        | If(_)
        | Else
        | End
        | Br(_)
        | BrIf(_)
        | BrTable { .. }
        | Return
        | Call(_)
        | CallIndirect { .. }
        | ReturnCall(_)
        | ReturnCallIndirect { .. }
        | Drop
        | Select
        | TypedSelect(_)
        | LocalGet(_)
        | LocalSet(_)
        | LocalTee(_)
        | GlobalGet(_)
        | GlobalSet(_)
        | I32Load(_)
        | I64Load(_)
        | F32Load(_)
        | F64Load(_)
        | I32Load8S(_)
        | I32Load8U(_)
        | I32Load16S(_)
        | I32Load16U(_)
        | I64Load8S(_)
        | I64Load8U(_)
        | I64Load16S(_)
        | I64Load16U(_)
        | I64Load32S(_)
        | I64Load32U(_)
        | I32Store(_)
        | I64Store(_)
        | F32Store(_)
        | F64Store(_)
        | I32Store8(_)
        | I32Store16(_)
        | I64Store8(_)
        | I64Store16(_)
        | I64Store32(_)
        | MemorySize(_)
        | MemoryGrow(_)
        | I32Const(_)
        | I64Const(_)
        | F32Const(_)
        | F64Const(_)
        | I32Eqz
        | I32Eq
        | I32Ne
        | I32LtS
        | I32LtU
        | I32GtS
        | I32GtU
        | I32LeS
        | I32LeU
        | I32GeS
        | I32GeU
        | I64Eqz
        | I64Eq
        | I64Ne
        | I64LtS
        | I64LtU
        | I64GtS
        | I64GtU
        | I64LeS
        | I64LeU
        | I64GeS
        | I64GeU
        | F32Eq
        | F32Ne
        | F32Lt
        | F32Gt
        | F32Le
        | F32Ge
        | F64Eq
        | F64Ne
        | F64Lt
        | F64Gt
        | F64Le
        | F64Ge
        | I32Clz
        | I32Ctz
        | I32Popcnt
        | I32Add
        | I32Sub
        | I32Mul
        | I32DivS
        | I32DivU
        | I32RemS
        | I32RemU
        | I32And
        | I32Or
        | I32Xor
        | I32Shl
        | I32ShrS
        | I32ShrU
        | I32Rotl
        | I32Rotr
        | I64Clz
        | I64Ctz
        | I64Popcnt
        | I64Sub
        | I64Mul
        | I64DivS
        | I64DivU
        | I64RemS
        | I64RemU
        | I64Shl
        | I64ShrS
        | I64ShrU
        | I64Rotl
        | I64Rotr
        | F32Abs
        | F32Neg
        | F32Ceil
        | F32Floor
        | F32Trunc
        | F32Nearest
        | F32Sqrt
        | F32Add
        | F32Sub
        | F32Mul
        | F32Div
        | F32Min
        | F32Max
        | F32Copysign
        | F64Abs
        | F64Neg
        | F64Ceil
        | F64Floor
        | F64Trunc
        | F64Nearest
        | F64Sqrt
        | F64Add
        | F64Sub
        | F64Mul
        | F64Div
        | F64Min
        | F64Max
        | F64Copysign
        | I32WrapI64
        | I32TruncF32S
        | I32TruncF32U
        | I32TruncF64S
        | I32TruncF64U
        | I64ExtendI32S
        | I64ExtendI32U
        | I64TruncF32S
        | I64TruncF32U
        | I64TruncF64S
        | I64TruncF64U
        | F32ConvertI32S
        | F32ConvertI32U
        | F32ConvertI64S
        | F32ConvertI64U
        | F32DemoteF64
        | F64ConvertI32S
        | F64ConvertI32U
        | F64ConvertI64S
        | F64ConvertI64U
        | F64PromoteF32
        | I32ReinterpretF32
        | I64ReinterpretF64
        | F32ReinterpretI32
        | F64ReinterpretI64
        | I32Extend8S
        | I32Extend16S
        | I64Extend8S
        | I64Extend16S
        | I64Extend32S
        | I32TruncSatF32S
        | I32TruncSatF32U
        | I32TruncSatF64S
        | I32TruncSatF64U
        | I64TruncSatF32S
        | I64TruncSatF32U
        | I64TruncSatF64S
        | I64TruncSatF64U
        | MemoryInit { .. }
        | DataDrop(_)
        | MemoryCopy { .. }
        | MemoryFill(_)
        | Prefixed { .. } => None,
    }
}

fn has_reduction_window(code: &[Instruction]) -> bool {
    code.windows(4).any(|window| {
        matches!(
            window,
            [LocalGet(_), LocalGet(_), operation, LocalSet(_)]
                if vector_opcode(operation).is_some()
        )
    })
}

struct Region<'a> {
    code: &'a [Instruction],
    reads: &'a [u8], // Saturated `LocalGet` count per local; `== 1` guarantees single-use.
    private_memory: bool, // False for shared memory; forbids widening scalar loads to `v128.load`.
}

impl Region<'_> {
    // Array lowering can leave a dead constant for the folded index.
    // Never remove it if any other instruction still reads its destination.
    fn word(&self, start: usize) -> Option<(Input, u32, usize)> {
        if !self.private_memory {
            return None;
        }
        let index = match &self.code[start..] {
            [I64Const(_) | I32Const(_), LocalSet(dead), ..] if self.reads[*dead as usize] == 0 => {
                start + 2
            }
            _ => start,
        };
        let [LocalGet(base), I64Load(address), LocalSet(result), ..] = self.code[index..] else {
            return None;
        };
        (self.reads[result as usize] == 1).then_some((
            Input::Word(base, address),
            result,
            index + 3,
        ))
    }

    // One term of a schoolbook product column. Both operands may already
    // reside in locals, or be adjacent independent scalar load expressions.
    fn term(&self, start: usize) -> Option<(Term, u32, usize)> {
        if let [
            LocalGet(left),
            LocalGet(right),
            I64Mul,
            LocalSet(result),
            ..,
        ] = self.code[start..]
        {
            return (self.reads[result as usize] == 1).then_some((
                Term::Product(Input::Local(left), Input::Local(right)),
                result,
                start + 4,
            ));
        }
        let (left, first, next) = self.word(start)?;
        if let Some((right, second, index)) = self.word(next)
            && let [
                LocalGet(first_use),
                LocalGet(second_use),
                I64Mul,
                LocalSet(result),
                ..,
            ] = self.code[index..]
            && first == first_use
            && second == second_use
            && self.reads[result as usize] == 1
        {
            return Some((Term::Product(left, right), result, index + 4));
        }
        Some((Term::Plain(left), first, next))
    }

    fn reduction(&self, start: usize, terms: &mut Vec<Term>) -> Option<(usize, u32, Instruction)> {
        terms.clear();
        let mut index = start;
        let mut accumulator;
        let operation;
        if let [
            LocalGet(left),
            LocalGet(right),
            ref instruction,
            LocalSet(result),
            ..,
        ] = self.code[start..]
            && vector_opcode(instruction).is_some()
        {
            terms.extend([
                Term::Plain(Input::Local(left)),
                Term::Plain(Input::Local(right)),
            ]);
            accumulator = result;
            operation = instruction;
            index += 4;
        } else {
            let (first, left, next) = self.term(start)?;
            let (second, right, combine) = self.term(next)?;
            let [
                LocalGet(first_use),
                LocalGet(second_use),
                ref instruction,
                LocalSet(result),
                ..,
            ] = self.code[combine..]
            else {
                return None;
            };
            if first_use != left || second_use != right || vector_opcode(instruction).is_none() {
                return None;
            }
            terms.extend([first, second]);
            accumulator = result;
            operation = instruction;
            index = combine + 4;
        }
        while terms.len() < MAX_TERMS && self.reads[accumulator as usize] == 1 {
            let (term, operand, combine) = if let Some(next) = self.term(index) {
                next
            } else if let [LocalGet(previous), LocalGet(right), ..] = self.code[index..]
                && previous == accumulator
            {
                (Term::Plain(Input::Local(right)), right, index)
            } else {
                break;
            };
            let [
                LocalGet(previous),
                LocalGet(next),
                ref instruction,
                LocalSet(result),
                ..,
            ] = self.code[combine..]
            else {
                break;
            };
            if previous != accumulator || next != operand || instruction != operation {
                break;
            }
            terms.push(term);
            accumulator = result;
            index = combine + 4;
        }
        (terms.len() >= 4 || matches!(terms[0], Term::Product(..)))
            .then(|| (index, accumulator, operation.clone()))
    }
}

// In a schoolbook square each off-diagonal product occurs twice in
// mirrored order. Double the half-column modulo 2^64 and include the
// central product exactly once. No carries or checks may intervene.
fn square_column(terms: &[Term], operation: &Instruction) -> bool {
    *operation == I64Add
        && terms
            .iter()
            .zip(terms.iter().rev())
            .take(terms.len() / 2)
            .all(|(first, last)| {
                matches!(
                    (first, last),
                    (Term::Product(left, right), Term::Product(other_left, other_right))
                        if (left == other_right && right == other_left)
                            || (left == other_left && right == other_right)
                )
            })
}

fn emit_square(terms: &[Term], output: &mut Vec<Instruction>) {
    let half = terms.len() / 2;
    tree(&terms[..half], &I64Add, output);
    output.extend([I64Const(1), I64Shl]);
    if !terms.len().is_multiple_of(2) {
        terms[half].emit(output);
        output.push(I64Add);
    }
}

// Pair only full-width contiguous loads from the same base. Neither
// speculative tail reads nor widening shared-memory accesses is allowed.
fn pack(terms: &mut Vec<Term>) -> bool {
    if terms.len() < 8 || !terms.len().is_multiple_of(2) {
        return false;
    }
    let Term::Plain(Input::Word(base, first)) = terms[0] else {
        return false;
    };
    for (index, term) in terms.iter().enumerate() {
        let Term::Plain(Input::Word(pointer, address)) = term else {
            return false;
        };
        if *pointer != base || first.offset.checked_add(8 * index as u64) != Some(address.offset) {
            return false;
        }
    }
    terms.truncate(terms.len() / 2);
    for (index, term) in terms.iter_mut().enumerate() {
        *term = Term::Pair(base, first.offset + 16 * index as u64);
    }
    true
}

pub(in crate::wasm::lower) fn lower_reductions(
    functions: &mut [DefinedFunction],
    types: &[FuncType],
    shared: bool,
) {
    let mut reads = Vec::new();
    let mut terms = Vec::with_capacity(MAX_TERMS);
    let mut output = Vec::new();
    for function in functions {
        let code = &function.body;
        if code.len() < 12 || !has_reduction_window(code) {
            continue;
        }
        let locals = types[function.type_idx as usize].params.len() + function.locals.len();
        reads.clear();
        reads.resize(locals, 0u8);
        for instruction in code {
            if let LocalGet(index) = instruction {
                let count = &mut reads[*index as usize];
                *count = count.saturating_add(1);
            }
        }
        let region = Region {
            code,
            reads: &reads,
            private_memory: !shared,
        };
        let mut vector_local = None;
        let mut copied = 0;
        let mut index = 0;
        output.clear();
        while index < code.len() {
            let can_start = matches!(code[index], LocalGet(_))
                || (!shared && matches!(code[index], I64Const(_) | I32Const(_)));
            if !can_start {
                index += 1;
                continue;
            }
            let Some((end, result, operation)) = region.reduction(index, &mut terms) else {
                index += 1;
                continue;
            };
            output.extend_from_slice(&code[copied..index]);
            if square_column(&terms, &operation) {
                emit_square(&terms, &mut output);
            } else if pack(&mut terms) {
                let scratch = *vector_local.get_or_insert_with(|| {
                    function.locals.push(ValType::V128);
                    locals as u32
                });
                tree(
                    &terms,
                    &simd_op(vector_opcode(&operation).unwrap()),
                    &mut output,
                );
                output.extend([
                    LocalTee(scratch),
                    simd_lane_op(SUBOP_I64X2_EXTRACT_LANE, 0),
                    LocalGet(scratch),
                    simd_lane_op(SUBOP_I64X2_EXTRACT_LANE, 1),
                    operation,
                ]);
            } else {
                tree(&terms, &operation, &mut output);
            }
            output.push(LocalSet(result));
            copied = end;
            index = end;
        }
        if copied != 0 {
            output.extend_from_slice(&code[copied..]);
            std::mem::swap(&mut function.body, &mut output);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lower(body: Vec<Instruction>, shared: bool) -> DefinedFunction {
        let mut functions = [DefinedFunction {
            type_idx: 0,
            name: None,
            locals: vec![ValType::I64; 80],
            body,
        }];
        let types = [FuncType {
            params: vec![ValType::I32],
            results: vec![ValType::I64],
        }];
        lower_reductions(&mut functions, &types, shared);
        functions.into_iter().next().unwrap()
    }

    fn words(count: u32, operation: Instruction) -> Vec<Instruction> {
        let mut code = Vec::new();
        for index in 0..count {
            let word = index + 1;
            code.extend([
                I64Const(index.into()),
                LocalSet(60 + index),
                LocalGet(0),
                I64Load(MemArg::new(1, 8 * u64::from(index))),
                LocalSet(word),
            ]);
            if index != 0 {
                code.extend([
                    LocalGet(if index == 1 { 1 } else { 30 + index - 1 }),
                    LocalGet(word),
                    operation.clone(),
                    LocalSet(30 + index),
                ]);
            }
        }
        code.extend([LocalGet(30 + count - 1), Return]);
        code
    }

    #[test]
    fn private_reduction_consumes_exact_pairs() {
        for operation in [I64Add, I64Xor, I64Or, I64And] {
            let code = words(8, operation.clone());
            let result = lower(code.clone(), false);
            assert_eq!(result.locals.last(), Some(&ValType::V128));
            for offset in [0, 16, 32, 48] {
                assert!(result.body.contains(&v128_load(offset)));
            }
            assert_eq!(
                result
                    .body
                    .iter()
                    .filter(|instruction| **instruction == operation)
                    .count(),
                1
            );
            assert_eq!(lower(code.clone(), true).body, code);
        }
    }

    #[test]
    fn holes_odd_tails_and_intervening_effects_do_not_widen() {
        let mut hole = words(8, I64Add);
        hole[3] = I64Load(MemArg::new(1, 80));
        let mut call = words(8, I64Add);
        call.insert(14, Call(1));
        let mut reused = words(8, I64Add);
        reused.splice(14..14, [LocalGet(31), Drop]);
        for code in [hole, words(9, I64Add), call, reused] {
            assert!(!lower(code, false).locals.contains(&ValType::V128));
        }
    }

    #[test]
    fn balance_four_terms_without_crossing_a_second_use() {
        let code = vec![
            LocalGet(1),
            LocalGet(2),
            I64Add,
            LocalSet(5),
            LocalGet(5),
            LocalGet(3),
            I64Add,
            LocalSet(6),
            LocalGet(6),
            LocalGet(4),
            I64Add,
            LocalSet(7),
            LocalGet(7),
            Return,
        ];
        assert_eq!(
            lower(code.clone(), false).body,
            [
                LocalGet(1),
                LocalGet(2),
                I64Add,
                LocalGet(3),
                LocalGet(4),
                I64Add,
                I64Add,
                LocalSet(7),
                LocalGet(7),
                Return
            ]
        );
        let mut shared = code;
        shared.splice(12..12, [LocalGet(5), Drop]);
        assert_eq!(lower(shared.clone(), false).body, shared);
    }

    #[test]
    fn mirror_only_matching_cross_products() {
        let code = vec![
            LocalGet(1),
            LocalGet(3),
            I64Mul,
            LocalSet(4),
            LocalGet(2),
            LocalGet(2),
            I64Mul,
            LocalSet(5),
            LocalGet(4),
            LocalGet(5),
            I64Add,
            LocalSet(6),
            LocalGet(3),
            LocalGet(1),
            I64Mul,
            LocalSet(7),
            LocalGet(6),
            LocalGet(7),
            I64Add,
            LocalSet(8),
            LocalGet(8),
            Return,
        ];
        assert_eq!(
            lower(code.clone(), false).body,
            [
                LocalGet(1),
                LocalGet(3),
                I64Mul,
                I64Const(1),
                I64Shl,
                LocalGet(2),
                LocalGet(2),
                I64Mul,
                I64Add,
                LocalSet(8),
                LocalGet(8),
                Return
            ]
        );
        let mut commuted = code.clone();
        commuted[12] = LocalGet(1);
        commuted[13] = LocalGet(3);
        assert_eq!(lower(commuted, false).body, lower(code.clone(), false).body);
        let mut different = code;
        different[13] = LocalGet(2);
        let result = lower(different, false);
        assert_eq!(
            result
                .body
                .iter()
                .filter(|instruction| **instruction == I64Mul)
                .count(),
            3
        );
    }
}
