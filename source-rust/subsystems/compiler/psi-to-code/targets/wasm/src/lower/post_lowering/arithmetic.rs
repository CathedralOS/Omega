// Post-lowering pass that inlines tiny straight-line, non-trapping `i64` policy helpers (such as limb/carry shifts) whose arguments are consumed once in stack order.
use self::Instruction::*;
use crate::wasm::codec::{BlockType, DefinedFunction, FuncType, Instruction, ValType};

struct Helpers {
    imported: u32,           // Offset between Wasm function index and `ranges` index.
    ranges: Vec<(u32, u32)>, // `(start, end)` slice into `pool`, or `Self::NONE` if not summarizable.
    pool: Vec<Instruction>, // Flat concatenated instruction pool for all summarized helper suffixes.
}

impl Helpers {
    const NONE: (u32, u32) = (u32::MAX, u32::MAX);

    fn new(imported: u32, function_count: usize) -> Self {
        Self {
            imported,
            ranges: vec![Self::NONE; function_count],
            pool: Vec::new(),
        }
    }

    fn insert(&mut self, index: usize, expression: &[Instruction]) {
        let start = self.pool.len() as u32;
        self.pool.extend_from_slice(expression);
        self.ranges[index] = (start, self.pool.len() as u32);
    }

    fn get(&self, index: u32) -> Option<&[Instruction]> {
        let &(start, end) = self
            .ranges
            .get(index.checked_sub(self.imported)? as usize)?;
        if (start, end) == Self::NONE {
            return None;
        }
        Some(&self.pool[start as usize..end as usize])
    }
}

const fn binary(instruction: &Instruction) -> bool {
    matches!(
        instruction,
        I64Add
            | I64Sub
            | I64Mul
            | I64And
            | I64Or
            | I64Xor
            | I64Shl
            | I64ShrU
            | I64ShrS
            | I64Rotl
            | I64Rotr
    )
}

fn is_summary_candidate(function: &DefinedFunction, signature: &FuncType) -> bool {
    function.body.len() <= 36
        && function.locals.len() <= 32
        && matches!(
            signature.params.as_slice(),
            [ValType::I64] | [ValType::I64, ValType::I64]
        )
        && signature.results == [ValType::I64]
}

#[derive(Default)]
struct SummaryScratch {
    locals: Vec<Option<Vec<Instruction>>>, // Symbolic expression currently held in each local; `take()` enforces single-use.
    stack: Vec<Vec<Instruction>>,          // Symbolic Wasm operand stack.
    spare: Vec<Vec<Instruction>>, // Recycled expression buffers to avoid per-function heap churn.
}

impl SummaryScratch {
    fn reset(&mut self, local_count: usize) {
        for mut expr in self.locals.drain(..).flatten() {
            expr.clear();
            self.spare.push(expr);
        }
        for mut expr in self.stack.drain(..) {
            expr.clear();
            self.spare.push(expr);
        }
        self.locals.resize(local_count, None);
    }

    fn take_expr(&mut self, instruction: Instruction) -> Vec<Instruction> {
        let mut expression = self.spare.pop().unwrap_or_default();
        expression.clear();
        expression.push(instruction);
        expression
    }

    fn recycle(&mut self, mut expression: Vec<Instruction>) {
        expression.clear();
        self.spare.push(expression);
    }
}

// Move each expression out of its local when read. A second read would
// duplicate work and is rejected. Guards may inspect a literal without
// consuming it, but only when the trap is statically unreachable.
fn summarize(
    function: &DefinedFunction,
    signature: &FuncType,
    helpers: &Helpers,
    scratch: &mut SummaryScratch,
) -> Option<Vec<Instruction>> {
    if !is_summary_candidate(function, signature) {
        return None;
    }
    let arity = signature.params.len();
    let (Return, mut code) = function.body.split_last()? else {
        return None;
    };
    scratch.reset(arity + function.locals.len());
    for index in 0..arity {
        let expr = scratch.take_expr(LocalGet(index as u32));
        scratch.locals[index] = Some(expr);
    }
    while !code.is_empty() {
        if let [
            LocalGet(count),
            I64Const(64),
            I64GeU,
            If(BlockType::Empty),
            Unreachable,
            End,
            rest @ ..,
        ] = code
        {
            let [I64Const(amount)] = scratch.locals[*count as usize].as_deref()? else {
                return None;
            };
            if !(0..64).contains(amount) {
                return None;
            }
            code = rest;
            continue;
        }
        let (instruction, rest) = code.split_first()?;
        code = rest;
        match instruction {
            LocalGet(index) => {
                let expr = scratch.locals[*index as usize].take()?;
                scratch.stack.push(expr);
            }
            LocalSet(index) => {
                let value = scratch.stack.pop()?;
                if let Some(prev) = scratch.locals[*index as usize].replace(value) {
                    scratch.recycle(prev);
                }
            }
            I64Const(_) => {
                let expr = scratch.take_expr(instruction.clone());
                scratch.stack.push(expr);
            }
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
            | I64Add
            | I64Sub
            | I64Mul
            | I64DivS
            | I64DivU
            | I64RemS
            | I64RemU
            | I64And
            | I64Or
            | I64Xor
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
            | Prefixed { .. } => {
                let operation = if let Call(index) = instruction {
                    let [primitive] = helpers.get(*index)? else {
                        return None;
                    };
                    primitive
                } else {
                    instruction
                };
                if !binary(operation) {
                    return None;
                }
                let right = scratch.stack.pop()?;
                let left = scratch.stack.last_mut()?;
                left.extend_from_slice(&right);
                left.push(operation.clone());
                scratch.recycle(right);
            }
        }
    }
    let mut expression = scratch.stack.pop()?;
    if !scratch.stack.is_empty() || expression.len() <= arity || expression.len() > arity + 4 {
        scratch.recycle(expression);
        return None;
    }
    for (index, instruction) in expression.iter().take(arity).enumerate() {
        if *instruction != LocalGet(index as u32) {
            scratch.recycle(expression);
            return None;
        }
    }
    if expression[arity..]
        .iter()
        .any(|instruction| matches!(instruction, LocalGet(_)))
    {
        scratch.recycle(expression);
        return None;
    }
    // Strip the leading `[LocalGet(0), .., LocalGet(arity - 1)]` prefix: callers already leave
    // those exact arguments on the Wasm operand stack right before `Call(index)`.
    expression.drain(..arity);
    Some(expression)
}

pub(in crate::wasm::lower) fn expose_arithmetic(
    functions: &mut [DefinedFunction],
    types: &[FuncType],
    imported: u32,
) {
    let mut helpers = Helpers::new(imported, functions.len());
    let mut scratch = SummaryScratch::default();
    // First resolve primitive policy operations. Then inspect one layer
    // of callers against that frozen table, independent of function order.
    for (index, function) in functions.iter().enumerate() {
        let signature = &types[function.type_idx as usize];
        if is_summary_candidate(function, signature)
            && !function
                .body
                .iter()
                .any(|instruction| matches!(instruction, Call(_)))
            && let Some(expression) = summarize(function, signature, &helpers, &mut scratch)
        {
            helpers.insert(index, &expression);
            scratch.recycle(expression);
        }
    }
    if helpers.pool.is_empty() {
        return;
    }
    let mut pending_ranges: Vec<(usize, u32, u32)> = Vec::new();
    let mut pending_pool: Vec<Instruction> = Vec::new();
    for (index, function) in functions.iter().enumerate() {
        let signature = &types[function.type_idx as usize];
        if is_summary_candidate(function, signature)
            && function
                .body
                .iter()
                .any(|instruction| matches!(instruction, Call(_)))
            && let Some(expression) = summarize(function, signature, &helpers, &mut scratch)
        {
            let start = pending_pool.len() as u32;
            pending_pool.extend_from_slice(&expression);
            pending_ranges.push((index, start, pending_pool.len() as u32));
            scratch.recycle(expression);
        }
    }
    if !pending_ranges.is_empty() {
        let base = helpers.pool.len() as u32;
        helpers.pool.extend(pending_pool);
        for (index, start, end) in pending_ranges {
            helpers.ranges[index] = (base + start, base + end);
        }
    }
    let mut output = Vec::new();
    for function in functions {
        let mut copied = 0;
        output.clear();
        for (position, instruction) in function.body.iter().enumerate() {
            if let Call(index) = instruction
                && let Some(expression) = helpers.get(*index)
            {
                output.extend_from_slice(&function.body[copied..position]);
                output.extend_from_slice(expression);
                copied = position + 1;
            }
        }
        if copied != 0 {
            output.extend_from_slice(&function.body[copied..]);
            std::mem::swap(&mut function.body, &mut output);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn function(type_idx: u32, body: Vec<Instruction>) -> DefinedFunction {
        DefinedFunction {
            type_idx,
            name: None,
            locals: vec![ValType::I64; 4],
            body,
        }
    }
    fn types() -> [FuncType; 2] {
        [1, 2].map(|count| FuncType {
            params: vec![ValType::I64; count],
            results: vec![ValType::I64],
        })
    }

    #[test]
    fn expose_constant_shift_through_wrapping_policy() {
        let mut definitions = [
            function(0, vec![LocalGet(0), Call(2), Return]),
            function(
                0,
                vec![
                    I64Const(36),
                    LocalSet(1),
                    LocalGet(0),
                    LocalGet(1),
                    Call(3),
                    LocalSet(2),
                    I64Const(36),
                    LocalSet(3),
                    LocalGet(3),
                    I64Const(64),
                    I64GeU,
                    If(BlockType::Empty),
                    Unreachable,
                    End,
                    LocalGet(2),
                    LocalGet(3),
                    I64ShrS,
                    Return,
                ],
            ),
            function(1, vec![LocalGet(0), LocalGet(1), I64Shl, Return]),
        ];
        expose_arithmetic(&mut definitions, &types(), 1);
        assert_eq!(
            definitions[0].body,
            [
                LocalGet(0),
                I64Const(36),
                I64Shl,
                I64Const(36),
                I64ShrS,
                Return
            ]
        );
    }

    #[test]
    fn reject_effects_traps_reordered_arguments_and_reuse() {
        for body in [
            vec![LocalGet(1), LocalGet(0), I64Sub, Return],
            vec![LocalGet(0), LocalGet(0), I64Add, Return],
            vec![LocalGet(0), LocalGet(1), I64DivU, Return],
            vec![LocalGet(0), GlobalSet(0), LocalGet(1), Return],
            vec![LocalGet(0), LocalGet(1), Call(0), Return],
            vec![
                I64Const(64),
                LocalSet(2),
                LocalGet(2),
                I64Const(64),
                I64GeU,
                If(BlockType::Empty),
                Unreachable,
                End,
                LocalGet(0),
                LocalGet(1),
                I64Shl,
                Return,
            ],
        ] {
            let mut definitions = [
                function(1, body),
                function(1, vec![LocalGet(0), LocalGet(1), Call(1), Return]),
            ];
            expose_arithmetic(&mut definitions, &types(), 1);
            assert_eq!(definitions[1].body[2], Call(1));
        }
    }

    #[test]
    fn helper_range_pool_respects_imported_offset_and_missing_entries() {
        let mut helpers = Helpers::new(2, 3);
        assert_eq!(helpers.get(0), None);
        assert_eq!(helpers.get(1), None);
        assert_eq!(helpers.get(2), None);
        assert_eq!(helpers.get(5), None);

        helpers.insert(0, &[I64Add]);
        helpers.insert(2, &[I64Const(7), I64Shl]);

        assert_eq!(helpers.get(2), Some(&[I64Add][..]));
        assert_eq!(helpers.get(3), None);
        assert_eq!(helpers.get(4), Some(&[I64Const(7), I64Shl][..]));
        assert_eq!(helpers.get(5), None);
    }
}
