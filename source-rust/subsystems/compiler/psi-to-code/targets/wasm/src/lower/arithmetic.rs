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
        let mut expr = self.spare.pop().unwrap_or_default();
        expr.clear();
        expr.push(instruction);
        expr
    }

    fn recycle(&mut self, mut expr: Vec<Instruction>) {
        expr.clear();
        self.spare.push(expr);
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
            _ => {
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

pub(super) fn expose_arithmetic(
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
