// Support pass in `wasm::lower` that rewrites complementary shift-and-OR
// sequences into native `i32`/`i64` rotate instructions after local allocation,
// preserving any checked subtraction and its trap.
use self::Instruction::*;
use crate::wasm::codec::{BlockType, DefinedFunction, FuncType, Instruction, ValType};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Left,
    Right,
    Union,
}

#[derive(Clone, Copy)]
struct Operation {
    width: u32, // Operand bit width: 32 or 64.
    kind: Kind,
}

const fn primitive(instruction: &Instruction) -> Option<Operation> {
    let (width, kind) = match instruction {
        I32Shl => (32, Kind::Left),
        I32ShrU => (32, Kind::Right),
        I32Or => (32, Kind::Union),
        I64Shl => (64, Kind::Left),
        I64ShrU => (64, Kind::Right),
        I64Or => (64, Kind::Union),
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
        | I32Xor
        | I32ShrS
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
        | I64Xor
        | I64ShrS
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
        | Prefixed { .. } => return None,
    };
    Some(Operation { width, kind })
}

// A policy helper must do exactly one operation on its two arguments.
// The two input copies must occupy distinct scratch locals.
fn helper(function: &DefinedFunction, signature: &FuncType) -> Option<Operation> {
    let [
        LocalGet(0),
        LocalSet(left),
        LocalGet(1),
        LocalSet(right),
        LocalGet(first),
        LocalGet(second),
        instruction,
        LocalSet(result),
        LocalGet(copy),
        LocalSet(output),
        LocalGet(returned),
        Return,
    ] = function.body.as_slice()
    else {
        return None;
    };
    let operation = primitive(instruction)?;
    let value_type = if operation.width == 32 {
        ValType::I32
    } else {
        ValType::I64
    };
    (signature.params == [value_type, value_type]
        && signature.results == [value_type]
        && *left >= 2
        && *right >= 2
        && left != right
        && left == first
        && right == second
        && result == copy
        && output == returned)
        .then_some(operation)
}

struct Operations {
    imported: u32, // Count of imported functions; subtracted from `Call(index)` to index `helpers`.
    helpers: Vec<Option<Operation>>, // Indexed by defined-function ordinal.
}

impl Operations {
    fn lookup(&self, instruction: &Instruction) -> Option<Operation> {
        if let Call(index) = instruction {
            return *self
                .helpers
                .get(index.checked_sub(self.imported)? as usize)?;
        }
        primitive(instruction)
    }
}

// We identify a value by its local plus the instruction that last defined it,
// so copies and later overwrites stay distinct without full SSA.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Value {
    local: u32,
    definition: usize, // 1-based index past the defining `LocalSet`/`LocalTee`; 0 means live-in to the span.
}

fn value(body: &[Instruction], local: u32) -> Value {
    let definition = body.iter().rposition(|instruction|
        matches!(instruction, LocalSet(index) | LocalTee(index) if *index == local))
        .map_or(0, |index| index + 1);
    Value { local, definition }
}

fn origin(body: &[Instruction], mut current: Value) -> Value {
    while let [prefix @ .., LocalGet(source), LocalSet(_)] = &body[..current.definition] {
        current = value(prefix, *source);
    }
    current
}

fn literal(body: &[Instruction], current: Value) -> Option<i64> {
    match &body[..origin(body, current).definition] {
        [.., I32Const(number), LocalSet(_)] => Some(i64::from(*number)),
        [.., I64Const(number), LocalSet(_)] => Some(*number),
        _ => None,
    }
}

// Wasm masks shift counts modulo the operand width. Subtracting from
// that width gives the opposite rotation even for a zero residue, where
// both shifts produce the same value and OR is idempotent.
fn complementary(body: &[Instruction], width: u32, count: Value, other: Value) -> bool {
    let limit = i64::from(width);
    if let (Some(first), Some(second)) = (literal(body, count), literal(body, other)) {
        return (1..limit).contains(&first) && second == limit - first;
    }
    let [
        prefix @ ..,
        LocalGet(base),
        LocalGet(amount),
        I32Sub | I64Sub,
        LocalSet(_),
    ] = &body[..origin(body, other).definition]
    else {
        return false;
    };
    literal(prefix, value(prefix, *base)) == Some(limit)
        && origin(prefix, value(prefix, *amount)) == origin(body, count)
}

#[derive(Clone, Copy)]
struct Shift {
    start: usize, // Offset within the straight-line region of the 4-instruction shift sequence.
    source: Value,
    count: Value,
    kind: Kind,
}

fn shift(body: &[Instruction], result: u32, width: u32, operations: &Operations) -> Option<Shift> {
    let [
        prefix @ ..,
        LocalGet(source),
        LocalGet(count),
        instruction,
        LocalSet(_),
    ] = &body[..value(body, result).definition]
    else {
        return None;
    };
    let operation = operations.lookup(instruction)?;
    (operation.width == width && operation.kind != Kind::Union).then(|| Shift {
        start: prefix.len(),
        source: value(prefix, *source),
        count: value(prefix, *count),
        kind: operation.kind,
    })
}

// No branches can enter the middle of a match. A checked arithmetic
// guard has one continuing path and cannot modify locals on that path.
fn straight_line(body: &[Instruction]) -> &[Instruction] {
    let mut start = body.len();
    // Bound the work per OR, allowing room for copies and a checked count.
    let lower = start.saturating_sub(48);
    while start > lower {
        match &body[..start] {
            [.., If(BlockType::Empty), Unreachable, End] => start -= 3,
            [
                ..,
                Block(_)
                | Loop(_)
                | If(_)
                | Else
                | End
                | Br(_)
                | BrIf(_)
                | BrTable { .. }
                | Return
                | ReturnCall(_)
                | ReturnCallIndirect { .. }
                | Unreachable,
            ] => break,
            _ => start -= 1,
        }
    }
    &body[start..]
}

fn select(
    body: &[Instruction],
    width: u32,
    first: u32,
    second: u32,
    operations: &Operations,
) -> Option<(Shift, Shift, Instruction)> {
    let left = shift(body, first, width, operations)?;
    let right = shift(body, second, width, operations)?;
    if left.kind == right.kind
        || left.source != right.source
        || value(body, left.source.local) != left.source
    {
        return None;
    }
    for (direct, other) in [(left, right), (right, left)] {
        if value(body, direct.count.local) != direct.count
            || !complementary(body, width, direct.count, other.count)
        {
            continue;
        }
        let instruction = match (width, direct.kind) {
            (32, Kind::Left) => I32Rotl,
            (32, Kind::Right) => I32Rotr,
            (64, Kind::Left) => I64Rotl,
            (64, Kind::Right) => I64Rotr,
            _ => return None,
        };
        return Some((direct, other, instruction));
    }
    None
}

pub(in crate::wasm::lower) fn select_rotates(
    functions: &mut [DefinedFunction],
    types: &[FuncType],
    imported: u32,
) {
    let operations = Operations {
        imported,
        helpers: functions
            .iter()
            .map(|function| helper(function, &types[function.type_idx as usize]))
            .collect(),
    };
    let mut reads: Vec<u8> = Vec::new();
    let mut removed_starts: Vec<usize> = Vec::new();
    for function in functions {
        let body = &mut function.body;
        if !body.windows(3).any(|window| {
            matches!(window, [LocalGet(_), LocalGet(_), _])
                && operations
                    .lookup(&window[2])
                    .is_some_and(|operation| operation.kind == Kind::Union)
        }) {
            continue;
        }
        // Only erase shifts whose sole read is the matched OR. The
        // straight-line check ensures each write reaches that read.
        let local_count = types[function.type_idx as usize].params.len() + function.locals.len();
        reads.clear();
        reads.resize(local_count, 0);
        for instruction in body.iter() {
            if let LocalGet(local) = instruction {
                let slot = &mut reads[*local as usize];
                *slot = slot.saturating_add(1);
            }
        }
        removed_starts.clear();
        for index in 2..body.len() {
            let Some(Operation {
                width,
                kind: Kind::Union,
            }) = operations.lookup(&body[index])
            else {
                continue;
            };
            let [LocalGet(first), LocalGet(second)] = body[index - 2..index] else {
                continue;
            };
            if reads[first as usize] != 1 || reads[second as usize] != 1 {
                continue;
            }
            let region = straight_line(&body[..index - 2]);
            let Some((direct, other, instruction)) =
                select(region, width, first, second, &operations)
            else {
                continue;
            };
            let offset = index - 2 - region.len();
            removed_starts.push(offset + direct.start);
            removed_starts.push(offset + other.start);
            body[index - 2] = LocalGet(direct.source.local);
            body[index - 1] = LocalGet(direct.count.local);
            body[index] = instruction;
        }
        if !removed_starts.is_empty() {
            removed_starts.sort_unstable();
            let mut cursor = 0usize;
            let mut index = 0usize;
            body.retain(|_| {
                while cursor < removed_starts.len() && index >= removed_starts[cursor] + 4 {
                    cursor += 1;
                }
                let keep = cursor >= removed_starts.len() || index < removed_starts[cursor];
                index += 1;
                keep
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn function(body: Vec<Instruction>, value_type: ValType) -> DefinedFunction {
        DefinedFunction {
            type_idx: 0,
            name: None,
            locals: vec![value_type; 8],
            body,
        }
    }

    fn signature(value_type: ValType) -> FuncType {
        FuncType {
            params: vec![value_type, value_type],
            results: vec![value_type],
        }
    }

    fn policy(instruction: Instruction) -> DefinedFunction {
        function(
            vec![
                LocalGet(0),
                LocalSet(2),
                LocalGet(1),
                LocalSet(3),
                LocalGet(2),
                LocalGet(3),
                instruction,
                LocalSet(4),
                LocalGet(4),
                LocalSet(5),
                LocalGet(5),
                Return,
            ],
            ValType::I64,
        )
    }

    fn checked() -> Vec<DefinedFunction> {
        vec![
            policy(I64ShrU),
            policy(I64Shl),
            policy(I64Or),
            function(
                vec![
                    LocalGet(1),
                    LocalSet(2),
                    LocalGet(0),
                    LocalGet(2),
                    Call(1),
                    LocalSet(3),
                    I64Const(64),
                    LocalSet(4),
                    LocalGet(4),
                    LocalGet(1),
                    I64LtU,
                    If(BlockType::Empty),
                    Unreachable,
                    End,
                    LocalGet(4),
                    LocalGet(1),
                    I64Sub,
                    LocalSet(5),
                    LocalGet(5),
                    LocalSet(6),
                    LocalGet(0),
                    LocalGet(6),
                    Call(2),
                    LocalSet(7),
                    LocalGet(3),
                    LocalGet(7),
                    Call(3),
                    Return,
                ],
                ValType::I64,
            ),
        ]
    }

    #[test]
    fn wrapping_helpers_keep_checked_subtraction_and_import_offset() {
        let mut functions = checked();
        let mut expected = functions[3].body.clone();
        expected.splice(20..27, [LocalGet(0), LocalGet(2), I64Rotr]);
        expected.drain(2..6);
        select_rotates(&mut functions, &[signature(ValType::I64)], 1);
        assert_eq!(functions[3].body, expected);
    }

    #[test]
    fn constant_shifts_in_either_order() {
        for count in 1..32 {
            for reverse in [false, true] {
                let (first, second, rotation) = if reverse {
                    (5, 4, I32Rotr)
                } else {
                    (4, 5, I32Rotl)
                };
                let mut functions = [function(
                    vec![
                        I32Const(count),
                        LocalSet(2),
                        I32Const(32 - count),
                        LocalSet(3),
                        LocalGet(0),
                        LocalGet(2),
                        I32Shl,
                        LocalSet(4),
                        LocalGet(0),
                        LocalGet(3),
                        I32ShrU,
                        LocalSet(5),
                        LocalGet(first),
                        LocalGet(second),
                        I32Or,
                        Return,
                    ],
                    ValType::I32,
                )];
                select_rotates(&mut functions, &[signature(ValType::I32)], 0);
                assert_eq!(
                    &functions[0].body[4..],
                    &[LocalGet(0), LocalGet(first - 2), rotation, Return]
                );
            }
        }
    }

    #[test]
    fn constant_policy_counts_must_be_complementary() {
        for (other, expected) in [(57, true), (56, false), (58, false)] {
            let mut functions = checked();
            let body = &mut functions[3].body;
            body.splice(6..20, [I64Const(other), LocalSet(6)]);
            body[0] = I64Const(7);
            let original = functions.clone();
            select_rotates(&mut functions, &[signature(ValType::I64)], 1);
            if expected {
                assert_eq!(
                    &functions[3].body[4..],
                    &[LocalGet(0), LocalGet(2), I64Rotr, Return]
                );
            } else {
                assert_eq!(functions, original);
            }
        }
    }

    #[test]
    fn reject_unsafe_matches() {
        for change in 0..9 {
            let mut functions = checked();
            match change {
                0 => functions[0].body[6] = I64ShrS,
                1 => functions[3].body[6] = I64Const(63),
                2 => functions[3].body[20] = LocalGet(1),
                3 => functions[3].body[4] = Call(0),
                4 => functions[0].body.insert(0, Nop),
                5 => functions[3]
                    .body
                    .splice(20..20, [LocalGet(3), Drop])
                    .for_each(drop),
                6 => functions[3]
                    .body
                    .splice(20..20, [I64Const(0), LocalSet(0)])
                    .for_each(drop),
                7 => functions[3]
                    .body
                    .splice(20..20, [Block(BlockType::Empty), End])
                    .for_each(drop),
                _ => functions[3]
                    .body
                    .splice(20..20, [I64Const(1), LocalSet(2)])
                    .for_each(drop),
            }
            let original = functions.clone();
            select_rotates(&mut functions, &[signature(ValType::I64)], 1);
            assert_eq!(functions, original, "case {change}");
        }
    }
}
