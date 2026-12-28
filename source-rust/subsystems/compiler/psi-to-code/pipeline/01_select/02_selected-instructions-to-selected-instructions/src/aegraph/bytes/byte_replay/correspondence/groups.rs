// Proof family for mixed scalar regions containing a single shared literal class whose
// external inputs come from distinct producers. We rebuild the normalized term DAG (`Terms`)
// from original operands and independently established singleton words, verify the canonical
// graph (`graph::verify`), and enforce the restricted virtual-register realization
// (`placement::check`) before allowing ordinary bit-vector replay to treat the group as equal.
//
// Scope boundary: we leave isolated copy chains and equal-arm selects to `transfers.rs`,
// never consume entry-range annotations as literal equality premises, and select the proof
// family strictly from the original rows so a bad placement cannot fall back to another proof.
#[path = "groups/graph.rs"]
mod graph;
#[path = "groups/placement.rs"]
mod placement;
#[cfg(test)]
#[path = "groups/tests.rs"]
mod tests;

use super::{Check, Invalid, Premises, Row, rows};
use std::fmt::Write;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Word {
    Input(u32),       // External register without a shared literal proof.
    Bits(u64),        // Concrete 64-bit constant from a materialization or literal premise.
    Operation(usize), // Index into `Terms.0`, deduplicated by structural equality.
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Operation {
    Add,
    Subtract,
    Select(&'static str), // Condition name (`Equal`, `NotEqual`, `U64LessThan`, `U64GreaterOrEqual`).
    OrShift(u8),          // AArch64 `ORR` with left shift in 1..=63.
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Node(Operation, Word, Word);

#[derive(Default)]
struct Terms(Vec<Node>); // Hash-consed term table; `Word::Operation(i)` indexes into this vec.

impl Terms {
    fn node(&mut self, node: Node) -> Word {
        if let Some(index) = self.0.iter().position(|prior| *prior == node) {
            return Word::Operation(index);
        }
        self.0.push(node);
        Word::Operation(self.0.len() - 1)
    }

    fn mask(&self, input: Word, width: u8) -> Check<Word> {
        let mask = (1u64 << width) - 1;
        match input {
            Word::Bits(bits) => Ok(Word::Bits(bits & mask)),
            Word::Operation(index)
                if matches!(
                    self.0[index],
                    Node(Operation::Select(_),Word::Bits(left),Word::Bits(right)) if (left | right) <= mask
                ) =>
            {
                Ok(input)
            }
            Word::Input(_) | Word::Operation(_) => Err(Invalid("unknown masked input")),
        }
    }
}

#[derive(Clone, Copy)]
struct Target {
    x86: bool,
}

impl Target {
    fn literal(self, bits: u64) -> Check<u32> {
        match (self.x86, bits) {
            // MOV r32,imm32; REX.W C7 /0 imm32 (sign extended); MOVZ.
            (true, 0..=0xffff_ffff) => Ok(5),
            (true, 0xffff_ffff_8000_0000..) => Ok(7),
            (false, 0..=0xffff) => Ok(4),
            _ => Err(Invalid("unknown group literal price")),
        }
    }
    fn select(self) -> u32 {
        if self.x86 { 7 } else { 4 }
    }
    fn copy(self) -> u32 {
        if self.x86 { 3 } else { 4 }
    }
    fn subtract(self) -> u32 {
        if self.x86 { 6 } else { 4 }
    }
}

type State = Vec<(u32, Word)>;

fn lookup(state: &State, source: u32) -> Check<Word> {
    state
        .iter()
        .find_map(|&(register, word)| (register == source).then_some(word))
        .ok_or(Invalid("missing mixed input"))
}

fn literal(kind: &str) -> Option<u64> {
    kind.strip_prefix("MaterializeI64{value:Unsigned(")?
        .strip_suffix(")}")?
        .parse()
        .ok()
}

fn field(kind: &str, prefix: &str) -> Option<u8> {
    kind.strip_prefix(prefix)?.strip_suffix('}')?.parse().ok()
}

fn condition(kind: &str) -> Option<&'static str> {
    ["Equal", "NotEqual", "U64LessThan", "U64GreaterOrEqual"]
        .into_iter()
        .find(|name| kind == format!("SelectI64{{condition:{name}}}"))
}

impl Terms {
    fn operation(&mut self, target: Target, kind: &str, arguments: &[Word]) -> Check<(Word, u32)> {
        use Word::Bits;
        let unsupported = Invalid("operation outside shared literal proof");
        match (kind, arguments) {
            ("CopyI64", [source]) => Ok((*source, target.copy())),
            ("ZeroExtendU8" | "ZeroExtendU16", [source]) => {
                let width = if kind == "ZeroExtendU8" { 8 } else { 16 };
                Ok((self.mask(*source, width)?, target.copy()))
            }
            (_, []) if let Some(bits) = literal(kind) => Ok((Bits(bits), target.literal(bits)?)),
            (_, [left, right]) if let Some(test) = condition(kind) => {
                let value = if left == right {
                    *left
                } else {
                    self.node(Node(Operation::Select(test), *left, *right))
                };
                Ok((value, target.select()))
            }
            (_, [source])
                if !target.x86
                    && let Some(width @ 1..=63) = field(kind, "BitwiseAndI64Mask{width:") =>
            {
                Ok((self.mask(*source, width)?, 4))
            }
            (_, [Bits(bits)])
                if !target.x86
                    && let Some(shift @ 1..=63) = field(kind, "ShiftRightU64Immediate{shift:") =>
            {
                Ok((Bits(*bits >> shift), 4))
            }
            (_, [left, right])
                if !target.x86
                    && let Some(shift @ 1..=63) =
                        field(kind, "ShiftedAluI64{op:BitwiseOr,shift_kind:Left,shift:") =>
            {
                let value = match (*left, *right) {
                    (Bits(base), Bits(bits)) => Bits(base | (bits << shift)),
                    (_, Bits(0)) => *left,
                    _ => self.node(Node(Operation::OrShift(shift), *left, *right)),
                };
                Ok((value, 4))
            }
            // A low-register LEA with disp8 on x86. ADD/SUB with a
            // positive unshifted immediate on AArch64.
            (_, [source])
                if let Some((operation, rest)) =
                    kind.split_once("I64Immediate{immediate:Unsigned(") =>
            {
                let Some(offset @ 1..=127) = rest
                    .split_once("),obligation:")
                    .and_then(|(value, _)| value.parse::<u64>().ok())
                else {
                    return Err(unsupported);
                };
                let action = match operation {
                    "ExactAdd" => Operation::Add,
                    // An unused signed displacement may vanish with a dead result.
                    "ExactSubtract" => Operation::Subtract,
                    _ => return Err(unsupported),
                };
                Ok((self.node(Node(action, *source, Bits(offset))), 4))
            }
            (_, [Bits(0), right]) if !target.x86 && kind.starts_with("ExactAddI64{") => {
                Ok((*right, 4))
            }
            (_, [left, right]) if kind.starts_with("ExactSubtractI64{") => {
                let value = match (*left, *right) {
                    (Bits(base), Bits(bits)) => Bits(base.wrapping_sub(bits)),
                    _ => self.node(Node(Operation::Subtract, *left, *right)),
                };
                Ok((value, target.subtract()))
            }
            _ => Err(unsupported),
        }
    }

    fn evaluate(
        &mut self,
        target: Target,
        inputs: &State,
        instructions: &[Row<'_>],
        text: &str,
    ) -> Check<State> {
        let mut state = inputs.clone();
        for (instruction, record) in instructions.iter().zip(text.split_terminator(';')) {
            let arguments = instruction
                .reads
                .iter()
                .map(|&source| lookup(&state, source))
                .collect::<Check<Vec<_>>>()?;
            let (word, price) = self.operation(target, instruction.kind, &arguments)?;
            let clobbers = if target.x86 && instruction.kind.starts_with("ExactSubtractI64{") {
                "[RegisterUnitId(160)]"
            } else {
                "[]"
            };
            if instruction.bytes != Some(price)
                || record.split('~').nth(7) != Some(clobbers)
                || state.iter().any(|item| item.0 == instruction.destination)
            {
                return Err(Invalid("mixed operation cost, effect or definition"));
            }
            state.push((instruction.destination, word));
        }
        Ok(state)
    }
}

// Keep symbolic identities unless a single, independently established
// literal class explains the collision. Never consume entry annotations.
fn inputs(original: &[Row<'_>], premises: &Premises) -> State {
    let mut inputs = Vec::new();
    for &source in original.iter().flat_map(|row| &row.reads) {
        if !inputs.iter().any(|&(register, _)| register == source)
            && !original.iter().any(|row| row.destination == source)
        {
            let value = premises
                .literals
                .iter()
                .find_map(|&(register, bits, _)| (source == register).then_some(Word::Bits(bits)))
                .unwrap_or(Word::Input(source));
            inputs.push((source, value));
        }
    }
    inputs
}

fn group(inputs: &State, original: &[Row<'_>], constants: &str) -> Check<(u64, Vec<u32>)> {
    let mut result = None;
    for (index, &(_, word)) in inputs.iter().enumerate() {
        let Word::Bits(bits) = word else { continue };
        if inputs[..index].iter().any(|item| item.1 == word) {
            continue;
        }
        let mut members = inputs
            .iter()
            .filter(|item| item.1 == word)
            .map(|item| item.0)
            .collect::<Vec<_>>();
        if members.len() < 2 {
            continue;
        }
        if result.is_some() {
            return Err(Invalid("multiple mixed literal groups"));
        }
        // Seed at the first read, unless the class was already present.
        // Directly known inputs join before later derived equalities.
        let seeded = original
            .iter()
            .take_while(|row| !row.reads.contains(&members[0]))
            .any(|row| literal(row.kind) == Some(bits));
        let start = usize::from(!seeded);
        members[start..].sort_by_key(|source| {
            !constants
                .split_terminator(',')
                .any(|pair| pair == format!("{source}={bits}"))
        });
        result = Some((bits, members));
    }
    result.ok_or(Invalid("no independent literal group"))
}

pub(super) fn prove(
    witness: &str,
    width: usize,
    observation: &str,
    premises: &Premises,
) -> Check<Option<(u64, Vec<u32>)>> {
    let fields = witness.split('!').collect::<Vec<_>>();
    let ["0", live, constants, incoming, external, emitted] = fields.as_slice() else {
        return Ok(None);
    };
    let Some(target) = (match premises.flags {
        Some("RegisterUnitId(160)") => Some(Target { x86: true }),
        Some("RegisterUnitId(97)") => Some(Target { x86: false }),
        _ => None,
    }) else {
        return Ok(None);
    };
    let fields = observation.splitn(4, ' ').collect::<Vec<_>>();
    let [mode, before, after, payload] = fields.as_slice() else {
        return Err(Invalid("missing mixed prices"));
    };
    let original = rows(incoming, "0", live, premises.flags)?;
    if original.len() != width
        || !(2..=64).contains(&width)
        || premises.vector_class.is_some()
        || !original.iter().any(|row| {
            row.kind.starts_with("Exact")
                || condition(row.kind).is_some()
                || literal(row.kind).is_some()
        })
    {
        return Ok(None);
    }
    let inputs = inputs(&original, premises);
    let Ok((bits, members)) = group(&inputs, &original, constants) else {
        return Ok(None);
    };
    if !applies(&original, &members, bits) {
        return Ok(None);
    }
    let mut terms = Terms::default();
    let state = terms.evaluate(target, &inputs, &original, incoming)?;
    let mut demands = Vec::new();
    for row in &original {
        let internal = original
            .iter()
            .flat_map(|other| &other.reads)
            .filter(|&&source| source == row.destination)
            .count();
        if row.uses > internal {
            demands.push((row.destination, lookup(&state, row.destination)?))
        }
    }
    graph::verify(
        target, &terms, &inputs, &demands, &members, external, payload,
    )?;
    match (*mode, *emitted) {
        ("keep", "=") if before == after => (),
        ("rewrite", text) if super::bytes(before) > super::bytes(after) => {
            let retained = rows(text, "0", live, premises.flags)?;
            if retained.len() > width || retained.iter().any(|row| row.uses != 0) {
                return Err(Invalid("wrong mixed span"));
            }
            super::transfers::identities(&original, &retained, incoming, text)?;
            super::transfers::references(&original, &retained, incoming, text, true)?;
            let placed = terms.evaluate(target, &inputs, &retained, text)?;
            for &(register, expected) in &demands {
                if lookup(&placed, register)? != expected {
                    return Err(Invalid("changed mixed output"));
                }
            }
            placement::check(&original, &retained, &demands, &placed, &members, bits)?;
        }
        _ => return Err(Invalid("unproved mixed outcome")),
    }
    Ok(Some((bits, members)))
}

// Leave the isolated copy and equal-select cases to transfers.rs.
// Select the proof family from the original rows alone. A bad proposed
// placement cannot cause replay to fall back to a different proof.
fn applies(original: &[Row<'_>], members: &[u32], bits: u64) -> bool {
    if original.iter().any(|row| row.kind.starts_with("Exact")) {
        return true;
    }
    let first = &original[0];
    if condition(first.kind).is_some() {
        // A single shared arm with another use, or an equal pair
        // joined to masked inputs from a third producer.
        let shared = first
            .reads
            .iter()
            .filter(|source| members.contains(source))
            .count();
        return shared == 1
            || (shared == 2
                && members.len() == 3
                && original[1..].iter().any(|row| {
                    row.kind.starts_with("BitwiseAndI64Mask{")
                        && row.reads.iter().any(|source| members.contains(source))
                }));
    }
    // Materializing a shared literal before its copies can change
    // the external order when a later leaf has a direct definition.
    literal(first.kind) == Some(bits)
        && original[1..].iter().all(|row| row.kind == "CopyI64")
        && (bits != 0
            || original
                .iter()
                .flat_map(|row| &row.reads)
                .find(|source| members.contains(source))
                != members.first())
}
