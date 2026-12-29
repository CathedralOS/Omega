// Independent semantic and cost correspondence verifier for captured pure regions.
// Given a witness (incoming rows, external leaf bindings, emitted rows) and externally
// supplied `Premises` (known literals, carrier bounds, entry ranges, flag unit, vector
// bank), we symbolically execute the original instructions, every alternative in the
// serialized e-graph, and the retained instructions in `values::Algebra`. We also check
// exact-arithmetic proof tokens (`facts`), target-specific shift/binary/select pricing
// and flag clobbers (`binary`, `shifts`), overlapping output-vs-input lifetimes, and
// specialized proof families for shared-literal groups (`groups`), copy transfers
// (`transfers`), packed 128-bit regions (`packed`), and Lean kernel export (`copy_kernel`,
// `word_kernel`).
//
// Scope boundary: inputs, use counts, literal producers, and ranges are strictly premises
// supplied by the enclosing site inventory—never inferred from the graph under test. Any
// operation outside our modeled scalar/packed subset fails closed with `Unsupported` or
// `Invalid` rather than assuming equivalence.
#[path = "correspondence/binary.rs"]
mod binary;
#[path = "correspondence/copy_kernel.rs"]
pub(crate) mod copy_kernel;
#[path = "correspondence/facts.rs"]
mod facts;
#[path = "correspondence/groups.rs"]
mod groups;
#[path = "correspondence/packed.rs"]
mod packed;
#[path = "correspondence/shifts.rs"]
mod shifts;
#[cfg(test)]
#[path = "correspondence/tests.rs"]
mod tests;
#[path = "correspondence/transfers.rs"]
pub(crate) mod transfers;
#[path = "correspondence/values.rs"]
mod values;
#[path = "correspondence/word_kernel.rs"]
mod word_kernel;

use super::{Graph, bytes, graph};
use values::{Algebra, Value};

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Failure {
    Invalid(&'static str), // Concrete soundness, pricing, or structural violation.
    Unsupported,           // Outside the modeled subset; neither proves nor refutes the region.
}
use Failure::{Invalid, Unsupported};
type Check<ValueType> = Result<ValueType, Failure>;

struct Row<'row> {
    kind: &'row str,    // Serialized `SelectedInstructionKind` debug name.
    reads: Vec<u32>,    // Source virtual registers in operand order.
    destination: u32,   // Single defined virtual register (last operand in the row).
    uses: usize,        // Pre-pass use count on incoming rows; must be 0 on emitted rows.
    bytes: Option<u32>, // Observed encoded byte length, if known.
}

// Check the low-register cost model independently for literals that
// need only a zero-extending MOV r32,imm32 or a single MOVZ halfword.
// Larger constants need a separate encoding proof.
fn small_literal_bytes(flags: Option<&str>, bits: u64) -> Option<u32> {
    match flags {
        Some("RegisterUnitId(160)") if u32::try_from(bits).is_ok() => Some(5),
        Some("RegisterUnitId(97)") if u16::try_from(bits).is_ok() => Some(4),
        _ => None,
    }
}

// Independent scalar pricing for low registers. The latency is the
// selector's modeled weight. It does not measure hardware execution.
fn scalar_literal_cost(flags: Option<&str>, bits: u64) -> Option<(u32, &'static str)> {
    if let Some(bytes) = small_literal_bytes(flags, bits) {
        return Some((bytes, "1"));
    }
    match flags {
        // REX.W C7 /0 imm32 sign extends. All remaining words need
        // REX.W B8+rd imm64. Neither form changes the flags.
        Some("RegisterUnitId(160)") if bits >= 0xffff_ffff_8000_0000 => Some((7, "1")),
        Some("RegisterUnitId(160)") => Some((10, "2")),
        _ => None,
    }
}

fn literal_word(kind: &str) -> Option<u64> {
    let value = kind.strip_suffix(")}")?;
    if let Some(bits) = value.strip_prefix("MaterializeI64{value:Unsigned(") {
        bits.parse().ok()
    } else {
        value
            .strip_prefix("MaterializeI64{value:Signed(")?
            .parse::<i64>()
            .ok()
            .map(|signed| signed as u64)
    }
}

fn check_leaf_actions(region: &Graph, premises: &Premises) -> Check<()> {
    let flags = premises.flags;
    for choice in region.classes.iter().flatten() {
        let (name, latency) = choice
            .name
            .split_once('~')
            .ok_or(Invalid("malformed action"))?;
        if name.starts_with("Select{") {
            let (price, weight) = match flags {
                Some("RegisterUnitId(97)") => (4, "1"),
                Some("RegisterUnitId(160)") => (7, "2"),
                _ => return Err(Unsupported),
            };
            if choice.bytes != Some(price) || latency != weight || choice.children.len() != 2 {
                return Err(Invalid("select action price or arity"));
            }
        }
        if name == "input" && latency != "0" {
            return Err(Invalid("input latency"));
        }
        if let Some(bits) = name
            .strip_prefix("Const(")
            .and_then(|value| value.strip_suffix(')'))
            .and_then(|value| value.parse::<u64>().ok())
            && let Some((price, weight)) = scalar_literal_cost(flags, bits)
            && (choice.bytes != Some(price) || latency != weight || !choice.children.is_empty())
        {
            return Err(Invalid("literal action"));
        }
    }
    Ok(())
}

// When a binary operation uses two distinct registers that are copies
// of one literal, a shared operand class still needs BOTH leaves. Bind
// them in source order. Equal bits cannot reveal a missing alternative.
fn check_shared_operands(
    original: &[Row<'_>],
    premises: &Premises,
    region: &Graph,
    leaves: &[(u32, usize)],
) -> Check<()> {
    let [row] = original else {
        return Ok(());
    };
    let [first, second] = row.reads.as_slice() else {
        return Ok(());
    };
    if first == second || row.uses == 0 {
        return Ok(());
    }
    let producer = |source| {
        premises
            .literals
            .iter()
            .find_map(|&(number, bits, producer)| (number == source).then_some((bits, producer)))
    };
    let Some((bits, source)) = producer(*first) else {
        return Ok(());
    };
    if producer(*second) != Some((bits, source)) {
        return Ok(());
    }
    let Some(&root) = region.roots.first() else {
        return Err(Invalid("missing binary result"));
    };
    for action in region
        .classes
        .get(root)
        .ok_or(Invalid("missing binary class"))?
    {
        let [left, right] = action.children.as_slice() else {
            continue;
        };
        if left != right {
            continue;
        }
        let forms = region
            .classes
            .get(*left)
            .ok_or(Invalid("missing operand class"))?;
        if leaves != [(*first, 0), (*second, 0)]
            || forms
                .iter()
                .filter(|form| form.name.as_ref() == "input~0")
                .count()
                != 2
            || scalar_literal_cost(premises.flags, bits).is_some_and(|(_, latency)| {
                !forms
                    .iter()
                    .any(|form| form.name.as_ref() == format!("Const({bits})~{latency}"))
            })
        {
            return Err(Invalid("incomplete shared operand alternatives"));
        }
    }
    Ok(())
}

fn units(text: &str) -> Check<Vec<u32>> {
    text.strip_prefix('[')
        .and_then(|text| text.strip_suffix(']'))
        .ok_or(Unsupported)?
        .split_terminator(',')
        .map(|unit| {
            unit.strip_prefix("RegisterUnitId(")
                .and_then(|unit| unit.strip_suffix(')'))
                .and_then(|unit| unit.parse().ok())
                .ok_or(Unsupported)
        })
        .collect()
}

fn rows<'row>(
    text: &'row str,
    class: &str,
    live: &str,
    flags: Option<&str>,
) -> Check<Vec<Row<'row>>> {
    let mut result = Vec::new();
    for row in text.split_terminator(';') {
        let fields = row.split('~').collect::<Vec<_>>();
        let [
            _,
            kind,
            registers,
            uses,
            cost,
            implicit,
            definitions,
            clobbers,
            _,
        ] = fields.as_slice()
        else {
            return Err(Invalid("malformed instruction"));
        };
        if kind.starts_with("MaterializeI64{") {
            if *implicit != "[]" || *definitions != "[]" || *clobbers != "[]" {
                return Err(Invalid("literal effects"));
            }
            if let Some(bits) = literal_word(kind)
                && let Some((price, _)) = scalar_literal_cost(flags, bits)
                && bytes(cost) != Some(price)
            {
                return Err(Invalid("literal instruction cost"));
            }
        }
        binary::effects(kind, flags, clobbers)?;
        shifts::instruction(kind, flags, bytes(cost), clobbers)?;
        let transformed = kind.starts_with("SelectTransformedI64{");
        if transformed
            && (flags != Some("RegisterUnitId(97)") || bytes(cost) != Some(4) || class != "0")
        {
            return Err(Invalid("transformed select target or price"));
        }
        if transformed || kind.starts_with("SelectI64{") {
            let flags = flags.ok_or(Unsupported)?;
            let (flag, price) = match flags {
                "RegisterUnitId(97)" => (97, 4),
                "RegisterUnitId(160)" => (160, 7),
                _ => return Err(Unsupported),
            };
            if *implicit != format!("[{flags}]")
                || *clobbers != "[]"
                || !units(live)?.contains(&flag)
                || bytes(cost) != Some(price)
            {
                return Err(Invalid("wrong flag input"));
            }
        } else if *implicit != "[]" {
            return Err(Unsupported);
        }
        if *definitions != "[]" {
            return Err(Unsupported);
        }
        if *clobbers != "[]" {
            let used = units(live)?;
            if units(clobbers)?.iter().any(|unit| used.contains(unit)) {
                return Err(Unsupported);
            }
        }
        let mut operands = registers.split_terminator(',');
        let register = |operand: &str, access| {
            let mut fields = operand.split('.');
            let number = fields
                .next()
                .unwrap()
                .parse()
                .map_err(|_| Invalid("bad register"))?;
            if fields.next() != Some(class) {
                return Err(Unsupported);
            }
            if fields.next() != Some(access) || fields.next().is_some() {
                return Err(Invalid("wrong operand role"));
            }
            Ok(number)
        };
        let destination = register(
            operands.next_back().ok_or(Invalid("missing definition"))?,
            "Def",
        )?;
        let reads = operands
            .map(|operand| register(operand, "Use"))
            .collect::<Check<Vec<_>>>()?;
        result.push(Row {
            kind,
            reads,
            destination,
            uses: uses.parse().map_err(|_| Invalid("bad use count"))?,
            bytes: bytes(cost),
        });
    }
    Ok(result)
}

type State = Vec<(u32, Value)>;

fn read(state: &State, register: u32) -> Check<Value> {
    state
        .iter()
        .find(|(number, _)| *number == register)
        .map(|(_, value)| value.clone())
        .ok_or(Invalid("unknown operand"))
}

fn execute(
    algebra: &mut Algebra,
    inputs: &State,
    instructions: &[Row<'_>],
    price: &str,
    proofs: &mut Vec<facts::Fact>,
) -> Check<State> {
    let mut state = inputs.clone();
    let mut total = 0u32;
    for row in instructions {
        total = total
            .checked_add(row.bytes.ok_or(Unsupported)?)
            .ok_or(Invalid("byte overflow"))?;
        if state.iter().any(|(number, _)| *number == row.destination) {
            return Err(Invalid("multiple definitions"));
        }
        let arguments = row
            .reads
            .iter()
            .map(|&source| read(&state, source))
            .collect::<Check<Vec<_>>>()?;
        if row.kind == "PackedCopy128Reg"
            && let [source] = arguments.as_slice()
        {
            state.push((row.destination, source.clone()));
            continue;
        }
        if row.kind == "PackedMaterializeZero" && arguments.is_empty() {
            state.push((row.destination, algebra.vector_zero()));
            continue;
        }
        if row.kind.starts_with("ImageAddress{") && row.kind.ends_with('}') && arguments.is_empty()
        {
            state.push((row.destination, algebra.image_address(row.kind)));
            continue;
        }
        if row.kind == "ByteViewAddress"
            && let [base, offset] = arguments.as_slice()
        {
            state.push((
                row.destination,
                algebra.byte_view_address(base.clone(), offset.clone()),
            ));
            continue;
        }
        if !row.kind.contains("I64")
            && !row.kind.starts_with("ZeroExtend")
            && !row.kind.starts_with("SignExtend")
            && !row.kind.starts_with("ShiftRightU64Immediate")
            && !row.kind.starts_with("ExtractBitsU64{")
        {
            return Err(Unsupported);
        }
        let value = if row.kind.starts_with("Exact") {
            let fact = facts::decode(row.kind, arguments)?;
            let value = fact.evaluate(algebra)?;
            proofs.push(fact);
            value
        } else {
            algebra.apply(row.kind, &arguments)?
        };
        state.push((row.destination, value));
    }
    if bytes(price) != Some(total) {
        return Err(Invalid("row byte total"));
    }
    Ok(state)
}

fn evaluate(
    algebra: &mut Algebra,
    graph: &Graph,
    inputs: &State,
    leaves: &[(u32, usize)],
    cutoffs: &str,
) -> Check<Vec<Value>> {
    // Bind external occurrences in serialization order, not evaluation order.
    let mut sources = Vec::new();
    let mut cutoffs = cutoffs.split(',');
    if cutoffs.next() != Some("") {
        return Err(Invalid("malformed cutoffs"));
    }
    let mut leaves = leaves.iter();
    for choices in &graph.classes {
        let mut source = None;
        for choice in choices {
            if choice.name.starts_with("input~") || choice.name.as_ref() == "vector~0" {
                if !choice.children.is_empty() {
                    return Err(Invalid("input has children"));
                }
                let &(register, expected) =
                    leaves.next().ok_or(Invalid("missing input identity"))?;
                if cutoffs.next().and_then(|count| count.parse().ok()) != Some(expected) {
                    return Err(Invalid("wrong last use"));
                }
                let value = read(inputs, register)?;
                if source
                    .replace(value.clone())
                    .is_some_and(|prior| prior != value)
                {
                    return Err(Invalid("distinct external operands"));
                }
            }
        }
        sources.push(source);
    }
    if leaves.next().is_some() || cutoffs.next().is_some() {
        return Err(Invalid("surplus input identity"));
    }
    let mut values: Vec<Option<Value>> = vec![None; graph.classes.len()];
    let mut remaining = values.len();
    while remaining != 0 {
        let before = remaining;
        for (index, choices) in graph.classes.iter().enumerate() {
            if values[index].is_some()
                || choices
                    .iter()
                    .flat_map(|choice| &choice.children)
                    .any(|&child| values.get(child).is_none_or(Option::is_none))
            {
                continue;
            }
            let mut result = sources[index].clone();
            for choice in choices {
                let (name, _) = choice.name.split_once('~').unwrap();
                if matches!(name, "input" | "vector") {
                    continue;
                }
                let arguments = choice
                    .children
                    .iter()
                    .map(|&child| values[child].clone().unwrap())
                    .collect::<Vec<_>>();
                if ((name.contains("I64") || name.contains("U64"))
                    && !name.starts_with("Select{transform:"))
                    || name.starts_with("ZeroExtend")
                    || name.starts_with("SignExtend")
                {
                    return Err(Unsupported);
                }
                let value = if name == "VecZero" && arguments.is_empty() {
                    algebra.vector_zero()
                } else if let Some(inner) = name
                    .strip_prefix("Gpr(")
                    .and_then(|rest| rest.strip_suffix(')'))
                {
                    if inner.starts_with("ImageAddress{")
                        && inner.ends_with('}')
                        && arguments.is_empty()
                    {
                        algebra.image_address(inner)
                    } else if inner == "ByteViewAddress"
                        && let [base, offset] = arguments.as_slice()
                    {
                        algebra.byte_view_address(base.clone(), offset.clone())
                    } else {
                        return Err(Unsupported);
                    }
                } else {
                    algebra.apply(name, &arguments)?
                };
                if result
                    .replace(value.clone())
                    .is_some_and(|prior| prior != value)
                {
                    return Err(Invalid("alternative differs"));
                }
            }
            values[index] = Some(result.ok_or(Invalid("empty class"))?);
            remaining -= 1;
        }
        if remaining == before {
            return Err(Invalid("unresolved dependency"));
        }
    }
    Ok(values.into_iter().map(Option::unwrap).collect())
}

#[cfg(test)]
fn check(witness: &str, width: usize, observation: &str) -> Check<()> {
    check_evidence(witness, width, observation).map(|_| ())
}

#[cfg(test)]
pub(crate) fn check_evidence(witness: &str, width: usize, observation: &str) -> Check<[usize; 4]> {
    verify(witness, width, observation, &Premises::default(), false)
}

#[derive(Clone, Copy)]
pub(crate) enum ExactCarrier {
    Unknown,                               // Carrier cannot justify erasing an exact obligation.
    Fixed,                       // Fixed integer carrier; safe whenever operands fit 0..=127.
    UnsignedWord { floor: u64 }, // Proved lower bound on an unsigned 64-bit minuend.
    UnsignedSum { left: u64, right: u64 }, // Proved upper bounds on two unsigned 64-bit addends.
    UnsignedIncrement { headroom: u64 }, // Proved distance below `u64::MAX` for an unsigned addend.
}

#[derive(Default)]
pub(crate) struct Premises {
    pub(crate) exact_origins: Vec<usize>, // Producer-supplied origin index per retained exact row.
    pub(crate) exact_inputs: usize,       // Count of `Exact*` rows in the incoming region.
    pub(crate) exact_carriers: Vec<ExactCarrier>, // One entry per original exact occurrence, before matching survivors.
    pub(crate) literals: Vec<(u32, u64, usize)>, // (input_reg, literal_bits, unique_producer_before_copies).
    pub(crate) carriers: Vec<(u32, i128, i128)>, // (input_reg, low, high) proved from selected operations alone.
    pub(crate) entries: Vec<(u32, i128, i128)>, // (input_reg, low, high) from entry-parameter ranges; opt-in only.
    pub(crate) flags: Option<&'static str>, // Target flags unit (`RegisterUnitId(160)` x86, `97` ARM64).
    pub(crate) vector_class: Option<u16>, // Verified 128-bit vector register class, if packed rows exist.
}

// A kept copy list is unchanged instruction for instruction. Its graph
// can merge equal values from distinct producers. Rebuild the complete
// leaf order and root membership from the original reads before comparing
// their bits. Never apply this rule to a replacement instruction.
fn verify_kept_copies(
    original: &[Row<'_>],
    demands: &[(u32, usize)],
    constants: &str,
    external: &str,
    payload: &str,
    premises: &Premises,
    inputs: &mut State,
) -> Check<()> {
    if original.len() < 2
        || original.iter().any(|row| {
            !(row.kind == "CopyI64" && row.reads.len() == 1
                || row.kind.starts_with("MaterializeI64{value:") && row.reads.is_empty())
        })
    {
        return Ok(());
    }
    let literal = |register| {
        premises
            .literals
            .iter()
            .find_map(|&(source, bits, _)| (source == register).then_some(bits))
            .or_else(|| {
                premises.carriers.iter().find_map(|&(source, low, high)| {
                    (source == register && low == high).then_some(low as u64)
                })
            })
    };
    let (proposal, key) = payload
        .split_once(' ')
        .ok_or(Invalid("missing copy graph"))?;
    let parsed = graph(key);
    let leaf_count = |choices: &[super::Choice]| {
        choices
            .iter()
            .filter(|choice| choice.name.starts_with("input~"))
            .count()
    };
    if !parsed.classes.iter().any(|choices| leaf_count(choices) > 1) {
        return Ok(());
    }
    #[derive(Clone, Copy, PartialEq)]
    enum Origin {
        Input(u32),
        Literal(u64),
    }
    let origin = |source| literal(source).map_or(Origin::Input(source), Origin::Literal);
    let mut state: Vec<_> = inputs
        .iter()
        .map(|&(source, _)| (source, origin(source)))
        .collect();
    let mut groups: Vec<(Origin, Vec<u32>)> = Vec::new();
    let mut roots = Vec::new();
    for (position, row) in original.iter().enumerate() {
        let value = if let [source] = row.reads.as_slice() {
            state
                .iter()
                .find(|item| item.0 == *source)
                .ok_or(Invalid("forward copy read"))?
                .1
        } else {
            let bits = literal_word(row.kind).ok_or(Invalid("malformed copy literal"))?;
            Origin::Literal(bits)
        };
        state.push((row.destination, value));
        if !demands.iter().any(|&(_, output)| position == output) {
            continue;
        }
        let index = groups
            .iter()
            .position(|item| item.0 == value)
            .unwrap_or(groups.len());
        if index == groups.len() {
            groups.push((value, Vec::new()));
        }
        roots.push(index);
    }
    // Direct materializations are known at insertion. A copy that
    // proves the same value only at saturation joins the direct leaves
    // later. Within each group preserve the original first-read order.
    let direct: Vec<u32> = constants
        .split_terminator(',')
        .filter_map(|entry| entry.split_once('=')?.0.parse().ok())
        .collect();
    for &(source, _) in inputs.iter() {
        let value = origin(source);
        let Some((_, members)) = groups.iter_mut().find(|item| item.0 == value) else {
            return Err(Invalid("undemanded copy input"));
        };
        members.push(source);
    }
    for (_, members) in &mut groups {
        if members
            .first()
            .is_some_and(|source| direct.contains(source))
        {
            members.sort_by_key(|source| !direct.contains(source));
        }
    }
    if parsed.roots != roots || parsed.classes.len() != groups.len() {
        return Err(Invalid("copy root identities"));
    }
    let expected: Vec<_> = groups
        .iter()
        .flat_map(|item| &item.1)
        .map(u32::to_string)
        .collect();
    if external
        .split_terminator(',')
        .ne(expected.iter().map(String::as_str))
    {
        return Err(Invalid("copy source order"));
    }
    let picks = proposal
        .split_once('/')
        .ok_or(Invalid("missing copy picks"))?
        .0
        .split(',')
        .collect::<Vec<_>>();
    if picks.len() != groups.len() {
        return Err(Invalid("wrong copy pick count"));
    }
    for (((origin, members), choices), pick) in groups.iter().zip(&parsed.classes).zip(picks) {
        if members.len() > 1 {
            let Origin::Literal(bits) = origin else {
                return Err(Invalid("unknown copy literal"));
            };
            let (price, latency) = scalar_literal_cost(premises.flags, *bits)
                .ok_or(Invalid("unproved copy literal cost"))?;
            if pick != "1"
                || choices.first().is_none_or(|choice| {
                    choice.name.as_ref() != format!("Const({bits})~{latency}")
                        || choice.bytes != Some(price)
                })
                || choices[1..]
                    .iter()
                    .any(|choice| choice.name.as_ref() != "input~0" || choice.bytes != Some(0))
            {
                return Err(Invalid("wrong copy pick or literal"));
            }
        }
        if choices.iter().any(|choice| {
            !choice.children.is_empty()
                || !(choice.name.starts_with("input~") || choice.name.starts_with("Const("))
        }) || leaf_count(choices) != members.len()
            || (members.len() > 1 && choices.len() != members.len() + 1)
        {
            return Err(Invalid("copy class membership"));
        }
    }
    for (source, value) in inputs {
        if let Some(bits) = literal(*source) {
            *value = Value::literal(bits);
        }
    }
    Ok(())
}

pub(crate) fn verify(
    witness: &str,
    width: usize,
    observation: &str,
    premises: &Premises,
    use_parameter_ranges: bool,
) -> Check<[usize; 4]> {
    let result = verify_with_transfers(
        witness,
        width,
        observation,
        premises,
        use_parameter_ranges,
        None,
    );
    if !use_parameter_ranges
        && result == Err(Invalid("distinct external operands"))
        && let Some((bits, sources)) = groups::prove(witness, width, observation, premises)?
    {
        return verify_with_transfers(
            witness,
            width,
            observation,
            premises,
            false,
            Some((bits, &sources)),
        );
    }
    result
}

fn verify_with_transfers(
    witness: &str,
    width: usize,
    observation: &str,
    premises: &Premises,
    use_parameter_ranges: bool,
    authorized: Option<(u64, &[u32])>,
) -> Check<[usize; 4]> {
    let fields = witness.split('!').collect::<Vec<_>>();
    let [class, live, constants, incoming, external, emitted] = fields.as_slice() else {
        return Err(Invalid("missing witness fields"));
    };
    let fields = observation.splitn(4, ' ').collect::<Vec<_>>();
    let [mode, before, after, payload] = fields.as_slice() else {
        return Err(Invalid("bad observation"));
    };
    if *mode == "joined" || *payload == "uncaptured" || width > 256 {
        return Err(Unsupported);
    }
    if let Some(vector_class) = premises.vector_class
        && !packed::isolated::applies(incoming)
    {
        return packed::verify(vector_class, witness, width, observation);
    }
    let parse = |text| match premises.vector_class {
        Some(vector) => packed::isolated::read(text, class, vector, live, premises.flags),
        None => {
            let sequence = rows(text, class, live, premises.flags)?;
            if sequence.iter().any(|row| row.kind.starts_with("Packed")) {
                return Err(Invalid("packed operation without a verified vector bank"));
            }
            Ok(sequence)
        }
    };
    // Each select must read the incoming flag unit. The row parser
    // rejects implicit definitions and every clobber of a live unit,
    // so no intervening row in either sequence may change that input.
    let original = parse(incoming)?;
    if original.len() != width {
        return Err(Invalid("span length"));
    }
    let mut algebra = Algebra::default();
    let mut inputs = Vec::new();
    let mut demands = Vec::new();
    for (position, row) in original.iter().enumerate() {
        let internal = original
            .iter()
            .flat_map(|other| &other.reads)
            .filter(|&&source| source == row.destination)
            .count();
        if row.uses < internal {
            return Err(Invalid("use count below internal uses"));
        }
        if row.uses > internal {
            demands.push((row.destination, position));
        }
        for &register in &row.reads {
            if !original.iter().any(|other| other.destination == register)
                && !inputs.iter().any(|&(number, _)| number == register)
            {
                inputs.push((register, algebra.input(register)));
            }
        }
    }
    // A price-preserving substitution can also replace one known
    // register with another of equal bits. Keep their distinct symbols
    // unless the inventory traces them to the same literal producer.
    let mut known = Vec::new();
    for &(source, _) in &inputs {
        if let Some(&(_, bits, producer)) = premises.literals.iter().find(|item| item.0 == source) {
            known.push((source, bits, Some(producer)));
        } else if use_parameter_ranges
            && let Some(&(_, min, max)) = premises.entries.iter().find(|item| item.0 == source)
        {
            if min == max && (i128::from(i64::MIN)..=i128::from(u64::MAX)).contains(&min) {
                known.push((source, min as u64, None));
            } else {
                algebra.range(source, min, max);
            }
        } else if let Some(&(_, low, high)) = premises.carriers.iter().find(|item| item.0 == source)
        {
            algebra.range(source, low, high);
        }
    }
    for pair in constants.split_terminator(',') {
        let (register, bits) = pair.split_once('=').ok_or(Invalid("constant premise"))?;
        let register = register
            .parse::<u32>()
            .map_err(|_| Invalid("constant source"))?;
        let bits = bits.parse().map_err(|_| Invalid("constant bits"))?;
        if let Some((_, prior, _)) = known.iter().find(|item| item.0 == register) {
            if bits != *prior {
                return Err(Invalid("conflicting constant premises"));
            }
        } else if inputs.iter().any(|item| item.0 == register) {
            known.push((register, bits, None));
        }
    }
    for &(source, bits, producer) in &known {
        if !authorized.is_some_and(|(word, sources)| word == bits && sources.contains(&source))
            && known.iter().any(|&(other, value, origin)| {
                other != source && value == bits && (producer.is_none() || origin != producer)
            })
        {
            continue;
        }
        inputs.iter_mut().find(|item| item.0 == source).unwrap().1 = Value::literal(bits);
    }
    if *mode == "keep" && *emitted == "=" {
        verify_kept_copies(
            &original,
            &demands,
            constants,
            external,
            payload,
            premises,
            &mut inputs,
        )?;
    }
    let mut incoming_facts = Vec::new();
    let reference = execute(
        &mut algebra,
        &inputs,
        &original,
        before,
        &mut incoming_facts,
    )?;
    let mut counts = [incoming_facts.len(), incoming_facts.len(), 0, 0];
    let retained = match (*mode, *emitted) {
        ("keep", "=") if before == after => reference.clone(),
        ("rewrite", text) => {
            let rewritten = parse(text)?;
            // An input whose final read preceded the original result may
            // share its home. A same-row read happens before its write.
            for &(register, _) in &inputs {
                let Some(last) = rewritten
                    .iter()
                    .rposition(|row| row.reads.contains(&register))
                else {
                    continue;
                };
                let original_last = original
                    .iter()
                    .rposition(|row| row.reads.contains(&register))
                    .unwrap();
                for &(output, position) in &demands {
                    if original_last <= position
                        && rewritten[..last]
                            .iter()
                            .any(|row| row.destination == output)
                    {
                        return Err(Invalid("overlapping output precedes last input read"));
                    }
                }
            }
            let mut retained_facts = Vec::new();
            let state = execute(
                &mut algebra,
                &inputs,
                &rewritten,
                after,
                &mut retained_facts,
            )?;
            counts = facts::compare_indexed(
                incoming_facts,
                retained_facts,
                &premises.exact_origins,
                &algebra,
                &premises.exact_carriers,
            )?;
            state
        }
        _ => return Err(Invalid("missing retained rows")),
    };
    let (proposal, key) = payload.split_once(' ').ok_or(Invalid("missing graph"))?;
    let (_, cutoffs) = proposal.split_once('/').ok_or(Invalid("missing cutoffs"))?;
    let region = graph(key);
    if premises.vector_class.is_none()
        && region
            .classes
            .iter()
            .flatten()
            .any(|form| form.name.starts_with("Vec") || form.name.starts_with("vector"))
    {
        return Err(Invalid("vector form in scalar graph"));
    }
    if region.classes.len() > 512 {
        return Err(Unsupported);
    }
    if demands.len() != region.roots.len() {
        return Err(Invalid("wrong output count"));
    }
    let mut leaves = Vec::new();
    for leaf in external.split_terminator(',') {
        let register = leaf.parse().map_err(|_| Invalid("bad leaf"))?;
        if leaves.iter().any(|&(prior, _)| prior == register) {
            return Err(Invalid("repeated external identity"));
        }
        let last = original
            .iter()
            .rposition(|row| row.reads.contains(&register))
            .ok_or(Invalid("foreign input"))?;
        leaves.push((
            register,
            demands.partition_point(|&(_, position)| position < last),
        ));
    }
    if let Some(vector) = premises.vector_class {
        packed::isolated::copy_ids(incoming, emitted)?;
        if *emitted == "=" {
            packed::isolated::verify(&original, &original, &demands, &region, vector, proposal)?;
        } else {
            let rewritten = parse(emitted)?;
            if rewritten.iter().any(|row| row.uses != 0) {
                return Err(Invalid("emitted demand"));
            }
            packed::isolated::verify(&original, &rewritten, &demands, &region, vector, proposal)?;
        }
    }
    // NZCV is an input to CSINC and CSNEG even when normalization
    // would erase the select. Never infer it from the chosen graph.
    if region.classes.iter().flatten().any(|choice| {
        choice.name.starts_with("Select{transform:Some(")
            && (premises.flags != Some("RegisterUnitId(97)")
                || *class != "0"
                || !original.iter().any(|row| {
                    row.kind.starts_with("SelectI64{")
                        || row.kind.starts_with("SelectTransformedI64{")
                })
                || choice.bytes != Some(4)
                || !choice.name.ends_with("~1")
                || choice.children.len() != 2)
    }) {
        return Err(Invalid("unverified transformed select"));
    }
    check_leaf_actions(&region, premises)?;
    shifts::alternatives(&original, premises.flags, &region, &leaves)?;
    binary::check(
        &original,
        &premises.literals,
        premises.flags,
        &region,
        &leaves,
    )?;
    check_shared_operands(&original, premises, &region, &leaves)?;
    let values = evaluate(&mut algebra, &region, &inputs, &leaves, cutoffs)?;
    for (&root, (register, _)) in region.roots.iter().zip(demands) {
        let expected = read(&reference, register)?;
        if values.get(root) != Some(&expected) {
            return Err(Invalid("graph output differs"));
        }
        if read(&retained, register)? != expected {
            return Err(Invalid("retained output differs"));
        }
    }
    Ok(counts)
}
