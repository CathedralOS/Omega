// Support for `bindings`: independent per-occurrence x86-64 shift catalog
// check verifying that each witnessed word shift (and its `MulImm`/`Add`
// equivalents or folded-zero rewrite) appears in the AEGraph with exact byte
// costs and preserved obligation references.
use super::{Input, Site, Span};
use crate::aegraph::byte_oracle::Graph;
use crate::aegraph::byte_replay::correspondence::Premises;
use crate::aegraph::byte_replay::graph;
use crate::aegraph::byte_site_replay::ShiftCatalog;

pub(super) fn integer(kind: &str) -> bool {
    let Some((bits, sign)) = kind
        .strip_prefix("Integer(IntegerType{kind:Fixed(Bits(")
        .and_then(|kind| kind.split_once(")),sign:"))
    else {
        return false;
    };
    matches!(bits, "8" | "16" | "32" | "64") && matches!(sign, "Signed})" | "Unsigned})")
}

fn flags_dead(live: &str) -> bool {
    let Some(units) = live
        .strip_prefix('[')
        .and_then(|units| units.strip_suffix(']'))
    else {
        return false;
    };
    units.is_empty()
        || units.split(',').all(|unit| {
            unit.strip_prefix("RegisterUnitId(")
                .and_then(|number| number.strip_suffix(')'))
                .and_then(|number| number.parse::<u32>().ok())
                .is_some_and(|number| number != 160)
        })
}

fn amount(site: &Site) -> Option<u32> {
    site.kind
        .strip_prefix("ShiftLeftI64Immediate{shift:")?
        .strip_suffix('}')?
        .parse()
        .ok()
}

// Follow definitions inside this region only. A value entering the region
// must keep its own register identity even if another word has equal bits.
fn external(input: &Input, rows: &[Site], position: usize) -> Option<usize> {
    let shift = &rows[position];
    let &[destination] = shift.writes.as_slice() else {
        return None;
    };
    let &[mut source] = shift.reads.as_slice() else {
        return None;
    };
    let typed = |index: usize| {
        let register = &input.registers[index];
        register.integer && register.class == 0 && register.definitions == 1
    };
    if !typed(destination) {
        return None;
    }
    let mut prefix = &rows[..position];
    loop {
        if !typed(source) {
            return None;
        }
        let Some(index) = prefix.iter().rposition(|site| site.writes == [source]) else {
            return (input.registers[source].literal.is_none()
                && !rows.iter().any(|row| row.writes.contains(&source)))
            .then_some(source);
        };
        let copy = &prefix[index];
        if copy.kind.as_ref() != "CopyI64" {
            return None;
        }
        let &[parent] = copy.reads.as_slice() else {
            return None;
        };
        source = parent;
        prefix = &prefix[..index];
    }
}

fn input_class(choices: &Graph, operands: &str, source: usize) -> Option<usize> {
    // Pair the witnessed register roster with input actions in wire order.
    // Do not depend on the plan's selected index or register placement.
    let mut leaves = operands.split_terminator(',');
    let mut child = None;
    for (index, class) in choices.classes.iter().enumerate() {
        for action in class {
            if action.name.starts_with("vector~") {
                return None;
            }
            if action.name.as_ref() == "input~0" {
                let register = leaves.next()?.parse::<usize>().ok()?;
                if register == source {
                    if child.is_some() || class.len() != 1 {
                        return None;
                    }
                    child = Some(index);
                }
            }
        }
    }
    if leaves.next().is_some() {
        return None;
    }
    child
}

fn check(choices: &Graph, operands: &str, source: usize, shift: u32) -> Option<bool> {
    pair(
        choices,
        input_class(choices, operands, source)?,
        shift,
        None,
    )
}

// A root is owed for each definition read outside the region, in definition
// order. Count repeated reads separately. Neither the solver's picks nor the
// survival of a particular graph action establishes demand.
fn demanded_positions(input: &Input, rows: &[Site]) -> Vec<usize> {
    rows.iter()
        .enumerate()
        .filter_map(|(position, site)| {
            let destination = site.writes[0]; // consume checked a unique definition
            let internal = rows
                .iter()
                .flat_map(|row| &row.reads)
                .filter(|&&source| source == destination)
                .count();
            (input.registers[destination].uses > internal).then_some(position)
        })
        .collect()
}

fn demanded_pair(
    choices: &Graph,
    operands: &str,
    source: usize,
    shift: u32,
    demands: &[usize],
    position: usize,
) -> Option<bool> {
    let Ok(index) = demands.binary_search(&position) else {
        return check(choices, operands, source, shift);
    };
    if choices.roots.len() != demands.len() {
        return Some(false);
    }
    let child = input_class(choices, operands, source)?;
    let root = choices.roots[index];
    if root == child || root >= choices.classes.len() {
        return Some(false);
    }
    pair(choices, child, shift, Some(root))
}

fn pair(choices: &Graph, child: usize, shift: u32, required_root: Option<usize>) -> Option<bool> {
    let mut reachable = vec![false; choices.classes.len()];
    let mut pending = choices.roots.clone();
    while let Some(index) = pending.pop() {
        let marked = reachable.get_mut(index)?;
        if !*marked {
            *marked = true;
            pending.extend(
                choices.classes[index]
                    .iter()
                    .flat_map(|form| &form.children),
            );
        }
    }
    let shift_name = format!("ShlImm(_,{shift})");
    let factor = 1u64 << shift;
    let product = format!("MulImm(_,{factor})");
    // MOV r64,r64 plus SHL by one or imm8. Three-operand IMUL uses
    // a sign-extended imm8 through 64 and a signed imm32 from 128.
    let shift_bytes = if shift == 1 { 6 } else { 7 };
    let product_bytes = if factor <= 127 { 4 } else { 7 };
    let mut found = false;
    for (index, class) in choices.classes.iter().enumerate() {
        let matches = |form: &crate::aegraph::byte_oracle::Choice, name: &str| {
            form.children == [child]
                && form
                    .name
                    .split_once('~')
                    .is_some_and(|(opcode, _)| opcode == name)
        };
        let mut shifts = class.iter().filter(|form| matches(form, &shift_name));
        let mut products = class.iter().filter(|form| matches(form, &product));
        // IMUL sign-extends its immediate. At count 31 and above, the
        // positive power of two cannot be represented by a signed imm32.
        let (action, multiply) = match (shifts.next(), products.next()) {
            (None, None) => continue,
            (Some(action), product) if product.is_some() == i32::try_from(factor).is_ok() => {
                (action, product)
            }
            _ => return Some(false),
        };
        if shift == 1 {
            let mut additions = class.iter().filter(|form| {
                form.children == [child, child] && form.name.starts_with("Add(_,_)~")
            });
            if !additions
                .next()
                .is_some_and(|form| form.name.as_ref() == "Add(_,_)~1" && form.bytes == Some(4))
                || additions.next().is_some()
            {
                return Some(false);
            }
        }
        if required_root.is_some_and(|root| root != index)
            || !reachable[index]
            || found
            || shifts.next().is_some()
            || products.next().is_some()
            || action.bytes != Some(shift_bytes)
            || action.name.as_ref() != format!("{shift_name}~1")
            || multiply.is_some_and(|form| {
                form.bytes != Some(product_bytes) || form.name.as_ref() != format!("{product}~3")
            })
        {
            return Some(false);
        }
        found = true;
    }
    (found || required_root.is_some()).then_some(found)
}

// Match a single-use logical producer (`AndMask` or `ShrUImm`) to the graph by
// its incoming operand, independent of unrelated outputs or action ordering.
struct Producer {
    prefix: &'static str, // Graph opcode prefix (`"AndMask(_,"` or `"ShrUImm(_,"`)
    amount: u32,          // Mask bit-width or shift count
    bytes: u32,           // Expected x86-64 encoding size in bytes
}

impl Producer {
    fn read(kind: &str) -> Option<Self> {
        let field = |prefix| {
            kind.strip_prefix(prefix)?
                .strip_suffix('}')?
                .parse::<u32>()
                .ok()
        };
        if let Some(width @ 1..=31) = field("BitwiseAndI64Mask{width:") {
            return Some(Self {
                prefix: "AndMask(_,",
                amount: width,
                bytes: if width <= 7 { 5 } else { 8 },
            });
        }
        let count = field("ShiftRightU64Immediate{shift:")?;
        (1..=63).contains(&count).then_some(Self {
            prefix: "ShrUImm(_,",
            amount: count,
            bytes: if count == 1 { 6 } else { 7 },
        })
    }

    fn verify(&self, graph: &Graph, leaf: usize, shift: u32, root: usize) -> Option<bool> {
        let mut producers = graph.classes.iter().enumerate().flat_map(|(index, class)| {
            class
                .iter()
                .filter(|action| action.name.starts_with(self.prefix))
                .map(move |action| (index, action))
        });
        let (child, producer) = producers.next()?;
        if producers.next().is_some()
            || graph.classes[child].len() != 1
            || producer.name.as_ref() != format!("{}{})~1", self.prefix, self.amount)
            || producer.bytes != Some(self.bytes)
            || producer.children != [leaf]
            || child == leaf
            || root == leaf
            || root == child
            || root >= graph.classes.len()
        {
            return Some(false);
        }
        pair(graph, child, shift, Some(root))
    }
}

// Follow a single chain of copies to a demanded result. Branching or
// arithmetic users need a separate proof of the surviving class.
fn output_index(
    input: &Input,
    rows: &[Site],
    demands: &[usize],
    mut position: usize,
) -> Option<usize> {
    loop {
        let output = rows[position].writes[0];
        let register = &input.registers[output];
        if !register.integer || register.class != 0 || register.definitions != 1 {
            return None;
        }
        if let Ok(index) = demands.binary_search(&position) {
            return Some(index);
        }
        if register.uses != 1 {
            return None;
        }
        position += 1;
        position += rows[position..]
            .iter()
            .position(|site| site.kind.as_ref() == "CopyI64" && site.reads == [output])?;
    }
}

struct Incoming<'region> {
    rows: &'region [Site],              // Selected sites covered by the span
    instructions: &'region str,         // Semicolon-separated witness rows
    retained: &'region str,             // Retained instruction stream (`"="` on keep)
    checked: Option<&'region Premises>, // Present only after an indexed scalar verdict
}

// A zero shifted by any admitted count contributes nothing to an add.
// Reconstruct the remaining output identities in demand order. No shift
// or multiplication is owed when only the original inputs survive.
fn folded_zero(
    input: &Input,
    region: &Incoming<'_>,
    position: usize,
    demands: &[usize],
    graph: &Graph,
    leaves: &str,
) -> Option<()> {
    let checked = region.checked?;
    let input_only = graph.classes.iter().all(|class| match class.as_slice() {
        [action] => {
            action.name.as_ref() == "input~0"
                && action.bytes == Some(0)
                && action.children.is_empty()
        }
        _ => false,
    });
    if !input_only
        || demands.is_empty()
        || demands.len() != graph.roots.len()
        || region.retained.is_empty()
        || region
            .retained
            .split_terminator(';')
            .any(|row| row.split('~').nth(1) != Some("CopyI64"))
        || (0..graph.classes.len()).any(|index| !graph.roots.contains(&index))
    {
        return None;
    }
    let mut values: Vec<Option<usize>> = Vec::new();
    for (index, site) in region.rows.iter().enumerate() {
        let value = |source| match region.rows.iter().position(|row| row.writes == [source]) {
            Some(writer) => values.get(writer).copied(),
            None => input_class(graph, leaves, source).map(Some),
        };
        let result = match (site.kind.as_ref(), site.reads.as_slice()) {
            (_, &[source]) if index == position => {
                let (_, _, producer) = checked
                    .literals
                    .iter()
                    .find(|&&(register, bits, _)| register as usize == source && bits == 0)?;
                let literal = &input.registers[*producer];
                if literal.literal != Some(0)
                    || !input.rows[literal.producer?].reads.is_empty()
                    || leaves
                        .split_terminator(',')
                        .any(|leaf| leaf.parse() == Ok(source))
                {
                    return None;
                }
                None
            }
            ("CopyI64", &[source]) => value(source)?,
            (kind, &[left, right])
                if kind.starts_with("ExactAddI64{") || kind == "WrappingAddI64" =>
            {
                match (value(left)?, value(right)?) {
                    (None, other) | (other, None) => other,
                    _ => return None,
                }
            }
            _ => return None,
        };
        values.push(result);
    }
    demands
        .iter()
        .zip(&graph.roots)
        .all(|(&index, &root)| values[index] == Some(root))
        .then_some(())
}

// Bind nested producers bottom up, retaining shared intermediate values.
// A matching class must contain the original ordered operation, even if
// extraction used a shorter equivalent expression.
fn nested_shift(
    input: &Input,
    region: &Incoming<'_>,
    position: usize,
    demands: &[usize],
    graph: &Graph,
    leaves: &str,
) -> Option<(usize, Option<bool>)> {
    region.checked?;
    let rows = region.rows;
    let typed = |register: usize| {
        let register = &input.registers[register];
        register.integer && register.class == 0 && register.definitions == 1
    };
    let [source] = rows[position].reads.as_slice() else {
        return None;
    };
    if !typed(rows[position].writes[0]) || !typed(*source) {
        return None;
    }
    let mut classes: Vec<Option<usize>> = Vec::new();
    for (site, raw) in rows[..position]
        .iter()
        .zip(region.instructions.split_terminator(';'))
    {
        let bind = || {
            let (name, bytes, flags, arity) = match site.kind.as_ref() {
                "SignExtendI32" => ("Sext(_,32)~1", "3", "[]", 1),
                "ZeroExtendU8" => ("Zext(_,8)~1", "3", "[]", 1),
                "WrappingSubtractI64" => ("Sub(_,_)~1", "6", "[RegisterUnitId(160)]", 2),
                "BitwiseAndI64" => ("And(_,_)~1", "6", "[RegisterUnitId(160)]", 2),
                _ => return None,
            };
            let fields = raw.split('~').collect::<Vec<_>>();
            if !typed(site.writes[0])
                || site.reads.len() != arity
                || fields[4..8] != [bytes, "[]", "[]", flags]
                || !references_preserved(fields[8], region.retained, true)
            {
                return None;
            }
            let children = site
                .reads
                .iter()
                .map(|&operand| {
                    if !typed(operand) {
                        return None;
                    }
                    match rows.iter().position(|row| row.writes == [operand]) {
                        Some(index) => *classes.get(index)?,
                        None => input_class(graph, leaves, operand),
                    }
                })
                .collect::<Option<Vec<_>>>()?;
            let mut found = None;
            for (index, class) in graph.classes.iter().enumerate() {
                for action in class {
                    if action.name.as_ref() == name
                        && (action.children == children
                            || (site.kind.as_ref() == "BitwiseAndI64"
                                && action.children == [children[1], children[0]]))
                    {
                        if found.is_some() || action.bytes != Some(bytes.parse().ok()?) {
                            return None;
                        }
                        found = Some(index);
                    }
                }
            }
            found
        };
        classes.push(bind());
    }
    let writer = rows[..position]
        .iter()
        .position(|row| row.writes == [*source])?;
    let child = classes[writer]?;
    if demands.len() != graph.roots.len()
        || demands.iter().zip(&graph.roots).any(|(&index, &root)| {
            classes
                .get(index)
                .copied()
                .flatten()
                .is_some_and(|class| class != root)
        })
    {
        return Some((*source, Some(false)));
    }
    let root = demands
        .binary_search(&position)
        .ok()
        .map(|index| graph.roots[index]);
    Some((*source, pair(graph, child, amount(&rows[position])?, root)))
}

fn produced_shift(
    input: &Input,
    region: &Incoming<'_>,
    position: usize,
    demands: &[usize],
    graph: &Graph,
    leaves: &str,
) -> Option<(usize, Option<bool>)> {
    let rows = region.rows;
    let mut consumer = position;
    let (index, producer, fields) = loop {
        let [intermediate] = rows[consumer].reads.as_slice() else {
            return None;
        };
        let register = &input.registers[*intermediate];
        if register.uses != 1
            || register.class != 0
            || !register.integer
            || register.definitions != 1
        {
            return None;
        }
        let index = rows[..consumer]
            .iter()
            .position(|site| site.writes == [*intermediate])?;
        let fields = region
            .instructions
            .split_terminator(';')
            .nth(index)?
            .split('~')
            .collect::<Vec<_>>();
        if !references_preserved(fields[8], region.retained, region.checked.is_some()) {
            return None;
        }
        if rows[index].kind.as_ref() != "CopyI64" {
            break (index, Producer::read(&rows[index].kind)?, fields);
        }
        if fields[4..8] != ["3", "[]", "[]", "[]"] {
            return None;
        }
        consumer = index;
    };
    let source = external(input, rows, index)?;
    let leaf = input_class(graph, leaves, source)?;
    let output = output_index(input, rows, demands, position)?;
    if graph.roots.len() != demands.len()
        || fields[4] != producer.bytes.to_string()
        || fields[5..8] != ["[]", "[]", "[RegisterUnitId(160)]"]
    {
        return Some((source, Some(false)));
    }
    let valid = producer.verify(graph, leaf, amount(&rows[position])?, graph.roots[output]);
    Some((source, valid))
}

// consume has checked the incoming references against the register inventory
// and the placement of the reference union. A shift is not an exact operation:
// never infer discharge from its wrapping arithmetic. Require every referenced
// obligation to survive, as well as an independent indexed scalar verdict.
fn references_preserved(references: &str, retained: &str, checked: bool) -> bool {
    references
        .split_terminator(',')
        .filter(|id| id.starts_with('o'))
        .all(|id| {
            checked
                && id[1..]
                    .parse::<u32>()
                    .is_ok_and(|number| id == format!("o{number}"))
                && (retained == "="
                    || retained.split_terminator(';').any(|row| {
                        row.split('~')
                            .nth(8)
                            .is_some_and(|items| items.split_terminator(',').any(|item| item == id))
                    }))
        })
}

impl Input {
    pub(in crate::aegraph::byte_site_replay) fn shifts(
        &self,
        span: &Span,
        witness: &str,
        region: &str,
        checked: Option<&Premises>,
        totals: &mut ShiftCatalog,
    ) {
        let start = self.blocks[span.block] + span.start;
        let rows = &self.rows[start..start + span.width];
        if !rows.iter().any(|site| amount(site).is_some()) {
            return;
        }
        let mut fields = witness.split('!');
        let class = fields.next().unwrap();
        let live = fields.next().unwrap();
        let incoming = fields.nth(1).unwrap();
        let leaves = fields.next().unwrap();
        let retained = fields.next().unwrap();
        let evidence = Incoming {
            rows,
            instructions: incoming,
            retained,
            checked,
        };
        let mut capture = region.splitn(5, ' ');
        let mode = capture.next().unwrap();
        let key = capture.nth(3);
        let mut parsed = None;
        let mut demands = None;
        for (position, (row, raw)) in rows.iter().zip(incoming.split_terminator(';')).enumerate() {
            let Some(shift) = amount(row) else { continue };
            totals.observed += 1;
            let skipped = |reason: &str| {
                if std::env::var_os("OMEGA_DAG_EXPLAIN").is_some() {
                    eprintln!(
                        "DAG shift skipped {span:?} instruction={} shift={shift} reason={reason}",
                        row.id
                    );
                }
            };
            if class != "0"
                || !(1..=63).contains(&shift)
                || !matches!(mode, "keep" | "rewrite")
                || !flags_dead(live)
            {
                skipped("target, count, mode or live flags");
                continue;
            }
            let Some(key) = key else {
                skipped("missing graph");
                continue;
            };

            let fields = raw.split('~').collect::<Vec<_>>();
            if !references_preserved(fields[8], retained, checked.is_some()) {
                skipped("unproved reference transport");
                continue;
            }
            let graph = parsed.get_or_insert_with(|| graph(key));
            let positions = demands.get_or_insert_with(|| demanded_positions(self, rows));
            let (source, valid) = if let Some(source) = external(self, rows, position) {
                let mut valid = demanded_pair(graph, leaves, source, shift, positions, position);
                if valid.is_none()
                    && mode == "rewrite"
                    && folded_zero(self, &evidence, position, positions, graph, leaves).is_some()
                {
                    totals.folded_zero += 1;
                    valid = Some(true);
                }
                (source, valid)
            } else if let Some(result) =
                produced_shift(self, &evidence, position, positions, graph, leaves)
            {
                result
            } else {
                let Some(result) =
                    nested_shift(self, &evidence, position, positions, graph, leaves)
                else {
                    skipped("unbound producer or output");
                    continue;
                };
                result
            };
            let Some(valid) = valid else {
                skipped("unresolved graph binding");
                continue;
            };
            totals.examined += 1;
            let shift_bytes = if shift == 1 { "6" } else { "7" };
            if !valid
                || fields[4] != shift_bytes
                || fields[5..8] != ["[]", "[]", "[RegisterUnitId(160)]"]
            {
                totals.failed += 1;
                eprintln!(
                    "DAG shift catalog mismatch {span:?} instruction={} source={source} shift={shift}",
                    row.id
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{check, graph, integer};
    fn scalar_input(instructions: &str) -> super::Input {
        let word = "Integer(IntegerType{kind:Fixed(Bits(64)),sign:Unsigned})";
        let registers = (0..5)
            .map(|index| {
                let origin = if index < 2 {
                    "EntryParameter{}"
                } else {
                    "InstructionResult{}"
                };
                format!("{index}~0~{word}~{origin}~None~None;")
            })
            .collect::<String>();
        super::Input::new(1, 1, "p0,p1,t2,", &format!("{registers}!{instructions}!"))
    }

    #[test]
    fn zero_fold_requires_a_literal_and_the_exact_surviving_input() {
        let mut input = scalar_input(
            "MaterializeI64{value:Unsigned(0)}~~2,~;ShiftLeftI64Immediate{shift:4}~2,~3,~;WrappingAddI64~3,0,~4,~;",
        );
        let mut facts = super::Premises::default();
        facts.literals.push((2, 0, 2));
        let audit = |input: &super::Input, leaves, retained, key: &str, demand, checked| {
            let region = super::Incoming {
                rows: &input.rows[1..],
                instructions: "",
                retained,
                checked,
            };
            super::folded_zero(input, &region, 0, &[demand], &graph(key), leaves)
        };
        let copies = "2~CopyI64~0.0.Use,4.0.Def,~0~3~[]~[]~[]~;";
        let key = "0 input~0@0";
        let checked = Some(&facts);
        assert_eq!(audit(&input, "0,", copies, key, 1, checked), Some(()));
        assert_eq!(audit(&input, "0,", copies, key, 1, None), None);
        assert_eq!(audit(&input, "1,", copies, key, 1, checked), None);
        assert_eq!(audit(&input, "0,", copies, key, 0, checked), None);
        assert_eq!(audit(&input, "0,", "=", key, 1, checked), None);
        assert_eq!(
            audit(&input, "0,", copies, "0 input~0@0|input~0@0", 1, checked),
            None
        );
        input.registers[2].literal = Some(1);
        assert_eq!(audit(&input, "0,", copies, key, 1, checked), None);
    }

    #[test]
    fn nested_shift_requires_ordered_subtraction_and_signed_extension() {
        let input = scalar_input(
            "WrappingSubtractI64~0,1,~2,~;SignExtendI32~2,~3,~;ShiftLeftI64Immediate{shift:1}~3,~4,~;",
        );
        let facts = super::Premises::default();
        let region = super::Incoming {
            rows: &input.rows,
            instructions: "0~WrappingSubtractI64~0.0.Use,1.0.Use,2.0.Def,~1~6~[]~[]~[RegisterUnitId(160)]~;1~SignExtendI32~2.0.Use,3.0.Def,~1~3~[]~[]~[]~;",
            retained: "=",
            checked: Some(&facts),
        };
        let key = "3,4 input~0@0|input~0@0|Sub(_,_)~1@6,0,1|Sext(_,32)~1@3,2|Add(_,_)~1@4,3,3;MulImm(_,2)~3@4,3;ShlImm(_,1)~1@6,3";
        let audit =
            |key: &str| super::nested_shift(&input, &region, 2, &[1, 2], &graph(key), "0,1,");
        assert_eq!(audit(key), Some((3, Some(true))));
        assert_eq!(audit(&key.replace("@6,0,1", "@6,1,0")), None);
        assert_eq!(audit(&key.replace("Sext", "Zext")), None);
        assert_eq!(audit(&key.replace("@3,2", "@2,2")), None);
        for mutation in [
            key.replace("3,4 ", "2,4 "),
            key.replace("@4,3,3", "@4,3,2"),
            key.replace("MulImm(_,2)~3@4,3;", ""),
        ] {
            assert_eq!(audit(&mutation), Some((3, Some(false))));
        }
    }

    #[test]
    fn equal_cost_shift_still_needs_the_product_of_the_same_argument() {
        let key = "0,1,2,2,3 input~0@0|input~0@0|Or(_,_)~1@6,0,4|Const(2)~1@5|MulImm(_,256)~3@7,1;ShlImm(_,8)~1@7,1";
        let audit = |text: &str| check(&graph(text), "0,1,", 1, 8);
        assert_eq!(audit(key), Some(true));
        assert_eq!(audit(&key.replace("0,1,2,2,3 ", "0,1,3 ")), Some(false));
        assert_eq!(
            audit(&key.replace("input~0@0|input", "vector~0@0|input")),
            None
        );
        for replacement in ["", ";ShlImm(_,8)~1@7,0", ";ShlImm(_,9)~1@7,1"] {
            assert_eq!(
                audit(&key.replace(";ShlImm(_,8)~1@7,1", replacement)),
                Some(false)
            );
        }
        let product = "MulImm(_,256)~3@7,1;";
        for replacement in [
            "",
            "MulImm(_,256)~3@7,0;",
            "MulImm(_,255)~3@7,1;",
            "MulImm(_,256)~1@7,1;",
            "MulImm(_,256)~bogus~3@7,1;",
            "MulImm(_,256)~3@4,1;",
            "MulImm(_,256)~3@7,1;MulImm(_,256)~3@7,1;",
        ] {
            assert_eq!(audit(&key.replace(product, replacement)), Some(false));
        }
        assert_eq!(
            audit(
                &key.replace(product, "")
                    .replace("Const(2)", &format!("{product}Const(2)"))
            ),
            Some(false)
        );
        assert_eq!(
            audit(&key.replace("ShlImm(_,8)~1@7", "ShlImm(_,8)~1@6")),
            Some(false)
        );
    }

    #[test]
    fn signed_immediate_and_shift_size_boundaries() {
        for shift in 31..=63 {
            let key = format!("1 input~0@0|ShlImm(_,{shift})~1@7,0");
            assert_eq!(check(&graph(&key), "81,", 81, shift), Some(true));
            let impossible = format!("{key};MulImm(_,{})~3@7,0", 1u64 << shift);
            assert_eq!(check(&graph(&impossible), "81,", 81, shift), Some(false));
            let underpriced = key.replace("~1@7", "~1@6");
            assert_eq!(check(&graph(&underpriced), "81,", 81, shift), Some(false));
        }
        for shift in 1..=30 {
            let factor = 1_u64 << shift;
            let bytes = if factor <= 127 { 4 } else { 7 };
            let cost = if shift == 1 { 6 } else { 7 };
            let mut key =
                format!("1 input~0@0|ShlImm(_,{shift})~1@{cost},0;MulImm(_,{factor})~3@{bytes},0");
            if shift == 1 {
                assert_eq!(check(&graph(&key), "81,", 81, shift), Some(false));
                key.push_str(";Add(_,_)~1@4,0,0");
            }
            assert_eq!(check(&graph(&key), "81,", 81, shift), Some(true));
            assert_eq!(check(&graph(&key), "81,", 82, shift), None);
            let changed = key.replace(
                &format!("MulImm(_,{factor})"),
                &format!("MulImm(_,{})", factor + 1),
            );
            assert_eq!(check(&graph(&changed), "81,", 81, shift), Some(false));
        }
        assert!(integer(
            "Integer(IntegerType{kind:Fixed(Bits(8)),sign:Unsigned})"
        ));
        assert!(!integer("Boolean"));
        assert!(!integer(
            "Integer(IntegerType{kind:Fixed(Bits(128)),sign:Unsigned})"
        ));
    }

    #[test]
    fn deletion_and_plan_renumbering_cannot_hide_either_missing_form() {
        use super::{Input, ShiftCatalog, Span};
        use crate::aegraph::byte_replay::correspondence::Premises;
        let byte = "Integer(IntegerType{kind:Fixed(Bits(8)),sign:Unsigned})";
        let word = "Integer(IntegerType{kind:Fixed(Bits(16)),sign:Unsigned})";
        let registers = format!(
            "0~0~{byte}~EntryParameter{{source_value:ValueId(1),parameter_index:0}}~Some(FunctionParameter(0))~Some(RegisterViewId(15));1~0~{byte}~InstructionResult{{instruction:SelectedInstructionId(1),source_value:ValueId(1)}}~Some(FunctionParameter(0))~None;2~0~{word}~InstructionResult{{instruction:SelectedInstructionId(2),source_value:ValueId(7)}}~None~None;"
        );
        let instructions = "CopyI64~0,~1,~v1,;ShiftLeftI64Immediate{shift:8}~1,~2,~v7,;~2,~~;";
        let witness = "0![]!!1~CopyI64~0.0.Use,1.0.Def,~1~3~[]~[]~[]~v1,;2~ShiftLeftI64Immediate{shift:8}~1.0.Use,2.0.Def,~1~7~[]~[]~[RegisterUnitId(160)]~v7,;!0,!=";
        let original = "keep 10 10 0,1/,0 1 input~0@0|MulImm(_,256)~3@7,0;ShlImm(_,8)~1@7,0";
        let removed = "keep 10 10 0,0/,0 1 input~0@0|ShlImm(_,8)~1@7,0";
        let audit = |body: &str, region: &str| {
            let mut input =
                Input::new(226, 1, "p1,p2,t3,", &format!("{registers}!{instructions}!"));
            let span = Span {
                visit: 226,
                target: 0,
                block: 0,
                start: 0,
                width: 2,
            };
            let mut counts = ShiftCatalog::default();
            assert!(input.consume(&span, body, &mut Premises::default()));
            input.shifts(&span, body, region, None, &mut counts);
            (counts.observed, counts.examined, counts.failed)
        };
        assert_eq!(audit(witness, original), (1, 1, 0));
        assert_eq!(audit(witness, removed), (1, 1, 1));
        assert_eq!(
            audit(&witness.replace("[RegisterUnitId(160)]", "[]"), original),
            (1, 1, 1)
        );
        assert_eq!(
            audit(
                &witness.replace("0![]!", "0![RegisterUnitId(160)]!"),
                original
            ),
            (1, 0, 0)
        );
        assert_eq!(
            audit(witness, "keep 10 10 0,0/,0 1 input~0@0|MulImm(_,256)~3@7,0"),
            (1, 1, 1)
        );
        assert_eq!(
            audit(witness, "keep 10 10 0,0/,0 1 input~0@0|Add(_,_)~1@6,0,0"),
            (1, 1, 1)
        );
        assert_eq!(
            audit(&witness.replace("~1~7~", "~1~6~"), original),
            (1, 1, 1)
        );
        for roots in ["0", "0,1", "1,1", "2"] {
            assert_eq!(
                audit(
                    witness,
                    &original.replace("/,0 1 ", &format!("/,0 {roots} "))
                ),
                (1, 1, 1)
            );
        }
    }

    #[test]
    fn demanded_shift_must_be_on_the_correct_root_even_if_reachable_elsewhere() {
        use super::demanded_pair;
        let audit = |roots: &str, position| {
            let choices = graph(&format!(
                "{roots} input~0@0|MulImm(_,256)~3@7,0;ShlImm(_,8)~1@7,0|Add(_,_)~1@6,1,0"
            ));
            demanded_pair(&choices, "81,", 81, 8, &[2, 4], position)
        };
        assert_eq!(audit("1,2", 2), Some(true));
        assert_eq!(audit("2,1", 2), Some(false));
        assert_eq!(audit("2,1", 4), Some(true));
        let folded = graph("1 input~0@0|Add(_,_)~1@6,0,0");
        assert_eq!(demanded_pair(&folded, "81,", 81, 8, &[3], 2), None);
        assert_eq!(demanded_pair(&folded, "81,", 81, 8, &[2], 2), Some(false));
    }
    #[test]
    fn logical_producer_requires_its_register_price_and_demanded_root() {
        let producer = super::Producer::read("ShiftRightU64Immediate{shift:4}").unwrap();
        let key = "0,1 input~0@0|MulImm(_,4)~3@4,2;ShlImm(_,2)~1@7,2|ShrUImm(_,4)~1@7,3|input~0@0";
        let verify = |text: &str| producer.verify(&graph(text), 3, 2, 1);
        assert_eq!(verify(key), Some(true));
        for changed in [
            key.replace("~1@7,3", "~1@7,0"),
            key.replace("~1@7,3", "~1@6,3"),
            key.replace("_,4)~1", "_,5)~1"),
            key.replace("MulImm(_,4)~3@4,2;", ""),
        ] {
            assert_eq!(verify(&changed), Some(false));
        }
        assert_eq!(producer.verify(&graph(key), 3, 2, 0), Some(false));
    }

    #[test]
    fn the_only_demanded_shift_needs_both_forms_on_the_mask() {
        use super::{Input, ShiftCatalog, Span};
        use crate::aegraph::byte_replay::correspondence::Premises;
        let word = "Integer(IntegerType{kind:Fixed(Bits(32)),sign:Unsigned})";
        let registers = format!(
            "0~0~{word}~EntryParameter{{source_value:ValueId(1),parameter_index:0}}~Some(FunctionParameter(0))~Some(RegisterViewId(15));1~0~{word}~InstructionResult{{instruction:SelectedInstructionId(1),source_value:ValueId(2)}}~None~None;2~0~{word}~InstructionResult{{instruction:SelectedInstructionId(2),source_value:ValueId(3)}}~None~None;"
        );
        let instructions =
            "BitwiseAndI64Mask{width:5}~0,~1,~v2,;ShiftLeftI64Immediate{shift:16}~1,~2,~v3,;~2,~~;";
        let witness = "0![]!!1~BitwiseAndI64Mask{width:5}~0.0.Use,1.0.Def,~1~5~[]~[]~[RegisterUnitId(160)]~v2,;2~ShiftLeftI64Immediate{shift:16}~1.0.Use,2.0.Def,~1~7~[]~[]~[RegisterUnitId(160)]~v3,;!0,!=";
        let original = "keep 12 12 1,0,0/,0 0 MulImm(_,65536)~3@7,1;ShlImm(_,16)~1@7,1|AndMask(_,5)~1@5,2|input~0@0";
        let audit = |body: &str, region: &str| {
            let mut input = Input::new(
                21995,
                1,
                "p1,p2,t3,",
                &format!("{registers}!{instructions}!"),
            );
            let span = Span {
                visit: 21995,
                target: 0,
                block: 0,
                start: 0,
                width: 2,
            };
            let mut counts = ShiftCatalog::default();
            assert!(input.consume(&span, body, &mut Premises::default()));
            input.shifts(&span, body, region, None, &mut counts);
            (counts.observed, counts.examined, counts.failed)
        };
        assert_eq!(audit(witness, original), (1, 1, 0));
        for mutated in [
            original.replace("1,0,0/,0 0 MulImm(_,65536)~3@7,1;", "0,0,0/,0 0 "),
            original
                .replace("1,0,0/", "0,0,0/")
                .replace(";ShlImm(_,16)~1@7,1", ""),
            original.replace("@7,1", "@7,2"),
            original.replace("~1@5,2", "~1@5,0"),
            original.replace("~1@5,2", "~1@8,2"),
            original.replace("~1@5,2", "~3@5,2"),
            original.replace("AndMask(_,5)", "AndMask(_,6)"),
            original.replace("/,0 0 ", "/,0 1 "),
        ] {
            assert_eq!(audit(witness, &mutated), (1, 1, 1), "{mutated}");
        }
        assert_eq!(
            audit(
                &witness.replacen("[RegisterUnitId(160)]", "[]", 1),
                original
            ),
            (1, 1, 1)
        );
        for (price, forged) in [("~1~7~", "~1~6~"), ("~1~5~", "~1~8~")] {
            assert_eq!(audit(&witness.replace(price, forged), original), (1, 1, 1));
        }
        for unit in ["160", "0160", "+160", "x"] {
            assert_eq!(
                audit(
                    &witness.replace("0![]!", &format!("0![RegisterUnitId({unit})]!")),
                    original
                ),
                (1, 0, 0)
            );
        }
        let add_only = graph("0 Add(_,_)~1@4,1,1|AndMask(_,7)~1@5,2|input~0@0");
        assert_eq!(
            super::Producer::read("BitwiseAndI64Mask{width:7}")
                .unwrap()
                .verify(&add_only, 2, 1, 0),
            Some(false)
        );
        assert_eq!(
            audit(
                witness,
                "keep 12 12 1,0/,0 0 MulImm(_,65536)~3@7,1;ShlImm(_,16)~1@7,1|input~0@0"
            ),
            (1, 0, 0)
        );
    }

    #[test]
    fn shift_references_need_indexed_correspondence_and_retained_identifiers() {
        use super::references_preserved;
        let retained = "7~CopyI64~1.0.Use,2.0.Def,~0~3~[]~[]~[]~v1,o1,o13,;";
        assert!(references_preserved("v1,o1,o13,", retained, true));
        assert!(references_preserved("o1,", "=", true));
        assert!(!references_preserved("o1,", "=", false));
        assert!(!references_preserved("o1,", retained, false));
        for broken in ["o3,", "o1,o2,", "o01,", "o,"] {
            assert!(!references_preserved(broken, retained, true));
        }
        assert!(!references_preserved("o1,", "", true));
    }
}
