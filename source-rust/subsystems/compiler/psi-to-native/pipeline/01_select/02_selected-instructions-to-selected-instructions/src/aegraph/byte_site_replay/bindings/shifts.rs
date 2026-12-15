//! Independent, per-occurrence x86-64 catalog check. Start with a witnessed
//! word shift, not a solver plan. This checks one family of alternatives.
//! Internally consumed shifts with no surviving form can remain unclassified.
use super::{Input, Site, Span};
use crate::aegraph::byte_oracle::Graph;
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
                .is_some_and(|number| number != 96)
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
        if copy.kind != "CopyI64" {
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
            if action.name == "input~0" {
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
        if required_root.is_some_and(|root| root != index)
            || !reachable[index]
            || found
            || shifts.next().is_some()
            || products.next().is_some()
            || action.bytes != Some(shift_bytes)
            || action.name != format!("{shift_name}~1")
            || multiply.is_some_and(|form| {
                form.bytes != Some(product_bytes) || form.name != format!("{product}~3")
            })
        {
            return Some(false);
        }
        found = true;
    }
    (found || required_root.is_some()).then_some(found)
}

// Only two witnessed instructions, with no use of the intermediate
// except the shift. An explicit mask and exactly one external leaf let
// us identify the demanded root even if neither shift form survives.
// An elided mask needs another argument about the input range.
fn masked_source(input: &Input, rows: &[Site], incoming: &str) -> Option<(usize, u32)> {
    let [mask, shift] = rows else { return None };
    let width = mask
        .kind
        .strip_prefix("BitwiseAndI64Mask{width:")?
        .strip_suffix('}')?
        .parse::<u32>()
        .ok()?;
    let [intermediate] = mask.writes.as_slice() else {
        return None;
    };
    let [result] = shift.writes.as_slice() else {
        return None;
    };
    let output = &input.registers[*result];
    let mask_row = incoming.split_once(';')?.0;
    let references = mask_row.rsplit_once('~')?.1;
    if !(1..=31).contains(&width)
        || references
            .split(',')
            .any(|reference| reference.starts_with('o'))
        || shift.reads != [*intermediate]
        || input.registers[*intermediate].uses != 1
        || output.class != 0
        || !output.integer
        || output.definitions != 1
        || output.uses == 0
    {
        return None;
    }
    Some((external(input, rows, 0)?, width))
}

fn masked_pair(
    choices: &Graph,
    operands: &str,
    source: usize,
    width: u32,
    shift: u32,
) -> Option<bool> {
    let leaf = input_class(choices, operands, source)?;
    if operands.split_terminator(',').count() != 1 {
        return None;
    }
    let mut masks = choices
        .classes
        .iter()
        .enumerate()
        .flat_map(|(index, class)| {
            class
                .iter()
                .filter(|action| action.name.starts_with("AndMask("))
                .map(move |action| (index, action))
        });
    let (child, mask) = masks.next()?;
    // AND on a distinct low non-accumulator register follows a move.
    // Its mask fits a signed byte through width seven.
    let mask_bytes = if width <= 7 { 5 } else { 8 };
    let [root] = choices.roots.as_slice() else {
        return Some(false);
    };
    if masks.next().is_some()
        || choices.classes[child].len() != 1
        || mask.name != format!("AndMask(_,{width})~1")
        || mask.bytes != Some(mask_bytes)
        || mask.children != [leaf]
        || *root == leaf
        || *root == child
    {
        return Some(false);
    }
    pair(choices, child, shift, Some(*root))
}

impl Input {
    pub(in crate::aegraph::byte_site_replay) fn shifts(
        &self,
        span: &Span,
        witness: &str,
        region: &str,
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
        let mut capture = region.splitn(5, ' ');
        let mode = capture.next().unwrap();
        let key = capture.nth(3);
        let mut parsed = None;
        let mut demands = None;
        for (position, (row, raw)) in rows.iter().zip(incoming.split_terminator(';')).enumerate() {
            let Some(shift) = amount(row) else { continue };
            totals.observed += 1;
            if class != "0"
                || !(1..=63).contains(&shift)
                || !matches!(mode, "keep" | "rewrite")
                || !flags_dead(live)
            {
                continue;
            }
            let Some(key) = key else { continue };

            let fields = raw.split('~').collect::<Vec<_>>();
            if fields[8].split(',').any(|id| id.starts_with('o')) {
                continue;
            }
            let graph = parsed.get_or_insert_with(|| graph(key));
            let (source, valid) = if let Some(source) = external(self, rows, position) {
                let positions = demands.get_or_insert_with(|| demanded_positions(self, rows));
                (
                    source,
                    demanded_pair(graph, leaves, source, shift, positions, position),
                )
            } else if position == 1
                && let Some((source, width)) = masked_source(self, rows, incoming)
            {
                let mask = incoming
                    .split_once(';')
                    .unwrap()
                    .0
                    .split('~')
                    .collect::<Vec<_>>();
                let valid = masked_pair(graph, leaves, source, width, shift).map(|valid| {
                    let bytes = if width <= 7 { "5" } else { "8" };
                    valid && mask[4] == bytes && mask[5..8] == ["[]", "[]", "[RegisterUnitId(96)]"]
                });
                (source, valid)
            } else {
                continue;
            };
            let Some(valid) = valid else { continue };
            totals.examined += 1;
            let shift_bytes = if shift == 1 { "6" } else { "7" };
            if !valid
                || fields[4] != shift_bytes
                || fields[5..8] != ["[]", "[]", "[RegisterUnitId(96)]"]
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
            let key =
                format!("1 input~0@0|ShlImm(_,{shift})~1@{cost},0;MulImm(_,{factor})~3@{bytes},0");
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
        let witness = "0![]!!1~CopyI64~0.0.Use,1.0.Def,~1~3~[]~[]~[]~v1,;2~ShiftLeftI64Immediate{shift:8}~1.0.Use,2.0.Def,~1~7~[]~[]~[RegisterUnitId(96)]~v7,;!0,!=";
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
            input.shifts(&span, body, region, &mut counts);
            (counts.observed, counts.examined, counts.failed)
        };
        assert_eq!(audit(witness, original), (1, 1, 0));
        assert_eq!(audit(witness, removed), (1, 1, 1));
        assert_eq!(
            audit(&witness.replace("[RegisterUnitId(96)]", "[]"), original),
            (1, 1, 1)
        );
        assert_eq!(
            audit(
                &witness.replace("0![]!", "0![RegisterUnitId(96)]!"),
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
    fn the_only_demanded_shift_needs_both_forms_on_the_mask() {
        use super::{Input, ShiftCatalog, Span};
        use crate::aegraph::byte_replay::correspondence::Premises;
        let word = "Integer(IntegerType{kind:Fixed(Bits(32)),sign:Unsigned})";
        let registers = format!(
            "0~0~{word}~EntryParameter{{source_value:ValueId(1),parameter_index:0}}~Some(FunctionParameter(0))~Some(RegisterViewId(15));1~0~{word}~InstructionResult{{instruction:SelectedInstructionId(1),source_value:ValueId(2)}}~None~None;2~0~{word}~InstructionResult{{instruction:SelectedInstructionId(2),source_value:ValueId(3)}}~None~None;"
        );
        let instructions =
            "BitwiseAndI64Mask{width:5}~0,~1,~v2,;ShiftLeftI64Immediate{shift:16}~1,~2,~v3,;~2,~~;";
        let witness = "0![]!!1~BitwiseAndI64Mask{width:5}~0.0.Use,1.0.Def,~1~5~[]~[]~[RegisterUnitId(96)]~v2,;2~ShiftLeftI64Immediate{shift:16}~1.0.Use,2.0.Def,~1~7~[]~[]~[RegisterUnitId(96)]~v3,;!0,!=";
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
            input.shifts(&span, body, region, &mut counts);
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
            audit(&witness.replacen("[RegisterUnitId(96)]", "[]", 1), original),
            (1, 1, 1)
        );
        for (price, forged) in [("~1~7~", "~1~6~"), ("~1~5~", "~1~8~")] {
            assert_eq!(audit(&witness.replace(price, forged), original), (1, 1, 1));
        }
        for unit in ["96", "096", "+96", "x"] {
            assert_eq!(
                audit(
                    &witness.replace("0![]!", &format!("0![RegisterUnitId({unit})]!")),
                    original
                ),
                (1, 0, 0)
            );
        }
        let add_only = graph("0 Add(_,_)~1@4,1,1|AndMask(_,7)~1@5,2|input~0@0");
        assert_eq!(super::masked_pair(&add_only, "32,", 32, 7, 1), Some(false));
        assert_eq!(
            audit(
                witness,
                "keep 12 12 1,0/,0 0 MulImm(_,65536)~3@7,1;ShlImm(_,16)~1@7,1|input~0@0"
            ),
            (1, 0, 0)
        );
    }
}
