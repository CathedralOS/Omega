//! Independent, per-occurrence x86-64 catalog check. Start with a witnessed
//! word shift, not a solver plan. This checks one family of alternatives.
//! It cannot certify a graph that has eliminated the shift and its input.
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

fn check(choices: &Graph, operands: &str, source: usize, shift: u32) -> Option<bool> {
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
    let child = child?;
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
        // Either surviving form commits the class to this witnessed pair.
        // If both vanished we lack independent evidence of a surviving demand.
        let (action, multiply) = match (shifts.next(), products.next()) {
            (None, None) => continue,
            (Some(action), Some(multiply)) => (action, multiply),
            _ => return Some(false),
        };
        if !reachable[index]
            || found
            || shifts.next().is_some()
            || products.next().is_some()
            || action.bytes != Some(shift_bytes)
            || action.name != format!("{shift_name}~1")
            || multiply.bytes != Some(product_bytes)
            || multiply.name != format!("{product}~3")
        {
            return Some(false);
        }
        found = true;
    }
    found.then_some(true)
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
        for (position, (row, raw)) in rows.iter().zip(incoming.split_terminator(';')).enumerate() {
            let Some(shift) = amount(row) else { continue };
            totals.observed += 1;
            if class != "0"
                || !(1..=30).contains(&shift)
                || !matches!(mode, "keep" | "rewrite")
                || live.contains("RegisterUnitId(96)")
            {
                continue;
            }
            let Some(key) = key else { continue };
            let Some(source) = external(self, rows, position) else {
                continue;
            };
            let fields = raw.split('~').collect::<Vec<_>>();
            if fields[8].split(',').any(|id| id.starts_with('o')) {
                continue;
            }
            let graph = parsed.get_or_insert_with(|| graph(key));
            let Some(valid) = check(graph, leaves, source, shift) else {
                continue;
            };
            totals.examined += 1;
            if !valid || fields[5..8] != ["[]", "[]", "[RegisterUnitId(96)]"] {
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
        for (shift, factor, bytes, cost) in [
            (1, 2, 4, 6),
            (6, 64, 4, 7),
            (7, 128, 7, 7),
            (30, 1073741824, 7, 7),
        ] {
            let key =
                format!("1 input~0@0|ShlImm(_,{shift})~1@{cost},0;MulImm(_,{factor})~3@{bytes},0");
            assert_eq!(check(&graph(&key), "81,", 81, shift), Some(true));
            assert_eq!(check(&graph(&key), "81,", 82, shift), None);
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
            (1, 0, 0)
        );
    }
}
