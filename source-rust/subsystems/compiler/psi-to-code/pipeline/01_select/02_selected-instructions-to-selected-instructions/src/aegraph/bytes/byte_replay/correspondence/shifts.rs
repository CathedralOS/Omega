// Independently prices immediate scalar shifts for x86-64 and ARM64 and verifies that
// every demanded single-shift region retains its original shift alternative on its input.
use super::{Check, Graph, Invalid, Row, Unsupported};

const SHIFTS: [(&str, &str); 3] = [
    ("ShiftLeftI64Immediate{shift:", "ShlImm(_,"),
    ("ShiftRightU64Immediate{shift:", "ShrUImm(_,"),
    ("ShiftRightI64Immediate{shift:", "ShrSImm(_,"),
];

fn count(text: &str) -> Check<u8> {
    text.parse::<u8>()
        .ok()
        .filter(|amount| (1..64).contains(amount))
        .ok_or(Invalid("invalid shift count"))
}

fn price(flags: Option<&str>, amount: u8) -> Check<(u32, &'static str)> {
    match flags {
        // MOV followed by D1 for a unit shift, C1 plus imm8 otherwise.
        Some("RegisterUnitId(160)") => {
            Ok((if amount == 1 { 6 } else { 7 }, "[RegisterUnitId(160)]"))
        }
        Some("RegisterUnitId(97)") => Ok((4, "[]")),
        _ => Err(Unsupported),
    }
}

pub(super) fn instruction(
    kind: &str,
    flags: Option<&str>,
    bytes: Option<u32>,
    clobbers: &str,
) -> Check<()> {
    for (prefix, _) in SHIFTS {
        if let Some(field) = kind
            .strip_prefix(prefix)
            .and_then(|field| field.strip_suffix('}'))
        {
            let (expected, effects) = price(flags, count(field)?)?;
            if bytes != Some(expected) || effects != clobbers {
                return Err(Invalid("shift price or effects"));
            }
        }
    }
    Ok(())
}

pub(super) fn alternatives(
    original: &[Row<'_>],
    flags: Option<&str>,
    graph: &Graph,
    leaves: &[(u32, usize)],
) -> Check<()> {
    for choice in graph.classes.iter().flatten() {
        for (_, prefix) in SHIFTS {
            if let Some(fields) = choice.name.strip_prefix(prefix) {
                let (amount, latency) = fields.split_once(")~").ok_or(Invalid("shift action"))?;
                if choice.children.len() != 1
                    || latency != "1"
                    || choice.bytes != Some(price(flags, count(amount)?)?.0)
                {
                    return Err(Invalid("shift action operands or price"));
                }
            }
        }
    }
    let [row] = original else { return Ok(()) };
    if row.uses == 0 {
        return Ok(());
    }
    for (kind, action) in SHIFTS {
        let Some(amount) = row
            .kind
            .strip_prefix(kind)
            .and_then(|field| field.strip_suffix('}'))
        else {
            continue;
        };
        let ([source], [(register, _)], [root]) =
            (row.reads.as_slice(), leaves, graph.roots.as_slice())
        else {
            return Err(Invalid("missing shift input or root"));
        };
        let expected = format!("{action}{amount})~1");
        let choices = graph
            .classes
            .get(*root)
            .ok_or(Invalid("missing shift class"))?;
        if source != register
            || !choices.iter().any(|choice| {
                choice.name.as_ref() == expected.as_str()
                    && graph.classes.get(choice.children[0]).is_some_and(|class| {
                        class.iter().any(|input| {
                            input.name.as_ref() == "input~0"
                                && input.bytes == Some(0)
                                && input.children.is_empty()
                        })
                    })
            })
        {
            return Err(Invalid("missing original shift choice"));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::{Premises, verify};
    use super::Invalid;

    #[test]
    fn shifts_bind_prices_flags_and_operands_on_both_architectures() {
        for (flags, clobbers) in [
            ("RegisterUnitId(160)", "[RegisterUnitId(160)]"),
            ("RegisterUnitId(97)", "[]"),
        ] {
            let premises = Premises {
                flags: Some(flags),
                ..Default::default()
            };
            let check = |text: &str, graph: &str| verify(text, 1, graph, &premises, false);
            for (kind, action) in [
                ("ShiftLeftI64Immediate", "ShlImm"),
                ("ShiftRightI64Immediate", "ShrSImm"),
                ("ShiftRightU64Immediate", "ShrUImm"),
            ] {
                for count in 1..=63 {
                    let bytes = if clobbers == "[]" {
                        4
                    } else {
                        6 + u32::from(count > 1)
                    };
                    let text = format!(
                        "0![]!!0~{kind}{{shift:{count}}}~1.0.Use,7.0.Def,~1~{bytes}~[]~[]~{clobbers}~;!1,!="
                    );
                    let plan = format!(
                        "keep {bytes} {bytes} 0,0/,0 0 {action}(_,{count})~1@{bytes},1|input~0@0"
                    );
                    assert_eq!(check(&text, &plan), Ok([0; 4]));
                    for changed in [
                        plan.replace("~1@", "~2@"),
                        plan.replace(&format!("@{bytes},"), "@9,"),
                        plan.replace(",1|", ",0|"),
                        plan.replace(&format!("_,{count})"), &format!("_,{})", count % 63 + 1)),
                    ] {
                        assert!(check(&text, &changed).is_err());
                    }
                    for changed in [
                        text.replace(&format!("~{clobbers}~;"), "~[RegisterUnitId(95)]~;"),
                        text.replace("1.0.Use", "2.0.Use"),
                        text.replace("![]!!", &format!("![{flags}]!!"))
                            .replace("~[]~[]~[]~;", "~[]~[]~[RegisterUnitId(97)]~;"),
                    ] {
                        assert!(check(&changed, &plan).is_err());
                    }
                    let wrong = text.replace(&format!("~{bytes}~[]"), "~9~[]");
                    assert_eq!(
                        check(
                            &wrong,
                            &plan.replace(&format!("keep {bytes} {bytes}"), "keep 9 9")
                        ),
                        Err(Invalid("shift price or effects"))
                    );
                }
            }
        }
    }

    #[test]
    fn equivalent_product_cannot_hide_an_omitted_shift() {
        let premises = Premises {
            flags: Some("RegisterUnitId(160)"),
            ..Default::default()
        };
        let text = "0![]!!0~ShiftLeftI64Immediate{shift:3}~1.0.Use,7.0.Def,~1~7~[]~[]~[RegisterUnitId(160)]~;!1,!=";
        let plan = "keep 7 7 0,0/,0 0 MulImm(_,8)~3@7,1;ShlImm(_,3)~1@7,1|input~0@0";
        let check = |plan: &str| verify(text, 1, plan, &premises, false);
        assert_eq!(check(plan), Ok([0; 4]));
        assert_eq!(
            check(&plan.replace(";ShlImm(_,3)~1@7,1", "")),
            Err(Invalid("missing original shift choice"))
        );
        assert_eq!(
            check(&plan.replace("~1@7", "~1@6")),
            Err(Invalid("shift action operands or price"))
        );
    }
}
