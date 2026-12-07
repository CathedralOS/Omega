//! A compilation reports every machine the checker cannot read yet, not only
//! the first: reading records each refused declaration and body and goes on
//! (`crate::lowering::read::Program::keep`), and the verdict list
//! holds one refusal for each. Each refusal must be the one that machine
//! meets when read by itself, so going on never invents a refusal.

use crate::tests::*;

const ADDRESS_CAST: &str =
    "this carrier cast has no exact conversion between its operand and target scalar types";

/// Each helper casts an unbounded integer to `address`, which the reader
/// refuses: an exact conversion reaches `address` only from a fixed-width
/// carrier. The entry calls all three so the grouped reader encounters every
/// body.
const THREE_HELPERS: &str = r#"
machine first() -> u32 { let value: u = 1; let address: address = value as address; 1 }
machine second() -> u32 { let value: u = 2; let address: address = value as address; 2 }
machine third() -> u32 { let value: u = 3; let address: address = value as address; 3 }
machine entry() -> u32 {
    let a: u32 = first();
    let b: u32 = second();
    let c: u32 = third();
    a
}
"#;

/// The entry closure's verdicts, as `judge_compilation` lists them.
fn verdicts(text: &str) -> Vec<Result<RouteVerdict, crate::CompilationRefusal>> {
    let typed = crate::prepare_fixture(boundary_calls::typed(text));
    let entry = boundary_calls::entry(typed.trees());
    crate::judge_compilation(
        crate::lowering::prepare_compilation(
            &typed,
            crate::lowering::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &[entry],
                subjects: &[],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("fixture must lower to checker input")
        .program,
    )
}

/// The detail of each verdict that refuses a construct as not supported.
fn not_supported(verdicts: &[Result<RouteVerdict, crate::CompilationRefusal>]) -> Vec<String> {
    verdicts
        .iter()
        .filter_map(|verdict| match verdict {
            Ok(RouteVerdict::FallBack(refused)) => Some(refused.detail.clone()),
            _ => None,
        })
        .collect()
}

/// The statement of each verdict that rejects a construct for a language rule violation.
fn rule_violations(verdicts: &[Result<RouteVerdict, crate::CompilationRefusal>]) -> Vec<String> {
    verdicts
        .iter()
        .filter_map(|verdict| match verdict {
            Ok(RouteVerdict::Rejected { violations, .. }) if violations.len() == 1 => {
                Some(violations[0].statement.clone())
            }
            _ => None,
        })
        .collect()
}

#[test]
fn every_refused_body_is_its_own_verdict() {
    let refused = rule_violations(&verdicts(THREE_HELPERS));
    assert_eq!(refused.len(), 3, "{refused:#?}");
    for (detail, helper) in refused.iter().zip(["first", "second", "third"]) {
        assert!(
            detail.contains(ADDRESS_CAST)
                && detail.ends_with(&format!("while reading the body of `{helper}`")),
            "{detail}"
        );
    }
}

/// Going on after a refusal reads each later machine exactly as it would be
/// read alone: the refusal of `second` in the program with all three is the
/// refusal of the program whose only problem is `second`.
#[test]
fn going_on_after_a_refusal_reports_what_each_machine_meets_alone() {
    let together = rule_violations(&verdicts(THREE_HELPERS));
    assert_eq!(together.len(), 3, "{together:#?}");
    for (number, expected) in together.iter().enumerate() {
        let mut alone = THREE_HELPERS.to_owned();
        for (index, value) in ["1", "2", "3"].into_iter().enumerate() {
            if index != number {
                alone = alone.replace(
                    &format!("let value: u = {value}; let address: address = value as address; "),
                    "",
                );
            }
        }
        assert_eq!(
            rule_violations(&verdicts(&alone)),
            std::slice::from_ref(expected)
        );
    }
}

/// A machine whose signature is refused is read once. Each later caller is
/// refused as depending on it, by name, instead of reading and refusing the
/// same signature again.
#[test]
fn callers_of_a_refused_signature_name_the_refused_machine() {
    let refused = not_supported(&verdicts(
        r#"
machine scaled(value: f64) -> u32 requires value > 1.5 { 1 }
machine left() -> u32 { scaled(2.0) }
machine right() -> u32 { scaled(3.0) }
machine entry() -> u32 {
    let a: u32 = left();
    let b: u32 = right();
    a
}
"#,
    ));
    assert_eq!(refused.len(), 2, "{refused:#?}");
    assert!(
        refused[0].contains("while reading the signature of `scaled`")
            && refused[0].ends_with("while reading the body of `left`"),
        "{}",
        refused[0]
    );
    assert!(
        refused[1].contains("while reading the signature of `scaled`")
            && refused[1].ends_with("while reading the body of `right`"),
        "{}",
        refused[1]
    );
}

/// A direct reading still refuses at the first machine it cannot read, so a
/// caller that asks for one closure gets the refusal it always got.
#[test]
fn a_direct_reading_still_refuses_at_the_first() {
    let typed = boundary_calls::typed(THREE_HELPERS);
    let entry = boundary_calls::entry(&typed);
    let frozen: crate::source_state::FrozenTypedTrees = typed.into();
    let refused = crate::lowering::elaborate_for(
        &frozen,
        crate::lowering::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &[entry],
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap_err();
    assert!(
        refused.detail.contains(ADDRESS_CAST)
            && refused
                .detail
                .ends_with("while reading the body of `first`"),
        "{refused:?}"
    );
}

/// Lowering, too, goes on past a machine it cannot plan yet. Both machines
/// read; the storage plan that lowering makes for each (the reference ends
/// of `reference_ends::install`) refuses each as not supported. Both
/// refusals are verdicts, in machine order, one per machine.
#[test]
fn every_machine_lowering_cannot_plan_is_its_own_verdict() {
    let take = |name: &str| {
        format!(
            "machine {name}(value: Inner, next: Inner) -> Both {{\n\
             mutable owner: Inner = value;\n\
             let local: @mutable Inner = @mutable owner;\n\
             let taken: Inner = move $local;\n\
             $local = next;\n\
             Both {{ detached: move taken, restored: move owner }}\n}}\n"
        )
    };
    let source = format!(
        "data Inner [linear] {{ value: u32; }}\n\
         data Both [linear] {{ detached: Inner; restored: Inner; }}\n\
         {}{}",
        take("take"),
        take("take_again"),
    );
    let typed = crate::prepare_fixture(boundary_calls::typed(&source));
    let verdicts = crate::judge_compilation(
        crate::lowering::prepare_compilation(
            &typed,
            crate::lowering::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &[],
                subjects: &[None],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("fixture must lower to checker input")
        .program,
    );
    let refused: Vec<_> = verdicts
        .iter()
        .filter_map(|verdict| match verdict {
            Ok(RouteVerdict::FallBack(refused)) => Some(refused),
            _ => None,
        })
        .collect();
    assert_eq!(refused.len(), 2, "{verdicts:#?}");
    assert!(refused.iter().all(|refused| refused.detail.contains(
        "whole-referent restoration cannot yet replay this owned home's custody or qualification obligations"
    )));
    let machines: Vec<_> = refused
        .iter()
        .map(|r| r.site.in_machine().unwrap().0)
        .collect();
    assert!(machines[0] < machines[1], "{refused:#?}");
}

/// Independent structural-qualification / permission refusals in different
/// machines must all be collected and reported in one `RouteVerdict::Rejected`,
/// rather than stopping after the first failing machine.
#[test]
fn every_independent_structural_qualification_violation_is_reported() {
    let source = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
data Ticket { number: u32; }
domain Ticket::Stamped access |layout|::IssuedBy<|reflect|::callable(stamp)>;
machine stamp(ticket: Ticket) -> Ticket in Stamped { ticket as +Stamped }
machine forge_a(ticket: Ticket) -> Ticket in Stamped { ticket as +Stamped }
machine forge_b(ticket: Ticket) -> Ticket in Stamped { ticket as +Stamped }
machine entry() -> u32 {
    let a: Ticket in Stamped = forge_a(Ticket { number: 1u32 });
    let b: Ticket in Stamped = forge_b(Ticket { number: 2u32 });
    let pa: Ticket = a as -Stamped;
    let pb: Ticket = b as -Stamped;
    pa.number + pb.number
}
"#;
    let typed = boundary_calls::typed(source);
    let entry = boundary_calls::entry(&typed);
    let frozen = crate::prepare_fixture(typed);
    let mut verdicts = crate::judge_compilation(
        crate::lowering::prepare_compilation(
            &frozen,
            crate::lowering::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &[entry],
                subjects: &[],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("fixture must lower to checker input")
        .program,
    );
    assert_eq!(verdicts.len(), 1, "{verdicts:#?}");
    match verdicts.remove(0).expect("must produce a verdict") {
        RouteVerdict::Rejected { violations, .. } => {
            assert_eq!(
                violations.len(),
                2,
                "both forge_a and forge_b violations must be reported: {violations:#?}"
            );
            assert_ne!(
                violations[0].machine, violations[1].machine,
                "violations must come from distinct machines: {violations:#?}"
            );
        }
        other => panic!("expected Rejected with 2 violations, got {other:#?}"),
    }
}
