//! `core/seq.omg`'s laws over `Seq<T>`, judged by the mathematical kernel.
//!
//! `Seq<T>` is generic recursive data with a payload: its `Cons` case holds a
//! value of the type parameter beside the tail. Stage 05 declares it once as
//! a kernel inductive with one uniform parameter and reads `Seq<u64>` as that
//! declaration applied to the carrier of `u64`.

use crate::laws::{SignatureJudgment, UnprovedLaw};
use crate::tests::*;

const SEQ: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../../../../source/library/core/math/seq.omg"
));
const ALGEBRA: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../../../../source/library/core/proof/algebra.omg"
));

/// The file's declarations from `Seq<T>` on, compiled as one program with
/// `core/nat.omg`'s, as the library compiles them in one package: `seq.omg`
/// cites laws `nat.omg` keeps private. The proof views (`BagView`, `Bag`) and
/// the consuming transforms (`map`, `filter`), which take machine parameters
/// and are not mathematical definitions, are left out.
pub(in crate::tests) fn library_declarations() -> String {
    let mut program = crate::tests::nat_semiring::library_declarations();
    let start = SEQ
        .find("public data Seq<T> {")
        .expect("the data declaration");
    let mut skipping = false;
    for line in SEQ[start..].lines() {
        skipping |= [
            "public data BagView",
            "public machine Bag(",
            "machine map<",
            "machine filter<",
        ]
        .iter()
        .any(|prefix| line.starts_with(prefix));
        if !skipping {
            program.push_str(&line.replace("|nat|::", ""));
            program.push('\n');
        } else if line == "}" {
            skipping = false;
        }
    }
    program
}

pub(in crate::tests) fn judged(source: &str) -> Vec<RouteVerdict> {
    let typed = crate::tests::build_purpose::frontier_with_core(
        source,
        "machine build_entry() {}",
        source_provenance::DependencyScope::Product,
        &[("proof/algebra.omg", "CommutativeSemiring", ALGEBRA)],
    );
    let prepared = crate::prepare_fixture(typed);
    let scope = source_provenance::DependencyScope::Product;
    let compilation = crate::lowering::prepare_compilation(
        &prepared,
        crate::tests::build_purpose::roster(
            &[],
            &[Some(crate::tests::build_purpose::package())],
            scope,
        ),
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap();
    crate::judge_compilation(compilation.program)
        .into_iter()
        .map(|verdict| verdict.expect("a judged part"))
        .collect()
}

pub(in crate::tests) fn signature(verdicts: &[RouteVerdict]) -> &SignatureJudgment {
    let mut laws = None;
    for verdict in verdicts {
        match verdict {
            RouteVerdict::Accepted(_) => {}
            RouteVerdict::Laws(judgment) => {
                assert!(laws.replace(&**judgment).is_none(), "one signature");
            }
            other => panic!("every part must be accepted: {other:?}"),
        }
    }
    laws.expect("the signature's judgment")
}

pub(in crate::tests) fn unproved(verdicts: &[RouteVerdict]) -> &UnprovedLaw {
    let mut laws = verdicts.iter().filter_map(|verdict| match verdict {
        RouteVerdict::UnprovedLaws(laws) => Some(laws),
        RouteVerdict::Laws(judgment) => panic!("the law must not be accepted: {judgment:?}"),
        _ => None,
    });
    let (Some([law]), None) = (laws.next().map(Vec::as_slice), laws.next()) else {
        panic!("expected exactly one unproved law: {verdicts:?}")
    };
    law
}

/// The laws of `seq.omg`, each proved by the kernel over the native
/// inductive `Seq`.
const SEQ_LAWS: [&str; 12] = [
    "length_empty",
    "length_cons",
    "append_empty_right",
    "append_assoc",
    "length_append",
    "length_reverse",
    "reverse_append",
    "reverse_reverse",
    "reverse_snoc",
    "length_snoc",
    "snoc_append",
    "snoc_reverse",
];

#[test]
fn every_law_of_seq_is_judged() {
    let verdicts = judged(&library_declarations());
    let judgment = signature(&verdicts);
    for law in &judgment.laws {
        assert!(
            matches!(law.decision, MathematicalCoreDecision::Judged(_)),
            "{law:?}"
        );
    }
    for machine in SEQ_LAWS {
        let law = judgment
            .laws
            .iter()
            .find(|law| law.machine == machine)
            .unwrap_or_else(|| panic!("`{machine}` is judged"));
        eprintln!("{machine}: {} conversion steps", law.conversion_steps);
    }
    // `Seq<u64>` is the generic block applied to the carrier of `u64`.
    assert!(
        judgment
            .carriers
            .iter()
            .any(|carrier| carrier.type_identity.contains("Seq")),
        "{:?}",
        judgment
            .carriers
            .iter()
            .map(|carrier| &carrier.type_identity)
            .collect::<Vec<_>>()
    );
}

#[test]
fn a_false_law_over_seq_is_refused() {
    let source = library_declarations().replace(
        "|proof|::Identity::<Seq<u64>>(reverse(reverse(s)), s)",
        "|proof|::Identity::<Seq<u64>>(reverse(s), s)",
    );
    let verdicts = judged(&source);
    let law = unproved(&verdicts);
    assert_eq!(law.machine, "reverse_reverse", "{law:?}");
}

#[test]
fn a_seq_law_without_its_induction_hypothesis_is_refused() {
    // `length_reverse`'s step cites itself at the tail; citing nothing there
    // leaves the step's goal open.
    let source = library_declarations().replace(
        "transition { _ -> Nat::Succ { prev: length_reverse(tail) } }",
        "transition { _ -> Nat::Succ { prev: length(tail) } }",
    );
    assert_ne!(source, library_declarations(), "the citation is removed");
    let verdicts = judged(&source);
    let law = unproved(&verdicts);
    assert_eq!(law.machine, "length_reverse", "{law:?}");
}

/// Generic data over `Seq<T>` whose recursion `rest` is at `rest_type`,
/// with one field `item: item_type`, and one law about it.
fn generic_program(item_type: &str, rest_type: &str) -> String {
    format!(
        "{}
data Tagged<T> {{
    case Nil;
    case More(item: {item_type}, rest: {rest_type});
}}

machine count(t: Tagged<u64>) -> Nat
terminates by t
{{
    transition t {{
        Tagged::Nil -> Nat::Zero,
        Tagged::More {{ item, rest }} -> Nat::Succ {{ prev: count(rest) }}
    }}
}}

machine count_nil()
ensures
    |proof|::Identity::<Nat>(count(Tagged::Nil), Nat::Zero)
{{
}}
",
        library_declarations()
    )
}

#[test]
fn generic_data_with_a_field_of_its_parameter_is_judged() {
    let verdicts = judged(&generic_program("T", "Tagged<T>"));
    let judgment = signature(&verdicts);
    assert!(
        judgment.laws.iter().any(|law| law.machine == "count_nil"
            && matches!(law.decision, MathematicalCoreDecision::Judged(_))),
        "{judgment:?}"
    );
}

#[test]
fn generic_data_with_a_field_applying_its_parameter_is_judged_at_its_application() {
    // `Seq<T>` names the parameter inside another application, which no
    // uniform parameter of one generic block states. `Tagged<u64>` is
    // declared as written instead, with a `Seq<u64>` payload.
    let verdicts = judged(&generic_program("Seq<T>", "Tagged<T>"));
    let judgment = signature(&verdicts);
    assert!(
        judgment.laws.iter().any(|law| law.machine == "count_nil"
            && matches!(law.decision, MathematicalCoreDecision::Judged(_))),
        "{judgment:?}"
    );
}

#[test]
fn a_false_law_over_generic_data_declared_at_its_application_is_refused() {
    let source = generic_program("Seq<T>", "Tagged<T>").replace(
        "count(Tagged::Nil), Nat::Zero)",
        "count(Tagged::Nil), Nat::Succ { prev: Nat::Zero })",
    );
    assert_ne!(
        source,
        generic_program("Seq<T>", "Tagged<T>"),
        "the law is changed"
    );
    let verdicts = judged(&source);
    let law = unproved(&verdicts);
    assert_eq!(law.machine, "count_nil", "{law:?}");
}

#[test]
fn generic_data_recursive_at_other_arguments_is_judged_at_its_application() {
    // A recursion at `Tagged<u64>` inside `Tagged<T>` is not uniform in the
    // parameter, but `Tagged<u64>` holds itself as written.
    let verdicts = judged(&generic_program("T", "Tagged<u64>"));
    let judgment = signature(&verdicts);
    assert!(
        judgment.laws.iter().any(|law| law.machine == "count_nil"
            && matches!(law.decision, MathematicalCoreDecision::Judged(_))),
        "{judgment:?}"
    );
}

/// `reverse_reverse`'s published proof evidence, with `forge` applied to the
/// recursor of the generic `Seq` block in its signature, through the wire
/// format a Psi consumer reads, and the kernel's verdict on it.
fn verify_forged(
    forge: impl FnOnce(&mut proof_admission::TermArena, &mut Vec<proof_admission::Declaration>, usize),
) -> Result<(), proof_admission::CoreError> {
    let verdicts = judged(&library_declarations());
    let judgment = signature(&verdicts);
    let law = judgment
        .laws
        .iter()
        .find(|law| law.machine == "reverse_reverse")
        .expect("the law is judged");
    let mut decoded =
        terminal_codec::decode_mathematical_proof_evidence(&law.proof_evidence).unwrap();
    // The block's recursor: the one whose family has a uniform parameter.
    let signature = &mut decoded.proof_evidence.signature;
    let recursor = signature
        .iter()
        .position(|declaration| match declaration.kind {
            proof_admission::DeclarationKind::Recursor { inductive } => matches!(
                signature[inductive as usize].kind,
                proof_admission::DeclarationKind::Inductive { num_params: 1, .. }
            ),
            _ => false,
        })
        .expect("the generic block's recursor");
    forge(&mut decoded.arena, signature, recursor);
    let bytes =
        terminal_codec::encode_mathematical_proof_evidence(&decoded.arena, &decoded.proof_evidence)
            .expect("a forged proof evidence record still encodes");
    let mut read = terminal_codec::decode_mathematical_proof_evidence(&bytes).unwrap();
    proof_admission::verify_mathematical_proof_evidence(
        &mut read.arena,
        &read.proof_evidence,
        &mut Default::default(),
    )
    .map(|_| ())
}

#[test]
fn a_published_seq_proof_checks_on_its_own() {
    verify_forged(|_, _, _| {}).expect("the proof evidence as published verifies");
}

#[test]
fn a_published_seq_proof_with_a_forged_recursor_type_is_refused() {
    // The recursor stated at the family's own type: not the type the kernel
    // derives from the block.
    let refused = verify_forged(|_, signature, recursor| {
        let proof_admission::DeclarationKind::Recursor { inductive } = signature[recursor].kind
        else {
            unreachable!()
        };
        signature[recursor].ty = signature[inductive as usize].ty;
    });
    assert_eq!(
        refused,
        Err(proof_admission::CoreError::InvalidRecursorType)
    );
}

#[test]
fn a_published_seq_proof_whose_recursor_is_an_assumption_is_refused() {
    // The same type as an ordinary assumption: it no longer computes on the
    // block's constructors, and the block lacks its recursor.
    let refused = verify_forged(|_, signature, recursor| {
        let ty = signature[recursor].ty;
        let level_arity = signature[recursor].level_arity;
        signature[recursor] = proof_admission::Declaration::assumption(level_arity, ty);
    });
    assert!(refused.is_err(), "{refused:?}");
}

/// A machine generic over its element type, `count<T>`, and one law about
/// its application at `u64`, which claims `claim` of one more element.
fn counted_at_a_type(claim: &str) -> String {
    format!(
        "{}
data Tagged<T> {{
    case Nil;
    case More(item: T, rest: Tagged<T>);
}}

machine count<T>(t: Tagged<T>) -> Nat
terminates by t
{{
    transition t {{
        Tagged::Nil -> Nat::Zero,
        Tagged::More {{ item, rest }} -> Nat::Succ {{ prev: count::<T>(rest) }}
    }}
}}

machine count_more(x: u64, t: Tagged<u64>)
ensures
    |proof|::Identity::<Nat>(count::<u64>(Tagged::More {{ item: x, rest: t }}), {claim})
{{
}}
",
        library_declarations()
    )
}

#[test]
fn a_machine_generic_over_types_is_judged_at_each_closed_application() {
    // Typed preparation generates `count` at `u64` for the clause's call;
    // the law must use the definition at that element type.
    let verdicts = judged(&counted_at_a_type("Nat::Succ { prev: count::<u64>(t) }"));
    let judgment = signature(&verdicts);
    assert!(
        judgment.laws.iter().any(|law| law.machine == "count_more"
            && matches!(law.decision, MathematicalCoreDecision::Judged(_))),
        "{judgment:?}"
    );
}

#[test]
fn a_false_law_of_a_machine_generic_over_types_is_refused() {
    let verdicts = judged(&counted_at_a_type("count::<u64>(t)"));
    assert_eq!(unproved(&verdicts).machine, "count_more");
}

#[test]
fn a_law_over_open_list_elements_requires_a_proof_without_any_callers() {
    const SOURCE: &str = r#"
use {omega}/language/core/proof/foundation.omg as proof;
public data List<T> { case Nil; case Cons(head: T, tail: List<T>); }
public machine same<T>(xs: List<T>, ys: List<T>)
ensures |proof|::Identity::<List<T>>(xs, xs) {}
"#;
    let accepted = judged(SOURCE);
    let sig = signature(&accepted);
    let law = sig.laws.iter().find(|law| law.machine == "same").unwrap();
    let mut checked =
        terminal_codec::decode_mathematical_proof_evidence(&law.proof_evidence).unwrap();
    proof_admission::verify_mathematical_proof_evidence(
        &mut checked.arena,
        &checked.proof_evidence,
        &mut Default::default(),
    )
    .unwrap();
    let closure =
        proof_admission::proof_evidence_assumption_closure(&checked.arena, &checked.proof_evidence);
    assert_eq!(closure.len(), 1, "only the arbitrary element carrier");
    let carrier = &checked.proof_evidence.signature[*closure.first().unwrap() as usize];
    assert!(carrier.body.is_none());
    assert!(matches!(
        checked.arena.get(carrier.ty),
        proof_admission::Term::Sort(_)
    ));
    let rejected = judged(&SOURCE.replace("(xs, xs)", "(xs, ys)"));
    assert_eq!(unproved(&rejected).machine, "same");
    let separate = SOURCE
        .replace("same<T>", "same<T, U>")
        .replace("ys: List<T>", "ys: List<U>");
    signature(&judged(&separate));
    let crossed = judged(&separate.replace("(xs, xs)", "(xs, ys)"));
    assert!(
        crossed.iter().any(|part| matches!(
            part,
            RouteVerdict::Rejected { violations, .. }
                if violations.iter().any(|violation| {
                    violation
                        .statement
                        .contains("Identity operand differs from the written carrier")
                })
        )),
        "{crossed:?}"
    );
}

#[test]
fn open_list_reversal_uses_its_tail_induction_hypothesis() {
    const SOURCE: &str =
        include_str!("../../../../tests/fixtures/generic_list/pass/reverse_reverse/main.omg");
    let judged_laws = judged(SOURCE);
    let accepted = signature(&judged_laws);
    let mut helper_keys = Vec::new();
    for law in &accepted.laws {
        let mut decoded =
            terminal_codec::decode_mathematical_proof_evidence(&law.proof_evidence).unwrap();
        proof_admission::verify_mathematical_proof_evidence(
            &mut decoded.arena,
            &decoded.proof_evidence,
            &mut Default::default(),
        )
        .unwrap();
        let closure = proof_admission::proof_evidence_assumption_closure(
            &decoded.arena,
            &decoded.proof_evidence,
        );
        let mut citations = Vec::new();
        let mut element_types = Vec::new();
        for index in closure {
            let entry = &decoded.proof_evidence.signature[index as usize];
            assert!(entry.body.is_none());
            if matches!(
                decoded.arena.get(entry.ty),
                proof_admission::Term::Sort(proof_admission::Sort::Type(_))
            ) {
                element_types.push(index);
            } else {
                let mut premise = decoded.proof_evidence.clone();
                premise.expected = entry.ty;
                citations.push(
                    terminal_codec::theorem_implication_key(&decoded.arena, &premise).unwrap(),
                );
            }
        }
        assert_eq!(element_types.len(), 1, "one arbitrary element type");
        let arena = &decoded.arena;
        let proof_admission::Term::Pi { domain, .. } = arena.get(decoded.proof_evidence.expected)
        else {
            panic!("expected a law quantified over lists");
        };
        let proof_admission::Term::Constant { declaration, .. } = arena.get(domain) else {
            panic!("expected list carrier, got {:?}", arena.get(domain));
        };
        let list = decoded.proof_evidence.signature[declaration as usize]
            .body
            .expect("applied List type");
        let proof_admission::Term::Apply { argument, .. } = arena.get(list) else {
            panic!("expected applied List, got {:?}", arena.get(list));
        };
        assert!(
            matches!(arena.get(argument), proof_admission::Term::Constant { declaration, .. } if declaration == element_types[0]),
            "the list input uses the arbitrary element type"
        );
        match law.machine.as_str() {
            "aux_twice" => {
                assert!(
                    citations.is_empty(),
                    "induction requires no axiom about the elements"
                );
                helper_keys.push(
                    terminal_codec::theorem_implication_key(
                        &decoded.arena,
                        &decoded.proof_evidence,
                    )
                    .unwrap(),
                );
            }
            "reverse_reverse" => {
                assert_eq!(citations.len(), 1);
                assert!(
                    helper_keys.contains(&citations[0]),
                    "the one hypothesis has the actual helper's checked type"
                );
            }
            other => panic!("unexpected law {other}"),
        }
    }
    assert!(
        accepted
            .laws
            .iter()
            .any(|law| law.machine == "reverse_reverse")
    );
    for (written, replacement, name) in [
        (
            "reverse::<T>(reverse::<T>(xs)), xs",
            "reverse::<T>(xs), xs",
            "reverse_reverse",
        ),
        (
            "aux_twice::<T>(tail, List::Cons { head: head, tail: ys });",
            "",
            "aux_twice",
        ),
    ] {
        assert_eq!(SOURCE.matches(written).count(), 1);
        let denied = judged(&SOURCE.replace(written, replacement));
        assert!(denied.iter().any(|verdict| matches!(verdict, RouteVerdict::UnprovedLaws(laws) if laws.iter().any(|law| law.machine == name))));
    }
}

/// `same_count<T>`, a proposition generic over the element type, applied at
/// `u64` by a law whose two sides are `left` and `right`.
fn related_at_a_type(left: &str, right: &str) -> String {
    format!(
        "{}
let same_count<T>(a: Tagged<T>, b: Tagged<T>): |proof|::Type<0> =
    |proof|::Identity::<Nat>(count::<T>(a), count::<T>(b));

machine same_count_more(x: u64, y: u64, t: Tagged<u64>)
ensures
    same_count::<u64>({left}, {right})
{{
}}
",
        counted_at_a_type("Nat::Succ { prev: count::<u64>(t) }")
    )
}

#[test]
fn a_proposition_generic_over_types_is_read_at_each_closed_application() {
    // The clause selects `same_count` at `u64`, whose formula applies
    // `count` at `u64`; neither template is a declaration.
    let verdicts = judged(&related_at_a_type(
        "Tagged::More { item: x, rest: t }",
        "Tagged::More { item: y, rest: t }",
    ));
    let judgment = signature(&verdicts);
    assert!(
        judgment
            .laws
            .iter()
            .any(|law| law.machine == "same_count_more"
                && matches!(law.decision, MathematicalCoreDecision::Judged(_))),
        "{judgment:?}"
    );
}

#[test]
fn a_false_law_of_a_proposition_generic_over_types_is_refused() {
    let verdicts = judged(&related_at_a_type("Tagged::More { item: x, rest: t }", "t"));
    assert_eq!(unproved(&verdicts).machine, "same_count_more");
}
