//! An admission claim cited by a law.
//!
//! A bodyless boundary machine's `ensures` is an axiom claim until admitted,
//! not a checked theorem (contracts.md, "Axioms and receiving policy"). The
//! signature states it as an assumed law: no proof of it is judged, and a law
//! whose body cites it rests on that assumption. Without the citation, the
//! claim's statement is not a fact the law can use.

use crate::RouteVerdict;

const NAT: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../../../../source/library/core/math/nat.omg"
));

const ALGEBRA: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../../../../source/library/core/proof/algebra.omg"
));

const PROGRAM: &str = "use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg;
boundary machine mul_zero_claim(a: |nat|::Nat, b: |nat|::Nat) -> |nat|::Nat
reaches none
ensures |proof|::Identity::<|nat|::Nat>(|nat|::mul(a, b), |nat|::Nat::Zero);
machine uses_claim(a: |nat|::Nat, b: |nat|::Nat) -> |nat|::Nat
ensures |proof|::Identity::<|nat|::Nat>(|nat|::mul(a, b), |nat|::Nat::Zero)
{
    transition {
        _ -> body(a, b)
    }
    machine body(a: |nat|::Nat, b: |nat|::Nat) -> |nat|::Nat {
        CITATION
        transition { _ -> |nat|::Nat::Zero }
    }
}
";

fn judged(citation: &str) -> Vec<Result<RouteVerdict, crate::CompilationRefusal>> {
    let typed = crate::tests::build_purpose::frontier_with_core(
        &PROGRAM.replace("CITATION", citation),
        "machine build_entry() {}",
        source_provenance::DependencyScope::Product,
        &[
            ("math/nat.omg", "Nat", NAT),
            ("math/nat.omg", "add", NAT),
            ("math/nat.omg", "mul", NAT),
            ("proof/algebra.omg", "CommutativeSemiring", ALGEBRA),
        ],
    );
    let prepared = crate::prepare_fixture(typed);
    let compilation = crate::lowering::prepare_compilation(
        &prepared,
        crate::tests::build_purpose::roster(
            &[],
            &[Some(crate::tests::build_purpose::package())],
            source_provenance::DependencyScope::Product,
        ),
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap();
    crate::judge_compilation(compilation.program)
}

#[test]
fn a_cited_admission_claim_is_an_assumed_law() {
    let verdicts = judged("mul_zero_claim(a, b);");
    let mut laws = Vec::new();
    for verdict in &verdicts {
        match verdict {
            Ok(RouteVerdict::Accepted(_)) => {}
            Ok(RouteVerdict::Laws(judgment)) => laws.extend(&judgment.laws),
            other => panic!("every part must be accepted: {other:?}"),
        }
    }
    // The citing law is proved; the claim itself is assumed, never judged.
    assert!(
        laws.iter().any(|law| law.machine == "uses_claim"),
        "{laws:?}"
    );
    assert!(
        !laws.iter().any(|law| law.machine == "mul_zero_claim"),
        "{laws:?}"
    );
}

#[test]
fn an_uncited_admission_claim_proves_nothing() {
    let verdicts = judged("");
    let text = format!("{verdicts:?}");
    assert!(
        verdicts.iter().any(|verdict| !matches!(
            verdict,
            Ok(RouteVerdict::Accepted(_) | RouteVerdict::Laws(_))
        )),
        "{text}"
    );
    assert!(text.contains("uses_claim"), "{text}");
}
