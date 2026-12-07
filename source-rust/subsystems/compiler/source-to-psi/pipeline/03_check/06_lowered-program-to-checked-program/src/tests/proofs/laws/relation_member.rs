//! A machine that satisfies a core relation law directly.
//!
//! `Antisymmetric<C, R>` ensures `|proof|::Identity::<C>(left, right)`. A
//! machine that names `Antisymmetric<Carrier, related>::antisymmetric` in its
//! `satisfies` clause reads that clause through the requirement's closed copy
//! at `C = Carrier`. When `related` compares every field of `Carrier`, the
//! premises prove the identity; when it ignores a field they do not.

use crate::RouteVerdict;

const RELATION: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../../../../source/library/core/proof/relation.omg"
));

const PROGRAM: &str = "use {omega}/language/core/proof/relation.omg;
use {omega}/language/core/proof/foundation.omg as proof;
data Carrier { code: u32; FIELDS }
let related(left: Carrier, right: Carrier): |proof|::Strict<0> = left.code == right.code;
machine related_antisymmetric(left: Carrier, right: Carrier)
satisfies |relation|::Antisymmetric<Carrier, related>::antisymmetric
requires
    related(left, right),
    related(right, left)
ensures |proof|::Identity::<Carrier>(left, right)
{
}
";

fn judged(fields: &str) -> Vec<Result<RouteVerdict, crate::CompilationRefusal>> {
    judged_source(&PROGRAM.replace("FIELDS", fields))
}

fn judged_source(source: &str) -> Vec<Result<RouteVerdict, crate::CompilationRefusal>> {
    let typed = crate::tests::build_purpose::frontier_with_core(
        source,
        "machine build_entry() {}",
        source_provenance::DependencyScope::Product,
        &[("proof/relation.omg", "Antisymmetric", RELATION)],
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
fn a_direct_member_reads_the_identity_its_requirement_ensures() {
    for verdict in judged("") {
        assert!(
            matches!(
                verdict,
                Ok(RouteVerdict::Accepted(_) | RouteVerdict::Laws(_))
            ),
            "{verdict:?}"
        );
    }
    // `related` ignores `spare`, so equal codes do not identify carriers.
    let verdicts = judged("spare: u32;");
    assert!(
        verdicts.iter().any(|verdict| !matches!(
            verdict,
            Ok(RouteVerdict::Accepted(_) | RouteVerdict::Laws(_))
        )),
        "{verdicts:?}"
    );
    assert!(
        !format!("{verdicts:?}").contains("lost the source selection"),
        "{verdicts:?}"
    );
}

#[test]
fn record_predicate_arguments_keep_the_callers_result_scope() {
    let source = "use {omega}/language/core/proof/foundation.omg as proof;
        data Carrier { code: u32; }
        let related(left: Carrier, right: Carrier): |proof|::Strict<0> = left.code == right.code;
        let alias(left: Carrier, right: Carrier): |proof|::Strict<0> = related(left, right);
        machine copy(input: Carrier) -> Carrier
        ensures alias(result, input)
        { Carrier { code: input.code } }
        machine main() { }
    ";
    let verdicts = judged_source(source);
    assert!(
        verdicts.iter().all(|verdict| matches!(
            verdict,
            Ok(RouteVerdict::Accepted(_) | RouteVerdict::Laws(_))
        )),
        "{verdicts:?}"
    );
    let wrong = source.replace("code: input.code", "code: 7");
    let verdicts = judged_source(&wrong);
    assert!(
        verdicts.iter().any(|verdict| matches!(
            verdict,
            Ok(RouteVerdict::Rejected { unproved, .. }) if unproved.iter().any(|obligation|
                obligation.statement.contains("ensures") && obligation.statement.contains("copy"))
        )),
        "{verdicts:?}"
    );
}
