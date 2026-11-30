//! Initializing a declared generic record preserves its element’s linear ownership.
use crate::tests::*;

const SOURCE: &str =
    include_str!("../../../tests/fixtures/ownership/run/declared_generic_record/main.omg");
const REPEATED: &str =
    include_str!("../../../tests/fixtures/ownership/fail/declared_generic_record_reuse/main.omg");

fn judged(text: &str) -> Vec<Result<RouteVerdict, crate::CompilationRefusal>> {
    let typed = crate::preparation::prepare_typed_trees(
        crate::tests::boundary_calls::typed(text),
        &[],
        &[],
    )
    .expect("the actual initializer must reach checked preparation");
    crate::judge_compilation(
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
    )
}

#[test]
fn typed_locals_keep_actual_generic_results_and_linear_ownership() {
    let accepted = judged(SOURCE);
    for verdict in &accepted {
        println!("declared generic result: {verdict:?}");
    }
    assert!(!accepted.is_empty());
    assert!(
        accepted
            .iter()
            .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
        "{accepted:?}"
    );

    let rejected = judged(REPEATED);
    for verdict in &rejected {
        println!("repeated generic result: {verdict:?}");
    }
    assert!(
        rejected.iter().any(|verdict| match verdict {
            Err(crate::CompilationRefusal::Elaboration(refusal))
            | Ok(RouteVerdict::FallBack(refusal)) => refusal
                .detail
                .contains("decomposition source is not a complete live value"),
            _ => false,
        }),
        "{rejected:?}"
    );
}
