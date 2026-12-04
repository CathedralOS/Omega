//! A crash route over the identity of two fields reaches the callers that
//! may crash with it.
//!
//! `inspect` may abort when its two borrowed messages are identical. `main`
//! calls it, so its body narrows its written `crashes? Abort` to that route
//! restated over its own formal (`main.left`, `main.right`). Its caller
//! `entry` passes uninitialized storage, which no input supplies, so the
//! route cannot be restated there. An unconditional `crashes? Abort` covers
//! the call whatever the route says; without it the call is refused.

use crate::RouteVerdict;

const PROGRAM: &str = "use {omega}/language/core/foundation.omg as proof;
data Message { active: bool; code: u32; }
data Main { left: Message; right: Message; }
machine inspect(main: @Main)
crashes? Abort
    |proof|::Identity::<Message>(main.left, main.right)
{}
machine main(main: @mutable Main)
crashes? Abort
{
    inspect(main);
}
machine entry()
CEILING
{
    let mutable storage: Main;
    main(@mutable storage);
}
";

fn judged(ceiling: &str) -> Vec<Result<RouteVerdict, crate::CompilationRefusal>> {
    let typed = crate::tests::build_purpose::frontier_with_core(
        &PROGRAM.replace("CEILING", ceiling),
        "machine build_entry() {}",
        source_provenance::DependencyScope::Product,
        &[],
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
fn an_unconditional_ceiling_covers_an_identity_route_over_unsupplied_storage() {
    for verdict in judged("crashes? Abort") {
        assert!(
            matches!(
                verdict,
                Ok(RouteVerdict::Accepted(_) | RouteVerdict::Laws(_))
            ),
            "{verdict:?}"
        );
    }
    // Without a ceiling the route must be stated at the call, and no input
    // supplies the uninitialized storage it names.
    let refused = judged("").into_iter().any(|verdict| {
        format!("{verdict:?}").contains("no single input supplies this projected value")
    });
    assert!(refused, "a caller that publishes no Abort route is refused");
}
