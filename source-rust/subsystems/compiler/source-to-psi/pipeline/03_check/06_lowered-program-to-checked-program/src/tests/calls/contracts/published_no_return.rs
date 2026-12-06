//! Non-return is a callable fact: an abstract requirement does not expose
//! the stronger private outcome of the body chosen to implement it.

use crate::tests::build_purpose::judge_build_all;
use crate::tests::*;

fn conformance(inline: bool, required: &str, supplied: &str, caller: &str) -> String {
    let implementation = if inline {
        format!(
            "Stops satisfies Answer {{ machine answer() -> u32 crashes? Trap {supplied} {{ crash Trap; }} }}"
        )
    } else {
        format!(
            "machine stopped() -> u32 satisfies Answer::answer crashes? Trap {supplied} {{ crash Trap; }}"
        )
    };
    let target = if inline { "Stops::answer" } else { "stopped" };
    format!(
        "trait Answer {{ machine answer() -> u32 crashes? Trap {required}; }}\n\
         {implementation}\n\
         machine build_entry() crashes? Trap {{ let value: u32 = {target}(); {caller} }}"
    )
}

/// The requirement permits a normal return with any u32. Neither the
/// implementation's impossible postcondition nor its private crash body
/// removes the caller's overflow obligation. Both inline and explicitly
/// declared conformance take the same published-contract route.
#[test]
fn a_returning_requirement_hides_its_members_private_nonreturn() {
    for inline in [false, true] {
        for supplied in ["", "ensures false"] {
            let verdicts = judge_build_all(&conformance(
                inline,
                "",
                supplied,
                "let next: u32 = value + 1;",
            ));
            let [Ok(RouteVerdict::Rejected { unproved, .. }), witnesses @ ..] = &verdicts[..]
            else {
                panic!(
                    "the returning requirement leaves an unsafe addition (inline={inline}, supplied={supplied:?})"
                );
            };
            assert!(
                unproved
                    .iter()
                    .any(|row| matches!(row.kind, ObligationKind::OperationSafety { .. }))
            );
            assert!(
                witnesses
                    .iter()
                    .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_))))
            );
            assert!(
                witnesses.iter().any(|verdict| {
                    let Ok(RouteVerdict::Accepted(accepted)) = verdict else {
                        return false;
                    };
                    accepted.elaboration.module.machines.iter().any(|machine| {
                        // This member is the program's only authored crash.
                        // A bodyless schema form cannot stand in for it.
                        machine.blocks.iter().any(|block| {
                            matches!(block.terminator, terminal_psi::Terminator::Crash { .. })
                        })
                    })
                }),
                "the actual member body is judged independently"
            );
        }
    }
}

/// A returning requirement that allows `crashes? Trap` still forces a caller
/// without crash coverage to reject, even while its conformer's private
/// guaranteed-crash body is independently accepted.
#[test]
fn a_hidden_body_still_contributes_its_deferred_crash_route() {
    let verdicts = judge_build_all(
        "trait Answer { machine answer() -> u32 crashes? Trap; }\n\
         Stops satisfies Answer { machine answer() -> u32 crashes? Trap { crash Trap; } }\n\
         machine build_entry() { let value: u32 = Stops::answer(); }",
    );
    let [Ok(RouteVerdict::Rejected { unproved, .. }), witnesses @ ..] = &verdicts[..] else {
        panic!("the requirement's crash route still needs caller coverage");
    };
    assert!(
        unproved
            .iter()
            .any(|row| matches!(row.kind, ObligationKind::CrashCoverage { .. }))
    );
    assert!(
        witnesses
            .iter()
            .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_))))
    );
}

/// Public visibility does not hide an exact checked body from its own unit.
/// The inferred outcome changes this local continuation, not the public API.
#[test]
fn a_local_public_nonreturn_still_ends_the_callers_path() {
    let verdicts = judge_build_all(
        "public machine stop() -> u32 crashes Trap { crash Trap; }\n\
         machine build_entry() crashes Trap {\n\
             let value: u32 = stop(); let next: u32 = value + 1;\n\
         }",
    );
    let [Ok(RouteVerdict::Accepted(accepted))] = &verdicts[..] else {
        panic!("the exact local body excludes the addition: {verdicts:?}");
    };
    assert_eq!(accepted.elaboration.unreachable_statements().count(), 1);
    let publication = accepted.publish_invocation().unwrap();
    let program =
        terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    let status = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(1_000))
        .unwrap();
    assert!(
        matches!(status, terminal_interpreter::TerminalExecutionStatus::Crashed(ref crash) if crash.cause == semantic_vocabulary::CrashCause::Trap),
        "{status:?}"
    );
}

/// The same public body in a dependency remains an ordinary returning API.
/// Importing its source does not let the client skip the unsafe addition.
#[test]
fn a_dependency_body_does_not_silently_publish_nonreturn() {
    let mut sources = crate::source_inputs::SourceMap::default();
    let mut syntax = None;
    let mut source_ids = Vec::with_capacity(2);
    let client_package = semantic_vocabulary::PackageKeyIdentity::from_digest([2; 32]).unwrap();
    for (path, root, text, digest) in [
        (
            "library/api.omg",
            "library",
            "public machine stop() -> u32 crashes? Trap { crash Trap; }",
            [1; 32],
        ),
        (
            "client/main.omg",
            "client",
            "machine entry() crashes? Trap { let value: u32 = stop(); let next: u32 = value + 1; }",
            [2; 32],
        ),
    ] {
        let source = sources
            .add_checked_instance(
                path.into(),
                text,
                root.into(),
                Some(semantic_vocabulary::PackageKeyIdentity::from_digest(digest).unwrap()),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        source_ids.push(source);
        let tokens = crate::frontend_fixture::Lexer::new(text)
            .tokenize()
            .unwrap();
        match &mut syntax {
            Some(syntax) => {
                crate::frontend_fixture::parse(syntax, source, &tokens).unwrap();
            }
            None => {
                syntax = Some(
                    crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens).unwrap(),
                )
            }
        }
    }
    let mut request = crate::resolution::ResolutionRequest::new(syntax.unwrap());
    request.sources = Some(std::sync::Arc::new(sources));
    request
        .top_level_bindings
        .push(crate::source_symbols::SourceScopedTopLevelBinding::new(
            source_ids[1],
            source_ids[0],
            "stop",
        ));
    let resolved = crate::resolution::test_support::resolve_complete(request).unwrap();
    let typed =
        crate::prepare_fixture(crate::typing::lower_symbol_resolved_trees(&resolved).unwrap());
    let entry = crate::tests::build_purpose::symbol(typed.trees(), "entry");
    let verdicts = crate::judge_compilation(
        crate::lowering::prepare_compilation(
            &typed,
            crate::tests::build_purpose::roster(
                &[entry],
                &[Some(client_package)],
                source_provenance::DependencyScope::Product,
            ),
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("fixture must lower to checker input")
        .program,
    );
    let [Ok(RouteVerdict::Rejected { unproved, .. })] = &verdicts[..] else {
        panic!("the dependency contract permits a returned value: {verdicts:?}");
    };
    assert!(
        unproved
            .iter()
            .any(|row| matches!(row.kind, ObligationKind::OperationSafety { .. }))
    );
}

/// A private helper with a guaranteed `crashes Trap` contract publishes no
/// normal return to its caller; changing `crashes` to optional `crashes?`
/// keeps the caller's continuation and rejects the unsafe addition.
#[test]
fn a_local_private_nonreturn_still_ends_the_callers_path() {
    let verdicts = judge_build_all(
        "machine stop() -> u32 crashes Trap { crash Trap; }\n\
         machine build_entry() crashes Trap {\n\
             let value: u32 = stop(); let next: u32 = value + 1;\n\
         }",
    );
    let [Ok(RouteVerdict::Accepted(accepted))] = &verdicts[..] else {
        panic!("the guaranteed-crash contract excludes the addition: {verdicts:?}");
    };
    assert_eq!(accepted.elaboration.unreachable_statements().count(), 1);
    accepted.publish_invocation().unwrap();

    let optional = judge_build_all(
        "machine stop() -> u32 crashes? Trap { crash Trap; }\n\
         machine build_entry() crashes? Trap {\n\
             let value: u32 = stop(); let next: u32 = value + 1;\n\
         }",
    );
    let [Ok(RouteVerdict::Rejected { unproved, .. })] = &optional[..] else {
        panic!("optional `crashes?` must keep checking the addition: {optional:?}");
    };
    assert!(
        unproved
            .iter()
            .any(|row| matches!(row.kind, ObligationKind::OperationSafety { .. })),
        "{unproved:?}"
    );
}
