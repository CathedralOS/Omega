//! Loans of a case payload. Read from source, as a Build program: the
//! toolchain's `Build::request_dependency` dispatches on a `Source` and hands
//! the selected case's views to the request it makes.
//!
//! A payload field is a place like any other projected place, one that
//! exists only while its case is selected. patterns.md, "A sum held in a
//! field": "The case fact belongs to the place", and "Payload mutation and
//! case replacement retain ordinary subject invalidation and loan rules."
//! So a loan of a payload is a loan of that exact place, formed where the
//! sum is known to hold the case, and it conflicts with whatever overlaps
//! it, as a loan of a field does.

use crate::tests::build_purpose::judge_build;
use crate::tests::*;

/// `accepted` for a program the checker accepts and can publish. For one it
/// judges wrong, the rule it breaks, what it could not establish or the loan
/// that conflicts. Else the refusal's text.
fn verdict(build: &str) -> String {
    match judge_build(build) {
        Err(crate::CompilationRefusal::Elaboration(refusal))
        | Ok(RouteVerdict::FallBack(refusal)) => refusal.detail,
        Ok(RouteVerdict::Accepted(accepted)) => {
            accepted.publish_invocation().unwrap();
            "accepted".to_owned()
        }
        Ok(RouteVerdict::Rejected {
            violations,
            unestablished,
            conflicts,
            ..
        }) => match (&violations[..], &unestablished[..], &conflicts[..]) {
            ([], [one], []) => one.detail.to_owned(),
            ([], [], [one]) => one.statement.clone(),
            ([one], [], []) => one.statement.clone(),
            _ => panic!("{violations:?} {unestablished:?} {conflicts:?}"),
        },
        other => panic!("{other:?}"),
    }
}

const NO_CASE: &str = "cannot prove selected case for payload access: a path to this access does not establish the case";

const VIEWS: &str = r#"
data Source<'storage> {
    case Path(location: @'storage [u8]);
    case Git(repository: @'storage [u8], revision: u32);
}
machine take(view: @[u8]) { }
machine measure(view: @[u8]) -> u32 { 1 }
"#;

const SCALARS: &str = r#"
data Source [copy] {
    case Path(location: u32);
    case Git(repository: u32, revision: u32);
}
machine look(value: @u32) -> u32 { 1 }
machine bump(value: @mutable u32) -> u32 { 1 }
machine two(value: @mutable u32, other: @u32) -> u32 { 1 }
machine both(held: @mutable Source, value: @u32) -> u32 { 1 }
machine replace(held: @mutable Source) { }
"#;

#[test]
fn remaining_arrivals_establish_both_case_payloads_in_the_final_row() {
    let source = r#"
data Choice [copy] { case Item(value: u64); case Empty; }
machine build_entry(left: @Choice, right: @Choice) -> u64 {
    transition (left, right) {
        (Choice::Empty, _) -> answer(1u64),
        (Choice::Item { value }, Choice::Empty) -> answer(value),
        (Choice::Item { value as a }, Choice::Item { value as b }) -> answer(a ^ b),
    }
    machine answer(value: u64) -> u64 { value }
}
"#;
    let result = judge_build(source).unwrap();
    assert!(matches!(result, RouteVerdict::Accepted(_)), "{result:?}");
}

#[test]
fn membership_of_a_constructed_case_proves_its_boolean_result() {
    let machine = |test: &str| {
        format!(
            r#"{SCALARS}
machine build_entry() -> bool
ensures result {{
    let source: Source = Source::Path {{ location: 1u32 }};
    {test}
}}
"#
        )
    };
    assert_eq!(verdict(&machine("source in Source::Path")), "accepted");
    let result = judge_build(&machine("source in Source::Git")).unwrap();
    let unproved = match result {
        RouteVerdict::Rejected { unproved, .. } | RouteVerdict::Incomplete(unproved) => unproved,
        other => panic!("{other:?}"),
    };
    assert!(
        unproved
            .iter()
            .any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))
    );
}

#[test]
fn an_indexed_case_payload_proves_a_recursive_arrival() {
    const SOURCE: &str = r#"
domain i64::FileHandle requires self != -1;
data Frame [copy] {
    case Empty;
    case Directory(handle: i64 in FileHandle);
}
machine entry(frames: @mutable [Frame; 2], depth: u64, restart: u8) -> i64
terminates?
requires depth > 0 && depth <= 2 && restart <= 1 {
    transition { _ -> blocks? next(frames, depth, restart) }
    machine next(frames: @mutable [Frame; 2], depth: u64, restart: u8) -> i64
    terminates?
    requires depth > 0 && depth <= 2 && restart <= 1 {
        transition frames[depth - 1] {
            Frame::Directory { handle } -> blocks? directory(frames, depth, restart, handle),
            Frame::Empty -> 0i64
        }
    }
    machine directory(frames: @mutable [Frame; 2], depth: u64, restart: u8,
        handle: i64 in FileHandle) -> i64
    terminates?
    requires depth > 0 && depth <= 2 && restart <= 1 {
        transition restart == 1 {
            true -> blocks? next(frames, depth, 0u8),
            false -> (handle as -FileHandle)
        }
    }
}
"#;

    let negative = SOURCE.replacen(
        "    requires depth > 0 && depth <= 2 && restart <= 1 {\n        transition restart",
        "    requires depth > 0 && depth < 2 && restart <= 1 {\n        transition restart",
        1,
    );
    assert_ne!(negative, SOURCE);

    for (source, accepts) in [(negative.as_str(), false), (SOURCE, true)] {
        let typed = boundary_calls::typed(source);
        let entry = boundary_calls::entry(&typed);
        let elaboration = crate::lowering::elaborate_for(
            &typed,
            crate::tests::build_purpose::roster(
                &[entry],
                &[],
                source_provenance::DependencyScope::Product,
            ),
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("the indexed frame cycle lowers");

        // Each lowered copy of the nested cycle may contain this authored
        // call. Bind its source position to the destination's actual arrival.
        let callee_start = source.find("blocks? directory(").unwrap() + "blocks? ".len();
        let mut arrivals = Vec::new();
        for (machine, sources) in elaboration.sources.iter() {
            let tables = elaboration.tables.machines.get(machine).unwrap();
            for (edge, origin) in sources.edges.iter() {
                if origin
                    .span()
                    .is_none_or(|span| span.span.start != callee_start)
                {
                    continue;
                }
                let edge_row = tables.edges.get(edge).unwrap();
                let terminal_check_tables::edges::Destination::Block(head) = edge_row.destination
                else {
                    panic!("the authored call must transfer to a block");
                };
                let (_, member) = sources
                    .heads
                    .iter()
                    .find(|(block, _)| *block == head)
                    .unwrap();
                assert_eq!(elaboration.names.get(*member).unwrap().machine, "directory");
                let lowered = elaboration.module.machine(machine).unwrap();
                let from = lowered
                    .blocks
                    .iter()
                    .find(|block| block.id == edge_row.source)
                    .unwrap();
                assert!(matches!(&from.terminator,
                    terminal_psi::Terminator::Jump { edge: jump, target, arguments, structural_arguments, .. }
                    if *jump == edge && *target == head
                        && arguments.len() == 3 && structural_arguments.len() == 1));
                let (obligation, row) = tables
                    .obligations
                    .iter()
                    .find(|(_, row)| row.kind == (ObligationKind::ArrivalInvariant { edge }))
                    .expect("the terminal directory edge owes an arrival invariant");
                assert_eq!(row.created_at, ProgramPoint::Edge(edge));
                assert_eq!(sources.obligations.get(obligation), Some(origin));
                assert!(
                    elaboration
                        .module
                        .proofs
                        .scalar_block_invariants
                        .iter()
                        .any(|invariant| invariant.machine == machine
                            && invariant.header == head
                            && invariant
                                .arrivals
                                .iter()
                                .any(|arrival| arrival.edge == edge
                                    && arrival.obligation == obligation))
                );
                arrivals.push((machine, obligation, edge, *origin));
            }
        }
        assert!(
            !arrivals.is_empty(),
            "lowering must retain the directory arrival"
        );

        let verdict = judge(Ok(elaboration)).unwrap();
        let directory_refused = matches!(&verdict, RouteVerdict::Rejected {
            formations, violations, unproved, unestablished, conflicts, exceeded
        } if formations.is_empty() && violations.is_empty() && unestablished.is_empty()
            && conflicts.is_empty() && exceeded.is_empty() && !unproved.is_empty()
            && unproved.iter().all(|row| {
                row.cause == UnprovedCause::NoDerivation
                    && row.statement.contains("call directory from next")
                    && arrivals.iter().any(|&(machine, obligation, edge, origin)| {
                        row.machine == machine && row.source == crate::ObligationSource::Lowered(obligation)
                            && row.kind == (ObligationKind::ArrivalInvariant { edge })
                            && row.site == origin
                    })
            }));
        if accepts {
            match verdict {
                RouteVerdict::Accepted(accepted) => {
                    accepted.publish_invocation().unwrap();
                }
                refused if directory_refused => {
                    panic!(
                        "the indexed case payload did not prove its recursive arrival: {refused:?}"
                    );
                }
                other => {
                    panic!("unexpected outcome for the unchanged recursive arrival: {other:?}")
                }
            }
        } else {
            assert!(
                directory_refused,
                "tightening directory's depth bound must refuse its authored recursive arrival: {verdict:?}"
            );
        }
    }
}

/// A vacated slot from an earlier iteration cannot supply the selected
/// payload of the frame copied before this iteration's slot replacement.
#[test]
fn a_copied_case_payload_keeps_its_domain_across_recursive_vacation() {
    const SOURCE: &str = r#"
domain i64::FileHandle requires self != -1;
data Frame [copy] {
    case Empty;
    case Directory(handle: i64 in FileHandle);
}
machine entry(frames: @mutable [Frame; 2], count: u64, original: u32) -> u32
terminates?
requires count <= 2 {
    transition { _ -> blocks? next(frames, count, original) }
    machine next(frames: @mutable [Frame; 2], count: u64, original: u32) -> u32
    terminates?
    requires count <= 2 {
        transition count > 0 {
            true -> blocks? pop(frames, count, original),
            false -> (original)
        }
    }
    machine pop(frames: @mutable [Frame; 2], count: u64, original: u32) -> u32
    terminates?
    requires count > 0 && count <= 2 {
        let frame: Frame = frames[count - 1];
        frames[count - 1] = Frame::Empty;
        transition frame {
            Frame::Empty -> blocks? next(frames, count - 1, original),
            Frame::Directory { handle } -> blocks? close(frames, count - 1, original, handle)
        }
    }
    machine close(frames: @mutable [Frame; 2], count: u64, original: u32,
        handle: i64 in FileHandle) -> u32
    terminates?
    requires count < 2 {
        transition (handle as -FileHandle) != 0 {
            true -> blocks? release(frames, count, original, handle),
            false -> blocks? next(frames, count, original)
        }
    }
    machine release(frames: @mutable [Frame; 2], count: u64, original: u32,
        handle: i64 in FileHandle) -> u32
    terminates?
    requires count < 2 && (handle as -FileHandle) != 0 {
        transition { _ -> blocks? next(frames, count, original) }
    }
}
"#;
    let negative = SOURCE.replacen(
        "    requires count < 2 {\n",
        "    requires count < 1 {\n",
        1,
    );
    assert_ne!(negative, SOURCE);
    for (source, accepts) in [(negative.as_str(), false), (SOURCE, true)] {
        let typed = boundary_calls::typed(source);
        let entry = boundary_calls::entry(&typed);
        let elaboration = crate::lowering::elaborate_for(
            &typed,
            crate::tests::build_purpose::roster(
                &[entry],
                &[],
                source_provenance::DependencyScope::Product,
            ),
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("the copied frame cycle lowers");
        let callee_start = source.find("blocks? close(").unwrap() + "blocks? ".len();
        let mut arrivals = Vec::new();
        for (machine, sources) in elaboration.sources.iter() {
            let tables = elaboration.tables.machines.get(machine).unwrap();
            for (edge, origin) in sources.edges.iter() {
                if origin
                    .span()
                    .is_none_or(|span| span.span.start != callee_start)
                {
                    continue;
                }
                let edge_row = tables.edges.get(edge).unwrap();
                let terminal_check_tables::edges::Destination::Block(head) = edge_row.destination
                else {
                    continue;
                };
                if !sources.heads.iter().any(|(block, member)| {
                    *block == head && elaboration.names.get(*member).unwrap().machine == "close"
                }) {
                    continue;
                }
                let (obligation, row) = tables
                    .obligations
                    .iter()
                    .find(|(_, row)| row.kind == (ObligationKind::ArrivalInvariant { edge }))
                    .expect("the actual close edge owes its arrival invariant");
                assert_eq!(row.created_at, ProgramPoint::Edge(edge));
                assert_eq!(sources.obligations.get(obligation), Some(origin));
                arrivals.push((machine, obligation, edge, *origin));
            }
        }
        assert!(
            !arrivals.is_empty(),
            "the authored close arrival must survive lowering"
        );
        let verdict = judge(Ok(elaboration)).unwrap();
        if accepts {
            match verdict {
                RouteVerdict::Accepted(accepted) => {
                    accepted.publish_invocation().unwrap();
                }
                other => panic!("the selected copied payload must retain its domain: {other:?}"),
            }
        } else {
            assert!(
                matches!(&verdict, RouteVerdict::Rejected {
                    formations, violations, unproved, unestablished, conflicts, exceeded
                } if formations.is_empty() && violations.is_empty() && unestablished.is_empty()
                    && conflicts.is_empty() && exceeded.is_empty() && !unproved.is_empty()
                    && arrivals.iter().any(|&(machine, obligation, edge, origin)| {
                        unproved.iter().any(|row| {
                            row.machine == machine
                                && row.source == crate::ObligationSource::Lowered(obligation)
                                && row.kind == (ObligationKind::ArrivalInvariant { edge })
                                && row.site == origin
                        })
                    })
                    && unproved.iter().all(|row| {
                        row.cause == UnprovedCause::NoDerivation
                            && row.statement.contains("call close from pop")
                            && arrivals.iter().any(|&(machine, obligation, edge, origin)| {
                                (row.machine == machine
                                    && row.source == crate::ObligationSource::Lowered(obligation)
                                    && row.kind == (ObligationKind::ArrivalInvariant { edge })
                                    && row.site == origin)
                                    || (matches!(row.kind, ObligationKind::CallRequirement { .. })
                                        && row.site == origin)
                            })
                    })),
                "the stricter count must refuse its exact authored close arrival: {verdict:?}"
            );
        }
    }
}

/// Build's Source dispatch forwards a shared builder and the selected payload.
/// Its Git case contains another sum, passed to the helper that selects it.
#[test]
fn a_dispatch_arm_forwards_its_shared_borrow_and_nested_payload() {
    assert_eq!(
        verdict(
            r#"
data Builder { count: u32; }
data Selection<'storage> {
    case Root;
    case Named(package: @'storage [u8]);
}
data Source<'storage> {
    case Path(location: @'storage [u8]);
    case Git(repository: @'storage [u8], revision: @'storage [u8], selection: Selection<'storage>);
}
machine build_entry(builder: @Builder, source: Source) { route(builder, source); }
machine route(builder: @Builder, source: Source) {
    transition source {
        Source::Path { location } -> request(builder, location, "", ""),
        Source::Git { repository, revision, selection } -> git(builder, repository, revision, selection)
    }
}
machine git(builder: @Builder, repository: @[u8], revision: @[u8], selection: Selection) {
    transition selection {
        Selection::Root -> request(builder, repository, revision, ""),
        Selection::Named { package } -> request(builder, repository, revision, package)
    }
}
machine request(builder: @Builder, location: @[u8], revision: @[u8], package: @[u8]) {
    let observed: u32 = builder.count;
}
"#
        ),
        "accepted"
    );
}

/// The toolchain's shape: each arm of a dispatch over an owned sum passes
/// a view its case holds. The binding is the payload place of the subject
/// the dispatch saved, and the arm is where that case is selected. A
/// binding of another case is no name in the arm.
#[test]
fn a_dispatch_arm_passes_the_view_its_case_holds() {
    let arms = |git: &str| {
        format!(
            r#"{VIEWS}
machine build_entry(source: Source) {{ route(source); }}
machine route(source: Source) {{
    transition source {{
        Source::Path {{ location }} -> take(location),
        Source::Git {{ repository, revision }} -> take({git})
    }}
}}
"#
        )
    };
    assert_eq!(verdict(&arms("repository")), "accepted");
    assert_eq!(
        verdict(&arms("location")),
        "this expression has no visible value declaration in its source scope: an unknown name is \
         an error wherever it appears while reading the signature of `route`"
    );
}

/// The same from a value-position `match`, and for a scalar payload lent
/// shared.
#[test]
fn a_match_arm_lends_the_payload_its_case_holds() {
    assert_eq!(
        verdict(&format!(
            r#"{VIEWS}
machine build_entry(source: Source) {{ let n: u32 = route(source); }}
machine route(source: Source) -> u32 {{
    match source {{
        Source::Path {{ location }} -> measure(location),
        Source::Git {{ repository, revision }} -> measure(repository)
    }}
}}
"#
        )),
        "accepted"
    );
    let scalar = |lent: &str| {
        format!(
            r#"{SCALARS}
machine build_entry(source: Source) {{ let n: u32 = route(source); }}
machine route(source: Source) -> u32 {{
    mutable held: Source = source;
    match held {{
        Source::Path {{ location }} -> {lent},
        Source::Git {{ repository, revision }} -> 2
    }}
}}
"#
        )
    };
    assert_eq!(verdict(&scalar("look(@location)")), "accepted");
    // The payload lies inside `held`, so lending both is lending one
    // place twice.
    assert_eq!(
        verdict(&scalar("both(@mutable held, @location)")),
        "state `both` receives `@<saved subject #1:1>.location` as both mutable and read-only"
    );
}

/// A transition holds its subject in a binding of its own, which nothing
/// may write, so an arm's payload is not lent exclusively.
#[test]
fn a_transition_arm_does_not_lend_its_payload_exclusively() {
    assert_eq!(
        verdict(&format!(
            r#"{SCALARS}
machine build_entry(source: Source) {{ route(source); }}
machine route(source: Source) {{
    mutable held: Source = source;
    transition held {{
        Source::Path {{ location }} -> replace_scalar(@mutable location),
        Source::Git {{ repository, revision }} -> replace_scalar(@mutable repository)
    }}
}}
machine replace_scalar(value: @mutable u32) {{ }}
"#
        )),
        "call exclusive loan of an immutable binding while reading the body of `route`"
    );
}

/// A payload named directly is lent where the sum is known to hold its
/// case, here from the construction that is its only reaching write, and
/// nowhere else: not a payload of another case, and not after a write that
/// may have changed the case.
#[test]
fn a_payload_is_lent_only_where_its_case_is_selected() {
    let view = |lent: &str| {
        format!(
            r#"{VIEWS}
machine build_entry() {{ let n: u32 = route(); }}
machine route() -> u32 {{
    let held: Source = Source::Path {{ location: "here" }};
    measure(held.{lent})
}}
"#
        )
    };
    assert_eq!(verdict(&view("location")), "accepted");
    let unselected_view = judge_build(&view("repository")).unwrap();
    assert!(
        matches!(
            &unselected_view,
            RouteVerdict::Rejected { unestablished, .. } if !unestablished.is_empty()
        ),
        "{unselected_view:?}"
    );

    let scalar = |before: &str| {
        format!(
            r#"{SCALARS}
machine build_entry() {{ let n: u32 = route(); }}
machine route() -> u32 {{
    mutable held: Source = Source::Path {{ location: 3 }};
    {before}
    bump(@mutable held.location)
}}
"#
        )
    };
    assert_eq!(verdict(&scalar("")), "accepted");
    assert_eq!(
        verdict(&scalar(
            "held = Source::Git { repository: 1, revision: 2 };"
        )),
        NO_CASE
    );
    // An exclusive loan of the sum lets its holder replace the case, and
    // what a helper may have written is the write frame it publishes
    // (dependent_values.md, "Mutation frames"). This helper writes nothing,
    // so the case it was lent still stands after the call.
    assert_eq!(verdict(&scalar("replace(@mutable held);")), "accepted");
}

/// A sum never known to hold the case lends no payload of it.
#[test]
fn a_sum_of_unknown_case_lends_no_payload() {
    assert_eq!(
        verdict(&format!(
            r#"{VIEWS}
machine build_entry(source: Source) {{ let n: u32 = route(source); }}
machine route(source: Source) -> u32 {{ measure(source.location) }}
"#
        )),
        NO_CASE
    );
}

/// A contract that tests a case is a proposition over the case's name, and
/// a payload read whose sum keeps that boundary's case is proved from it.
/// `requires source in Source::Path` lets `route` read `source.location`,
/// and so does a disjunction the machine can eliminate, by a second clause
/// or by testing the other case. A callee's `ensures` does the same for its
/// result. A wrong case, a disjunction left open, or a store of another
/// case refuses the read.
#[test]
fn a_stated_case_lets_its_payload_be_read() {
    let entry = |requires: &str, body: &str| {
        verdict(&format!(
            r#"{SCALARS}
machine build_entry() {{ let n: u32 = route(Source::Path {{ location: 3 }}, false); }}
machine route(source: Source, flag: bool) -> u32 {requires} {{ {body} }}
"#
        ))
    };
    let read = "source.location";
    assert_eq!(entry("requires source in Source::Path", read), "accepted");
    assert_eq!(
        entry(
            "requires (source in Source::Path) || flag requires !flag",
            read
        ),
        "accepted"
    );
    let eliminated = "transition source in Source::Git { true -> 0u32, false -> source.location }";
    assert_eq!(entry("", eliminated), "accepted");
    let copied = "let held: Source = source; held.location";
    assert_eq!(entry("requires source in Source::Path", copied), "accepted");

    assert_eq!(entry("requires source in Source::Git", read), NO_CASE);
    assert_eq!(
        entry("requires (source in Source::Path) || flag", read),
        NO_CASE
    );
    // `route` writes no contract here, so it may rely on the case its one
    // caller passes. That caller must itself not know the case for the arm
    // that excludes Path to stay open.
    let tested = "transition source in Source::Path { true -> 0u32, false -> source.location }";
    assert_eq!(
        verdict(&format!(
            r#"{SCALARS}
machine build_entry(source: Source) {{ let n: u32 = route(source, false); }}
machine route(source: Source, flag: bool) -> u32 {{ {tested} }}
"#
        )),
        NO_CASE
    );
    // Without a written precondition on `route`, the excluding arm stays open.
    assert_eq!(entry("", tested), NO_CASE);
    assert_eq!(entry("requires source in Source::Path", tested), "accepted");
    let replaced = "mutable held: Source = source; \
                    held = Source::Git { repository: 1, revision: 2 }; held.location";
    assert_eq!(entry("requires source in Source::Path", replaced), NO_CASE);

    let returned = |ensures: &str, before: &str| {
        let public_scalars = SCALARS.replace("data Source [copy]", "public data Source [copy]");
        verdict(&format!(
            r#"{public_scalars}
public machine pick() -> Source {ensures} {{ Source::Path {{ location: 3 }} }}
machine build_entry() {{ let n: u32 = route(); }}
machine route() -> u32 {{ mutable held: Source = pick(); {before} held.location }}
"#
        ))
    };
    assert_eq!(returned("ensures result in Source::Path", ""), "accepted");
    assert_eq!(
        returned(
            "ensures result in Source::Path",
            "held = Source::Git { repository: 1, revision: 2 };"
        ),
        NO_CASE
    );
    assert_eq!(returned("", ""), NO_CASE);
}

/// Two payload fields of one case are disjoint places: one lent
/// exclusively beside the other. The same field is one place.
#[test]
fn payload_fields_of_one_case_are_lent_as_sibling_places() {
    let lent = |other: &str| {
        format!(
            r#"{SCALARS}
machine build_entry() {{ let n: u32 = route(); }}
machine route() -> u32 {{
    mutable held: Source = Source::Git {{ repository: 1, revision: 2 }};
    two(@mutable held.repository, @held.{other})
}}
"#
        )
    };
    assert_eq!(verdict(&lent("revision")), "accepted");
    assert_eq!(
        verdict(&lent("repository")),
        "state `two` receives `@held.repository` as both mutable and read-only"
    );
}

// An owned payload is replaced at its captured case path, while its sum keeps
// its case and neighboring storage. The false arm makes the authored value seven an
// executable oracle rather than accepting any completing store.
const OWNED_STORE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../../../source-rust/subsystems/compiler/source-to-psi/pipeline/06_lowered-program-to-checked-program/tests/fixtures/ownership/run/known_case_payload_store/main.omg"
));

// The inline source harness selects build_entry; the kept executable binds
// the same body as main through each target's ordinary ProgramEntry.
fn owned_store_source() -> String {
    OWNED_STORE.replace("machine main()", "machine build_entry()")
}

fn execute_owned_store(source: &str) {
    let verdict = judge_build(source);
    let Ok(RouteVerdict::Accepted(accepted)) = verdict else {
        panic!("the exact selected payload store must be checked: {verdict:?}");
    };
    let publication = accepted.publish_invocation().unwrap();
    let program =
        terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    let status = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
        .unwrap();
    assert!(
        matches!(
            status,
            terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Unit
            )
        ),
        "the program must complete without reaching its trap: {status:?}"
    );
}

/// A match arm reads its payload `s.n` with a call `arm` beside it. The
/// entry traps unless the arm yields 1, the payload the dispatch saw.
fn arm_read(arm: &str) -> String {
    format!(
        r#"
data Slot {{ case Full(n: u32); case Empty; }}
machine peek(held: @mutable Slot) -> u32 ensures result == 0 {{ 0 }}
machine refill(held: @mutable Slot) -> u32 ensures result == 0 {{
    $held = Slot::Full {{ n: 9 }};
    0
}}
machine build_entry() crashes? Trap {{
    mutable s: Slot = Slot::Full {{ n: 1 }};
    let got: u32 = match s {{
        Slot::Full {{ .. }} -> {arm},
        Slot::Empty -> 0
    }};
    transition got == 1 {{
        true -> done(),
        false -> bad()
    }}
    machine done() {{ }}
    machine bad() crashes Trap {{ crash Trap; }}
}}
"#
    )
}

/// Inside an arm, `s.n` is the payload the dispatch selected only until a
/// write or exclusive loan may change `s`. After `refill` replaces `s`, the
/// arm reads `s` again (structural_access.md: "A read is not equality with
/// the initializer or a previous read: intervening stores and calls can
/// change storage"), and nothing establishes the case there. Lowering used
/// to return the dispatch-time 1 here, in Psi and natively, instead of 9.
#[test]
fn a_payload_read_after_the_subject_is_lent_exclusively_reads_the_subject_again() {
    assert_eq!(verdict(&arm_read("refill(@mutable s) + s.n")), NO_CASE);
    // A helper that writes nothing leaves the case established, so the
    // fresh read is accepted and still sees 1.
    execute_owned_store(&arm_read("peek(@mutable s) + s.n"));
    // A read before the loan is the dispatch-time payload.
    execute_owned_store(&arm_read("s.n + refill(@mutable s)"));
}

/// The callee can change this exact scalar payload, but cannot replace its
/// containing sum. A reread after handback retains the enclosing case fact.
#[test]
fn a_scalar_payload_loan_preserves_the_enclosing_case() {
    execute_owned_store(
        r#"
        data Slot { case Full(n:u32); case Empty; }
        machine bump(value:@mutable u32)->u32 { $value=9; 0 }
        machine last(first:u32, result:u32)->u32 { result }
        machine read(held:@mutable Slot)->u32 { match held {
            Slot::Full {n}->last(bump(@mutable held.n), n),
            Slot::Empty->0
        } }
        machine build_entry() crashes? Trap {
            mutable held:Slot=Slot::Full {n:1};
            transition read(@mutable held)==9 { true->done(), _->bad() }
            machine done() {}
            machine bad() crashes Trap { crash Trap; }
        }
    "#,
    );
}

#[test]
fn a_known_owned_case_payload_replacement_publishes_and_executes() {
    execute_owned_store(&owned_store_source());
}

#[test]
fn a_nested_scalar_store_keeps_the_selected_payload_path() {
    execute_owned_store(
        &owned_store_source().replace("choice.item = item(7);", "choice.item.value = 7;"),
    );
}

#[test]
fn an_owned_payload_store_requires_its_exact_selected_case() {
    let source = owned_store_source().replace(
        "Choice::Left { item: Item { value: 3 } }",
        "Choice::Right {}",
    );
    let verdict = judge_build(&source);
    let Ok(RouteVerdict::Rejected { unestablished, .. }) = verdict else {
        panic!("a different selected case cannot receive the payload: {verdict:?}");
    };
    // A member's source span names its selector. Pin it inside this exact
    // assignment target, independently of the later payload read.
    let target = "choice.item";
    let start = source.find(&format!("{target} =")).unwrap();
    let end = start + target.len();
    assert!(unestablished.iter().any(|failure| failure.detail == NO_CASE
        && matches!(&failure.site, Some(terminal_check_tables::program::SourceOrigin::Authored(span))
            if start <= span.span.start && span.span.end <= end)));
}

#[test]
fn an_owned_payload_store_requires_mutability_of_the_existing_root() {
    let source = owned_store_source().replace("mutable choice:", "let choice:");
    let verdict = judge_build(&source);
    let Ok(RouteVerdict::Rejected { violations, .. }) = verdict else {
        panic!("the immutable root cannot receive the payload: {verdict:?}");
    };
    let [violation] = violations.as_slice() else {
        panic!("expected one mutability violation: {violations:?}");
    };
    assert_eq!(
        violation.statement,
        "writing to an immutable owned binding requires `mutable` while reading the body of `build_entry`"
    );
    let start = source.find("choice.item = item(7);").unwrap() + "choice.".len();
    assert_eq!(
        violation.site,
        Some(source_text::SourceSpan::new(
            source_text::SourceId(1),
            source_text::Span::new(start, start + "item".len())
        ))
    );
}

#[test]
fn a_payload_store_cannot_use_case_membership_invalidated_by_its_replacement() {
    let source = owned_store_source()
        .replace("machine item(value: u32) -> Item { Item { value: value } }",
            "data Holder { choice: Choice; }\nmachine item(value: u32, owner: @mutable Holder) -> Item { Item { value: value } }")
        .replace("machine consume(choice: Choice) { }", "machine consume(holder: Holder) { }")
        .replace("mutable choice: Choice = Choice::Left { item: Item { value: 3 } };",
            "mutable holder: Holder = Holder { choice: Choice::Left { item: Item { value: 3 } } };")
        .replace("choice.item = item(7);", "holder.choice.item = item(7, @mutable holder);")
        .replace("choice.item.value", "holder.choice.item.value")
        .replace("consume(choice)", "consume(holder)");
    execute_owned_store(&source);
    let changed = source.replace(
        "machine item(value: u32, owner: @mutable Holder) -> Item { Item { value: value } }",
        "machine item(value: u32, owner: @mutable Holder) -> Item { let replacement: Choice = Choice::Right {}; owner.choice = replacement; Item { value: value } }",
    );
    let verdict = judge_build(&changed);
    let Ok(RouteVerdict::Rejected { unestablished, .. }) = verdict else {
        panic!("the RHS cannot remove the case of the captured destination: {verdict:?}");
    };
    // A member's source span names its selector. Pin it inside this exact
    // assignment target, independently of the later payload read.
    let target = "holder.choice.item";
    let start = changed.find(&format!("{target} =")).unwrap();
    let end = start + target.len();
    assert!(unestablished.iter().any(|failure| failure.detail == NO_CASE
        && matches!(&failure.site, Some(terminal_check_tables::program::SourceOrigin::Authored(span))
            if start <= span.span.start && span.span.end <= end)));
}

/// Two copyable sums in an array, and `body` as the body of a machine that
/// is lent the array and an index `slot` chosen at run time.
fn shelf(body: &str) -> String {
    format!(
        r#"
data Choice [copy] {{ case Left(value: u32); case Right; }}
data Shelf [copy] {{ items: [Choice; 2]; }}
machine pick(shelf: @mutable Shelf, slot: u64) -> u32 requires slot < 2 {{
    {body}
}}
machine build_entry() {{
    mutable shelf: Shelf;
    let seen: u32 = pick(@mutable shelf, 0u64);
}}
"#
    )
}

/// Storing `Left` into `items[0]` makes its case known only until a store
/// that may reach `items[0]`. A store to `items[slot]` overlaps every element
/// of the array (structural_access.md: a store crossing a runtime element
/// "overlaps every element of that array"), so with `slot == 0` it would
/// replace `Left` by `Right` before the read of `Left`'s payload. The twins
/// differ only in the element the second store selects: `items[1]` is a
/// different fixed element and leaves the case of `items[0]` known.
fn element_store(element: &str) -> String {
    shelf(&format!(
        "shelf.items[0] = Choice::Left {{ value: 3u32 }};
    shelf.items[{element}] = Choice::Right {{}};
    shelf.items[0].value"
    ))
}

#[test]
fn a_store_to_another_fixed_element_keeps_the_known_case() {
    assert_eq!(verdict(&element_store("1")), "accepted");
}

#[test]
fn a_store_to_a_runtime_element_retires_the_known_case_of_every_element() {
    assert_eq!(verdict(&element_store("slot")), NO_CASE);
}

#[test]
fn default_initialized_sum_skips_inactive_qualified_cases_and_checks_active_first_case() {
    let source = |cases: &str| {
        format!(
            r#"
domain u64::NonZero requires self != 0;
data Slot [copy] {{
    {cases}
}}
machine build_entry() -> u64 {{
    mutable slot: Slot;
    transition slot {{
        Slot::Empty -> done(0u64),
        Slot::Held {{ value }} -> done(value as -NonZero),
    }}
    machine done(result: u64) -> u64 {{ result }}
}}
"#
        )
    };
    let positive = source("case Empty;\n    case Held(value: u64 in NonZero);");
    assert_eq!(verdict(&positive), "accepted");

    let negative = source("case Held(value: u64 in NonZero);\n    case Empty;");
    assert_ne!(
        verdict(&negative),
        "accepted",
        "zero-initializing a sum whose active first case has a NonZero payload must reject"
    );
}

#[test]
fn case_payload_domain_predicates_prove_guarantees_without_extra_reads() {
    let source = |payload: &str, forward: &str| {
        format!(
            r#"
domain u64::Bounded requires self < 10;
data Entry [copy] {{
    case Empty;
    case Small(value: {payload});
}}
machine build_entry(entry: Entry) -> u64
ensures result < 10 {{
    transition entry {{
        Entry::Empty -> done(0u64),
        Entry::Small {{ value }} -> done({forward}),
    }}
    machine done(value: u64) -> u64
    requires value < 10
    ensures result < 10 {{ value }}
}}
"#
        )
    };
    assert_eq!(
        verdict(&source("u64 in Bounded", "value as -Bounded")),
        "accepted"
    );
    let negative = judge_build(&source("u64", "value")).unwrap();
    assert!(
        !matches!(negative, RouteVerdict::Accepted(_)),
        "unqualified payload must not prove the bounded guarantee: {negative:?}"
    );
}

#[test]
fn a_dispatch_instantiates_the_sum_predicate_on_its_bound_payloads() {
    let source = r#"
data Interval [copy]
    requires (self in Interval::Empty) || ((self in Interval::Point) && (self.lo == self.hi))
{
    case Empty;
    case Point(lo: u64, hi: u64);
}
machine build_entry(interval: Interval) -> u64 {
    match interval {
        Interval::Point { lo, hi } -> hi - lo,
        Interval::Empty -> 0,
    }
}
"#;
    let positive = judge_build(source).unwrap();
    let RouteVerdict::Accepted(accepted) = positive else {
        panic!("{positive:?}");
    };
    accepted.publish_invocation().unwrap();

    let negative = judge_build(&source.replace(" && (self.lo == self.hi)", "")).unwrap();
    let RouteVerdict::Rejected { unproved, .. } = &negative else {
        panic!("{negative:?}");
    };
    assert!(
        unproved.iter().any(|row| row
            .statement
            .contains("exact arithmetic in machine `build_entry`")),
        "{negative:?}"
    );
}

fn prepare_build_compilation(
    build: &str,
) -> terminal_check_tables::compilation::TerminalCompilation {
    use crate::tests::build_purpose::{frontier_with_core, package, roster, symbol};
    use source_provenance::DependencyScope;
    let typed = crate::prepare_fixture(frontier_with_core(
        "machine product_entry() { }",
        build,
        DependencyScope::Build,
        &[],
    ));
    let entry = symbol(typed.trees(), "build_entry");
    crate::lowering::prepare_compilation(
        &typed,
        roster(&[entry], &[Some(package())], DependencyScope::Build),
        terminal_codec::TerminalPublication::Invocation,
    )
    .expect("fixture must lower to checker input")
    .program
}

fn assert_returns_42(accepted: crate::AcceptedClosure) {
    let publication = accepted.publish_invocation().unwrap();
    let program =
        terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    let status = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
        .unwrap();
    assert!(
        matches!(
            status,
            terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Scalar(
                    terminal_interpreter::TerminalScalarValue::Integer {
                        value: semantic_vocabulary::IntegerValue::Unsigned(42),
                        ..
                    }
                )
            )
        ),
        "{status:?}"
    );
}

#[test]
fn structural_case_leaf_copy_judges_active_case_and_refuses_wrong_case_or_write_only() {
    use semantic_vocabulary::CanonicalStructuralPathSegment as Canonical;
    use terminal_check_tables::compilation::TerminalCompilation;
    use terminal_psi::{OperationKind, StructuralPathSegment, StructuralTypeShape};

    let source = r#"
data Pair [copy] { a: u64; b: u64; }
data Choice [copy] {
    case First(inner: Pair);
    case Second(inner: Pair);
}
machine build_entry() -> u64
ensures result == 42 {
    let choice: Choice = Choice::First { inner: Pair { a: 42u64, b: 1u64 } };
    match choice {
        Choice::First { inner } -> {
            let copied: Pair = inner;
            copied.a
        },
        Choice::Second { inner } -> inner.b,
    }
}
"#;
    let base = prepare_build_compilation(source);

    let rewrite_copy = |program: &mut TerminalCompilation, use_wrong_case: bool| {
        let TerminalCompilation::Prepared(prepared) = program else {
            panic!("expected prepared compilation");
        };
        let module = &mut prepared.closure.as_mut().unwrap().module;
        let (first_case, first_field, second_case, second_field) = module
            .types
            .structural_types
            .iter()
            .find_map(|decl| {
                let StructuralTypeShape::Sum { cases } = &decl.shape else {
                    return None;
                };
                if cases.len() != 2 {
                    return None;
                }
                let f0 = cases[0].fields.first()?;
                let f1 = cases[1].fields.first()?;
                Some((cases[0].id, f0.id, cases[1].id, f1.id))
            })
            .expect("Choice sum declaration with two single-field cases");

        let mut rewrote = false;
        for machine in &mut module.machines {
            for block in &mut machine.blocks {
                for op in &mut block.operations {
                    if let OperationKind::StructuralLeafCopy { source, path } = &op.kind
                        && matches!(path.first(), Some(StructuralPathSegment::Case(case)) if *case == first_case)
                        && path.len() == 2
                    {
                        let canonical_path = if use_wrong_case {
                            vec![Canonical::Case(second_case), Canonical::Field(second_field)]
                        } else {
                            vec![Canonical::Case(first_case), Canonical::Field(first_field)]
                        };
                        op.kind = OperationKind::StructuralCaseLeafCopy {
                            source: *source,
                            path: canonical_path,
                        };
                        rewrote = true;
                    }
                }
            }
        }
        assert!(
            rewrote,
            "expected StructuralLeafCopy of Choice::First.inner"
        );
    };

    // Positive: active case copy proves `result == 42`, publishes, and executes to 42.
    let mut positive = base.clone();
    rewrite_copy(&mut positive, false);
    let accepted =
        match crate::tests::entryless::whole_subject_result(crate::judge_compilation(positive))
            .unwrap()
        {
            RouteVerdict::Accepted(accepted) => accepted,
            other => panic!("active StructuralCaseLeafCopy must accept: {other:?}"),
        };
    assert_returns_42(*accepted);

    // Negative twin 1: copying the inactive `Second` case inside `First`'s arm must reject with NO_CASE.
    let mut wrong_case = base;
    rewrite_copy(&mut wrong_case, true);
    let wrong_verdict =
        crate::tests::entryless::whole_subject_result(crate::judge_compilation(wrong_case))
            .unwrap();
    match &wrong_verdict {
        RouteVerdict::Rejected { unestablished, .. } => {
            assert!(
                unestablished.iter().any(|row| row.detail == NO_CASE),
                "expected NO_CASE rejection, got: {wrong_verdict:?}"
            );
        }
        other => panic!("wrong-case StructuralCaseLeafCopy must reject: {other:?}"),
    }

    // Negative twin 2: `StructuralCaseLeafCopy` through a write-only parameter must reject as a violation.
    let wo_source = r#"
data Pair [copy] { a: u64; b: u64; }
data Choice [copy] {
    case First(inner: Pair);
    case Second(inner: Pair);
}
machine build_entry(choice: @Choice) -> u64 {
    match choice {
        Choice::First { inner } -> {
            let copied: Pair = inner;
            copied.a
        },
        Choice::Second { inner } -> inner.b,
    }
}
"#;
    let mut wo = prepare_build_compilation(wo_source);
    rewrite_copy(&mut wo, false);
    let TerminalCompilation::Prepared(ref mut prepared) = wo else {
        panic!("expected prepared compilation");
    };
    let module = &mut prepared.closure.as_mut().unwrap().module;
    let entry_machine = module
        .machines
        .iter_mut()
        .find(|m| !m.structural_parameters.is_empty())
        .expect("entry machine with choice parameter");
    entry_machine.structural_parameters[0].access = terminal_psi::StructuralAccess::WriteOnlyBorrow;
    let wo_verdict =
        crate::tests::entryless::whole_subject_result(crate::judge_compilation(wo)).unwrap();
    match &wo_verdict {
        RouteVerdict::FallBack(refusal) => {
            assert_eq!(refusal.reason, RefusalReason::Violation, "{wo_verdict:?}");
            assert!(
                refusal
                    .detail
                    .contains("cannot read stored contents through write-only access"),
                "{wo_verdict:?}"
            );
        }
        RouteVerdict::Rejected { violations, .. } => {
            assert!(
                violations.iter().any(|row| row
                    .statement
                    .contains("cannot read stored contents through write-only access")),
                "{wo_verdict:?}"
            );
        }
        other => panic!("write-only StructuralCaseLeafCopy must reject as violation: {other:?}"),
    }
}

#[test]
fn conditional_edge_structural_arguments_judge_live_and_reject_incomplete_storage() {
    use terminal_check_tables::compilation::TerminalCompilation;
    use terminal_psi::{OperationKind, StructuralArgument, Terminator};

    let source = r#"
data Pair [copy] { a: u64; b: u64; }
machine build_entry() -> u64
ensures result == 42 {
    let flag: bool = true;
    let left: Pair = Pair { a: 42u64, b: 1u64 };
    let right: Pair = Pair { a: 42u64, b: 2u64 };
    let chosen: Pair = match flag {
        true -> left,
        _ -> right,
    };
    chosen.a
}
"#;
    let pass_on_true_edge = |program: &mut TerminalCompilation,
                             direct_true_source: bool|
     -> semantic_vocabulary::EdgeId {
        let TerminalCompilation::Prepared(prepared) = program else {
            panic!("expected prepared compilation");
        };
        let closure = prepared.closure.as_mut().unwrap();
        let machine = closure
            .module
            .machines
            .iter_mut()
            .find(|m| {
                m.blocks
                    .iter()
                    .any(|b| matches!(b.terminator, Terminator::Conditional { .. }))
            })
            .expect("entry machine with Conditional terminator");
        let machine_id = machine.id;

        let cond_idx = machine
            .blocks
            .iter()
            .position(|b| matches!(b.terminator, Terminator::Conditional { .. }))
            .unwrap();
        let (true_edge, true_target, false_target) = match &machine.blocks[cond_idx].terminator {
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => (when_true.edge, when_true.target, when_false.target),
            _ => unreachable!(),
        };
        let true_idx = machine
            .blocks
            .iter()
            .position(|b| b.id == true_target)
            .unwrap();
        let false_idx = machine
            .blocks
            .iter()
            .position(|b| b.id == false_target)
            .unwrap();
        let Terminator::Jump {
            target: join_id,
            structural_arguments,
            ..
        } = &machine.blocks[true_idx].terminator
        else {
            panic!("expected Jump on true arm");
        };
        let join_id = *join_id;
        assert!(!structural_arguments.is_empty());
        let arg_access = structural_arguments[0].access;
        let join_param = machine
            .blocks
            .iter()
            .find(|b| b.id == join_id)
            .unwrap()
            .structural_parameters[0]
            .clone();

        // Hoist the true arm's copy op into `cond_idx` (or retarget it to `right` in the negative
        // twin) and pass the structural argument across `when_true.structural_arguments` into a
        // fresh block structural parameter on `true_target`, which forwards it to `join_id`.
        let mut passed_arg = structural_arguments[0].clone();
        let mut ops_t = std::mem::take(&mut machine.blocks[true_idx].operations);
        if direct_true_source {
            let right_src = machine.blocks[false_idx]
                .operations
                .iter()
                .find_map(|op| match &op.kind {
                    OperationKind::StructuralLeafCopy { source, path } if path.is_empty() => {
                        Some(*source)
                    }
                    _ => None,
                })
                .expect("false arm copies initialized right");
            let mut left_src = None;
            for op in &mut ops_t {
                if let OperationKind::StructuralLeafCopy { source, path } = &mut op.kind
                    && path.is_empty()
                {
                    left_src = Some(*source);
                    *source = right_src;
                }
            }
            passed_arg =
                StructuralArgument::whole(left_src.expect("true arm copies left"), arg_access);
        }
        machine.blocks[cond_idx].operations.extend(ops_t);

        let new_place_id = semantic_vocabulary::PlaceId::new(
            u64::try_from(machine.structural_places.len() + 1).unwrap(),
        )
        .unwrap();
        machine
            .structural_places
            .push(terminal_psi::StructuralPlaceDeclaration {
                id: new_place_id,
                kind: semantic_vocabulary::StructuralPlaceKind::BlockParameter {
                    block: true_target,
                    position: 0,
                },
            });
        let mut true_param = join_param;
        true_param.place = new_place_id;
        true_param.position = 0;
        machine.blocks[true_idx]
            .structural_parameters
            .push(true_param);

        if let Terminator::Conditional { when_true, .. } = &mut machine.blocks[cond_idx].terminator
        {
            when_true.structural_arguments = vec![passed_arg];
        }
        if let Terminator::Jump {
            structural_arguments,
            ..
        } = &mut machine.blocks[true_idx].terminator
        {
            structural_arguments[0] = StructuralArgument::whole(new_place_id, arg_access);
        }

        // Passing a structural argument across `true_edge` makes that arrival owe
        // the same `ArrivalInvariant` row that lowering emits for argument-bearing edges,
        // and the new block parameter place must be registered in the machine's place table.
        let tables = closure.tables.machines.get_mut(machine_id).unwrap();
        let exact = tables
            .places
            .push(terminal_check_tables::bindings::PlaceRow {
                origin: terminal_check_tables::bindings::PlaceOrigin::Root(new_place_id),
                children: Vec::new(),
            });
        assert_eq!(tables.roots.push(exact), new_place_id);
        let obligation =
            tables
                .obligations
                .push(terminal_check_tables::obligations::ObligationRow {
                    created_at: terminal_check_tables::ProgramPoint::Edge(true_edge),
                    kind: ObligationKind::ArrivalInvariant { edge: true_edge },
                });
        let sources = closure.sources.get_mut(machine_id).unwrap();
        let edge_source = *sources.edges.get(true_edge).unwrap();
        assert_eq!(sources.obligations.push(edge_source), obligation);
        true_edge
    };

    let mut program = prepare_build_compilation(source);
    let _ = pass_on_true_edge(&mut program, false);

    // Positive: conditional edges passing live structural arguments accept, prove `result == 42`, and execute to 42.
    let accepted =
        match crate::tests::entryless::whole_subject_result(crate::judge_compilation(program))
            .unwrap()
        {
            RouteVerdict::Accepted(accepted) => accepted,
            other => panic!("Conditional with live structural arguments must accept: {other:?}"),
        };
    assert_returns_42(*accepted);

    // Negative twin: passing a mutable local with an uninitialized omitted field across
    // `when_true.structural_arguments` must be judged and rejected at `Construct::Edge(true_edge)`
    // (not refused as Unsupported).
    let neg_source = r#"
data Pair [copy] requires b > 0 { a: u64; b: u64; }
machine build_entry() -> u64 {
    let flag: bool = true;
    mutable left: Pair = Pair { a: 42u64, .. };
    let right: Pair = Pair { a: 42u64, b: 2u64 };
    let chosen: Pair = match flag {
        true -> left,
        _ -> right,
    };
    chosen.a
}
"#;
    let mut neg = prepare_build_compilation(neg_source);
    let true_edge = pass_on_true_edge(&mut neg, true);

    let neg_verdict =
        crate::tests::entryless::whole_subject_result(crate::judge_compilation(neg)).unwrap();
    match &neg_verdict {
        RouteVerdict::Rejected { unproved, .. } => {
            assert!(
                unproved.iter().any(|row| {
                    matches!(row.kind, ObligationKind::DataDomain { .. })
                        && row
                            .consumed
                            .as_ref()
                            .is_some_and(|site| site.at == Construct::Edge(true_edge))
                }),
                "expected omitted-field domain rejection consumed at conditional true edge {true_edge:?}, got: {neg_verdict:?}"
            );
        }
        other => {
            panic!("incomplete structural argument on Conditional edge must reject: {other:?}")
        }
    }
}

#[test]
fn a_case_edge_transfers_a_record_to_its_selected_arm() {
    use semantic_vocabulary::StructuralPlaceKind;
    use terminal_psi::{
        OperationKind, StructuralAccess, StructuralArgument, StructuralParameterDeclaration,
        StructuralPlaceDeclaration, Terminator,
    };
    let arrange = |initialize: bool| {
        let fields = if initialize {
            "amount: 42u64, ready: 1u64"
        } else {
            "amount: 42u64, .."
        };
        let source = format!(
            r#"
data Pair [copy] requires ready > 0 {{ amount: u64; ready: u64; }}
data Choice [copy] {{ case Left; case Right; }}
machine build_entry() -> u64 {{
    let choice: Choice = Choice::Left {{}};
    mutable pair: Pair = Pair {{ {fields} }};
    match choice {{
        Choice::Left -> pair.amount,
        Choice::Right -> 0u64,
    }}
}}
"#
        );
        let mut program = prepare_build_compilation(&source);
        let terminal_check_tables::compilation::TerminalCompilation::Prepared(prepared) =
            &mut program
        else {
            panic!("missing prepared compilation")
        };
        let closure = prepared.closure.as_mut().unwrap();
        let machine = &mut closure.module.machines[0];
        // Lowering leaves the dominating record directly visible in both arms. Exercise
        // the Psi edge form by making the arm that reads it receive it as a parameter.
        let (pair, amount) = machine.blocks[0]
            .operations
            .iter()
            .find_map(|op| {
                let OperationKind::EstablishRecord { fields } = &op.kind else {
                    return None;
                };
                Some((op.result.as_structural()?.clone(), fields.first()?.field))
            })
            .expect("record with amount field");
        let Terminator::StructuralCase { cases, .. } = &mut machine.blocks[0].terminator else {
            panic!("expected dispatch")
        };
        let edge = cases[0].edge;
        let arm = cases[0].target;
        cases[0]
            .structural_arguments
            .push(StructuralArgument::whole(
                pair.place,
                StructuralAccess::Owned,
            ));
        let place = id(machine.structural_places.len() as u64 + 1);
        machine.structural_places.push(StructuralPlaceDeclaration {
            id: place,
            kind: StructuralPlaceKind::BlockParameter {
                block: arm,
                position: 0,
            },
        });
        let tables = closure.tables.machines.get_mut(machine.id).unwrap();
        let exact = tables
            .places
            .push(terminal_check_tables::bindings::PlaceRow {
                origin: terminal_check_tables::bindings::PlaceOrigin::Root(place),
                children: Vec::new(),
            });
        assert_eq!(tables.roots.push(exact), place);
        terminal_check_tables::bindings::intern_projection(
            machine.id,
            &mut tables.places,
            exact,
            terminal_check_tables::bindings::Segment::Field(amount),
        )
        .unwrap();
        let target = machine
            .blocks
            .iter_mut()
            .find(|block| block.id == arm)
            .unwrap();
        target
            .structural_parameters
            .push(StructuralParameterDeclaration {
                place,
                position: 0,
                structural_type: pair.structural_type,
                multiplicity: pair.multiplicity,
                access: StructuralAccess::Owned,
                qualifications: vec![],
                projected_qualifications: vec![],
                additional_input_qualifications: vec![],
            });
        let [read] = target.operations.as_mut_slice() else {
            panic!("expected one field read")
        };
        let OperationKind::PrimitiveScalarRead { source, .. } = &mut read.kind else {
            panic!("expected a field read")
        };
        assert_eq!(*source, pair.place);
        *source = place;
        (program, edge)
    };
    let (program, _) = arrange(true);
    let positive =
        crate::tests::entryless::whole_subject_result(crate::judge_compilation(program)).unwrap();
    let RouteVerdict::Accepted(accepted) = positive else {
        panic!("record transfer refused: {positive:?}")
    };
    assert_returns_42(*accepted);

    let (incomplete, edge) = arrange(false);
    let verdict =
        crate::tests::entryless::whole_subject_result(crate::judge_compilation(incomplete))
            .unwrap();
    assert!(
        matches!(&verdict, RouteVerdict::Rejected { unproved, .. } if unproved.iter().any(|row|
            matches!(row.kind, ObligationKind::DataDomain { .. })
            && row.consumed.as_ref().is_some_and(|site| site.at == Construct::Edge(edge))
        )),
        "{verdict:?}"
    );
}
