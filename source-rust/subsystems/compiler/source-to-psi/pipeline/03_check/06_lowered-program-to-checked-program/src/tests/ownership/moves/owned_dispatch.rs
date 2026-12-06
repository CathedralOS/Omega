//! Dispatch over an owned sum that is not `[copy]`. Read from source, as a
//! Build program: the toolchain's `Build::request_git` dispatches on the
//! `PackageSelection` it was given, and its `Root` arm has no payload to
//! name.
//!
//! The subject is the machine's to dispose of (ownership.md: "Affine |
//! Default owned data | Move at most once; discard through eligible
//! cleanup."), and an arm that never names it again leaves that to its
//! case's edge. control_flow.md: "Selected payload fields become scalar
//! parameters on that case's edge before cleanup." Only the selected case
//! holds anything (ownership.md: "An inactive case creates no obligation for
//! its absent payload."), so each arm owes exactly what its own case holds.

use crate::tests::build_purpose::judge_build;
use crate::tests::*;
use terminal_psi::{TerminalAffineCleanupAction, Terminator};
use terminal_semantics::plain_affine;

const DATA: &str = r#"
data Selection<'storage> {
    case Root;
    case Named(package: @'storage [u8]);
}
data Source<'storage> {
    case Path(location: @'storage [u8]);
    case Git(repository: @'storage [u8], selection: Selection<'storage>);
}
machine take(view: @[u8]) { }
machine pair(first: Selection, second: Selection) { }
"#;

/// `accepted`, the first thing a rejected program could not establish, or
/// the refusal's text.
fn verdict(build: &str) -> String {
    match judge_build(build) {
        Err(crate::CompilationRefusal::Elaboration(refusal))
        | Ok(RouteVerdict::FallBack(refusal)) => refusal.detail,
        Ok(RouteVerdict::Accepted(accepted)) => {
            accepted.publish_invocation().unwrap();
            "accepted".to_owned()
        }
        Ok(RouteVerdict::Rejected { unestablished, .. }) => match &unestablished[..] {
            [first, ..] => first.detail.to_owned(),
            [] => panic!("rejected for something other than a use of storage"),
        },
        other => panic!("{other:?}"),
    }
}

fn selecting(root: &str) -> String {
    format!(
        r#"{DATA}
machine build_entry(selection: Selection, view: @[u8]) {{ select(view, selection); }}
machine select(view: @[u8], selection: Selection) {{
    transition selection {{
        Selection::Root -> {root},
        Selection::Named {{ package }} -> take(package)
    }}
}}
"#
    )
}

/// An arm with nothing of the subject to name: the subject is discarded on
/// that case's edge. The other arm still reads its payload, so its edge
/// discards nothing and the subject lives until the arm returns.
#[test]
fn an_arm_that_never_names_the_subject_leaves_it_to_its_edge() {
    assert_eq!(verdict(&selecting("take(view)")), "accepted");
}

/// The toolchain's shape: one arm lends a view its case holds, the other
/// lends a view and moves the nested sum its case holds into the call. What
/// is moved out is moved once.
#[test]
fn an_arm_moves_the_owned_payload_its_case_holds() {
    let routing = |git: &str| {
        format!(
            r#"{DATA}
machine build_entry(source: Source) {{ route(source); }}
machine route(source: Source) {{
    transition source {{
        Source::Path {{ location }} -> take(location),
        Source::Git {{ repository, selection }} -> {git}
    }}
}}
machine select(view: @[u8], selection: Selection) {{
    transition selection {{
        Selection::Root -> take(view),
        Selection::Named {{ package }} -> take(package)
    }}
}}
"#
        )
    };
    assert_eq!(
        verdict(&routing("select(repository, selection)")),
        "accepted"
    );
    assert_eq!(
        verdict(&routing("pair(selection, selection)")),
        "owned storage is used after its value was transferred or consumed in machine `route`"
    );
}

#[test]
fn matching_a_borrowed_field_preserves_its_holder_for_the_successor() {
    let route = |access: &str, take: &str| {
        format!(
            r#"
data Command {{ case Set(level: i32); case Off; }}
data State {{ command: Command; }}
machine build_entry(state: @{access}State) {{
    {take}
    transition state.command {{
        Command::Set {{ level }} -> apply(state, level),
        Command::Off -> apply(state, 0)
    }}
}}
machine apply(state: @{access}State, level: i32) {{ }}
"#
        )
    };
    for access in ["", "mutable "] {
        assert_eq!(verdict(&route(access, "")), "accepted");
    }
    assert_eq!(
        verdict(&route("mutable ", "let taken: Command = state.command;")),
        "owned storage is used after its value was transferred or consumed in machine `build_entry`"
    );
}

#[test]
fn dispatch_requires_the_last_tag_written_to_the_selected_field() {
    let program = |second_write: &str| {
        format!(
            r#"
data Command {{ case Off; case Set(level: i32); }}
data State {{ command: Command; other: Command; }}
machine build_entry(state: @mutable State) {{
    state.command = Command::Off;
    {second_write}
    transition state.command {{
        Command::Off -> consume(1),
        Command::Set {{ level }} -> consume(level)
    }}
}}
machine consume(level: i32) requires level == 1 {{ }}
"#
        )
    };
    assert_eq!(
        verdict(&program("state.other = Command::Set { level: 9 };")),
        "accepted"
    );
    let result = judge_build(&program("state.command = Command::Set { level: 9 };"));
    let Ok(RouteVerdict::Rejected { unproved, .. }) = result else {
        panic!("the reachable call must still establish its requirement");
    };
    assert!(
        unproved
            .iter()
            .any(|row| row.statement.contains("requires contract for call consume"))
    );
}

/// The controller's Dim arm also owes its contract when the caller supplies
/// the command and every tag can reach the dispatch.
#[test]
fn an_unknown_borrowed_command_checks_each_selected_payload() {
    let program = |maximum| {
        format!(
            r#"
data Command requires ((self in Command::Set) && (self.level >= 0 && self.level <= 100))
                   || ((self in Command::Dim) && (self.amount >= 0 && self.amount <= {maximum}))
                   || (self in Command::Off) {{
    case Set(level: i32);
    case Dim(amount: i32);
    case Off;
}}
data State {{ command: Command; }}
machine build_entry(state: @mutable State) {{
    transition state.command {{
        Command::Set {{ level }} -> consume(state, level),
        Command::Dim {{ amount }} -> consume(state, amount * 10),
        Command::Off -> consume(state, 0)
    }}
}}
machine consume(state: @mutable State, level: i32) requires level >= 0 && level <= 100 {{ }}
"#
        )
    };
    assert_eq!(verdict(&program(10)), "accepted");
    let Ok(RouteVerdict::Rejected { unproved, .. }) = judge_build(&program(11)) else {
        panic!("an eleven-step dim command can exceed one hundred");
    };
    assert!(
        unproved
            .iter()
            .any(|row| row.statement.contains("requires contract for call consume"))
    );
}

/// The discard on a dispatch edge is the affine judgment's to hold to its
/// schedule: an edge that drops it, and an edge that disposes of storage
/// the schedule does not own, are each refused.
#[test]
fn a_dispatch_edge_disposes_of_exactly_what_the_schedule_says() {
    let Ok(RouteVerdict::Accepted(accepted)) = judge_build(&selecting("take(view)")) else {
        panic!("the program is accepted as lowered");
    };
    let module = &accepted.elaboration.module;
    let (machine, block) = module
        .machines
        .iter()
        .find_map(|machine| {
            let block = machine.blocks.iter().position(|block| {
                matches!(&block.terminator, Terminator::StructuralCase { cases, .. }
                    if cases.iter().any(|case| !case.cleanup_actions.is_empty()))
            })?;
            Some((machine, block))
        })
        .expect("a dispatch edge carries the subject's discard");
    let plan = plain_affine::verify(machine, &module.types.structural_types).unwrap();
    let Terminator::StructuralCase { cases, .. } = &machine.blocks[block].terminator else {
        unreachable!()
    };
    let discarding: Vec<_> = cases
        .iter()
        .map(|case| case.cleanup_actions.as_slice())
        .collect();
    let [[TerminalAffineCleanupAction::DiscardRoot(subject)], []] = discarding[..] else {
        panic!("`Root` discards the subject and `Named` keeps it: {discarding:?}");
    };
    assert!(plan.affine_roots.contains(*subject));

    let edit = |change: &dyn Fn(&mut Vec<TerminalAffineCleanupAction>)| {
        let mut machine = machine.clone();
        let Terminator::StructuralCase { cases, .. } = &mut machine.blocks[block].terminator else {
            unreachable!()
        };
        change(&mut cases[0].cleanup_actions);
        plain_affine::verify(&machine, &module.types.structural_types).map(|_| ())
    };
    assert!(matches!(
        edit(&|actions| actions.clear()),
        Err(plain_affine::Error::Malformed { detail, .. })
            if detail == "normal edge affine disposal differs from its canonical schedule"
    ));
    let borrowed = machine
        .structural_places
        .iter()
        .map(|place| place.id)
        .find(|place| !plan.affine_roots.contains(*place))
        .expect("the view formal is storage the schedule does not own");
    for action in [
        TerminalAffineCleanupAction::DiscardRoot(borrowed),
        TerminalAffineCleanupAction::RetireHome(borrowed),
    ] {
        assert!(matches!(
            edit(&|actions| actions.push(action.clone())),
            Err(plain_affine::Error::Malformed { detail, .. })
                if detail == "disposal of storage the affine schedule does not own"
        ));
    }
}

#[test]
fn a_copyable_case_edge_can_retire_its_home() {
    const WRONG_CUSTODY: &str = "disposal of storage the affine schedule does not own";
    let program = format!(
        r#"{DATA}
data CopyHolder [copy] {{ value: u32; }}
machine build_entry() {{
    let spare: CopyHolder = CopyHolder {{ value: 1 }};
    dispatch(Selection::Root, spare);
}}
machine dispatch(selection: Selection, spare: CopyHolder) {{
    transition selection {{
        Selection::Root -> done(),
        Selection::Named {{ package }} -> take(package)
    }}
}}
machine done() {{ }}
"#
    );
    let run = |closure: &crate::AcceptedClosure| {
        let publication = closure.publish_invocation().unwrap();
        let program =
            terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
        let mut instance = program.instantiate(Default::default()).unwrap();
        assert_eq!(
            instance
                .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
                .unwrap(),
            terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Unit
            )
        );
    };
    let Ok(RouteVerdict::Accepted(unchanged)) = judge_build(&program) else {
        panic!("the original case dispatch should execute");
    };
    run(&unchanged);

    use crate::tests::build_purpose::{frontier_of, package, roster, symbol};
    let typed = frontier_of("machine product_entry() { }", &program);
    let original = crate::lowering::elaborate_for(
        &typed,
        roster(
            &[symbol(&typed, "build_entry")],
            &[Some(package())],
            source_provenance::DependencyScope::Build,
        ),
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap();
    let edit = |module: &mut terminal_psi::TerminalModule,
                change: &dyn Fn(PlaceId, &mut Vec<TerminalAffineCleanupAction>)| {
        let machine = module
            .machines
            .iter_mut()
            .find(|machine| {
                machine.structural_parameters.len() == 2
                    && machine
                        .blocks
                        .iter()
                        .any(|block| matches!(block.terminator, Terminator::StructuralCase { .. }))
            })
            .unwrap();
        let spare = machine
            .structural_parameters
            .iter()
            .find(|parameter| parameter.position == 1)
            .unwrap();
        assert_eq!(
            spare.multiplicity,
            terminal_psi::StructuralMultiplicity::Unrestricted
        );
        assert_eq!(spare.access, terminal_psi::StructuralAccess::Owned);
        let place = spare.place;
        let branch = machine
            .blocks
            .iter_mut()
            .find_map(|block| match &mut block.terminator {
                Terminator::StructuralCase { cases, .. } => cases
                    .iter_mut()
                    .find(|edge| !edge.cleanup_actions.is_empty()),
                _ => None,
            })
            .unwrap();
        assert!(branch.payload_fields.is_empty(), "the entry selects Root");
        change(place, &mut branch.cleanup_actions);
        (machine.id, branch.edge)
    };

    let mut retirement = original.clone();
    edit(&mut retirement.module, &|place, actions| {
        actions.push(TerminalAffineCleanupAction::RetireHome(place));
    });
    let verdict = judge(Ok(retirement));
    let Ok(RouteVerdict::Accepted(retirement)) = verdict else {
        panic!("the owned copyable binding may retire: {verdict:?}");
    };
    run(&retirement);

    let mut discard = original;
    let (machine, edge) = edit(&mut discard.module, &|place, actions| {
        actions.push(TerminalAffineCleanupAction::DiscardRoot(place));
    });
    let verdict = judge(Ok(discard));
    assert!(
        matches!(
            &verdict,
            Err(refusal)
                if refusal.reason == terminal_check_tables::RefusalReason::ForeignIdentity
                    && refusal.detail == format!("{WRONG_CUSTODY} in machine `dispatch`")
                    && refusal.site.in_machine().unwrap().0 == machine
                    && refusal.site.in_machine().unwrap().1 == terminal_check_tables::Construct::Edge(edge)
        ),
        "{verdict:?}"
    );

    // The receiver checks the action even when the source checker never saw
    // the supplied bytes. Change only the accepted edge's retirement action.
    let module = retirement.elaboration.module.clone();
    let encoded = terminal_codec::ClosedTerminalModule::new(module.clone()).unwrap();
    terminal_codec::ClosedTerminalModule::from_semantic_bytes(encoded.semantic_bytes()).unwrap();

    let mut wrong = module;
    edit(&mut wrong, &|place, actions| {
        let action = actions
            .iter_mut()
            .find(|action| **action == TerminalAffineCleanupAction::RetireHome(place))
            .unwrap();
        *action = TerminalAffineCleanupAction::DiscardRoot(place);
    });
    let encoded = terminal_codec::ClosedTerminalModule::new(wrong).unwrap();
    assert_eq!(
        terminal_codec::ClosedTerminalModule::from_semantic_bytes(encoded.semantic_bytes()),
        Err(terminal_codec::CodecError::MalformedStructuralFoundation(
            "whole-root discard has no owned affine source"
        ))
    );
}

#[test]
fn moving_linear_opaque_case_payload_out_of_sum_retires_the_sum_home() {
    use crate::tests::build_purpose::{frontier_of, package, roster, symbol};
    let positive = r#"
public boundary data MyOpaque [linear];
public data MySum {
    case A(x: MyOpaque);
    case B(y: MyOpaque);
}

machine test_local_opaque(c: MySum) -> MyOpaque {
    transition c {
        MySum::A { x } -> done(x),
        MySum::B { y } -> done(y)
    }
    machine done(v: MyOpaque) -> MyOpaque { v }
}
"#;
    let typed = frontier_of(positive, "machine build_entry() { }");
    let elaborated = crate::lowering::elaborate_for(
        &typed,
        roster(
            &[symbol(&typed, "test_local_opaque")],
            &[Some(package())],
            source_provenance::DependencyScope::Product,
        ),
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap();
    let result = judge(Ok(elaborated));
    assert!(
        matches!(result, Ok(RouteVerdict::Accepted(_))),
        "expected accepted, got: {result:?}"
    );

    // Negative twin: leaving a second linear opaque payload unconsumed in the
    // matched case must still reject with an unconsumed linear value.
    let negative = r#"
public boundary data MyOpaque [linear];
public data MyPairSum {
    case A(x: MyOpaque, second: MyOpaque);
    case B(y: MyOpaque);
}

machine test_local_opaque(c: MyPairSum) -> MyOpaque {
    transition c {
        MyPairSum::A { x, second } -> x,
        MyPairSum::B { y } -> y
    }
}
"#;
    let typed = frontier_of(negative, "machine build_entry() { }");
    let refusal = crate::lowering::elaborate_for(
        &typed,
        roster(
            &[symbol(&typed, "test_local_opaque")],
            &[Some(package())],
            source_provenance::DependencyScope::Product,
        ),
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap_err();
    assert!(
        refusal
            .detail
            .contains("a linear value is still held when this path leaves its storage"),
        "expected unconsumed linear refusal, got: {refusal:?}"
    );
}
