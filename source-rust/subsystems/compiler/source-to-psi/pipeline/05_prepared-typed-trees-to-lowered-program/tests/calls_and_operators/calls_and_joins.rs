//! Stage 05 must lower each call with the arguments written, in the order
//! written and each evaluated once, and must lower each branch so that an
//! arm's operations run only on that arm and its value reaches the join or
//! the return it belongs to. The tests write small programs and read the
//! operations, blocks and edges stage 05 produced; where the checker can
//! tell a right product from a wrong one, a twin shows its verdict.
//!
//! The spec rules: arguments are evaluated left to right, once
//! (`wiki/spec/language/expressions.md`, "Evaluation schedule"); a
//! value-position `match` evaluates its subject once and only the first
//! matching arm (`expressions.md`); a non-Unit call result is discarded only
//! by `_ = call();`, "subject to the result's ordinary ownership and
//! legal-disposition obligations; the marker cannot erase linear custody"
//! (`wiki/spec/language/effects.md`, "Recoverable outcomes and strict use").

#[path = "../../../06_lowered-program-to-checked-program/tests/support/source_handoff.rs"]
mod program;

use program::{Program, scalar};
use semantic_vocabulary::{BlockId, ValueId};
use terminal_psi::{Operation, OperationKind, StructuralAccess, TerminalMachine, Terminator};

fn formals(machine: &TerminalMachine) -> Vec<ValueId> {
    machine
        .contract
        .parameters
        .iter()
        .map(|parameter| parameter.id)
        .collect()
}

/// The block of `machine` that holds `operation`.
fn block_of(machine: &TerminalMachine, operation: &Operation) -> BlockId {
    machine
        .blocks
        .iter()
        .find(|block| block.operations.iter().any(|held| held.id == operation.id))
        .expect("the operation is in a block")
        .id
}

/// `choose(true, keep(array), offset, other)` passes its two scalars and its
/// two arrays in the order written. The array `keep` returns is a fresh
/// place passed whole, `other` is copied once and passed whole, and `keep`
/// itself receives a copy of `array`.
#[test]
fn a_call_passes_scalars_and_whole_arrays_in_the_order_written() {
    let program = Program::of(
        "machine keep(array: [[u8; 2]; 3]) -> [[u8; 2]; 3] { array } \
         machine choose(flag: bool, left: [[u8; 2]; 3], offset: u8, right: [[u8; 2]; 3]) \
             -> [[u8; 2]; 3] { right } \
         machine caller(array: [[u8; 2]; 3], other: [[u8; 2]; 3], offset: u8) -> [[u8; 2]; 3] { \
             choose(true, keep(array), offset, other) }",
    );
    let lowered = program.lower();
    let caller = lowered.machine("caller");
    let [offset] = formals(caller)[..] else {
        panic!("one scalar formal")
    };
    let [array, other] =
        [0, 1].map(|position| caller.contract.structural_parameters[position].place);
    let operations = lowered.operations("caller");
    let kinds: Vec<_> = operations
        .iter()
        .map(|(written, operation)| (*written, operation))
        .collect();
    let [
        (_, flag),
        (_, copied),
        (_, kept),
        (_, other_copy),
        (_, chosen),
    ] = kinds[..]
    else {
        panic!("five operations: {kinds:?}")
    };
    assert!(matches!(
        flag.kind,
        OperationKind::BooleanConstant { value: true }
    ));
    assert!(
        matches!(copied.kind, OperationKind::StructuralLeafCopy { source, .. } if source == array)
    );
    let place = |operation: &Operation| operation.result.as_structural().unwrap().place;
    let OperationKind::CallStructuralWithScalarArguments {
        callee,
        structural_arguments,
        ..
    } = &kept.kind
    else {
        panic!("{kept:?}")
    };
    assert_eq!(*callee, lowered.machine_id("keep"));
    assert_eq!(
        structural_arguments
            .iter()
            .map(|argument| (argument.place, argument.access))
            .collect::<Vec<_>>(),
        [(place(copied), StructuralAccess::Owned)]
    );
    assert!(
        matches!(other_copy.kind, OperationKind::StructuralLeafCopy { source, .. } if source == other)
    );
    let OperationKind::CallStructuralWithScalarArguments {
        callee,
        arguments,
        structural_arguments,
        ..
    } = &chosen.kind
    else {
        panic!("{chosen:?}")
    };
    assert_eq!(*callee, lowered.machine_id("choose"));
    assert_eq!(arguments.as_slice(), [scalar(flag), offset]);
    assert_eq!(
        structural_arguments
            .iter()
            .map(|argument| argument.place)
            .collect::<Vec<_>>(),
        [place(kept), place(other_copy)]
    );
    program.judged(|_| {}).accepted();
}

/// Two calls of a machine with no result are two operations in written
/// order, each with the one argument, and neither produces a value.
#[test]
fn unit_calls_keep_their_order_and_produce_nothing() {
    let program = Program::of(
        "machine consume(value: bool) {} \
         machine caller(flag: bool) { consume(flag); consume(flag); }",
    );
    let lowered = program.lower();
    let [flag] = formals(lowered.machine("caller"))[..] else {
        panic!("one formal")
    };
    let consume = lowered.machine_id("consume");
    let calls = lowered.operations("caller");
    assert_eq!(calls.len(), 2, "{calls:?}");
    for (_, call) in calls {
        assert!(
            matches!(&call.kind, OperationKind::CallUnit { callee, arguments, .. }
                if *callee == consume && arguments.as_slice() == [flag]),
            "{call:?}"
        );
        assert_eq!(call.result, terminal_psi::OperationResult::Unit);
    }
}

fn discard(declaration: &str) -> Result<Program, program::EarlierRefusal> {
    Program::try_of(&[(
        "product/main.omg",
        &format!(
            "data Handle {declaration} {{ v: u8; }} \
             machine make() -> Handle {{ Handle {{ v: 1u8 }} }} \
             machine caller() {{ _ = make(); }}"
        ),
    )])
}

/// `_ = leaf(x)` calls `leaf` once and drops only its scalar result. `_ =
/// make()` disposes of an affine `Handle` and is accepted, but a linear one
/// may not be discarded: the program is rejected before it reaches the
/// checker, because no edge may dispose of the linear result.
#[test]
fn a_discard_drops_one_call_result_and_cannot_drop_a_linear_one() {
    let program =
        Program::of("machine leaf(x: u8) -> u8 { x } machine caller(x: u8) { _ = leaf(x); }");
    let lowered = program.lower();
    let [x] = formals(lowered.machine("caller"))[..] else {
        panic!("one formal")
    };
    let [(_, call)] = lowered.operations("caller")[..] else {
        panic!("one call")
    };
    assert!(
        matches!(&call.kind, OperationKind::Call { callee, arguments, .. }
            if *callee == lowered.machine_id("leaf") && arguments.as_slice() == [x]),
        "{call:?}"
    );
    program.judged(|_| {}).accepted();

    discard("").unwrap().judged(|_| {}).accepted();
    let linear = discard("[linear]")
        .err()
        .expect("a linear result cannot be discarded");
    assert_eq!(
        (linear.stage, linear.message.as_str()),
        (
            "lowering",
            "Violation: while checking control-flow edge: a linear value is still held when \
             this path leaves its storage, and nothing consumes it: every path must pass it on, \
             return it or end it by its declared disposition, and neither `_ =` nor leaving \
             scope can discard it"
        )
    );
}

/// Returning the shared field ends the unused mutable loan in that case.
/// The other case still owns a linear ticket on every normal return.
#[test]
fn returning_a_borrowed_field_disposes_only_the_matched_payload() {
    const NEVER: &str = include_str!("../../../../../../../../source/library/core/never.omg");
    let source = r#"
        use {omega}/language/core/never.omg;
        data Ticket [linear] { marker: u8; }
        data Outcome<'value, 'back> {
            case Returned(value: @'value u8, retained: @'back mutable [u8]);
            case Parked(ticket: Ticket);
        }
        machine failed() -> |never|::Never crashes? Trap { crash Trap; }
        machine select<'value, 'back>(outcome: Outcome<'value, 'back>, fallback: @'value u8)
            -> @'value u8 crashes? Trap {
            match outcome {
                Outcome::Returned { value, retained } -> value,
                Outcome::Parked { ticket } -> failed(),
            }
        }
    "#;
    let check = |text| Program::try_of(&[("core/never.omg", NEVER), ("product/main.omg", text)]);
    let good = check(source).expect("the selected branch can return its input reference");
    good.judged(|_| {}).accepted();
    let leak = source.replace("-> failed(),", "-> fallback,");
    let refusal = check(&leak)
        .err()
        .expect("the parked branch still owns its ticket");
    assert_eq!(refusal.stage, "lowering");
    assert!(
        refusal.message.contains("a linear value is still held"),
        "{refusal:?}"
    );
}

/// A `match` statement whose arms call Unit machines runs only the selected
/// arm's call, and every arm continues at one join that takes no value,
/// where `after` is called (`patterns.md`, "Coverage and domain tests": "An
/// intentional Unit completion is explicit, for example `_ -> {}`"). This
/// holds with a subject and without one, and for a `{}` arm.
#[test]
fn a_match_of_unit_calls_rejoins_before_the_next_call() {
    for (body, arm_calls) in [
        (
            "match flag { true -> act(1u8), false -> act(2u8), }; after();",
            2,
        ),
        ("match { flag -> act(1u8), _ -> act(2u8), }; after();", 2),
        ("match { flag -> act(1u8), _ -> {} }; after();", 1),
    ] {
        let program = Program::of(&format!(
            "machine act(x: u8) {{}} machine after() {{}} \
             machine choose(flag: bool) {{ {body} }}"
        ));
        let lowered = program.lower();
        let machine = lowered.machine("choose");
        let (act, after) = (lowered.machine_id("act"), lowered.machine_id("after"));
        let calls = lowered.operations("choose");
        let arms: Vec<_> = calls
            .iter()
            .filter(|(_, call)| matches!(&call.kind, OperationKind::CallUnit { callee, .. } if *callee == act))
            .map(|(_, call)| block_of(machine, call))
            .collect();
        assert_eq!(arms.len(), arm_calls, "{body}");
        if let [first, second] = arms[..] {
            assert_ne!(first, second, "{body}");
        }
        let [(_, last)] = calls
            .iter()
            .filter(|(_, call)| matches!(&call.kind, OperationKind::CallUnit { callee, .. } if *callee == after))
            .copied()
            .collect::<Vec<_>>()[..]
        else {
            panic!("one call of `after`: {body}")
        };
        let join = block_of(machine, last);
        let joined = machine
            .blocks
            .iter()
            .find(|block| block.id == join)
            .unwrap();
        assert!(joined.parameters.is_empty() && joined.structural_parameters.is_empty());
        // Each arm's block jumps to the join with no argument, and the arm
        // calls run before it on separate paths.
        let arrivals: Vec<_> = machine
            .blocks
            .iter()
            .filter(|block| matches!(&block.terminator, Terminator::Jump { target, .. } if *target == join))
            .map(|block| {
                let Terminator::Jump { arguments, .. } = &block.terminator else {
                    unreachable!()
                };
                assert!(arguments.is_empty(), "{body}");
                block.id
            })
            .collect();
        assert_eq!(arrivals.len(), 2, "{body}: {machine:?}");
        for arm in &arms {
            assert!(arrivals.contains(arm), "{body}: {machine:?}");
        }
        program.judged(|_| {}).accepted();
    }
}

/// The negative twins: an arm that produces a value cannot join an arm that
/// completes with Unit, in either order, and a Unit arm does not supply a
/// value the context receives ("A result-producing context still requires a
/// compatible result").
#[test]
fn a_unit_arm_and_a_value_arm_do_not_join() {
    for (body, message) in [
        (
            "match flag { true -> act(1u8), false -> 2u8, };",
            "this match arm produces a value, but an earlier arm completes with Unit",
        ),
        (
            "match flag { true -> 2u8, false -> act(1u8), };",
            "this match arm completes with Unit, but the match produces a value",
        ),
        (
            "let x: u8 = match flag { true -> act(1u8), false -> act(2u8), };",
            "this match arm completes with Unit, but the match produces a value",
        ),
    ] {
        let refusal = Program::try_of(&[(
            "product/main.omg",
            &format!("machine act(x: u8) {{}} machine choose(flag: bool) {{ {body} }}"),
        )])
        .err()
        .unwrap_or_else(|| panic!("refused: {body}"));
        assert_eq!(refusal.stage, "lowering", "{refusal:?}");
        assert!(
            refusal
                .message
                .starts_with(&format!("Violation: {message}")),
            "{body}: {refusal:?}"
        );
    }
}

/// `pair(left +% 1u8, (match flag { ... }) +% 4u8)` computes the first
/// argument before the `match` branches. Each arm computes its own sum only
/// on its own edge and hands it to the join, and the join adds 4 and then
/// calls `pair` with the two arguments in order.
#[test]
fn a_match_in_an_argument_joins_before_the_next_operand_and_the_call() {
    let program = Program::of(
        "machine pair(left: u8, right: u8) -> u8 { left +% right } \
         machine choose(flag: bool, left: u8, right: u8) -> u8 { \
             pair(left +% 1u8, (match flag { false -> left +% 2u8, true -> right +% 3u8, }) +% 4u8) }",
    );
    let lowered = program.lower();
    let machine = lowered.machine("choose");
    let [_, left, right] = formals(machine)[..] else {
        panic!("three formals")
    };
    let sums: Vec<_> = machine
        .operations()
        .filter(|operation| matches!(operation.kind, OperationKind::WrappingIntegerAdd { .. }))
        .collect();
    let [first, false_arm, true_arm, plus_four] = sums[..] else {
        panic!("four sums: {sums:?}")
    };
    let entry = machine.entry;
    assert_eq!(block_of(machine, first), entry);
    assert!(matches!(first.kind, OperationKind::WrappingIntegerAdd { left: l, .. } if l == left));
    assert!(
        matches!(false_arm.kind, OperationKind::WrappingIntegerAdd { left: l, .. } if l == left)
    );
    assert!(
        matches!(true_arm.kind, OperationKind::WrappingIntegerAdd { left: l, .. } if l == right)
    );
    let join = block_of(machine, plus_four);
    let join_block = machine
        .blocks
        .iter()
        .find(|block| block.id == join)
        .unwrap();
    let [joined] = join_block.parameters[..] else {
        panic!("the join receives one value")
    };
    assert!(
        matches!(plus_four.kind, OperationKind::WrappingIntegerAdd { left: l, .. } if l == joined.id)
    );
    let mut arrivals: Vec<_> = machine
        .blocks
        .iter()
        .filter_map(|block| match &block.terminator {
            Terminator::Jump {
                target, arguments, ..
            } if *target == join => Some((block.id, arguments.clone())),
            _ => None,
        })
        .collect();
    arrivals.sort();
    assert_eq!(
        arrivals,
        [
            (block_of(machine, false_arm), vec![scalar(false_arm)]),
            (block_of(machine, true_arm), vec![scalar(true_arm)]),
        ]
    );
    let call = machine
        .operations()
        .find(|operation| matches!(operation.kind, OperationKind::Call { .. }))
        .unwrap();
    assert_eq!(block_of(machine, call), join);
    assert!(matches!(&call.kind, OperationKind::Call { arguments, .. }
            if arguments.as_slice() == [scalar(first), scalar(plus_four)]));
    program.judged(|_| {}).accepted();
}

/// A `transition` whose only arm is the wildcard calls its machine with no
/// branch at all.
#[test]
fn a_wildcard_only_transition_calls_without_a_condition() {
    let program = Program::of(
        "machine leaf(x: u8) -> u8 { x } machine choose(x: u8) -> u8 { transition { _ -> leaf(x), } }",
    );
    let lowered = program.lower();
    let machine = lowered.machine("choose");
    assert!(
        machine
            .blocks
            .iter()
            .all(|block| !matches!(block.terminator, Terminator::Conditional { .. })),
        "{machine:?}"
    );
    let [(_, call)] = lowered.operations("choose")[..] else {
        panic!("one call")
    };
    assert!(
        matches!(&call.kind, OperationKind::Call { callee, arguments, .. }
            if *callee == lowered.machine_id("leaf") && arguments.as_slice() == formals(machine))
    );
}

/// The guards of a match without a subject are tested in written order, and
/// a constant guard tests the value its declaration holds: `false`, then
/// `READY` (false), then `true`.
#[test]
fn constant_guards_are_tested_in_order_with_their_declared_values() {
    let program = Program::of(
        "const READY: bool = false; \
         machine choose() -> u8 { match { false -> 1u8, READY -> 2u8, true -> 3u8, } }",
    );
    let lowered = program.lower();
    let guards: Vec<_> = lowered
        .operations("choose")
        .into_iter()
        .filter_map(|(written, operation)| match operation.kind {
            OperationKind::BooleanConstant { value } => Some((written, value)),
            _ => None,
        })
        .collect();
    assert_eq!(guards, [("false", false), ("READY", false), ("true", true)]);
    program.judged(|_| {}).accepted();
}

const HELD: &str = "data Schema<'t> { bytes: @'t [u8]; } data Held<'t> { schema: Schema<'t>; }";

/// Each arm of a returned `match` builds its own record from its own formal
/// and returns it, after releasing the reference the other formal holds.
/// When the `false` arm returns the `held` formal itself, that arm returns
/// the formal's own place.
#[test]
fn each_arm_of_a_returned_match_returns_what_its_own_formal_built() {
    let program = Program::of(&format!(
        "{HELD} machine keep<'t>(first: bool, left: Schema<'t>, right: Schema<'t>) -> Held<'t> {{ \
             match first {{ true -> Held {{ schema: left }}, false -> Held {{ schema: right }}, }} }}"
    ));
    let lowered = program.lower();
    let machine = lowered.machine("keep");
    let [left, right] =
        [0, 1].map(|position| machine.contract.structural_parameters[position].place);
    let returned_from = |moved: semantic_vocabulary::PlaceId| {
        let moves: Vec<_> = machine
            .operations()
            .filter_map(|operation| match &operation.kind {
                OperationKind::MoveStructuralValue { source } => Some((
                    source.place,
                    operation.result.as_structural().unwrap().place,
                )),
                _ => None,
            })
            .collect();
        let (_, moved_to) = moves
            .into_iter()
            .find(|(source, _)| *source == moved)
            .expect("the formal is moved");
        let record = machine
            .operations()
            .find(|operation| match &operation.kind {
                OperationKind::EstablishRecord { fields } => fields.iter().any(|field| {
                    matches!(&field.value, terminal_psi::RecordFieldValue::Structural(argument)
                        if argument.place == moved_to)
                }),
                _ => false,
            })
            .expect("a record holds the moved formal");
        let built = record.result.as_structural().unwrap().place;
        let block = block_of(machine, record);
        let terminator = &machine
            .blocks
            .iter()
            .find(|b| b.id == block)
            .unwrap()
            .terminator;
        assert!(
            matches!(terminator, Terminator::ReturnStructural { source, .. } if *source == built),
            "{terminator:?}"
        );
        block
    };
    assert_ne!(returned_from(left), returned_from(right));
    program.judged(|_| {}).accepted();

    let forwarded = Program::of(&format!(
        "{HELD} machine keep<'t>(first: bool, left: Schema<'t>, held: Held<'t>) -> Held<'t> {{ \
             match first {{ true -> Held {{ schema: left }}, false -> held, }} }}"
    ));
    let lowered = forwarded.lower();
    let machine = lowered.machine("keep");
    let held = machine.contract.structural_parameters[1].place;
    let moved: Vec<_> = machine
        .operations()
        .filter_map(|operation| match &operation.kind {
            OperationKind::MoveStructuralValue { source } if source.place == held => {
                Some(operation.result.as_structural().unwrap().place)
            }
            _ => None,
        })
        .collect();
    let [moved] = moved[..] else {
        panic!("held is moved once")
    };
    assert!(machine.blocks.iter().any(|block| matches!(
        block.terminator,
        Terminator::ReturnStructural { source, .. } if source == moved
    )));
    forwarded.judged(|_| {}).accepted();
}

fn views(access: &str) -> Program {
    bounded_views(access, "requires right.length < 1000")
}

fn bounded_views(access: &str, right: &str) -> Program {
    Program::of(&format!(
        "machine measure(n: u64) -> u8 requires n < 1000 {{ 1u8 }} \
         machine pick<'a>(flag: bool, left: @'a {access}[u32], right: @'a {access}[u32]) -> u8 \
             requires left.length < 1000 {right} {{ \
             let chosen: @'a {access}[u32] = match flag {{ true -> left, false -> right, }}; \
             measure(chosen.length) }}"
    ))
}

/// A view chosen by a `match` keeps the length of whichever view arrived,
/// whether the views are shared or exclusive. An exclusive view is affine,
/// so stage 05 moves the joined view into the local `chosen`; the join names
/// its length, and the checker relates that name to each arm's view, so
/// `measure`'s `requires n < 1000` holds when both formals are bounded. The
/// twin without the bound on `right` is rejected at the call.
#[test]
fn a_joined_view_keeps_the_length_of_the_view_that_arrived() {
    for access in ["", "mutable "] {
        views(access).judged(|_| {}).accepted();
        let unbounded = bounded_views(access, "").judged(|_| {}).rejected();
        assert_eq!(
            unbounded.unproved,
            ["CallRequirement { invocation: InvocationId(1), clause: 0 }"],
            "{access}: {unbounded:?}"
        );
    }
}

/// A `match` that chooses between two exclusive views lends each arm's
/// formal exclusively into a fresh view and moves that view to the join; the
/// shared twin copies each formal's view instead. Each arm reads its own
/// formal.
#[test]
fn an_exclusive_view_arm_lends_and_moves_and_a_shared_one_copies() {
    let exclusive = views("mutable ");
    let lowered = exclusive.lower();
    let machine = lowered.machine("pick");
    let formals: Vec<_> = machine
        .structural_parameters
        .iter()
        .map(|parameter| parameter.place)
        .collect();
    let lent: Vec<_> = machine
        .operations()
        .filter_map(|operation| match &operation.kind {
            OperationKind::EstablishMutableElementView { source, .. } => {
                Some((source.place, source.access))
            }
            _ => None,
        })
        .collect();
    assert_eq!(
        lent,
        [
            (formals[0], StructuralAccess::MutableBorrow),
            (formals[1], StructuralAccess::MutableBorrow),
        ]
    );
    let shared = views("");
    let lowered = shared.lower();
    let machine = lowered.machine("pick");
    let copied: Vec<_> = machine
        .operations()
        .filter_map(|operation| match &operation.kind {
            OperationKind::StructuralLeafCopy { source, .. } => Some(*source),
            _ => None,
        })
        .collect();
    let formals: Vec<_> = machine
        .structural_parameters
        .iter()
        .map(|parameter| parameter.place)
        .collect();
    assert_eq!(copied, formals);
    shared.judged(|_| {}).accepted();
}

/// An argument that is itself a call may borrow storage that the outer call
/// also lends, when both loans are shared: `finish(first(@items), @items)`.
/// Shared loans "may duplicate or reborrow" (`wiki/spec/language/ownership.md`,
/// "Borrows and aliases"), and the shared loan moves nothing, so stage 05
/// lowers the call and the checker accepts it. The twin lends `items`
/// mutably to the inner call. The lowered form forms every loan at the call,
/// so it cannot say that the inner loan ends before the outer one starts,
/// and stage 05 refuses the twin by name.
#[test]
fn a_nested_call_may_borrow_shared_what_the_outer_call_lends_shared() {
    let program = |access: &str| {
        Program::try_of(&[(
            "product/main.omg",
            &format!(
                "machine first(items: @{access}[u8; 2]) -> u8 {{ items[0] }} \
                 machine finish(value: u8, items: @[u8; 2]) -> u8 {{ items[1] }} \
                 machine caller() -> u8 {{ \
                     let mutable items: [u8; 2] = [7u8, 11u8]; \
                     finish(first(@{access}items), @items) }}"
            ),
        )])
    };
    program("").unwrap().judged(|_| {}).accepted();
    let refused = program("mutable ")
        .err()
        .expect("a mutable inner loan beside the outer loan is refused");
    assert_eq!(refused.stage, "lowering", "{refused:?}");
    assert!(
        refused
            .message
            .contains("call argument that names storage another argument lends"),
        "{refused:?}"
    );
}

/// Mutually recursive states that pass or return region-free records share one
/// loop owner instead of duplicating the full component body into every
/// internal state. The external entry retains the loop; the internal state
/// forwards back to it and still discharges its positive and negative twins.
/// A sibling loop returning a borrowed record (`Regions != NONE`) keeps its own
/// loop head rather than forwarding a loan across a call frame.
#[test]
fn mutually_recursive_states_with_region_free_records_share_one_loop() {
    let source = |guard: &str| {
        format!(
            "data Counter {{ value: u64; }} \
             data StepMode {{ case Continue; case Stop; }} \
             data StepOutcome {{ case Done(final_value: u64); }} \
             machine walk(counter: @mutable Counter, mode: StepMode) -> StepOutcome terminates? {{ \
                 transition {{ _ -> head(counter, mode) }} \
                 machine head(counter: @mutable Counter, mode: StepMode) -> StepOutcome terminates? {{ \
                     transition mode {{ \
                         StepMode::Stop -> (StepOutcome::Done {{ final_value: counter.value }}), \
                         StepMode::Continue -> step(counter, StepMode::Continue) \
                     }} \
                 }} \
                 machine step(counter: @mutable Counter, mode: StepMode) -> StepOutcome terminates? {{ \
                     transition {guard} {{ \
                         true -> advance(counter), \
                         false -> head(counter, StepMode::Stop) \
                     }} \
                 }} \
                 machine advance(counter: @mutable Counter) -> StepOutcome \
                     requires counter.value > 0 terminates? \
                 {{ \
                     counter.value = counter.value - 1; \
                     transition {{ _ -> head(counter, StepMode::Continue) }} \
                 }} \
             }} \
             machine caller() -> StepOutcome terminates? {{ \
                 let mutable counter: Counter = Counter {{ value: 3 }}; \
                 walk(@mutable counter, StepMode::Continue) \
             }}"
        )
    };
    let positive = Program::of(&source("counter.value > 0"));
    let lowered = positive.lower();
    let head_id = lowered.machine_id("walk\\head");
    let step_id = lowered.machine_id("walk\\step");
    let advance_id = lowered.machine_id("walk\\advance");
    let head_tables = lowered.elaboration.tables.machines.get(head_id).unwrap();
    let step_tables = lowered.elaboration.tables.machines.get(step_id).unwrap();
    let advance_tables = lowered.elaboration.tables.machines.get(advance_id).unwrap();
    assert!(
        head_tables.invocations.is_empty(),
        "external entry `head` should retain the component loop with local jumps"
    );
    assert!(
        !step_tables.invocations.is_empty(),
        "internal state `step` should forward rather than copy the full loop"
    );
    assert!(
        !advance_tables.invocations.is_empty(),
        "internal state `advance` should forward rather than copy the full loop"
    );
    positive.judged(|_| {}).accepted();

    // Negative twin: dropping the `counter.value > 0` guard before `advance`
    // must still reject both the loop edge and the forwarding call.
    let negative = Program::of(&source("counter.value <= 10"));
    negative.judged(|_| {}).rejected();

    // Negative structural boundary: a cycle returning a region-bearing record
    // must keep its loop heads instead of forwarding a borrowed result.
    let borrowed_result = Program::of(
        "data Boxed { value: u64; } \
         data View<'a> { item: @'a Boxed; } \
         machine run<'a>(item: @'a Boxed, n: u64) -> View<'a> terminates? { \
             transition { _ -> a(item, n) } \
             machine a<'a>(item: @'a Boxed, n: u64) -> View<'a> terminates? { \
                 transition n > 0 { \
                     true -> b(item, n - 1), \
                     false -> (View { item: item }) \
                 } \
             } \
             machine b<'a>(item: @'a Boxed, n: u64) -> View<'a> terminates? { \
                 transition { _ -> a(item, n) } \
             } \
         } \
         machine caller() -> u64 terminates? { \
             let item: Boxed = Boxed { value: 4 }; \
             let view: View = run(@item, 2); \
             view.item.value \
         }",
    );
    let borrowed_lowered = borrowed_result.lower();
    let a_tables = borrowed_lowered
        .elaboration
        .tables
        .machines
        .get(borrowed_lowered.machine_id("run\\a"))
        .unwrap();
    let b_tables = borrowed_lowered
        .elaboration
        .tables
        .machines
        .get(borrowed_lowered.machine_id("run\\b"))
        .unwrap();
    assert!(
        a_tables.invocations.is_empty() && b_tables.invocations.is_empty(),
        "borrowed-region results must not forward across loop entries"
    );
    borrowed_result.judged(|_| {}).accepted();
}

/// Inner sub-cycles inside a larger mutually recursive component retain only
/// their own sub-loop instead of duplicating the full enclosing component.
/// A self-loop keeps 1 head and calls back to the outer loop owner; a 2-state
/// inner cycle forwards one state and keeps 2 heads on the other; the external
/// entry keeps all 4 heads with no intra-component calls. A negative twin
/// verifies `requires` is still enforced across the sub-loop boundary, and a
/// region-bearing return type keeps the full component on every state.
#[test]
fn inner_sub_cycles_retain_only_their_sub_loop_instead_of_full_component() {
    let source = |guard: &str| {
        format!(
            "data Counter {{ value: u64; }} \
             data Mode {{ case Skip; case Pair; case Stop; }} \
             data Outcome {{ case Done(final_value: u64); }} \
             machine walk(counter: @mutable Counter, mode: Mode) -> Outcome terminates? {{ \
                 transition {{ _ -> outer(counter, mode) }} \
                 machine outer(counter: @mutable Counter, mode: Mode) -> Outcome terminates? {{ \
                     transition mode {{ \
                         Mode::Stop -> (Outcome::Done {{ final_value: counter.value }}), \
                         Mode::Skip -> skip_zeros(counter), \
                         Mode::Pair -> pair_a(counter) \
                     }} \
                 }} \
                 machine skip_zeros(counter: @mutable Counter) -> Outcome terminates? {{ \
                     transition counter.value > 1 {{ \
                         true -> {{ counter.value = counter.value - 1; skip_zeros(counter) }}, \
                         false -> outer(counter, Mode::Stop) \
                     }} \
                 }} \
                 machine pair_a(counter: @mutable Counter) -> Outcome terminates? {{ \
                     transition {guard} {{ \
                         true -> pair_b(counter), \
                         false -> outer(counter, Mode::Stop) \
                     }} \
                 }} \
                 machine pair_b(counter: @mutable Counter) -> Outcome \
                     requires counter.value > 0 terminates? \
                 {{ \
                     counter.value = counter.value - 1; \
                     transition counter.value > 0 {{ \
                         true -> pair_a(counter), \
                         false -> outer(counter, Mode::Stop) \
                     }} \
                 }} \
             }} \
             machine caller() -> Outcome terminates? {{ \
                 let mutable counter: Counter = Counter {{ value: 4 }}; \
                 walk(@mutable counter, Mode::Skip) \
             }}"
        )
    };
    let positive = Program::of(&source("counter.value > 0"));
    let lowered = positive.lower();
    let outer_id = lowered.machine_id("walk\\outer");
    let skip_id = lowered.machine_id("walk\\skip_zeros");
    let pair_a_id = lowered.machine_id("walk\\pair_a");
    let pair_b_id = lowered.machine_id("walk\\pair_b");

    let heads_of = |id| lowered.elaboration.sources.get(id).unwrap().heads.len();
    let invocations_of = |id| {
        lowered
            .elaboration
            .tables
            .machines
            .get(id)
            .unwrap()
            .invocations
            .len()
    };

    assert_eq!(
        heads_of(outer_id),
        4,
        "external entry `outer` should retain the full 4-member component"
    );
    assert_eq!(
        invocations_of(outer_id),
        0,
        "external entry `outer` should make no intra-component calls"
    );
    assert_eq!(
        heads_of(skip_id),
        1,
        "self-loop `skip_zeros` should retain only its own 1-member sub-loop"
    );
    assert!(
        invocations_of(skip_id) > 0,
        "self-loop `skip_zeros` should exit to `outer` via an ordinary call"
    );
    let pair_heads = [heads_of(pair_a_id), heads_of(pair_b_id)];
    assert!(
        pair_heads == [0, 2] || pair_heads == [2, 0],
        "2-state inner cycle should forward one state and retain a 2-member sub-loop on the other, got {pair_heads:?}"
    );
    assert!(
        invocations_of(pair_a_id) > 0 && invocations_of(pair_b_id) > 0,
        "both states of the inner cycle should exit to `outer` via ordinary calls"
    );
    positive.judged(|_| {}).accepted();

    // Negative twin: dropping the `counter.value > 0` guard before `pair_b`
    // must still reject across both the full loop and the sub-loop.
    let negative = Program::of(&source("counter.value <= 10"));
    negative.judged(|_| {}).rejected();

    // Negative structural boundary: a component returning a region-bearing
    // record must keep all members on every inner self-loop instead of exiting
    // across an ordinary call boundary.
    let borrowed = Program::of(
        "data Boxed { value: u64; } \
         data View<'a> { item: @'a Boxed; } \
         machine walk<'a>(item: @'a Boxed, n: u64) -> View<'a> terminates? { \
             transition { _ -> outer(item, n) } \
             machine outer<'a>(item: @'a Boxed, n: u64) -> View<'a> terminates? { \
                 transition n > 0 { \
                     true -> inner(item, n - 1), \
                     false -> (View { item: item }) \
                 } \
             } \
             machine inner<'a>(item: @'a Boxed, n: u64) -> View<'a> terminates? { \
                 transition n > 1 { \
                     true -> inner(item, n - 1), \
                     false -> outer(item, n) \
                 } \
             } \
         } \
         machine caller() -> u64 terminates? { \
             let item: Boxed = Boxed { value: 4 }; \
             let view: View = walk(@item, 3); \
             view.item.value \
         }",
    );
    let borrowed_lowered = borrowed.lower();
    let b_inner = borrowed_lowered.machine_id("walk\\inner");
    assert_eq!(
        borrowed_lowered
            .elaboration
            .sources
            .get(b_inner)
            .unwrap()
            .heads
            .len(),
        2,
        "region-bearing result must keep the full component on inner self-loops"
    );
    assert!(
        borrowed_lowered
            .elaboration
            .tables
            .machines
            .get(b_inner)
            .unwrap()
            .invocations
            .is_empty(),
        "region-bearing inner self-loop must not exit via ordinary call"
    );
    borrowed.judged(|_| {}).accepted();

    // Non-cuttable edge taint: a state that passes a derived subslice into a
    // helper state inside the component must not cut the helper's later call
    // into an ordinary call.
    let subslice_taint = Program::of(
        "machine run(n: u64, data: @[u8]) -> u64 terminates? { \
             transition { _ -> outer(n, data) } \
             machine outer(n: u64, data: @[u8]) -> u64 terminates? { \
                 transition n > 0 { \
                     true -> build(n, data), \
                     false -> (0) \
                 } \
             } \
             machine build(n: u64, data: @[u8]) -> u64 requires n > 0 terminates? { \
                 transition { _ -> pass_through(n, data, @data[0..data.length]) } \
             } \
             machine pass_through(n: u64, data: @[u8], sub: @[u8]) -> u64 requires n > 0 terminates? { \
                 transition sub.length > 0 { \
                     true -> drain(n, data, sub, 0), \
                     false -> outer(n - 1, data) \
                 } \
             } \
             machine drain(n: u64, data: @[u8], sub: @[u8], i: u64) -> u64 requires n > 0 terminates? { \
                 transition i < sub.length { \
                     true -> drain(n, data, sub, i + 1), \
                     false -> outer(n - 1, data) \
                 } \
             } \
         } \
         machine caller() -> u64 terminates? { \
             let buf: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; \
             run(2, @buf[..]) \
         }",
    );
    let lb_lowered = subslice_taint.lower();
    let build_id = lb_lowered.machine_id("run\\build");
    let drain_id = lb_lowered.machine_id("run\\drain");
    assert_eq!(
        lb_lowered
            .elaboration
            .sources
            .get(build_id)
            .unwrap()
            .heads
            .len(),
        4,
        "subslice producer `build` must retain the full component instead of cutting after `pass_through`"
    );
    assert_eq!(
        lb_lowered
            .elaboration
            .sources
            .get(drain_id)
            .unwrap()
            .heads
            .len(),
        1,
        "inner self-loop `drain` with its own incoming borrow still shrinks to 1 head"
    );
    subslice_taint.judged(|_| {}).accepted();
}
