//! A machine that calls a machine value it received as an argument may enter
//! that argument's code, so its `invokes` row must name the formal. When a
//! `match` chooses between two such formals and the program calls the
//! result, the call may enter either one. Stage 05 infers the row of a
//! machine that writes none, and the lowered-form checker computes, for
//! each call through a machine value, which formals the value may have come
//! from and requires the row to cover them.
//!
//! The spec rule is `wiki/spec/language/effects.md`, "Direct synchronous invocation":
//! "Call of a callable argument or a statically bound callback | Yes", and
//! for a checked body with no `invokes` clause, "Infer and publish its
//! entries". A named machine selected in place is not a callable argument:
//! calling it enters what its callable type permits, and these types permit
//! nothing (`wiki/spec/language/machine_values.md`).
//!
//! The rows below number formals from zero (`flag` is 0); the checker's
//! messages count from one.

#[path = "support/source_handoff.rs"]
mod program;

use program::{Program, the_operation};
use terminal_psi::{OperationKind, TerminalCallableInvocation, Terminator};

const TYPES: &str = "data Left = machine(x: u8) -> u8 reaches none crashes none; \
    data Right = machine(x: u8) -> u8 reaches none crashes none; \
    data Chosen = machine(x: u8) -> u8 reaches none crashes none; \
    machine named(x: u8) -> u8 reaches none crashes none { x }";

#[test]
fn a_trait_record_projects_the_exact_callable_named_by_its_field() {
    let program = Program::of(
        "trait Preview { machine read() -> i32 reaches none crashes none; } \
         machine display(ops: @Preview) -> i32 { let read: Preview::read = ops.read; read() } \
         machine direct(ops: @Preview) -> i32 { ops.read() }",
    );
    program.judged(|_| {}).accepted();
    let module = &program.elaboration().module;
    for name in ["display", "direct"] {
        let row = module
            .execution
            .callables
            .machine_envelope(program.machine(name).id)
            .unwrap();
        assert!(
            matches!(row.invocations.as_slice(), [TerminalCallableInvocation::ProjectedParameter { parameter: 0, path }] if !path.is_empty()),
            "{row:?}"
        );
    }
}

#[test]
fn a_trait_record_constructor_requires_its_own_operation() {
    let program = |owner: &str| {
        format!(
            "trait First {{ machine read() -> i32 reaches none crashes none; }} \
             trait Second {{ machine read() -> i32 reaches none crashes none; }} \
             Version satisfies {owner} {{ machine read() -> i32 reaches none crashes none {{ 29 }} }} \
             machine built() -> First {{ First {{ read: Version::read }} }}"
        )
    };
    Program::of(&program("First")).judged(|_| {}).accepted();
    let wrong = program("Second");
    let refusal = Program::try_of(&[("product/main.omg", &wrong)])
        .err()
        .expect("a same-signature operation on another trait is not First::read");
    assert!(
        refusal.message.contains("bound to that exact requirement"),
        "{refusal:?}"
    );
}

#[test]
fn diamond_inheritance_contributes_one_operation_record_field() {
    let positive = r#"
trait Base { machine op() -> i32 reaches none crashes none; }
trait Left: Base {}
trait Right: Base {}
trait Diamond: Left + Right {}
BaseImpl satisfies Base { machine op() -> i32 reaches none crashes none { 41 } }
machine built_qualified() -> Diamond { Diamond { Base::op: BaseImpl::op } }
machine built_short() -> Diamond { Diamond { op: BaseImpl::op } }
machine forward_from_left(left: @Left) -> Diamond { Diamond { Base::op: left.op } }
machine call_short(ops: @Diamond) -> i32 { ops.op() }
machine call_qualified(ops: @Diamond) -> i32 { ops.Base::op() }
"#;
    let program = Program::of(positive);
    program.judged(|_| {}).accepted();
    let module = &program.elaboration().module;
    for name in ["call_short", "call_qualified"] {
        let row = module
            .execution
            .callables
            .machine_envelope(program.machine(name).id)
            .unwrap();
        assert!(
            matches!(row.invocations.as_slice(), [TerminalCallableInvocation::ProjectedParameter { parameter: 0, path }] if !path.is_empty()),
            "{name}: {row:?}"
        );
    }

    // Negative twin 1: supplying both qualified and short labels for the same
    // diamond-inherited field duplicates the single originating field.
    let duplicate = r#"
trait Base { machine op() -> i32 reaches none crashes none; }
trait Left: Base {}
trait Right: Base {}
trait Diamond: Left + Right {}
BaseImpl satisfies Base { machine op() -> i32 reaches none crashes none { 41 } }
machine dup() -> Diamond { Diamond { Base::op: BaseImpl::op, op: BaseImpl::op } }
"#;
    assert!(
        Program::try_of(&[("product/main.omg", duplicate)]).is_err(),
        "diamond field initialized twice must reject"
    );

    // Negative twin 2: qualifying by an intermediate inheriting trait rather than
    // the originating declaring trait rejects.
    let wrong_qualifier = r#"
trait Base { machine op() -> i32 reaches none crashes none; }
trait Left: Base {}
trait Right: Base {}
trait Diamond: Left + Right {}
BaseImpl satisfies Base { machine op() -> i32 reaches none crashes none { 41 } }
machine wrong() -> Diamond { Diamond { Left::op: BaseImpl::op } }
"#;
    let refusal = Program::try_of(&[("product/main.omg", wrong_qualifier)])
        .err()
        .expect("non-originating qualifier Left::op must reject");
    assert!(
        refusal.message.contains("has no inherited requirement"),
        "{refusal:?}"
    );
}

#[test]
fn distinct_inherited_origins_with_same_short_name_require_qualification() {
    let positive = r#"
trait Left { machine op() -> i32 reaches none crashes none; }
trait Right { machine op() -> i32 reaches none crashes none; }
trait Both: Left + Right {}
LeftImpl satisfies Left { machine op() -> i32 reaches none crashes none { 10 } }
RightImpl satisfies Right { machine op() -> i32 reaches none crashes none { 20 } }
machine built() -> Both { Both { Left::op: LeftImpl::op, Right::op: RightImpl::op } }
machine call_left(ops: @Both) -> i32 { ops.Left::op() }
machine call_right(ops: @Both) -> i32 { ops.Right::op() }
"#;
    let program = Program::of(positive);
    program.judged(|_| {}).accepted();
    let module = &program.elaboration().module;
    let left_row = module
        .execution
        .callables
        .machine_envelope(program.machine("call_left").id)
        .unwrap();
    let right_row = module
        .execution
        .callables
        .machine_envelope(program.machine("call_right").id)
        .unwrap();
    assert_ne!(left_row.invocations, right_row.invocations);

    // Negative twin 1: unqualified short label in struct literal is ambiguous.
    let ambiguous_literal = r#"
trait Left { machine op() -> i32 reaches none crashes none; }
trait Right { machine op() -> i32 reaches none crashes none; }
trait Both: Left + Right {}
LeftImpl satisfies Left { machine op() -> i32 reaches none crashes none { 10 } }
RightImpl satisfies Right { machine op() -> i32 reaches none crashes none { 20 } }
machine bad() -> Both { Both { op: LeftImpl::op, Right::op: RightImpl::op } }
"#;
    let refusal = Program::try_of(&[("product/main.omg", ambiguous_literal)])
        .err()
        .expect("ambiguous short label in Both literal must reject");
    assert!(refusal.message.contains("ambiguous"), "{refusal:?}");

    // Negative twin 2: unqualified projection on @Both is ambiguous.
    let ambiguous_projection = r#"
trait Left { machine op() -> i32 reaches none crashes none; }
trait Right { machine op() -> i32 reaches none crashes none; }
trait Both: Left + Right {}
machine bad(ops: @Both) -> i32 { ops.op() }
"#;
    assert!(
        Program::try_of(&[("product/main.omg", ambiguous_projection)]).is_err(),
        "ambiguous short projection ops.op() must reject"
    );

    // Negative twin 3: supplying Right::op's selection to Left::op rejects.
    let wrong_route = r#"
trait Left { machine op() -> i32 reaches none crashes none; }
trait Right { machine op() -> i32 reaches none crashes none; }
trait Both: Left + Right {}
RightImpl satisfies Right { machine op() -> i32 reaches none crashes none { 20 } }
machine bad() -> Both { Both { Left::op: RightImpl::op, Right::op: RightImpl::op } }
"#;
    let refusal = Program::try_of(&[("product/main.omg", wrong_route)])
        .err()
        .expect("RightImpl::op cannot satisfy Left::op");
    assert!(
        refusal.message.contains("bound to that exact requirement"),
        "{refusal:?}"
    );
}

#[test]
fn a_named_requirement_parameter_keeps_its_route_when_called() {
    let program = Program::of(
        "trait First { machine read() -> i32 reaches none crashes none; } \
         trait Second { machine read() -> i32 reaches none crashes none; } \
         Admitted satisfies First { machine read() -> i32 reaches none crashes none { 23 } } \
         machine selected() -> i32 { let read: First::read = Admitted::read; read() } \
         machine first(read: First::read) -> i32 { read() } \
         machine second(read: Second::read) -> i32 { read() }",
    );
    program.judged(|_| {}).accepted();
    let call_contract = |name: &str| {
        let call = the_operation(program.machine(name), |kind| {
            matches!(kind, OperationKind::CallMachine { .. })
        });
        let OperationKind::CallMachine { contract, .. } = call.kind else {
            unreachable!()
        };
        contract
    };
    assert_ne!(call_contract("first"), call_contract("second"));
    use source_compiler::test_support::checking::{RouteVerdict, judge};
    let RouteVerdict::Accepted(accepted) = judge(Ok(program.elaboration().clone())).unwrap() else {
        panic!("the named callable must publish");
    };
    let published = accepted.prepare_publication().unwrap();
    let module = published.module();
    let catalog = &module.execution.callables;
    let first = catalog
        .contract(call_contract("first"))
        .unwrap()
        .requirement
        .unwrap();
    let second = catalog
        .contract(call_contract("second"))
        .unwrap()
        .requirement
        .unwrap();
    assert_ne!(first, second);
    let descriptor = catalog
        .descriptors
        .iter()
        .find(|row| row.origin.requirement == Some(first))
        .expect("the selected callable is bound to First::read");
    let bytes = terminal_codec::encode_module(module).unwrap();
    let mut reopened = terminal_codec::decode_module(&bytes).unwrap();
    assert_eq!(reopened.execution.callables.contracts, catalog.contracts);
    let changed = reopened
        .execution
        .callables
        .descriptors
        .iter_mut()
        .find(|row| row.id == descriptor.id)
        .unwrap();
    changed.origin.requirement = Some(second);
    assert!(
        terminal_codec::encode_module(&reopened)
            .and_then(|bytes| terminal_codec::decode_module(&bytes))
            .unwrap_err()
            .to_string()
            .contains("not bound to the named callable requirement")
    );
    let rejected = Program::try_of(&[(
        "product/main.omg",
        "trait First { machine read() -> i32 reaches none crashes none; } \
         machine plain() -> i32 reaches none crashes none { 4 } \
         machine forged() -> i32 { let read: First::read = plain; read() }",
    )])
    .err()
    .expect("a matching signature is not a requirement binding");
    assert!(
        rejected.message.contains("bound to that exact requirement"),
        "{rejected:?}"
    );
}

fn choose(clauses: &str, arms: &str) -> Program {
    Program::of(&format!(
        "{TYPES} machine choose(flag: bool, left: Left, right: Right, n: u8) -> u8 {clauses} \
         {{ let chosen: Chosen = match flag {{ {arms} }}; chosen(n) }}"
    ))
}

/// The invocation row stage 05 published for `choose`.
fn invokes(program: &Program) -> Vec<TerminalCallableInvocation> {
    let id = program.machine("choose").id;
    program
        .elaboration()
        .module
        .execution
        .callables
        .machine_envelope(id)
        .expect("choose has a published envelope")
        .invocations
        .clone()
}

/// `chosen(n)` calls whichever of `left` and `right` the `match` chose, so
/// `choose` invokes both formals, and stage 05 publishes both for a body
/// that writes no `invokes` clause. The call takes its callee from the
/// join, and the two arms hand the join exactly the two formals. Dropping
/// `right` from the published row, as stage 05 did when it followed only
/// a value bound straight from one formal, leaves the call outside the row,
/// and the checker says which formal is missing.
#[test]
fn a_call_through_a_joined_machine_value_invokes_each_formal_that_reaches_it() {
    let program = choose("", "false -> left, true -> right,");
    assert_eq!(
        invokes(&program),
        [
            TerminalCallableInvocation::Parameter(1),
            TerminalCallableInvocation::Parameter(2),
        ]
    );
    let machine = program.machine("choose");
    let call = the_operation(machine, |kind| {
        matches!(kind, OperationKind::CallMachine { .. })
    });
    let OperationKind::CallMachine { callee, .. } = call.kind else {
        unreachable!()
    };
    let join = machine
        .blocks
        .iter()
        .find(|block| block.parameters.iter().any(|value| value.id == callee))
        .expect("the callee is a parameter of the join");
    let mut arrivals: Vec<_> = machine
        .blocks
        .iter()
        .filter_map(|block| match &block.terminator {
            Terminator::Jump {
                target, arguments, ..
            } if *target == join.id => Some(arguments.clone()),
            _ => None,
        })
        .collect();
    arrivals.sort();
    let formal = |position: usize| machine.contract.parameters[position].id;
    assert_eq!(arrivals, [vec![formal(1)], vec![formal(2)]]);
    program.judged(|_| {}).accepted();

    let id = machine.id;
    let rejection = program
        .judged(|lowered| {
            let row = lowered
                .module
                .execution
                .callables
                .machine_envelopes
                .iter_mut()
                .flatten()
                .find(|row| row.machine == id)
                .unwrap();
            row.envelope
                .invocations
                .retain(|entry| *entry != TerminalCallableInvocation::Parameter(2));
        })
        .rejected();
    assert_eq!(
        rejection.exceeded,
        [
            "machine `choose` invokes `parameter 2` but its call of `evaluated callable \
             value 8` contributes `parameter 2 + parameter 3`, which adds `parameter 3`"
        ],
        "{rejection:?}"
    );

    // The source twin writes the same short row, and the checker refuses
    // it with the same statement.
    let written = choose("invokes left", "false -> left, true -> right,")
        .judged(|_| {})
        .rejected();
    assert_eq!(written.exceeded, rejection.exceeded, "{written:?}");
}

/// The forwarded record has two callbacks of the same type. Its caller may
/// enter only the one the helper calls, not any callback in the record.
#[test]
fn borrowing_and_forwarding_a_record_invokes_only_its_selected_field() {
    let program = Program::of(
        "data Read = machine() -> i32 reaches none crashes none; \
        data Preview { active: Read; idle: Read; } \
        machine display(operations: @Preview) -> i32 { operations.active() } \
        machine display_idle(operations: @Preview) -> i32 { operations.idle() } \
        machine choose(operations: @Preview) -> i32 { display(operations) }",
    );
    let row = invokes(&program);
    let [TerminalCallableInvocation::ProjectedParameter { parameter: 0, path }] = &row[..] else {
        panic!("forwarding lost the active field: {row:?}");
    };
    let Some(semantic_vocabulary::InvocationPathSegment::Field(name)) = path.last() else {
        panic!("expected the selected field, got {path:?}");
    };
    assert!(name.ends_with("active"), "{name}");
    program.judged(|_| {}).accepted();
    let id = program.machine("choose").id;
    use source_compiler::test_support::checking::{RouteVerdict, judge};
    let RouteVerdict::Accepted(accepted) = judge(Ok(program.elaboration().clone())).unwrap() else {
        panic!("the checked forwarding body must publish");
    };
    let module = accepted.prepare_publication().unwrap();
    let bytes = terminal_codec::encode_module(module.module()).unwrap();
    let reopened = terminal_codec::decode_module(&bytes).unwrap();
    assert_eq!(
        reopened
            .execution
            .callables
            .machine_envelope(id)
            .unwrap()
            .invocations,
        row
    );
    let idle = program
        .elaboration()
        .module
        .execution
        .callables
        .machine_envelope(program.machine("display_idle").id)
        .expect("idle has its own inferred effects")
        .invocations
        .clone();
    assert_ne!(row, idle);
    let rejection = program
        .judged(|lowered| {
            let row = lowered
                .module
                .execution
                .callables
                .machine_envelopes
                .iter_mut()
                .flatten()
                .find(|row| row.machine == id)
                .unwrap();
            row.envelope.invocations = idle;
        })
        .rejected();
    assert!(
        rejection
            .exceeded
            .iter()
            .any(|error| error.contains("active")),
        "{rejection:?}"
    );
}

/// When one arm is the formal `left` and the other selects the machine
/// `named` in place, the call may enter only `left` among the formals:
/// stage 05 publishes that one, and the checker accepts it.
#[test]
fn a_joined_named_machine_adds_no_formal_to_the_invocation_row() {
    let program = choose("", "false -> left, true -> named,");
    assert_eq!(
        invokes(&program),
        [TerminalCallableInvocation::Parameter(1)]
    );
    program.judged(|_| {}).accepted();
}

fn measure(requires: &str) -> Program {
    Program::of(&format!(
        "data Measure = machine(n: u64) -> u8 requires n < 1000 ensures result < 200 \
         reaches none crashes none; \
         machine pick<'a>(flag: bool, left: @'a [u32], right: @'a [u32], f: Measure, \
         g: Measure) -> u8 requires left.length < 1000 {requires} {{ \
         let chosen: @'a [u32] = match flag {{ true -> left, false -> right, }}; \
         let m: Measure = match flag {{ true -> f, false -> g, }}; \
         m(chosen.length) }}"
    ))
}

/// A view chosen by one `match` and a machine value chosen by another meet
/// at one call. The call owes `Measure`'s `requires n < 1000` on the length
/// of whichever view arrived, and invokes whichever of `f` and `g` arrived,
/// so `pick` must bound both views' lengths and invokes both formals.
/// Without the bound on `right`, the call's requirement is unproved.
#[test]
fn a_joined_view_and_a_joined_machine_value_meet_at_one_call() {
    let program = measure("requires right.length < 1000");
    let id = program.machine("pick").id;
    assert_eq!(
        program
            .elaboration()
            .module
            .execution
            .callables
            .machine_envelope(id)
            .unwrap()
            .invocations,
        [
            TerminalCallableInvocation::Parameter(3),
            TerminalCallableInvocation::Parameter(4),
        ]
    );
    program.judged(|_| {}).accepted();

    let unbounded = measure("").judged(|_| {}).rejected();
    assert_eq!(
        unbounded.unproved,
        ["CallRequirement { invocation: InvocationId(1), clause: 0 }"],
        "{unbounded:?}"
    );
}
