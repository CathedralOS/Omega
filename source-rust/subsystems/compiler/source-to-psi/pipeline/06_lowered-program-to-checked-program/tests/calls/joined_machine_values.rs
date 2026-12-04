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

#[path = "../support/source_handoff.rs"]
mod program;

use program::{Program, the_operation};
use terminal_psi::{OperationKind, TerminalCallableInvocation, Terminator};

const TYPES: &str = "data Left = machine(x: u8) -> u8 reaches none; \
    data Right = machine(x: u8) -> u8 reaches none; \
    data Chosen = machine(x: u8) -> u8 reaches none; \
    machine named(x: u8) -> u8 reaches none { x }";

#[test]
fn a_trait_record_projects_the_exact_callable_named_by_its_field() {
    let program = Program::of(
        "trait Preview { machine read() -> i32 reaches none; } \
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
            "trait First {{ machine read() -> i32 reaches none; }} \
             trait Second {{ machine read() -> i32 reaches none; }} \
             Version satisfies {owner} {{ machine read() -> i32 reaches none {{ 29 }} }} \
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
trait Base { machine op() -> i32 reaches none; }
trait Left: Base {}
trait Right: Base {}
trait Diamond: Left + Right {}
BaseImpl satisfies Base { machine op() -> i32 reaches none { 41 } }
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
trait Base { machine op() -> i32 reaches none; }
trait Left: Base {}
trait Right: Base {}
trait Diamond: Left + Right {}
BaseImpl satisfies Base { machine op() -> i32 reaches none { 41 } }
machine dup() -> Diamond { Diamond { Base::op: BaseImpl::op, op: BaseImpl::op } }
"#;
    assert!(
        Program::try_of(&[("product/main.omg", duplicate)]).is_err(),
        "diamond field initialized twice must reject"
    );

    // Negative twin 2: qualifying by an intermediate inheriting trait rather than
    // the originating declaring trait rejects.
    let wrong_qualifier = r#"
trait Base { machine op() -> i32 reaches none; }
trait Left: Base {}
trait Right: Base {}
trait Diamond: Left + Right {}
BaseImpl satisfies Base { machine op() -> i32 reaches none { 41 } }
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
trait Left { machine op() -> i32 reaches none; }
trait Right { machine op() -> i32 reaches none; }
trait Both: Left + Right {}
LeftImpl satisfies Left { machine op() -> i32 reaches none { 10 } }
RightImpl satisfies Right { machine op() -> i32 reaches none { 20 } }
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
trait Left { machine op() -> i32 reaches none; }
trait Right { machine op() -> i32 reaches none; }
trait Both: Left + Right {}
LeftImpl satisfies Left { machine op() -> i32 reaches none { 10 } }
RightImpl satisfies Right { machine op() -> i32 reaches none { 20 } }
machine bad() -> Both { Both { op: LeftImpl::op, Right::op: RightImpl::op } }
"#;
    let refusal = Program::try_of(&[("product/main.omg", ambiguous_literal)])
        .err()
        .expect("ambiguous short label in Both literal must reject");
    assert!(refusal.message.contains("ambiguous"), "{refusal:?}");

    // Negative twin 2: unqualified projection on @Both is ambiguous.
    let ambiguous_projection = r#"
trait Left { machine op() -> i32 reaches none; }
trait Right { machine op() -> i32 reaches none; }
trait Both: Left + Right {}
machine bad(ops: @Both) -> i32 { ops.op() }
"#;
    assert!(
        Program::try_of(&[("product/main.omg", ambiguous_projection)]).is_err(),
        "ambiguous short projection ops.op() must reject"
    );

    // Negative twin 3: supplying Right::op's selection to Left::op rejects.
    let wrong_route = r#"
trait Left { machine op() -> i32 reaches none; }
trait Right { machine op() -> i32 reaches none; }
trait Both: Left + Right {}
RightImpl satisfies Right { machine op() -> i32 reaches none { 20 } }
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
        "trait First { machine read() -> i32 reaches none; } \
         trait Second { machine read() -> i32 reaches none; } \
         Admitted satisfies First { machine read() -> i32 reaches none { 23 } } \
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
        "trait First { machine read() -> i32 reaches none; } \
         machine plain() -> i32 reaches none { 4 } \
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
    // The callee's value number is the lowering's own and is not pinned.
    assert!(
        matches!(rejection.exceeded.as_slice(), [only]
            if only.starts_with(
                "machine `choose` invokes `parameter 2` but its call of `evaluated callable value "
            ) && only.ends_with(
                "` contributes `parameter 2 + parameter 3`, which adds `parameter 3`"
            )),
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
        "data Read = machine() -> i32 reaches none; \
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
         reaches none; \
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

#[test]
fn owned_provider_get_retains_owner_loan_across_projected_callables_and_helpers() {
    let try_with_provider = |main: &str| {
        Program::try_of(&[
            (
                "core/provider.omg",
                include_str!("../../../../../../../../source/library/core/provider.omg"),
            ),
            ("product/main.omg", main),
        ])
    };
    let with_provider =
        |main: &str| try_with_provider(main).unwrap_or_else(|refusal| panic!("{refusal:?}"));

    let header = r#"
use {omega}/language/core/provider.omg as provider;

trait Preview {
    machine read() -> i32 reaches none;
}

machine call_reader(read: Preview::read) -> i32 {
    read()
}

machine forward_reader(read: Preview::read) -> Preview::read {
    read
}

machine extract_reader<'owner>(p: @'owner |provider|::Provider<Preview>) -> Preview::read {
    let ops: @'owner Preview = |provider|::get(p);
    ops.read
}

machine consume_provider(p: |provider|::Provider<Preview>) {}
"#;

    // Positive twin: use projected callable directly, through a helper, and
    // extracted via a helper, then replace the provider only after the last use.
    let positive = format!(
        r#"{header}
machine replace_after_use(v1_img: @[u8], v1_desc: @[u8], v2_img: @[u8], v2_desc: @[u8]) -> i32
crashes? Trap {{
    let mutable preview: |provider|::Provider<Preview> = |provider|::ProviderLoader::<Preview>::load_provider(v1_img, v1_desc);
    let next: |provider|::Provider<Preview> = |provider|::ProviderLoader::<Preview>::load_provider(v2_img, v2_desc);
    let ops: @Preview = |provider|::get(@preview);
    let read: Preview::read = ops.read;
    let first: i32 = read();
    let via_helper: i32 = call_reader(read);
    let extracted: Preview::read = extract_reader(@preview);
    let second: i32 = extracted();
    preview = next;
    let after: @Preview = |provider|::get(@preview);
    let third: i32 = after.read();
    third
}}
"#
    );
    with_provider(&positive).judged(|_| {}).accepted();

    // Negative twin 1: direct use of projected callable after replacement rejects.
    let direct_after_replace = format!(
        r#"{header}
machine bad_replace(v1_img: @[u8], v1_desc: @[u8], v2_img: @[u8], v2_desc: @[u8]) -> i32
crashes? Trap {{
    let mutable preview: |provider|::Provider<Preview> = |provider|::ProviderLoader::<Preview>::load_provider(v1_img, v1_desc);
    let next: |provider|::Provider<Preview> = |provider|::ProviderLoader::<Preview>::load_provider(v2_img, v2_desc);
    let ops: @Preview = |provider|::get(@preview);
    let read: Preview::read = ops.read;
    preview = next;
    read()
}}
"#
    );
    let rejected = with_provider(&direct_after_replace)
        .judged(|_| {})
        .rejected();
    assert!(
        !rejected.conflicts.is_empty(),
        "direct use after replacement must reject: {rejected:?}"
    );

    // Negative twin 2: use of projected callable after releasing/moving the provider rejects.
    let after_release = format!(
        r#"{header}
machine bad_release(v1_img: @[u8], v1_desc: @[u8]) -> i32
crashes? Trap {{
    let preview: |provider|::Provider<Preview> = |provider|::ProviderLoader::<Preview>::load_provider(v1_img, v1_desc);
    let ops: @Preview = |provider|::get(@preview);
    let read: Preview::read = ops.read;
    consume_provider(preview);
    read()
}}
"#
    );
    let rejected = with_provider(&after_release).judged(|_| {}).rejected();
    assert!(
        !rejected.conflicts.is_empty(),
        "use after release must reject: {rejected:?}"
    );

    // Negative twin 3: passing projected callable to a helper after replacement rejects.
    let helper_call_after_replace = format!(
        r#"{header}
machine bad_helper_call(v1_img: @[u8], v1_desc: @[u8], v2_img: @[u8], v2_desc: @[u8]) -> i32
crashes? Trap {{
    let mutable preview: |provider|::Provider<Preview> = |provider|::ProviderLoader::<Preview>::load_provider(v1_img, v1_desc);
    let next: |provider|::Provider<Preview> = |provider|::ProviderLoader::<Preview>::load_provider(v2_img, v2_desc);
    let ops: @Preview = |provider|::get(@preview);
    let read: Preview::read = ops.read;
    preview = next;
    call_reader(read)
}}
"#
    );
    let rejected = with_provider(&helper_call_after_replace)
        .judged(|_| {})
        .rejected();
    assert!(
        !rejected.conflicts.is_empty(),
        "helper call after replacement must reject: {rejected:?}"
    );

    // Negative twin 4: callable extracted through a helper and used after replacement rejects.
    let extracted_after_replace = format!(
        r#"{header}
machine bad_extract(v1_img: @[u8], v1_desc: @[u8], v2_img: @[u8], v2_desc: @[u8]) -> i32
crashes? Trap {{
    let mutable preview: |provider|::Provider<Preview> = |provider|::ProviderLoader::<Preview>::load_provider(v1_img, v1_desc);
    let next: |provider|::Provider<Preview> = |provider|::ProviderLoader::<Preview>::load_provider(v2_img, v2_desc);
    let read: Preview::read = extract_reader(@preview);
    preview = next;
    read()
}}
"#
    );
    let rejected = with_provider(&extracted_after_replace)
        .judged(|_| {})
        .rejected();
    assert!(
        !rejected.conflicts.is_empty(),
        "helper-extracted callable after replacement must reject: {rejected:?}"
    );

    // Negative twin 5: callable forwarded through a helper and used after replacement rejects.
    let forwarded_after_replace = format!(
        r#"{header}
machine bad_forward(v1_img: @[u8], v1_desc: @[u8], v2_img: @[u8], v2_desc: @[u8]) -> i32
crashes? Trap {{
    let mutable preview: |provider|::Provider<Preview> = |provider|::ProviderLoader::<Preview>::load_provider(v1_img, v1_desc);
    let next: |provider|::Provider<Preview> = |provider|::ProviderLoader::<Preview>::load_provider(v2_img, v2_desc);
    let ops: @Preview = |provider|::get(@preview);
    let read: Preview::read = forward_reader(ops.read);
    preview = next;
    read()
}}
"#
    );
    let rejected = with_provider(&forwarded_after_replace)
        .judged(|_| {})
        .rejected();
    assert!(
        !rejected.conflicts.is_empty(),
        "helper-forwarded callable after replacement must reject: {rejected:?}"
    );

    // Negative twin 6: returning a projected callable borrowing a local owned provider rejects.
    let escape_local = format!(
        r#"{header}
machine bad_escape(v1_img: @[u8], v1_desc: @[u8]) -> Preview::read
crashes? Trap {{
    let preview: |provider|::Provider<Preview> = |provider|::ProviderLoader::<Preview>::load_provider(v1_img, v1_desc);
    let ops: @Preview = |provider|::get(@preview);
    ops.read
}}
"#
    );
    let rejected = with_provider(&escape_local).judged(|_| {}).rejected();
    assert!(
        !rejected.conflicts.is_empty(),
        "returning callable borrowing local provider must reject: {rejected:?}"
    );

    // Negative twin 7: Provider<R> rejects non-trait and non-materializable arguments.
    let non_trait = r#"
use {omega}/language/core/provider.omg as provider;
machine bad_scalar(p: @|provider|::Provider<u32>) {}
"#;
    let refusal = try_with_provider(non_trait)
        .err()
        .expect("Provider<u32> must reject");
    assert!(
        refusal.message.contains("runtime-materializable"),
        "{refusal:?}"
    );

    let open_generic_trait = r#"
use {omega}/language/core/provider.omg as provider;
trait OpenGeneric<T> { machine id(x: T) -> T reaches none; }
machine bad_open(p: @|provider|::Provider<OpenGeneric>) {}
"#;
    let refusal = try_with_provider(open_generic_trait)
        .err()
        .expect("Provider<OpenGeneric> must reject");
    assert!(
        refusal.message.contains("runtime-materializable")
            || refusal.message.contains("type argument")
            || refusal.message.contains("generic"),
        "{refusal:?}"
    );
}
