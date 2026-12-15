use super::storage_stability::coverage_bindings;
use super::*;
use crate::lowerer::TypingCohort;
use arena::HandleSpan;
use resolved::expression::{BinaryOperator, ExpressionNode, TableBinaryExpression, TableNamePath};
use resolved::name::DiagnosticName;
use resolved::statement::{TableTransition, TransitionGuardNode, TransitionTargetNode};

fn resolve(text: &str) -> SymbolResolvedTrees {
    let mut sources = crate::source_inputs::SourceMap::default();
    let source = sources
        .add("coverage/main.omg".into(), text.to_owned())
        .source_id;
    let tokens = crate::frontend_fixture::Lexer::new(text)
        .tokenize()
        .unwrap();
    let syntax = crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens).unwrap();
    let mut request = crate::resolution::ResolutionRequest::new(syntax);
    request.sources = Some(std::sync::Arc::new(sources));
    crate::resolution::test_support::resolve_complete(request).unwrap()
}

#[test]
fn separately_evaluated_calls_do_not_prove_dispatch_coverage() {
    for text in [
        "machine flag<const B: bool>() -> bool { B } machine uncovered() { transition { flag::<false>() == true -> {}, flag::<true>() == false -> {} } }",
        "machine flag() -> bool { false } machine uncovered() { transition { flag() == true -> {}, flag() == false -> {} } }",
        "machine number() -> u32 { 0u32 } machine uncovered() { transition { number() == 0u32 -> {}, number() != 0u32 -> {} } }",
    ] {
        let program = resolve(text);
        let error = validate_case_dispatch_exhaustiveness_in(&program, &TypingCohort::default())
            .expect_err("separate invocations do not name one unchanged subject");
        assert_eq!(
            error.refusal_kind,
            Some(diagnostics::RefusalKind::Typing(
                TypingRefusalKind::DispatchUncoveredSubject
            )),
            "{error:?}"
        );
    }
}

#[test]
fn a_case_its_default_domain_refutes_at_the_subject_type_needs_no_arm() {
    // data_and_literals.md, "Case constraints": on `Value<bool>` the type
    // equation leaves `Integer` impossible, so the dispatch is exhaustive.
    let value = "data Value<T> requires ((self in Value::Integer) && T == i32) || ((self in Value::Boolean) && T == bool) { case Integer(value: T); case Boolean(value: T); }";
    let program = resolve(&format!(
        "{value} machine covered() {{ let v: Value<bool> = Value::Boolean {{ value: true }}; transition v {{ Value::Boolean {{ value }} -> {{}} }} }}"
    ));
    validate_case_dispatch_exhaustiveness_in(&program, &TypingCohort::default())
        .expect("the refuted case owes no arm");
    // The other instance keeps `Boolean` impossible but owes `Integer`.
    let program = resolve(&format!(
        "{value} machine uncovered() {{ let v: Value<i32> = Value::Integer {{ value: 1 }}; transition v {{ Value::Boolean {{ value }} -> {{}} }} }}"
    ));
    let error = validate_case_dispatch_exhaustiveness_in(&program, &TypingCohort::default())
        .expect_err("the instance's own case still needs an arm");
    assert!(error.message.contains("Value::Integer"), "{error:?}");
}

#[test]
fn capturing_a_call_result_or_adding_a_wildcard_closes_coverage() {
    for text in [
        "machine flag() -> bool { false } machine covered() { let value: bool = flag(); transition { value == true -> {}, value == false -> {} } }",
        "machine flag() -> bool { false } machine covered() { transition flag() { true -> {}, false -> {} } }",
        "data Predicate = machine(value: @u64) -> bool; machine covered<const P: Predicate>(value: u64) { transition P(@value) { true -> {}, false -> {} } }",
        "machine flag() -> bool { false } machine covered() { transition { flag() == true -> {}, _ -> {} } }",
        "machine covered(value: u32) { transition { value == 0u32 -> {}, value != 0u32 -> {} } }",
    ] {
        let program = resolve(text);
        crate::lower_symbol_resolved_trees(&program)
            .expect("one captured value or wildcard has exhaustive coverage");
    }
}

#[test]
fn coverage_distinguishes_conversion_targets_and_builtin_policies() {
    for text in [
        "machine uncovered(value: u16) { transition { 0 == (value as u8) -> {}, 0 != (value as u16) -> {} } }",
        "machine uncovered(value: u8) { transition { 255 == (value +% 1u8) -> {}, 255 != (value +| 1u8) -> {} } }",
    ] {
        let program = resolve(text);
        validate_case_dispatch_exhaustiveness_in(&program, &TypingCohort::default())
            .expect_err("different conversions or unselected computations need a capture");
    }
    for text in [
        "machine covered(value: u8) { transition { 0 == (value as u16) -> {}, 0 != (value as u16) -> {} } }",
        "machine covered(value: u8) { transition { 0 == (value +% 1u8) -> {}, 0 != (value +% 1u8) -> {} } }",
        "machine covered(value: u8) { transition { 0 == (value * 0u8) -> {}, 0 != (value * 0u8) -> {} } }",
    ] {
        let program = resolve(text);
        crate::lower_symbol_resolved_trees(&program)
            .expect("the same builtin computation covers its complement");
    }
}

#[test]
fn coverage_uses_copied_values_and_versions_memory_reads_across_calls() {
    let prefix = "machine flip(value: @mutable bool) -> bool { $value = false; false } ";
    let program = resolve(&format!(
        "{prefix} machine uncovered(value: @mutable bool) {{ transition {{ value == true -> {{}}, flip(value) == true -> {{}}, value == false -> {{}} }} }}"
    ));
    validate_case_dispatch_exhaustiveness_in(&program, &TypingCohort::default())
        .expect_err("the call can change the pointee between alternatives");
    for body in [
        "machine covered(value: @mutable bool, captured: bool) { transition { captured == true -> {}, flip(value) == true -> {}, captured == false -> {} } }",
        "machine covered(value: @mutable bool) { transition { $value == true -> {}, $value == false -> {}, flip(value) == true -> {} } }",
        "machine covered(value: @mutable bool) { transition { flip(value) == true -> {}, $value == true -> {}, $value == false -> {} } }",
    ] {
        let program = resolve(&format!("{prefix}{body}"));
        crate::lower_symbol_resolved_trees(&program)
            .expect("snapshots, complete prefixes and fresh complete suffixes cover arrivals");
    }
}

#[test]
fn dispatch_checks_both_values_of_a_dereferenced_boolean() {
    let complete =
        "machine encode(value: @bool) -> u64 { transition $value { true -> 1u64, false -> 0u64 } }";
    crate::lower_symbol_resolved_trees(&resolve(complete))
        .expect("a shared Boolean has two possible values");

    let missing = complete.replace(", false -> 0u64", "");
    let error = crate::lower_symbol_resolved_trees(&resolve(&missing))
        .expect_err("the false value still needs an arm");
    assert_eq!(
        error.refusal_kind,
        Some(diagnostics::RefusalKind::Typing(
            TypingRefusalKind::DispatchUncoveredSubject
        )),
        "{error:?}"
    );
}

#[test]
fn unchanged_fields_and_captured_fields_keep_boolean_coverage() {
    for body in [
        "machine covered(flags: @Flags) { transition { flags.flag == true -> {}, flags.flag == false -> {} } }",
        "machine covered(flags: @Flags) { transition flags.flag { true -> {}, false -> {} } }",
        "machine covered(flags: @Flags) { let captured: bool = flags.flag; transition { captured == true -> {}, captured == false -> {} } }",
    ] {
        let program = resolve(&format!("data Flags {{ flag: bool; }} {body}"));
        crate::lower_symbol_resolved_trees(&program)
            .unwrap_or_else(|error| panic!("{body}: {error:?}"));
    }
}

#[test]
fn shared_fields_remain_unchanged_across_an_unrelated_call() {
    for source in [
        "data Flags { flag: bool; } machine covered(flags: @Flags) { transition { flags.flag == true -> {}, noise() == true -> {}, flags.flag == false -> {} } }",
        "data Flags { flag: bool; } data Outer { inner: Flags; } machine covered(flags: @Outer) { transition { flags.inner.flag == true -> {}, noise() == true -> {}, flags.inner.flag == false -> {} } }",
        "data Flags { flag: bool; } data Outer { inner: @Flags; } machine covered(flags: @Outer) { transition { flags.inner.flag == true -> {}, noise() == true -> {}, flags.inner.flag == false -> {} } }",
        "data Flags { flag: bool; } data Outer { good: bool; other: @mutable Flags; } machine covered(flags: @Outer) { transition { flags.good == true -> {}, noise() == true -> {}, flags.good == false -> {} } }",
        "machine covered(flag: @bool) { transition { $flag == true -> {}, noise() == true -> {}, $flag == false -> {} } }",
        "machine covered(flags: @[bool; 2]) { transition { flags[0u64] == true -> {}, noise() == true -> {}, flags[0u64] == false -> {} } }",
        "machine covered(flags: @[bool]) requires 0u64 < flags.length { transition { flags[0u64] == true -> {}, noise() == true -> {}, flags[0u64] == false -> {} } }",
        "data Flags { flag: bool; } domain Flags::Seen; machine covered(flags: @Flags in Seen) { transition { flags.flag == true -> {}, noise() == true -> {}, flags.flag == false -> {} } }",
        "data Flags { flag: bool; } data Holder<T> { flag: bool; other: T; } machine covered(flags: @Holder<@mutable Flags>) { transition { flags.flag == true -> {}, noise() == true -> {}, flags.flag == false -> {} } }",
    ] {
        let program = resolve(&format!("machine noise() -> bool {{ false }} {source}"));
        crate::lower_symbol_resolved_trees(&program)
            .unwrap_or_else(|error| panic!("{source}: {error:?}"));
    }
}

#[test]
fn shared_outer_storage_does_not_freeze_an_exclusive_reference_path() {
    for source in [
        "data Flags { flag: bool; } machine flip(flags: @mutable Flags) -> bool { flags.flag = true; false } machine uncovered(flags: @mutable Flags) { transition { flags.flag == true -> {}, flip(flags) == true -> {}, flags.flag == false -> {} } }",
        "data Flags { flag: bool; } data Outer { inner: @mutable Flags; } machine flip(flags: @Outer) -> bool { flags.inner.flag = true; false } machine uncovered(flags: @Outer) { transition { flags.inner.flag == true -> {}, flip(flags) == true -> {}, flags.inner.flag == false -> {} } }",
        "data Flags { flag: bool; } data Outer { inner: @Flags; } machine replace(flags: @mutable Outer, other: @Flags) -> bool { flags.inner = other; false } machine uncovered(flags: @mutable Outer, other: @Flags) { transition { flags.inner.flag == true -> {}, replace(flags, other) == true -> {}, flags.inner.flag == false -> {} } }",
        "machine change(index: @mutable u64) -> bool { $index = 1u64; false } machine uncovered(flags: @[bool; 2]) { mutable index: u64 = 0u64; transition { flags[index] == true -> {}, change(@mutable index) == true -> {}, flags[index] == false -> {} } }",
        "data Flags { flag: bool; } data Holder<T> { inner: T; } machine noise() -> bool { false } machine uncovered(flags: @Holder<@mutable Flags>) { transition { flags.inner.flag == true -> {}, noise() == true -> {}, flags.inner.flag == false -> {} } }",
    ] {
        let program = resolve(source);
        let error = validate_case_dispatch_exhaustiveness_in(&program, &TypingCohort::default())
            .expect_err("mutable storage, reference carriers and selectors retain their versions");
        assert_eq!(
            error.refusal_kind,
            Some(diagnostics::RefusalKind::Typing(
                TypingRefusalKind::DispatchUncoveredSubject
            )),
            "{source}: {error:?}"
        );
    }
}

#[test]
fn opaque_and_atomic_carriers_do_not_gain_shared_stability() {
    let program = resolve(
        "boundary data External; machine inspect(external: @External, atomic: @AtomicBool) {}",
    );
    let machine = &program.machines[0];
    let state = program.machine_state(program.machine_state_handles(machine.states)[0]);
    let generic_instances = std::cell::OnceCell::new();
    let scope = DispatchScope {
        program: &program,
        machine,
        state,
        bindings: Vec::new(),
        generic_instances: &generic_instances,
    };
    let bindings = coverage_bindings(&scope);
    assert_eq!(bindings.len(), 2);
    assert!(
        bindings
            .iter()
            .all(|binding| !binding.shared && !binding.snapshot)
    );
}

#[test]
fn borrowed_case_captures_keep_their_storage_version() {
    let mut program = resolve(
        "data Mode { case First; case Second; } machine change(value: @mutable Mode) -> bool { $value = Mode::First; false } machine uncovered(value: @mutable Mode) { transition { value in Mode::First -> {}, change(value) == true -> {}, value in Mode::Second -> {} } }",
    );
    validate_case_dispatch_exhaustiveness_in(&program, &TypingCohort::default())
        .expect_err("the call changes the case between borrowed reads");

    // A saved structural subject retains the borrowed place; its capture
    // identity does not snapshot the referent's case. Use the ordinary
    // capture producer with the same resolved borrowed subject.
    let expressions = &mut program.tables.bodies.expressions;
    let memberships = expressions
        .iter_expressions()
        .filter_map(|(handle, node)| match node {
            ExpressionNode::Membership(membership) => Some((handle, membership.value)),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(memberships.len(), 2);
    let capture = expressions.insert_match_subject(memberships[0].1);
    for (membership, _) in memberships {
        let saved = expressions.insert(ExpressionNode::SavedSubject(
            resolved::expression::TableSavedSubject {
                capture,
                ..Default::default()
            },
        ));
        let ExpressionNode::Membership(membership) = expressions.expression_mut(membership) else {
            unreachable!();
        };
        membership.value = saved;
    }
    validate_case_dispatch_exhaustiveness_in(&program, &TypingCohort::default())
        .expect_err("a borrowed capture cannot freeze the referent's case");
}

#[test]
fn constants_boolean_captures_and_builtin_indices_keep_coverage() {
    for text in [
        "const YES: bool = true; const NO: bool = false; machine covered(a: bool, b: bool) { transition { a == YES && b == YES -> {}, a == YES && b == NO -> {}, a == NO -> {} } }",
        "const ENABLED: bool = true; machine covered() { transition { ENABLED == true -> {} } }",
        "const COUNT: u32 = 1u32; machine covered() { transition { COUNT == 0u32 -> {}, COUNT != 0u32 -> {} } }",
        "machine covered<const COUNT: u32>() { transition { COUNT == 0u32 -> {}, COUNT != 0u32 -> {} } }",
        "machine covered() { transition true { true -> {}, false -> {} } }",
        "machine covered(left: u32, right: u32) { transition (left == right) { true -> {}, false -> {} } }",
        "machine covered(items: @[bool; 2]) { transition { items[0u64] == true -> {}, items[0u64] == false -> {} } }",
        "machine covered(items: @[bool; 2]) { transition items[0u64] { true -> {}, false -> {} } }",
    ] {
        let program = resolve(text);
        crate::lower_symbol_resolved_trees(&program)
            .unwrap_or_else(|error| panic!("{text}: {error:?}"));
    }
}

#[test]
fn a_boolean_element_at_a_parameter_index_has_two_values() {
    for text in [
        "machine covered(items: @[bool; 2], index: u64) requires index < 2 { transition items[index] { true -> {}, false -> {} } }",
        "data Flags { used: [bool; 8]; } machine covered(flags: @Flags, index: u64) requires index < 8 { transition flags.used[index] { true -> {}, false -> {} } }",
        "data Flags { used: [bool; 8]; } machine covered(flags: @mutable Flags, index: u64) requires index < 8 { transition flags.used[index] { true -> {}, false -> {} } }",
        "machine covered(items: @[bool; 2]) { let index: u64 = 1u64; transition items[index] { true -> {}, false -> {} } }",
    ] {
        let program = resolve(text);
        crate::lower_symbol_resolved_trees(&program)
            .unwrap_or_else(|error| panic!("{text}: {error:?}"));
    }
    let missing = "machine uncovered(items: @[bool; 2], index: u64) requires index < 2 { transition items[index] { true -> {} } }";
    let error = crate::lower_symbol_resolved_trees(&resolve(missing))
        .expect_err("the false element still needs an arm");
    assert_eq!(
        error.refusal_kind,
        Some(diagnostics::RefusalKind::Typing(
            TypingRefusalKind::DispatchUncoveredSubject
        )),
        "{error:?}"
    );
}

#[test]
fn coverage_follows_a_field_through_a_builtin_index() {
    for text in [
        "data Row { flag: bool; } data Table { rows: [Row; 8]; } machine covered(table: @Table, index: u64) requires index < 8 { transition table.rows[index].flag { true -> {}, false -> {} } }",
        "data Row { flag: bool; } machine covered(items: @[Row], index: u64) requires index < items.length { transition items[index].flag { true -> {}, false -> {} } }",
        "data Row { flag: bool; } machine covered(items: @[Row; 2], index: u64) requires index < 2 { transition { items[index].flag == true -> {}, items[index].flag == false -> {} } }",
    ] {
        crate::lower_symbol_resolved_trees(&resolve(text))
            .unwrap_or_else(|error| panic!("{text}: {error:?}"));
    }
    for text in [
        "data Row { flag: bool; } machine uncovered(items: @[Row; 2], index: u64) requires index < 2 { transition items[index].flag { true -> {} } }",
        "data Row { flag: bool; } machine uncovered(items: @[Row; 2]) { transition { items[0u64].flag == true -> {}, items[1u64].flag == false -> {} } }",
        "data Row { flag: bool; } machine flip(items: @mutable [Row; 2]) -> bool { items[0u64].flag = true; false } machine uncovered(items: @mutable [Row; 2]) { transition { items[0u64].flag == true -> {}, flip(items) == true -> {}, items[0u64].flag == false -> {} } }",
    ] {
        let error = crate::lower_symbol_resolved_trees(&resolve(text))
            .expect_err("only stable reads of the same field can cover both outcomes");
        assert_eq!(
            error.refusal_kind,
            Some(diagnostics::RefusalKind::Typing(
                TypingRefusalKind::DispatchUncoveredSubject
            )),
            "{text}: {error:?}"
        );
    }
}

#[test]
fn an_authored_indexer_is_an_effectful_guard_evaluation() {
    let program = resolve(
        "data Buffer { flag: bool; } machine [] select(buffer: @mutable Buffer, index: u64) -> bool { buffer.flag = true; false } machine uncovered(buffer: @mutable Buffer) { transition { buffer.flag == true -> {}, buffer[0u64] -> {}, buffer.flag == false -> {} } }",
    );
    validate_case_dispatch_exhaustiveness_in(&program, &TypingCohort::default())
        .expect_err("index syntax can invoke the authored machine and change the field");
}

#[test]
fn a_complete_prefix_does_not_enumerate_later_storage_versions() {
    let suffix = "flip(value) == true -> {}, value == true -> {}, ".repeat(20);
    let program = resolve(&format!(
        "machine flip(value: @mutable bool) -> bool {{ $value = false; false }} machine covered(value: @mutable bool) {{ transition {{ value == true -> {{}}, value == false -> {{}}, {suffix} }} }}"
    ));
    validate_case_dispatch_exhaustiveness_in(&program, &TypingCohort::default())
        .expect("the first pair covers every arrival before the later guards");
}

#[test]
fn partial_matrix_search_retains_exact_witnesses_and_bounds_work() {
    let mut program = resolve("machine matrix(left: bool, right: bool) {}");
    let machine = &program.machines[0];
    let state_handle = program.machine_state_handles(machine.states)[0];
    let parameters = program.state_parameters(program.machine_state(state_handle).parameters);
    let symbols = [parameters[0].symbol, parameters[1].symbol];
    let subjects = symbols.map(|symbol| {
        program
            .tables
            .bodies
            .expressions
            .insert(ExpressionNode::Name(TableNamePath {
                symbol,
                head_symbol: symbol,
                ..Default::default()
            }))
    });
    let generic_instances = std::cell::OnceCell::new();
    let mut scope = DispatchScope {
        program: &program,
        machine: &program.machines[0],
        state: program.machine_state(state_handle),
        bindings: Vec::new(),
        generic_instances: &generic_instances,
    };
    scope.bindings = coverage_bindings(&scope);
    let boolean = |position: usize, value| FiniteConstraint::Bool {
        subject: subjects[position],
        epoch: 0,
        value,
    };
    let mut arms = vec![
        vec![boolean(0, false)],
        vec![boolean(0, true), boolean(1, false)],
    ];
    let axes = finite_axes(&scope, &arms, &[]);
    assert!(
        matches!(first_uncovered_assignment(&scope, &axes, &arms), MatrixCoverage::Uncovered(values) if values == [1, 1])
    );
    arms.push(vec![boolean(0, true), boolean(1, true)]);
    assert!(matches!(
        first_uncovered_assignment(&scope, &axes, &arms),
        MatrixCoverage::Complete
    ));
    let expensive = vec![(0..65_537).map(|_| boolean(0, true)).collect()];
    assert!(matches!(
        first_uncovered_assignment(&scope, &axes, &expensive),
        MatrixCoverage::TooLarge
    ));
}

fn dispatches(groups: &[&[Option<bool>]], retained_continuation: bool) -> SymbolResolvedTrees {
    let mut program = resolve("machine dispatch_test(selected: bool) {}");
    let machine = &program.machines[0];
    let state_handle = program.machine_state_handles(machine.states)[0];
    let state = program.machine_state(state_handle);
    let subject_symbol = program.state_parameters(state.parameters)[0].symbol;
    let expressions = &mut program.tables.bodies.expressions;
    let mut members = HandleSpan::empty();
    expressions.push_name_path_member(&mut members, DiagnosticName::generated("selected"));
    let subject = expressions.insert(ExpressionNode::Name(TableNamePath {
        members,
        symbol: subject_symbol,
        head_symbol: subject_symbol,
        ..Default::default()
    }));
    let terminal = program
        .tables
        .bodies
        .statements
        .insert_transition_target(TransitionTargetNode::Terminal);
    let mut statement_nodes = HandleSpan::empty();
    for group in groups {
        for (arm_position, value) in group.iter().enumerate() {
            let guard = match value {
                None => TransitionGuardNode::Always,
                Some(value) => {
                    let expressions = &mut program.tables.bodies.expressions;
                    let expected = expressions.insert(ExpressionNode::Boolean(*value));
                    TransitionGuardNode::When(expressions.insert(ExpressionNode::Binary(
                        TableBinaryExpression {
                            left: subject,
                            operator: BinaryOperator::Equal,
                            right: expected,
                            policy: numerics::arithmetic::ArithmeticDomain::Exact,
                            negation: false,
                        },
                    )))
                }
            };
            let statement = program
                .tables
                .bodies
                .statements
                .insert(StatementNode::Transition(TableTransition {
                    guard,
                    target: terminal,
                    continuation: if retained_continuation {
                        terminal
                    } else {
                        Default::default()
                    },
                    ends_dispatch: arm_position + 1 == group.len(),
                    ..Default::default()
                }));
            statement_nodes.push_contiguous(statement);
        }
    }
    let state = program
        .tables
        .declarations
        .machine_states
        .get_mut(state_handle);
    state.name = DiagnosticName::generated("dispatch_test");
    state.statement_nodes = statement_nodes;
    program
}

#[test]
fn dispatch_continuation_does_not_supply_a_missing_boolean_arm() {
    for retained_continuation in [false, true] {
        let missing = dispatches(&[&[Some(true)]], retained_continuation);
        let error = validate_case_dispatch_exhaustiveness_in(&missing, &TypingCohort::default())
            .expect_err("the false input has no selected arm");
        assert!(
            error
                .message
                .contains("transition dispatch in `dispatch_test` can fall through"),
            "{error:?}"
        );
        for arms in [&[Some(true), Some(false)][..], &[Some(true), None][..]] {
            validate_case_dispatch_exhaustiveness_in(
                &dispatches(&[arms], retained_continuation),
                &TypingCohort::default(),
            )
            .expect("a complete pair or wildcard covers the same subject");
        }
    }
}

#[test]
fn dispatch_continuation_cannot_borrow_the_next_dispatchs_wildcard() {
    let program = dispatches(&[&[Some(true)], &[None]], true);
    let error = validate_case_dispatch_exhaustiveness_in(&program, &TypingCohort::default())
        .expect_err("each authored dispatch owes its own coverage");
    assert!(
        error
            .message
            .contains("no arm matches when every guard is false"),
        "{error:?}"
    );
    validate_case_dispatch_exhaustiveness_in(
        &dispatches(&[&[Some(true), Some(false)], &[None]], true),
        &TypingCohort::default(),
    )
    .expect("two independently complete dispatches remain valid");
}

#[test]
fn uninhabited_payload_cases_need_no_arm_when_proved_empty_but_not_when_open_or_inhabited() {
    let valid = resolve(
        r#"
data Impossible requires false {}
data Wrap { inner: Impossible; }
data Outcome<T, E> {
case Ok(value: T);
case Err(error: E);
}
data Detailed {
case Live(value: u32);
case Multi(code: u32, dead: Impossible);
case Nested(wrapper: Wrap);
}
machine closed_generic(subject: Outcome<u32, Impossible>) {
transition subject {
    Outcome::Ok { value } -> {},
}
}
machine closed_detailed(subject: Detailed) {
transition subject {
    Detailed::Live { value } -> {},
}
}
"#,
    );
    validate_case_dispatch_exhaustiveness_in(&valid, &TypingCohort::default())
        .expect("proved-empty payloads need no arm in closed transition dispatches");

    let open_generic = resolve(
        r#"
data Outcome<T, E> {
case Ok(value: T);
case Err(error: E);
}
machine open<T, E>(subject: Outcome<T, E>) {
transition subject {
    Outcome::Ok { value } -> {},
}
}
"#,
    );
    let error = validate_case_dispatch_exhaustiveness_in(&open_generic, &TypingCohort::default())
        .expect_err("an unconstrained type parameter is not proved uninhabited");
    assert!(
        error.message.contains("Outcome::Err"),
        "open generic should report missing Outcome::Err: {error:?}"
    );

    let inhabited_empty = resolve(
        r#"
data EmptyRecord {}
data Outcome<T, E> {
case Ok(value: T);
case Err(error: E);
}
machine inhabited(subject: Outcome<u32, EmptyRecord>) {
transition subject {
    Outcome::Ok { value } -> {},
}
}
"#,
    );
    let error =
        validate_case_dispatch_exhaustiveness_in(&inhabited_empty, &TypingCohort::default())
            .expect_err("an ordinary zero-field record without requires false is inhabited");
    assert!(
        error.message.contains("Outcome::Err"),
        "inhabited empty record should still require Outcome::Err: {error:?}"
    );
}

#[test]
fn a_case_pattern_belongs_to_its_subjects_exact_sum() {
    let declarations = "data Choice<T [copy]> [copy] { case Value(value: T); case Empty; } \
        data Other [copy] { case Value(value: u64); case Empty; } \
        data Plain [copy] { case Value(value: u64); case Empty; } \
        data Renamed = Plain; \
        machine word() -> Choice<u64> { Choice::Value { value: 17u64 } } ";
    for body in [
        "machine observe(selected: Choice<u64>) -> u64 { transition selected { Choice::Value { value } -> value, Choice::Empty -> 0 } }",
        "machine observe() -> u64 { transition word() { Choice::Value { value } -> value, Choice::Empty -> 0 } }",
        "machine observe(selected: @Plain) -> u64 { transition selected { Plain::Value { value } -> value, Plain::Empty -> 0 } }",
        "machine observe(selected: Renamed) -> u64 { transition selected { Plain::Value { value } -> value, Plain::Empty -> 0 } }",
    ] {
        let program = resolve(&format!("{declarations}{body}"));
        crate::lower_symbol_resolved_trees(&program)
            .expect("a case of the subject's own sum is selected");
    }
    for body in [
        "machine observe(selected: Choice<u64>) -> u64 { transition selected { Other::Value { value } -> value, Choice::Empty -> 0, _ -> 0 } }",
        "machine observe() -> u64 { transition word() { Other::Value { value } -> value, Choice::Empty -> 0, _ -> 0 } }",
    ] {
        let program = resolve(&format!("{declarations}{body}"));
        let error = crate::lower_symbol_resolved_trees(&program)
            .expect_err("a same-spelled case of another sum supplies no authority");
        assert!(
            error.message.contains(
                "match pattern does not select a record or case of its subject's exact carrier"
            ) && error
                .message
                .contains("`Other::Value` is not a case of `Choice<u64>`"),
            "{error:?}"
        );
    }
}

#[test]
fn generic_data_instance_index_matches_linear_lookup_across_multiple_instantiations() {
    let program = resolve(
        r#"
data Choice<T [copy]> [copy] {
    case Value(value: T);
    case Empty;
}
data Wrap<T [copy]> [copy] {
    case Inner(item: T);
    case None;
}
machine dispatch_many(a: Choice<u64>, b: Choice<bool>, c: Wrap<u64>) -> u64 {
    let first: u64 = match a {
        Choice::Value { value } -> value,
        Choice::Empty -> 0u64,
    };
    let second: u64 = match b {
        Choice::Value { value } -> match value { true -> 1u64, false -> 2u64 },
        Choice::Empty -> 3u64,
    };
    let third: u64 = match c {
        Wrap::Inner { item } -> item,
        Wrap::None -> 0u64,
    };
    first + second + third
}
"#,
    );
    validate_case_dispatch_exhaustiveness_in(&program, &TypingCohort::default())
        .expect("exhaustive dispatches across multiple generic instantiations pass");

    let index = super::subjects::GenericDataInstanceIndex::from_program(&program);
    let machine = &program.machines[0];
    let state = program.machine_state(program.machine_state_handles(machine.states)[0]);
    let generic_instances = std::cell::OnceCell::new();
    let scope = DispatchScope {
        program: &program,
        machine,
        state,
        bindings: Vec::new(),
        generic_instances: &generic_instances,
    };
    for parameter in program.state_parameters(state.parameters) {
        let indexed = super::subjects::data_index_for_type(&scope, &parameter.type_reference);
        if let resolved::types::TypeReference::Generic(generic) = &parameter.type_reference {
            let direct = index.find_instance(&program, generic.base_symbol, generic.arguments);
            let linear = program.data_definitions.iter().position(|definition| {
                matches!(
                    &definition.generic_instance,
                    Some(resolved::types::TypeReference::Generic(instance))
                        if instance.base_symbol == generic.base_symbol
                            && super::subjects::type_arguments_equal(
                                &program,
                                instance.arguments,
                                generic.arguments,
                            )
                )
            });
            assert_eq!(indexed, linear);
            assert_eq!(direct, linear);
        }
    }
}
