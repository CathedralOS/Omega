//! A primitive operation keeps its actual operand types during source admission.

use crate::tests::*;

fn enum_operator(text: &str) -> Result<RouteVerdict, String> {
    let typed = crate::tests::boundary_calls::try_typed(text).map_err(|error| error.message)?;
    operator_program(&typed)
}

fn operator_program(typed: &crate::source_state::TypedTrees) -> Result<RouteVerdict, String> {
    let entry = crate::tests::boundary_calls::entry(typed);
    let prepared = crate::prepare_fixture(typed.clone());
    let compilation = crate::lowering::prepare_compilation(
        &prepared,
        crate::lowering::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &[entry],
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Invocation,
    )
    .map_err(|diagnostics| {
        diagnostics
            .into_iter()
            .map(|diagnostic| diagnostic.message)
            .collect::<Vec<_>>()
            .join("; ")
    })?;
    let verdict = crate::tests::entryless::whole_subject_result(crate::judge_compilation(
        compilation.program,
    ))
    .map_err(|error| format!("{error:?}"))?;
    match verdict {
        RouteVerdict::FallBack(refusal) => Err(refusal.detail),
        RouteVerdict::Rejected {
            ref violations,
            ref unproved,
            ref unestablished,
            ref conflicts,
            ..
        } if !violations.is_empty()
            && unproved.is_empty()
            && unestablished.is_empty()
            && conflicts.is_empty() =>
        {
            Err(violations
                .iter()
                .map(|violation| violation.statement.as_str())
                .collect::<Vec<_>>()
                .join("; "))
        }
        other => Ok(other),
    }
}

fn assert_enum_operator_value(source: &str, expected: bool) {
    assert_operator_value(enum_operator(source), expected);
}

fn assert_operator_value(verdict: Result<RouteVerdict, String>, expected: bool) {
    let verdict = verdict.unwrap();
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("enum operator was not accepted: {verdict:?}");
    };
    let publication = accepted.publish_invocation().unwrap();
    let program =
        terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    let status = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(1_000))
        .unwrap();
    assert!(
        matches!(status,
            terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Scalar(
                    terminal_interpreter::TerminalScalarValue::Boolean(value)
                )
            ) if value == expected
        ),
        "{status:?}"
    );
}

#[test]
fn a_partial_range_selects_the_projected_array_as_its_operand() {
    let source = r#"
data Packet { bytes: [u8; 4]; }
machine first(packet: @mutable Packet, count: u64) -> u8
requires count > 0u64, count <= 4u64
{
    let prefix: @[u8] = packet.bytes[0u64..count];
    prefix[0u64]
}
machine entry() -> bool {
    mutable packet: Packet = Packet { bytes: [11u8, 22u8, 33u8, 44u8] };
    first(@mutable packet, 2u64) == 11u8
}
"#;
    assert_operator_value(
        operator_program(&crate::tests::boundary_calls::typed(source)),
        true,
    );
}

#[test]
fn mutable_byte_formals_keep_their_source_operator_access() {
    let source = r#"
machine store(bytes: @mutable [u8], peer: @[u8]) requires bytes.length > 0u64 {
    bytes[0u64] = 7u8;
}
machine entry() -> bool {
    mutable bytes: [u8; 2] = [19u8, 23u8];
    let peer: [u8; 1] = [42u8];
    store(@mutable bytes[..], @peer[..]);
    bytes[0u64] == 7u8 && bytes[1u64] == 23u8
}
"#;
    let mut typed = crate::tests::boundary_calls::typed(source);
    assert_operator_value(operator_program(&typed), true);
    let store = typed
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "store")
        .unwrap();
    let states = typed.machine_states.span(store.states).unwrap();
    let state = &states[0];
    let peer = typed
        .state_parameters(state)
        .iter()
        .find(|parameter| parameter.name.as_str() == "peer")
        .unwrap()
        .type_reference;
    let base = typed
        .expression_table
        .iter_expressions()
        .find_map(|(_, node)| {
            let crate::source_state::expression::ExpressionNode::Indexed(indexed) = node else {
                return None;
            };
            let reference = typed
                .expression_table
                .constructed_value_type_reference(indexed.collection);
            (reference.is_valid()
                && matches!(
                    typed.type_reference_table.type_reference(reference),
                    crate::source_state::types::TypeReferenceNode::Reference {
                        access: language_core::ReferenceAccess::Mutable,
                        ..
                    }
                ))
            .then_some(indexed.collection)
        })
        .expect("the indexed store retains its mutable source reference");
    typed
        .expression_table
        .set_constructed_value_type_reference(base, peer);
    let refused = operator_program(&typed).unwrap_err();
    assert!(
        refused.contains("a formed operator operand differs from its retained declared type"),
        "{refused}"
    );
}

#[test]
fn enum_case_comparisons_keep_their_validated_operand_types() {
    for (operator, case, expected) in [
        ("==", "On", true),
        ("==", "Off", false),
        ("!=", "On", false),
        ("!=", "Off", true),
        ("in", "On", true),
        ("in", "Off", false),
    ] {
        assert_enum_operator_value(
            &format!(
                "data Kind [copy] {{ case On; case Off; }}\n\
                 data Other [copy] {{ case On; case Off; }}\n\
                 machine == other_equal(left: Other, right: Other) -> bool {{ false }}\n\
                 machine entry() -> bool {{ let kind: Kind = Kind::On; kind {operator} Kind::{case} }}"
            ),
            expected,
        );
    }
}

#[test]
fn an_enum_case_test_cannot_use_a_case_of_another_enum() {
    for operator in ["==", "!=", "in"] {
        let source = format!(
            "data Kind [copy] {{ case On; case Off; }}\n\
             data Other [copy] {{ case On; case Off; }}\n\
             machine entry() -> bool {{ let kind: Kind = Kind::On; kind {operator} Other::On }}"
        );
        let Err(detail) = enum_operator(&source) else {
            panic!("a foreign enum case must be refused");
        };
        let expected = if operator == "in" {
            "case of another type than its subject's"
        } else {
            "the operands are different data types"
        };
        assert!(detail.contains(expected), "{detail}");
    }
}

#[test]
fn a_declared_enum_comparison_keeps_its_selected_meaning() {
    assert_enum_operator_value(
        "data Kind [copy] { case On; case Off; }\n\
         machine == same(left: Kind, right: Kind) -> bool { false }\n\
         machine entry() -> bool { let kind: Kind = Kind::On; kind == Kind::On }",
        false,
    );
}

#[test]
fn unrelated_operator_declarations_do_not_leave_scalar_operations_unresolved() {
    for (contract, accepted) in [("requires value <= 10", true), ("", false)] {
        let typed = crate::tests::boundary_calls::typed(&format!(
            r#"
data Pair [copy] {{ first: u32; second: u32; }}
machine + combine(left: Pair, right: Pair) -> Pair {{ left }}
machine <= ordered(left: Pair, right: Pair) -> bool {{ left.first <= right.first }}
machine entry(value: u32) -> u32 {contract} {{ value + 1u32 }}
"#
        ));
        let entry = crate::tests::boundary_calls::entry(&typed);
        let elaboration = crate::lowering::elaborate_for(
            &typed,
            crate::lowering::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &[entry],
                subjects: &[],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("scalar operands exclude the unrelated Pair operator families");
        let verdict = judge(Ok(elaboration)).unwrap();
        if accepted {
            assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
        } else {
            assert!(
                matches!(verdict, RouteVerdict::Rejected { .. }),
                "{verdict:?}"
            );
        }
    }
}

#[test]
fn closed_type_disjunctions_complete_folded_operators_before_guard_pruning() {
    for (kind, expected) in [
        ("RoomHeader", true),
        ("FixedVec<i32, 4>", true),
        ("FixedVec<i32, 5>", false),
        ("u32", false),
    ] {
        let typed = crate::tests::boundary_calls::typed(&format!(
            r#"
data RoomHeader {{ room_id: u32; }}
data FixedVec<Element, const Capacity: u64> {{ items: [Element; Capacity]; length: u64; }}
machine == header_values(left: RoomHeader, right: RoomHeader) -> bool {{ false }}
machine policy_kind<Kind>() -> bool {{
    transition {{
        Kind == u32 || Kind == i32 || Kind == bool -> false,
        Kind == RoomHeader -> true,
        Kind == FixedVec<i32, 4> -> true,
        _ -> false
    }}
}}
machine entry() -> bool {{ policy_kind::<{kind}>() }}
"#
        ));
        let typed = crate::preparation::prepare_typed_trees(typed, &[], &[])
            .expect("the actual closed application retains its complete nominal tuple");
        assert_operator_value(operator_program(typed.trees()), expected);
    }
}

#[test]
fn folded_type_truth_values_and_clauses_keep_nested_boolean_operator_selections() {
    for source in [
        "data RoomHeader { room_id: u32; }\n\
         machine entry() -> bool { (RoomHeader == RoomHeader || RoomHeader == u32) == true }",
        "data RoomHeader { room_id: u32; }\n\
         machine entry() -> bool requires RoomHeader == RoomHeader || RoomHeader == u32 { true }",
    ] {
        assert_enum_operator_value(source, true);
    }
}

#[test]
fn declared_value_comparisons_under_disjunctive_guards_keep_their_selected_meaning() {
    assert_enum_operator_value(
        "data Kind [copy] { case On; case Off; }\n\
         machine == same(left: Kind, right: Kind) -> bool { false }\n\
         machine entry() -> bool {\n\
             let kind: Kind = Kind::On;\n\
             transition {\n\
                 kind == Kind::On || kind == Kind::Off -> true,\n\
                 _ -> false\n\
             }\n\
         }",
        false,
    );
}

#[test]
fn mutable_boolean_locals_do_not_reuse_their_initial_static_truth() {
    assert_enum_operator_value(
        "machine entry() -> bool { mutable flag: bool = u32 == u32; flag = false; flag || u32 == u64 }",
        false,
    );
    assert_enum_operator_value(
        "machine entry() -> bool { let flag: bool = u32 == u32; flag || u32 == u64 }",
        true,
    );
}

#[test]
fn nested_indexed_record_stores_keep_the_actual_array_and_hoisted_selector_types() {
    let typed = crate::tests::boundary_calls::typed(
        r#"
data Cell [copy] { value: u32; }
data Schema [copy] { fields: [Cell; 4]; }
data Capture { schema: Schema; }
data Info { position: u64; }
machine replacement() -> u32 { 7u32 }
machine describe<Kind>(capture: @mutable Capture, info: @Info)
requires info.position < 4u64
{
    put(capture, info)
    machine put(capture: @mutable Capture, info: @Info)
    requires info.position < 4u64
    {
        capture.schema.fields[info.position] = Cell { value: replacement() };
    }
}
machine entry() -> bool {
    mutable capture: Capture;
    let info: Info = Info { position: 1u64 };
    describe::<bool>(@mutable capture, @info);
    capture.schema.fields[1u64].value == 7u32
}
"#,
    );
    let typed = crate::preparation::prepare_typed_trees(typed, &[], &[])
        .expect("the nested writer retains its actual enclosing application");
    assert_operator_value(operator_program(typed.trees()), true);
}

#[test]
fn qualified_index_requires_a_matching_declaration() {
    let read = |declaration: &str| {
        let source = format!(
            r#"
use {{omega}}/language/core/numeric_policy/numeric_policy.omg;
data Cell [copy] {{ value: u32; }}
{declaration}
machine entry() -> bool {{
    let cells: [Cell; 1];
    let index: u64 in |numeric_policy|::Wrapping = 0u64 as + |numeric_policy|::Wrapping;
    cells[index].value == 7u32
}}
"#
        );
        let typed = crate::tests::boundary_calls::typed(&source);
        operator_program(&typed)
    };
    let missing = match read("") {
        Err(detail) => detail,
        Ok(RouteVerdict::Rejected { violations, .. }) => violations
            .into_iter()
            .map(|violation| violation.statement)
            .collect::<Vec<_>>()
            .join("; "),
        Ok(other) => panic!("a qualified index needs a declaration: {other:?}"),
    };
    assert!(
        missing.contains("no `[]` declaration accepts collection"),
        "{missing}"
    );
    assert!(missing.contains("Wrapping"), "{missing}");

    let supplied = read(
        "machine [] at(cells: @[Cell; 1], index: u64 in |numeric_policy|::Wrapping) -> Cell { Cell { value: 7u32 } }",
    );
    assert_operator_value(supplied, true);
}

#[test]
fn a_qualified_collection_selects_its_exact_borrowed_operator() {
    let supplied =
        include_str!("../../../../tests/fixtures/operators/pass/qualified_collection/main.omg");
    let unrelated =
        include_str!("../../../../tests/fixtures/operators/fail/qualified_collection/main.omg");
    let evaluate = |source| operator_program(&crate::tests::boundary_calls::typed(source));
    assert_operator_value(evaluate(supplied), true);
    let missing = evaluate(unrelated).expect_err("another collection domain cannot supply []");
    assert!(
        missing.contains("no `[]` declaration accepts collection") && missing.contains("Ready"),
        "{missing}"
    );
}

#[test]
fn qualified_collection_range_and_generic_domain_operator_matching() {
    let read = |declaration: &str, body: &str| {
        let source = format!(
            r#"
domain [u16; 4]::Terminated requires self[3] == 0u16;
{declaration}
machine entry() -> bool {{
    let words: [u16; 4] in Terminated = [11u16, 23u16, 37u16, 0u16] as +Terminated;
    {body}
}}
"#
        );
        let typed = crate::tests::boundary_calls::typed(&source);
        operator_program(&typed)
    };
    let reject_detail = |verdict: Result<RouteVerdict, String>| match verdict {
        Err(detail) => detail,
        Ok(RouteVerdict::Rejected { violations, .. }) => violations
            .into_iter()
            .map(|violation| violation.statement)
            .collect::<Vec<_>>()
            .join("; "),
        Ok(other) => panic!("a qualified collection needs a declaration or cast: {other:?}"),
    };

    // Ranging over a qualified collection without a matching `[..]` declaration
    // or explicit `-Domain` cast is refused cleanly, while an explicit cast works.
    let missing_range = reject_detail(read(
        "",
        "let slice: @[u16] = @words[0..2]; slice[0] == 11u16",
    ));
    assert!(
        missing_range.contains("no `[..]` declaration accepts collection")
            && missing_range.contains("a qualified collection requires")
            && missing_range.contains("Terminated"),
        "{missing_range}"
    );
    assert_operator_value(
        read(
            "",
            "let view: @[u16; 4] = (@words) as -Terminated; let slice: @[u16] = @view[0..2]; slice[0] == 11u16",
        ),
        true,
    );

    // An unqualified user-collection `[]` declaration cannot absorb a domain.
    let unqualified_user_collection = crate::tests::boundary_calls::typed(
        r#"
data Word [copy] { value: u16; }
domain [Word; 4]::Marked;
machine [] at(words: @[Word; 4], index: u64) -> Word { Word { value: 99u16 } }
machine entry() -> bool {
    let words: [Word; 4] in Marked = [
        Word { value: 1u16 },
        Word { value: 2u16 },
        Word { value: 3u16 },
        Word { value: 0u16 }
    ] as +Marked;
    words[3].value == 0u16
}
"#,
    );
    let unqualified = reject_detail(operator_program(&unqualified_user_collection));
    assert!(
        unqualified.contains("no `[]` declaration accepts collection")
            && unqualified.contains("Marked"),
        "{unqualified}"
    );

    // Generic indexed domains must match their exact domain arguments.
    let generic_domain = |actual_tag: u64| {
        let typed = crate::tests::boundary_calls::typed(&format!(
            r#"
domain<const N: u64> [u16; 4]::Tag<N>;
machine [] at(words: @[u16; 4] in Tag<1>, index: u64) -> u16 {{ 42u16 }}
machine entry() -> bool {{
    let words: [u16; 4] in Tag<{actual_tag}> = [11u16, 23u16, 37u16, 0u16] as +Tag<{actual_tag}>;
    words[3] == 42u16
}}
"#
        ));
        operator_program(&typed)
    };
    assert_operator_value(generic_domain(1), true);
    let mismatched = reject_detail(generic_domain(2));
    assert!(
        mismatched.contains("no `[]` declaration accepts collection") && mismatched.contains("Tag"),
        "{mismatched}"
    );
}

#[test]
fn declared_index_lends_the_collection_and_returns_the_selected_value() {
    let declarations = "data Cell [copy] { value: u32; }\n\
        machine [] at(buffer: @[Cell; 4], index: u64) -> Cell { Cell { value: 99u32 } }";
    let read = |body| {
        let typed = crate::tests::boundary_calls::typed(&format!(
            "{declarations}\nmachine entry() -> bool {{ {body} }}"
        ));
        let prepared = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
        operator_program(prepared.trees())
    };
    assert_operator_value(
        read("let buffer: [Cell; 4]; buffer[0u64].value == 99u32"),
        true,
    );
    let refused = read(
        "mutable buffer: [Cell; 4]; let replacement: Cell = Cell { value: 7u32 }; \
         buffer[0u64] = replacement; true",
    )
    .expect_err("a value returned by the index operator is not an assignable place");
    assert!(
        refused.contains("assignment to a projected place"),
        "{refused}"
    );
}

#[test]
fn a_generic_call_accepts_and_publishes_an_indexed_array_result() {
    let source = r#"
data Page<const N: u64> { items: [u16; N]; }
machine [] words<const N: u64>(page: @Page<N>, index: u64) -> [u16; N] { page.items }
machine take<T>(value: T) {}
machine entry() -> bool {
    let page: Page<2> = Page::<2> { items: [21u16, 34u16] };
    take(page[0]);
    let read: [u16; 2] = page[0];
    read[0] == 21u16 && read[1] == 34u16
}
"#;
    assert_operator_value(enum_operator(source), true);
}

#[test]
fn a_borrowed_index_result_uses_the_collection_argument_lifetime() {
    let source = r#"
data Buffer { value: u64; }
machine [] slot<'buffer>(buffer: @'buffer mutable Buffer, index: u64) -> @'buffer mutable u64 {
    @mutable buffer.value
}
machine entry() -> bool {
    mutable buffer: Buffer = Buffer { value: 4u64 };
    let element: @mutable u64 = buffer[0u64];
    $element = 8u64;
    buffer.value == 8u64
}
"#;
    let check = |source| {
        let typed = crate::tests::boundary_calls::typed(source);
        let prepared = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
        operator_program(prepared.trees())
    };
    assert_operator_value(check(source), true);
    let overlapping = source.replace(
        "$element = 8u64;",
        "let observed: u64 = buffer.value; $element = observed;",
    );
    let refused = check(&overlapping).unwrap();
    assert!(
        matches!(refused, RouteVerdict::Rejected { ref conflicts, .. }
            if conflicts.iter().any(|row| row.conflict == crate::LoanConflict::ObserveWhileExclusive)),
        "{refused:?}"
    );
}

#[test]
fn exclusive_index_evaluates_the_selector_once_and_lends_the_original_collection() {
    let source = r#"
data Buffer { value: u64; }
machine [] update(buffer: @mutable Buffer, index: u64) -> u64 {
    buffer.value = index;
    buffer.value
}
machine next(calls: @mutable u64) -> u64 {
    $calls = $calls +% 1u64;
    $calls
}
machine entry() -> bool {
    mutable buffer: Buffer = Buffer { value: 99u64 };
    mutable calls: u64 = 0u64;
    let result: u64 = buffer[next(@mutable calls)];
    result == 1u64 && calls == 1u64 && buffer.value == 1u64
}
"#;
    let typed = crate::tests::boundary_calls::typed(source);
    let prepared = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    assert_operator_value(operator_program(prepared.trees()), true);
}

fn indexed_writer_source(requirement: &str) -> String {
    format!(
        r#"
trait Writer {{
    machine put(items: @mutable [u32; 4], index: u64)
    requires index < 4u64 reaches none;
}}
machine supplied(items: @mutable [u32; 4], index: u64)
{requirement} reaches none
{{ items[index] = 7u32; }}
machine entry() -> bool {{
    mutable items: [u32; 4];
    supplied(@mutable items, 1u64);
    items[1u64] == 7u32
}}
"#
    )
}

#[test]
fn logical_callable_witnesses_capture_headers_without_reading_indexed_bodies() {
    for requirement in ["", "requires index < 4u64"] {
        let source = indexed_writer_source(requirement);
        // A finite authored ceiling supplies the public contract without
        // inferring entries from the uninvoked body, as in the ceiling tests.
        let complete = format!(
            "boundary trait HeaderCallback {{}}\n{}",
            source.replace("reaches none", "reaches none invokes HeaderCallback",)
        );
        for (source, complete_header) in [(&source, false), (&complete, true)] {
            let typed = crate::tests::boundary_calls::typed(source);
            let required = typed
                .trait_machine_signatures
                .iter()
                .find(|(_, signature)| signature.name.as_str() == "put")
                .unwrap()
                .1;
            let supplied = typed
                .machines()
                .iter()
                .find(|machine| machine.name.as_str() == "supplied")
                .unwrap()
                .symbol;
            let witness = crate::lowering::elaborate_callable_witness(
                &typed,
                required,
                crate::lowering::CallableDeclaration::Machine(supplied),
            );
            if !complete_header {
                let Err(refused) = witness else {
                    panic!("an unread body cannot supply its inferred public entry row");
                };
                assert_eq!(
                    refused.reason,
                    terminal_check_tables::RefusalReason::Unsupported
                );
                assert_eq!(
                    refused.detail,
                    "machine invokes ceiling over a requirement that defers its entries"
                );
                continue;
            }
            let witness = witness
                .expect("logical refinement reads the complete header, not its uninvoked body");
            crate::prove_callable_refinement(witness, &mut crate::ProofSearchActivity::default())
                .expect("the public callable contract refines the requirement");
        }
    }
}

#[test]
fn demanded_indexed_bodies_still_need_their_own_bounds_proof() {
    assert_enum_operator_value(&indexed_writer_source("requires index < 4u64"), true);
    let verdict = enum_operator(&indexed_writer_source("requires true"))
        .expect("the body is well typed and reaches ordinary checking");
    let RouteVerdict::Rejected {
        formations,
        violations,
        unproved,
        unestablished,
        conflicts,
        exceeded,
    } = verdict
    else {
        panic!("the demanded body must be rejected");
    };
    assert!(formations.is_empty());
    assert!(violations.is_empty());
    assert!(unestablished.is_empty());
    assert!(conflicts.is_empty());
    assert!(exceeded.is_empty());
    assert_eq!(unproved.len(), 1);
    assert!(matches!(
        unproved[0].kind,
        ObligationKind::CollectionRequirement { .. }
    ));
    assert_eq!(
        unproved[0].statement,
        "cannot prove operation safety in machine `supplied` state `entry`: cannot prove index is within length 4"
    );
}

#[test]
fn an_inlined_predicate_body_keeps_its_own_source_operator_owner() {
    let typed = crate::tests::boundary_calls::typed(
        "data Other [copy] { value: u32; }\n\
         machine < other_order(left: Other, right: Other) -> bool { false }\n\
         machine below_limit(value: u32) -> bool { value < 4u32 }\n\
         machine entry(value: u32) -> bool requires below_limit(value) { true }",
    );
    let verdict =
        operator_program(&typed).expect("the actual denotational body has its own source owner");
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn arithmetic_contract_terms_keep_their_checked_operand_types() {
    let source = r#"
data Pair [copy] { first: i64; second: i64; }
machine - subtract(left: Pair, right: Pair) -> Pair { left }
machine bounded(value: i64) -> i64
requires value >= (0i64 - 2147483648i64) && value <= 2147483647i64
{ value }
machine entry() -> bool { bounded(42i64) == 42i64 }
"#;
    assert_operator_value(enum_operator(source), true);
    let rejected = enum_operator(&source.replace("bounded(42i64)", "bounded(2147483648i64)"))
        .expect("the unchanged complete contract must still be read");
    assert!(
        matches!(rejected, RouteVerdict::Rejected { ref unproved, .. }
            if unproved.iter().any(|row|
                matches!(row.kind, ObligationKind::CallRequirement { .. }))),
        "{rejected:?}"
    );
}

#[test]
fn static_completion_keeps_later_guard_answers_without_assuming_the_result() {
    let source = r#"
        machine entry<Kind>(value: @Kind) -> bool
        requires Kind == bool
        ensures result
        {
            transition {
                Kind == bool -> true,
                Kind == u8 || Kind == u16 -> false,
                $value == $value -> false,
                _ -> ($value == $value)
            }
        }
    "#;
    for (source, accepts) in [
        (source.to_owned(), true),
        (
            source.replace("Kind == bool -> true", "Kind == bool -> false"),
            false,
        ),
    ] {
        let typed = crate::tests::boundary_calls::typed(&source);
        let forms = crate::lowering::elaborate_generic_forms(
            &typed,
            &[crate::tests::boundary_calls::entry(&typed)],
        )
        .expect("the closed type family retains every static guard selection");
        assert!(!forms.is_empty());
        for form in forms {
            let verdict = judge(Ok(form)).unwrap();
            if accepts {
                assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
            } else {
                assert!(
                    matches!(verdict, RouteVerdict::Rejected { ref unproved, .. }
                    if unproved.iter().any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))),
                    "{verdict:?}"
                );
            }
        }
    }
}

#[test]
fn mixed_contracts_keep_static_guard_answers_and_runtime_obligations() {
    let source = r#"
machine bounded<Kind>(value: u32) -> u32
requires value <= 10u32 && (Kind == u32 || Kind == u64)
{ value }
machine entry() -> bool { bounded::<u32>(7u32) == 7u32 }
"#;
    let prepared = |text: &str| {
        crate::preparation::prepare_typed_trees(crate::tests::boundary_calls::typed(text), &[], &[])
            .expect("ordinary specialization must retain the mixed contract")
    };
    assert_operator_value(operator_program(prepared(source).trees()), true);
    let rejected = operator_program(
        prepared(&source.replace("bounded::<u32>(7u32)", "bounded::<u32>(11u32)")).trees(),
    )
    .expect("the closed type guard must not hide the remaining value contract");
    assert!(
        matches!(rejected, RouteVerdict::Rejected { ref unproved, .. }
            if unproved.iter().any(|row|
                matches!(row.kind, ObligationKind::CallRequirement { .. }))),
        "{rejected:?}"
    );
}

#[test]
fn fixed_array_contract_indices_keep_their_selected_collection_operation() {
    let source = |index, byte| {
        format!(
            r#"
machine last(name: @[u8; 8]) -> bool requires name[{index}] == 0 {{ true }}
machine entry() -> bool {{ let name: [u8; 8] = [1, 2, 3, 4, 5, 6, 7, {byte}]; last(@name) }}
"#
        )
    };
    assert_enum_operator_value(&source(7, 0), true);
    let detail = enum_operator(&source(8, 0)).unwrap_err();
    assert!(detail.contains("outside its fixed extent 8"), "{detail}");
    let verdict = enum_operator(&source(7, 1)).expect("the wrong byte reaches ordinary checking");
    let RouteVerdict::Rejected { unproved, .. } = verdict else {
        panic!("the caller must establish the indexed precondition");
    };
    assert!(unproved.iter().any(|row| matches!(
        row.kind,
        terminal_check_tables::obligations::ObligationKind::CallRequirement { .. }
    )));
}

#[test]
fn stored_byte_view_reads_keep_the_declarations_lifetime() {
    let source = crate::tests::boundary_calls::typed(include_str!(
        "../../../../tests/fixtures/views/run/borrowed_view_lifetime_owner/main.omg"
    ));
    let verdict = operator_program(&source).unwrap();
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("{verdict:?}");
    };
    let program =
        terminal_semantics::callable_values::terminal_callable_values(&accepted.elaboration.module)
            .unwrap();
    let entry = accepted
        .elaboration
        .machines
        .iter()
        .find_map(|(id, symbol)| {
            (*symbol == crate::tests::boundary_calls::entry(&source)).then_some(id)
        })
        .unwrap();
    let reached =
        terminal_semantics::callable_values::reachable_callable_invocations(&program, [entry]);
    let calls = program
        .bodies
        .iter()
        .flat_map(|(caller, body)| {
            body.invocations.iter().filter_map(|record| {
                let invocation = record.value.as_ref().ok()?;
                let terminal_semantics::callable_values::CallableInvocationTarget::Machine(callee) =
                    invocation.target
                else {
                    return None;
                };
                let expected = &program.bodies.iter().find(|(id, _)| *id == callee)?.1;
                Some((
                    *caller,
                    callee,
                    &invocation.structural_actual_types,
                    &expected.structural_parameters,
                ))
            })
        })
        .collect::<Vec<_>>();
    assert!(
        reached.is_ok(),
        "{:?}; calls: {calls:?}; types: {:?}",
        reached.err(),
        program.structural_types
    );
    assert_operator_value(Ok(RouteVerdict::Accepted(accepted)), true);
}

#[test]
fn core_policy_comparisons_keep_the_selected_mixed_operand_signature() {
    let source = include_str!(
        "../../../../tests/fixtures/operators/run/core_policy_operator_selection/main.omg"
    );
    let mut typed = crate::tests::boundary_calls::typed(source);
    assert_operator_value(operator_program(&typed), true);
    let find_wrapping_op = |suffix: &str| {
        typed
            .machines()
            .iter()
            .find(|machine| {
                typed
                    .symbols
                    .display_path(machine.symbol, "::")
                    .ends_with(suffix)
                    || machine.name.as_str() == suffix
            })
            .unwrap_or_else(|| panic!("core numeric_policy declares {suffix}"))
            .symbol
    };
    let ge_operator = find_wrapping_op("Wrapping::ge_plain_right");
    let other_operator = find_wrapping_op("Wrapping::le_plain_right");
    let comparison = typed
        .expression_table
        .iter_expressions()
        .find_map(|(handle, node)| {
            let crate::source_state::expression::ExpressionNode::Call(call) = node else {
                return None;
            };
            let occurrence = call.authored_call_selection?;
            let selection = typed.authored_declaration_selections().get(occurrence)?;
            (selection.kind()
                == crate::declaration_selection::AuthoredDeclarationSelectionKind::Operator
                && matches!(
                    selection.target(),
                    crate::declaration_selection::AuthoredDeclarationSelectionTarget::Resolved(
                        selected
                    ) if selected.selected_symbol() == ge_operator
                ))
            .then_some(handle)
        })
        .expect("value >= 0i64 selects its core numeric_policy operator declaration");
    // Changing the operation cannot reuse the earlier selected application.
    let crate::source_state::expression::ExpressionNode::Call(call) =
        typed.expression_table.expression_mut(comparison)
    else {
        unreachable!()
    };
    call.target_symbol = other_operator;
    let refused = operator_program(&typed);
    assert!(
        !matches!(refused, Ok(RouteVerdict::Accepted(_))),
        "mutating the operator after selection must not be accepted: {refused:?}"
    );
}

#[test]
fn core_policy_selection_cannot_remove_an_additional_domain() {
    let refused = enum_operator(
        r#"
        domain i64::Distance;
        machine entry(value: i64 in Wrapping & Distance) -> bool { value >= 0i64 }
    "#,
    )
    .unwrap_err();
    assert!(
        refused.contains("requires unqualified operands") && refused.contains("Distance"),
        "{refused}"
    );
}

#[test]
fn core_policy_selection_cannot_combine_different_operand_policies() {
    let refused = enum_operator(
        r#"
        use {omega}/language/core/numeric_policy/numeric_policy.omg;
        machine entry(left: i64 in |numeric_policy|::Wrapping, right: i64 in |numeric_policy|::Saturating) -> bool { left >= right }
    "#,
    )
    .unwrap_err();
    assert!(
        refused.contains("requires unqualified operands")
            && refused.contains("with no declared `>=`"),
        "{refused}"
    );
}

const COPIED_STATIC_PATTERN: &str = r#"
machine choose<Kind>() -> u8
requires Kind == u8 || Kind == u16
ensures result == 7u8
{
    transition Kind == u8 { true -> (7u8), _ -> (7u8) }
}
machine unary_first<Kind>() -> bool
requires Kind == u8
ensures result
{
    transition {
        !(Kind == u8) -> false,
        _ -> true
    }
}
machine entry() -> bool { choose::<u16>() == 7u8 && unary_first::<u8>() }
"#;

fn copied_static_pattern() -> (
    prepared_source::PreparedTypedTrees,
    crate::source_state::expression::ExpressionHandle,
    crate::source_state::expression::ExpressionHandle,
) {
    use crate::source_state::statement::{StatementNode, TransitionGuardNode};
    let typed = crate::tests::boundary_calls::typed(COPIED_STATIC_PATTERN);
    let templates = typed
        .machines()
        .iter()
        .filter(|machine| machine.name.as_str() == "choose")
        .map(|machine| machine.symbol)
        .collect::<Vec<_>>();
    let [template] = templates.as_slice() else {
        panic!("one authored choose template");
    };
    let template = *template;
    let typed = crate::preparation::prepare_typed_trees(typed, &[], &[])
        .expect("ordinary preparation copies the actual finite-family body");
    let trees = typed.trees();
    let applications = trees
        .machine_specializations
        .iter()
        .filter(|application| application.template == template)
        .collect::<Vec<_>>();
    assert_eq!(
        applications.len(),
        1,
        "choose has one exact source application"
    );
    let instance = applications[0].instance;
    let machine = trees.machine_by_symbol(instance).unwrap();
    let Some([state]) = trees.machine_states(machine).as_array() else {
        panic!("one authored body");
    };
    let (guard, condition) = trees
        .statement_table
        .statements(state.statement_nodes)
        .iter()
        .find_map(|statement| {
            let StatementNode::Transition(transition) = statement else {
                return None;
            };
            let TransitionGuardNode::When(guard) = transition.guard else {
                return None;
            };
            let [pattern] = trees
                .statement_table
                .transition_patterns(transition.patterns)
            else {
                return None;
            };
            Some((guard, pattern.pattern.condition))
        })
        .expect("the false first arm retains guard and pattern coordinates");
    assert_ne!(
        guard, condition,
        "the declaration copier creates distinct expression rows"
    );
    let guard_questions = trees
        .expression_table
        .authored_selection_occurrences(guard)
        .collect::<Vec<_>>();
    let pattern_questions = trees
        .expression_table
        .authored_selection_occurrences(condition)
        .collect::<Vec<_>>();
    assert!(!guard_questions.is_empty());
    assert_eq!(
        guard_questions, pattern_questions,
        "genuine copies retain their exact source question"
    );
    eprintln!(
        "copied static arm owner={instance:?} guard={guard:?} pattern={condition:?} occurrences={guard_questions:?}"
    );
    (typed, guard, condition)
}

#[test]
fn static_false_pattern_reads_guard_and_copy_without_its_target() {
    let (typed, _, _) = copied_static_pattern();
    let prepared = crate::lowering::prepare_compilation(
        &typed,
        crate::lowering::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &[crate::tests::boundary_calls::entry(typed.trees())],
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Invocation,
    )
    .expect("fixture must lower to checker input");
    let verdicts = crate::judge_compilation(prepared.program);
    assert_eq!(
        verdicts.len(),
        4,
        "the closure, both choose alternatives and unary_first's fixed alternative"
    );
    assert!(
        verdicts
            .iter()
            .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
        "complete refusals, including exact expression/occurrence coordinates: {verdicts:#?}"
    );
}

#[test]
fn static_false_pattern_cannot_hide_missing_or_conflicting_occurrences() {
    use crate::declaration_selection::{
        AuthoredDeclarationSelectionKind as Kind,
        AuthoredDeclarationSelectionLateBinding as Binding,
    };
    for conflict in [false, true] {
        let (typed, _, condition) = copied_static_pattern();
        let mut typed = typed.into_inner();
        let occurrence = typed
            .expression_table
            .authored_selection_occurrences(condition)
            .find(|occurrence| {
                typed
                    .authored_declaration_selections()
                    .get(*occurrence)
                    .is_some_and(|row| row.kind() == Kind::Operator)
            })
            .unwrap();
        let original = *typed
            .authored_declaration_selections()
            .get(occurrence)
            .unwrap();
        let mut ledger = typed.authored_declaration_selections().clone();
        let injected = if conflict {
            ledger
                .record_resolved(
                    original.source_span(),
                    original.exposure(),
                    Kind::Operator,
                    crate::tests::boundary_calls::entry(&typed),
                )
                .unwrap()
        } else {
            ledger
                .record_late_bound(
                    original.source_span(),
                    original.exposure(),
                    Kind::Operator,
                    Binding::CheckedOperator,
                )
                .unwrap()
        };
        if conflict {
            typed.retain_authored_declaration_selections(ledger);
        } else {
            assert!(
                typed
                    .authored_declaration_selections()
                    .get(injected)
                    .is_none()
            );
        }
        typed
            .expression_table
            .attach_authored_selection_occurrences(condition, [injected]);
        let expected = if conflict {
            "conflicts with its authored selection"
        } else {
            "lost occurrence"
        };
        let verdicts = crate::tests::boundary_calls::compilation_results_of(&typed);
        assert!(verdicts.iter().any(|verdict| matches!(verdict,
            Err(crate::CompilationRefusal::Elaboration(refusal))
                if refusal.reason == RefusalReason::ForeignIdentity && refusal.detail.contains(expected))),
            "the actual pattern copy must be read: {verdicts:#?}");
    }
}

#[test]
fn static_false_pattern_keeps_the_computation_guard() {
    use crate::source_state::expression::ExpressionNode;
    let (typed, _, condition) = copied_static_pattern();
    let mut typed = typed.into_inner();
    let ExpressionNode::Binary(original) = typed.expression_table.expression(condition) else {
        panic!("the retained pattern is ordinary selected equality");
    };
    assert_eq!(
        original.operator,
        crate::source_state::expression::BinaryOperator::Equal
    );
    assert!(matches!(
        typed.expression_table.expression(original.right),
        ExpressionNode::Boolean(true)
    ));
    let false_value = typed
        .expression_table
        .insert(ExpressionNode::Boolean(false));
    let ExpressionNode::Binary(binary) = typed.expression_table.expression_mut(condition) else {
        panic!("the retained pattern is ordinary selected equality");
    };
    binary.right = false_value;
    let verdicts = crate::tests::boundary_calls::compilation_results_of(&typed);
    assert!(
        verdicts.iter().any(|verdict| matches!(
            verdict,
            Err(crate::CompilationRefusal::Elaboration(refusal))
                if refusal.reason == RefusalReason::ForeignIdentity
                    && refusal.detail.contains("guard and pattern condition differ")
        )),
        "pruning cannot waive the ordinary computation guard: {verdicts:#?}"
    );
}

#[test]
fn byte_equality_after_a_domain_cast_keeps_its_exact_operand_types() {
    for (operator, peer, expected) in [("==", "é", true), ("==", "ê", false), ("!=", "é", false)]
    {
        let source = format!(
            r#"
domain [u8]::Utf8 requires |byte_observation|::valid_utf8(@self[..]);
machine build_entry() -> bool {{
    let encoded: @[u8] in Utf8 = "é" as +Utf8;
    (encoded as -Utf8) {operator} "{peer}"
}}
"#
        );
        let verdict =
            crate::tests::byte_domains::judge_build(&source).map_err(|error| format!("{error:?}"));
        assert_operator_value(verdict, expected);
    }
}

#[test]
fn a_sibling_requirement_can_compare_its_closed_qualified_results() {
    use crate::tests::build_purpose::roster;

    let source = r#"
        use {omega}/language/core/numeric_policy/numeric_policy.omg;
        trait Reader {
            machine read(offset: u32) -> u8 in |numeric_policy|::Saturating reaches none;
            machine stable(offset: u32)
                requires read(offset) == read(offset);
        }
        machine entry() {}
    "#;
    let lower = |source: &str| {
        let typed = crate::tests::boundary_calls::try_typed(source).expect("type Reader");
        let entry = crate::tests::boundary_calls::entry(&typed);
        let subject = typed.symbols.symbol_package_identity(entry);
        let prepared = crate::prepare_fixture(typed);
        let compilation = crate::lowering::prepare_compilation(
            &prepared,
            roster(
                &[entry],
                &[subject],
                source_provenance::DependencyScope::Product,
            ),
            terminal_codec::TerminalPublication::Invocation,
        )
        .map_err(|errors| format!("{errors:?}"))?;
        match crate::tests::entryless::whole_subject_result(crate::judge_compilation(
            compilation.program,
        )) {
            Ok(RouteVerdict::Accepted(_)) => Ok(()),
            other => Err(format!("{other:?}")),
        }
    };
    lower(source).expect("compare u8 in Saturating using its concrete domain application");
    let unrelated_membership = r#"
        use {omega}/language/core/numeric_policy/numeric_policy.omg;
        domain u8::Small requires self < 16u8;
        machine small(byte: u8 in |numeric_policy|::Saturating) -> bool
            reaches none requires byte in Small { true }
        trait Reader {
            machine stable(byte: u8 in |numeric_policy|::Saturating) requires small(byte);
        }
        machine entry() {}
    "#;
    lower(unrelated_membership).expect_err("Saturating cannot discharge a different membership");
    let effectful = lower(&source.replace(" reaches none", ""))
        .expect_err("a sibling without a pure reach declaration has no unconditional denotation");
    assert!(
        effectful.contains("unconditional pure and total operation"),
        "{effectful:?}"
    );
}

#[test]
fn policy_contract_diagnostics_keep_the_operator_and_substitute_the_actual() {
    let source = r#"
        use {omega}/language/core/numeric_policy/numeric_policy.omg;
        data Room [copy] { count: u32 in |numeric_policy|::Wrapping; }
        machine need(room: Room) -> bool requires room.count == 10u32 { true }
        machine entry(actual: Room) -> bool { need(actual) }
    "#;
    for source in [
        source.to_owned(),
        source
            .replace("machine need(", "machine need<Kind>(")
            .replace("need(actual)", "need::<u32>(actual)"),
    ] {
        let verdict = enum_operator(&source).expect("the contract is well typed");
        let RouteVerdict::Rejected { unproved, .. } = verdict else {
            panic!("an unconstrained actual cannot satisfy the requirement: {verdict:?}");
        };
        let requirement = unproved
            .iter()
            .find(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))
            .expect("the call has an unproved requirement");
        assert!(
            requirement.statement.contains("actual.count == 10"),
            "{requirement:?}"
        );
        assert!(
            !requirement.statement.contains("eq_plain_right"),
            "{requirement:?}"
        );
        assert!(
            !requirement
                .statement
                .split(" (needs fact")
                .next()
                .unwrap()
                .contains("room.count"),
            "{requirement:?}"
        );
        let accepted = enum_operator(&source.replace(
            "machine entry(actual: Room) -> bool",
            "machine entry(actual: Room) -> bool requires actual.count == 10u32",
        ))
        .expect("the caller can establish the same requirement");
        assert!(
            matches!(accepted, RouteVerdict::Accepted(_)),
            "{accepted:?}"
        );
    }
}

#[test]
fn nominal_cleanup_contract_diagnostics_keep_the_operator() {
    let source = r#"
        use {omega}/language/core/numeric_policy/numeric_policy.omg;
        data Room dropped by drop_room { count: u32 in |numeric_policy|::Wrapping; }
        machine drop_room(room: Room) requires room.count == 10u32 {
            let Room { count } = move room;
        }
        machine entry() -> bool {
            let room: Room = Room { count: 11u32 as + |numeric_policy|::Wrapping };
            true
        }
    "#;
    let verdict = enum_operator(source).expect("the cleanup contract is well typed");
    let RouteVerdict::Rejected { unproved, .. } = verdict else {
        panic!("the cleanup requirement must be rejected: {verdict:?}");
    };
    let requirement = unproved
        .iter()
        .find(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))
        .expect("cleanup has an unproved requirement");
    assert!(
        requirement.statement.contains("room.count == 10"),
        "{requirement:?}"
    );
    let accepted = enum_operator(&source.replace("count: 11u32", "count: 10u32")).unwrap();
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "{accepted:?}"
    );
}
