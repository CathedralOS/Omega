//! Removing a qualification keeps the value and its facts, without granting
//! permission to issue that qualification again.

use crate::tests::*;

#[test]
fn saved_scalar_arrays_preserve_the_domains_of_every_element() {
    use crate::tests::boundary_calls::{lower_boundary, typed};
    use terminal_psi::{OperationKind, OperationResult, StructuralPathSegment};

    let input = typed(
        "domain u32::Span;
         machine entry() -> u32 {
             let distance: u32 in Span = 7u32 as +Span;
             let samples: [u32 in Span; 2] = [distance, distance];
             samples[0] as -Span
         }",
    );
    let RouteVerdict::Accepted(accepted) = judge(lower_boundary(
        input,
        terminal_codec::TerminalPublication::Portable,
    ))
    .unwrap() else {
        panic!("the checked array must carry its elements' Span domain");
    };
    let bytes = terminal_codec::encode_module(&accepted.elaboration.module).unwrap();
    let received = terminal_codec::decode_module(&bytes).unwrap();
    terminal_codec::sealing::prepare_received_execution(&received).unwrap();

    let alter = |change: fn(&mut Vec<terminal_psi::StructuralPathQualification>)| {
        let mut altered = received.clone();
        let result = altered
            .machines
            .iter_mut()
            .flat_map(|machine| &mut machine.blocks)
            .flat_map(|block| &mut block.operations)
            .find_map(|operation| match (&operation.kind, &mut operation.result) {
                (
                    OperationKind::EstablishScalarArray { .. },
                    OperationResult::Structural(result),
                ) => Some(result),
                _ => None,
            })
            .expect("a real scalar-array constructor");
        let [membership] = result.projected_qualifications.as_mut_slice() else {
            panic!("one domain shared by the two elements");
        };
        assert_eq!(membership.path, [StructuralPathSegment::AllElements]);
        change(&mut result.projected_qualifications);
        altered
    };

    let indexed = alter(|memberships| {
        memberships[0].path = vec![StructuralPathSegment::FixedIndex(0)];
    });
    let bytes = terminal_codec::encode_module(&indexed).unwrap();
    let refusal = terminal_codec::decode_module(&bytes).unwrap_err();
    assert!(
        refusal
            .to_string()
            .contains("scalar array element does not preserve its declared membership"),
        "{refusal}"
    );

    let erased = alter(Vec::clear);
    let refusal = terminal_codec::sealing::prepare_received_execution(&erased).unwrap_err();
    assert!(
        refusal
            .to_string()
            .contains("scalar array does not preserve its elements' exact domains"),
        "{refusal}"
    );
}

#[test]
fn saved_array_borrow_preserves_the_element_domain() {
    use crate::tests::boundary_calls::{lower_boundary, typed};

    let input = typed(
        "domain i32::Marked;
         machine store(values: @mutable [i32 in Marked; 2]) {
             values[0] = 1i32 as +Marked;
         }
         machine entry() {
             mutable values: [i32 in Marked; 2];
             store(@mutable values);
         }",
    );
    let RouteVerdict::Accepted(accepted) = judge(lower_boundary(
        input,
        terminal_codec::TerminalPublication::Portable,
    ))
    .unwrap() else {
        panic!("a mutable loan preserves the array's element domain");
    };
    let bytes = terminal_codec::encode_module(&accepted.elaboration.module).unwrap();
    let received = terminal_codec::decode_module(&bytes).unwrap();
    terminal_codec::sealing::prepare_received_execution(&received).unwrap();
}

#[test]
fn projecting_a_called_record_retains_every_fields_formation() {
    let source = |kept, count| {
        format!(
            "data Flag [copy] {{ kept: bool; count: i32; }}
             machine project(value: bool) -> Flag {{
                 Flag {{ kept: {kept}, count: {count} }}
             }}
             domain bool::Held requires project(self).kept;
             machine entry() {{ let held: bool in Held = true as +Held; }}"
        )
    };
    let accepted = judge(invocation(&source("value", "1i32"))).unwrap();
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "{accepted:?}"
    );
    let wrong_field = judge(invocation(&source("false", "1i32"))).unwrap();
    assert!(
        matches!(&wrong_field, RouteVerdict::Rejected { unproved, .. }
        if unproved.iter().any(|row| row.statement.contains("domain `bool::Held`"))),
        "{wrong_field:?}"
    );
    let invalid_sibling = judge(invocation(&source("value", "1i32 / 0i32"))).unwrap();
    assert!(
        matches!(&invalid_sibling, RouteVerdict::Rejected { violations, .. }
        if violations.iter().any(|row| row.statement.contains("contract arithmetic is not proved total"))),
        "{invalid_sibling:?}"
    );
    let invalid_record = source("value", "1i32").replace(
        "data Flag [copy] {",
        "data Flag [copy] requires self.count == 0 {",
    );
    let bad_return = judge(invocation(&invalid_record)).unwrap();
    assert!(
        matches!(&bad_return, RouteVerdict::Rejected { unproved, .. }
        if unproved.iter().any(|row| row.statement.contains("data type in machine `project`"))),
        "{bad_return:?}"
    );
}

#[test]
fn the_lowered_scalar_type_retains_its_declared_domain() {
    // This is the ordinary static unit-domain transport used by the kept
    // qualified_operator_home program, without depending on operator selection.
    let elaboration = invocation(UNIT_DOMAIN).unwrap();
    assert_eq!(
        elaboration.module.types.scalar_qualifications.domains.len(),
        1,
        "the checker must receive the nominal domain, not only its erased carrier"
    );
    assert!(
        elaboration.module.machines.iter().any(|machine| {
            machine.parameters.iter().any(|parameter| {
                parameter.qualifications != semantic_vocabulary::ScalarQualificationSetId::ZERO
            })
        }),
        "a qualified formal must retain its complete declared type"
    );
    let verdict = judge(Ok(elaboration)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

const UNIT_DOMAIN: &str = r#"
domain u32::Span;
machine relay(distance: u32 in Span) -> u32 in Span { distance }
machine entry() -> u32 {
    let distance: u32 in Span = relay(7u32 as +Span);
    distance as -Span
}
"#;

#[test]
fn the_checker_rejects_a_missing_nominal_argument_even_with_the_same_carrier() {
    let mut elaboration = invocation(UNIT_DOMAIN).unwrap();
    let caller = elaboration
        .module
        .machines
        .iter_mut()
        .find(|machine| {
            machine.operations().any(|operation| {
                matches!(
                    operation.kind,
                    terminal_psi::OperationKind::IntegerConstant { .. }
                )
            })
        })
        .unwrap();
    let bare = caller
        .operations()
        .find(|operation| {
            matches!(
                operation.kind,
                terminal_psi::OperationKind::IntegerConstant { .. }
            )
        })
        .unwrap()
        .result
        .scalar_ref()
        .unwrap()
        .id;
    let call = caller
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.operations)
        .find(|operation| operation.declared_invocation().is_some())
        .unwrap();
    let terminal_psi::OperationKind::Call { arguments, .. } = &mut call.kind else {
        panic!("the relay has an ordinary scalar call")
    };
    arguments[0] = bare;
    let refusal = judge(Ok(elaboration)).unwrap_err();
    assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
    assert!(
        refusal
            .detail
            .contains("scalar call argument does not preserve its complete declared type"),
        "{refusal:?}"
    );
}

#[test]
fn a_qualified_result_annotation_does_not_replace_its_cast_edge() {
    let mut elaboration = invocation(UNIT_DOMAIN).unwrap();
    let catalog = &mut elaboration.module.types.scalar_qualifications;
    catalog.coercions.clear();
    catalog.returns.clear();
    let refusal = judge(Ok(elaboration)).unwrap_err();
    assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
    assert!(
        refusal.detail.contains(
            "scalar successor changes membership without its explicit cast or checked completion"
        ),
        "{refusal:?}"
    );
}

#[test]
fn a_forged_completion_cannot_issue_a_domain_whose_issuer_set_is_empty() {
    use terminal_psi::{ScalarReturnOrigin, ScalarReturnSite};
    let mut elaboration = invocation(
        "domain u32::Span requires self > 0u32;
         machine entry() -> u32 in Span { 7u32 as +Span }",
    )
    .unwrap();
    let catalog = &mut elaboration.module.types.scalar_qualifications;
    catalog.domains[0].establishment_routes = Some(Vec::new());
    let completion = catalog
        .returns
        .iter_mut()
        .find(|row| matches!(row.site, ScalarReturnSite::Completion { .. }))
        .unwrap();
    assert_eq!(completion.origins, [ScalarReturnOrigin::Proved]);
    completion.origins = vec![ScalarReturnOrigin::Vacuous];
    let refusal = judge(Ok(elaboration)).unwrap_err();
    assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
    assert!(refusal.detail.contains("authorized issuer"), "{refusal:?}");
}

const DOMAIN: &str = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
domain i64::Classified
requires self != -1
access |layout|::IssuedBy<|reflect|::callable(issue)>;
machine issue(value: i64) -> i64 in Classified
requires value != -1
ensures (result as -Classified) == value
{
    value as +Classified
}
"#;

fn judged_invocation(text: &str) -> RouteVerdict {
    let typed = boundary_calls::typed(text);
    let entry = boundary_calls::entry(&typed);
    let prepared = crate::prepare_fixture(typed);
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
    .expect("fixture must lower");
    crate::tests::entryless::whole_subject_result(crate::judge_compilation(compilation.program))
        .unwrap()
}

fn invocation(text: &str) -> Checked<crate::lowering::Elaboration> {
    invocation_for(text, &[])
}

fn invocation_for(
    text: &str,
    subjects: &[Option<semantic_vocabulary::PackageKeyIdentity>],
) -> Checked<crate::lowering::Elaboration> {
    let typed = boundary_calls::typed(text);
    let entry = boundary_calls::entry(&typed);
    let prepared = crate::prepare_fixture(typed);
    crate::lowering::elaborate_for(
        prepared.trees(),
        crate::lowering::Compilation {
            calling: None,
            providers: None,

            declaration_metadata: &[],
            entries: &[entry],
            subjects,
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Invocation,
    )
}

fn consumer(actual: i64, requirement: &str) -> String {
    format!(
        r#"
{DOMAIN}
machine consume(handle: i64 in Classified) -> i64
requires {requirement}
ensures result != -1
{{
    handle as -Classified
}}
machine entry() -> i64 {{
    let handle: i64 in Classified = issue({actual});
    consume(handle)
}}
"#
    )
}

#[test]
fn an_explicit_carrier_lands_an_anonymous_literal_before_adding_a_domain() {
    let verdict = judge(invocation(
        r#"
domain i32::Positive requires self > 0;
machine entry() -> i32 ensures result == 5 {
    let five: i32 in Positive = 5 as i32 +Positive;
    five as -Positive
}
"#,
    ))
    .unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn explicit_domain_removal_keeps_the_call_precondition_and_value_fact() {
    let requirement = "(handle as -Classified) != 0";
    let accepted = judge(invocation(&consumer(7, requirement))).unwrap();
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "{accepted:?}"
    );

    // Zero satisfies Classified's predicate, but not consume's independent
    // nonzero precondition. The domain cannot establish that extra fact.
    let refused = judge(invocation(&consumer(0, requirement))).unwrap();
    assert!(
        matches!(refused, RouteVerdict::Rejected { ref unproved, .. }
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))),
        "{refused:?}"
    );
}

fn boundary_consumer(actual: i64) -> String {
    format!(
        r#"
{DOMAIN}
boundary trait Probe {{
    machine consume(handle: i64 in Classified) -> i64
    requires handle in Classified
    requires (handle as -Classified) != 0
    reaches none;
}}
machine entry() -> i64 {{ Probe::consume(issue({actual})) }}
"#
    )
}

#[test]
fn a_boundary_formal_keeps_its_domain_and_independent_requirement() {
    let elaboration = invocation(&boundary_consumer(7)).unwrap();
    let [boundary] = elaboration.module.interfaces.boundary_machines.as_slice() else {
        panic!("the source calls one qualified scalar boundary");
    };
    let [domain] = elaboration
        .module
        .types
        .scalar_qualifications
        .domains
        .as_slice()
    else {
        panic!("the source retains its one routed scalar domain");
    };
    let [required] = boundary.scalar_domain_requirements.as_slice() else {
        panic!("the boundary retains one exact scalar input domain");
    };
    assert_eq!(
        boundary.parameter_order,
        [terminal_psi::BoundaryParameterKind::Scalar]
    );
    assert_eq!(boundary.scalar_parameters, [domain.carrier]);
    assert_eq!(required.argument_index, 0);
    assert_eq!(required.domain, domain.id);
    assert!(boundary.structural_parameters.is_empty());
    assert!(boundary.requires.is_empty());
    assert!(boundary.normal_qualifications.is_empty());
    assert!(boundary.reference_outputs.is_empty());
    assert!(boundary.content_guarantees.is_empty());
    assert!(boundary.result_reference_regions.is_empty());
    assert!(boundary.program_local_root_introductions.is_empty());
    assert!(matches!(&boundary.result,
        terminal_psi::BoundaryMachineResult::Scalar(result) if result.qualifications.is_empty()));
    assert!(!boundary.scalar_requires.is_empty());
    // Membership validation precedes publication; the nonzero clause still
    // needs its own call proof, which the zero twin below cannot supply.
    terminal_semantics::scalar_qualifications::validate(&elaboration.module).unwrap();
    let accepted = judge(Ok(elaboration)).unwrap();
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "{accepted:?}"
    );
    let refused = judge(invocation(&boundary_consumer(0))).unwrap();
    assert!(
        matches!(refused, RouteVerdict::Rejected { ref unproved, .. }
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))),
        "{refused:?}"
    );
}

#[test]
fn a_borrowed_domain_postcondition_belongs_to_its_declared_place() {
    let source = r#"
public domain [u16; 2]::Terminated requires self[1] == 0u16;
public boundary trait Probe {
    machine read(other: @[u16; 2], path: @[u16; 2] in Terminated) -> i32
    ensures result >= 0i32 reaches none;
}
machine entry() -> i32 {
    let other: [u16; 2] = [1u16, 1u16];
    let path: [u16; 2] in Terminated = [1u16, 0u16] as +Terminated;
    Probe::read(@other, @path)
}
"#;
    let elaboration = invocation_for(source, &[None]).unwrap();
    let [boundary] = elaboration.module.interfaces.boundary_machines.as_slice() else {
        panic!("expected Probe::read")
    };
    let [other, path] = boundary.structural_parameters.as_slice() else {
        panic!("expected the two borrowed parameters")
    };
    let declaration = elaboration
        .static_schemas
        .iter()
        .flat_map(|schema| &schema.requirements)
        .find(|requirement| {
            Some(&requirement.declaration) == elaboration.boundaries.get(boundary.id)
        })
        .and_then(|requirement| requirement.signature.as_ref())
        .unwrap();
    declaration.validate_boundary_predicates(boundary).unwrap();
    assert_eq!(boundary.scalar_requires.len(), 1);
    assert_eq!(boundary.scalar_ensures.len(), 2);

    let mut wrong = boundary.clone();
    let replace_with = (other.place, Vec::new());
    let mut changes = 0;
    for postcondition in &mut wrong.scalar_ensures {
        let moved =
            terminal_semantics::substitution::substitute_proposition_structural_places_with(
                postcondition,
                &|id| (id == path.place).then_some(&replace_with),
            )
            .unwrap();
        if *postcondition != moved {
            *postcondition = moved;
            changes += 1;
        }
    }
    // The independent authored postcondition remains valid in the same account.
    assert_eq!(changes, 1);
    assert_eq!(
        declaration.validate_boundary_predicates(&wrong),
        Err("the declared normal-return predicates")
    );

    let mut missing = boundary.clone();
    missing.scalar_requires.clear();
    assert_eq!(
        declaration.validate_boundary_predicates(&missing),
        Err("the declared input predicates")
    );

    let mut extra = boundary.clone();
    extra
        .scalar_ensures
        .push(semantic_vocabulary::Proposition::Falsehood);
    assert_eq!(
        declaration.validate_boundary_predicates(&extra),
        Err("the declared normal-return predicates")
    );

    let mut wrong_mode = boundary.clone();
    wrong_mode.structural_parameters[1].access = terminal_psi::StructuralAccess::MutableBorrow;
    assert_eq!(
        declaration.validate_boundary_predicates(&wrong_mode),
        Err("the predicate's original parameter positions and borrow modes")
    );
}

#[test]
fn a_boundary_call_rejects_an_unqualified_actual_with_the_same_carrier() {
    let mut elaboration = invocation(&boundary_consumer(7)).unwrap();
    // Establish the original boundary call before testing its altered actual.
    let accepted = judge(Ok(elaboration.clone())).unwrap();
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "{accepted:?}"
    );
    let boundary = elaboration.module.interfaces.boundary_machines[0].id;
    let carrier = elaboration.module.interfaces.boundary_machines[0].scalar_parameters[0];
    let caller = elaboration
        .module
        .machines
        .iter_mut()
        .find(|machine| {
            machine.operations().any(|operation| {
                matches!(operation.kind,
                    terminal_psi::OperationKind::BoundaryCall { boundary: called, .. }
                    if called == boundary)
            })
        })
        .unwrap();
    let bare = caller
        .operations()
        .filter(|operation| {
            matches!(
                operation.kind,
                terminal_psi::OperationKind::IntegerConstant { .. }
            )
        })
        .filter_map(|operation| operation.result.scalar_ref())
        .find(|value| value.scalar_type == carrier && value.qualifications.is_empty())
        .unwrap()
        .id;
    let arguments = caller
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.operations)
        .find_map(|operation| match &mut operation.kind {
            terminal_psi::OperationKind::BoundaryCall {
                boundary: called,
                arguments,
                ..
            } if *called == boundary => Some(arguments),
            _ => None,
        })
        .unwrap();
    assert_eq!(arguments.len(), 1);
    assert_ne!(arguments[0], bare);
    arguments[0] = bare;

    let expected = "boundary scalar argument does not preserve its complete declared type";
    let refused =
        terminal_semantics::scalar_qualifications::validate(&elaboration.module).unwrap_err();
    assert!(
        matches!(&refused,
        terminal_semantics::scalar_qualifications::ScalarQualificationError::MalformedMachine { detail, .. }
        if *detail == expected),
        "{refused:?}"
    );
    let refused = judge(Ok(elaboration)).unwrap_err();
    assert_eq!(refused.reason, RefusalReason::ForeignIdentity);
    assert!(refused.detail.contains(expected), "{refused:?}");
}

#[test]
fn membership_of_another_formal_is_not_implied_by_a_qualified_formal() {
    let source = format!(
        r#"
{DOMAIN}
boundary trait Probe {{
    machine consume(handle: i64 in Classified, other: i64) -> i64
    requires other in Classified
    reaches none;
}}
machine forward(first: i64 in Classified, other: i64) -> i64
requires other in Classified
{{
    Probe::consume(first, other)
}}
machine entry() -> i64 {{ forward(issue(7), issue(0) as -Classified) }}
"#
    );
    let accepted = judge(invocation(&source)).unwrap();
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "{accepted:?}"
    );
    // Identical runtime value satisfies the arithmetic predicate. Only the
    // first of these paths went through the issuer for the second argument.
    let other = source.replace("issue(0) as -Classified", "0");
    assert_routed_input_violation(
        judge(invocation(&other)).unwrap(),
        &other,
        "forward(issue(7), 0)",
    );
}

/// Typing's error for a program that breaks a language rule.
fn typing_error(text: &str) -> String {
    boundary_calls::try_typed(text).unwrap_err().message
}

/// domains.md, "Operands": a builtin comparison takes unqualified operands
/// only, the same in `requires` as in executable code. The twins differ only
/// in the cast that removes the domain.
#[test]
fn a_bare_qualified_comparison_does_not_become_a_builtin_comparison() {
    let accepted = judge(invocation(&consumer(7, "(handle as -Classified) != 0"))).unwrap();
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "{accepted:?}"
    );
    assert_eq!(
        typing_error(&consumer(7, "handle != 0")),
        "builtin operator `!=` requires unqualified operands, but `handle` has type \
         `i64 in Classified` with no declared `!=`; strip the domain first, e.g. \
         `(handle as -Classified)`"
    );
}

#[test]
fn a_bare_qualified_operand_in_executable_code_needs_its_cast() {
    let source = |left, right| {
        format!(
            r#"
{DOMAIN}
machine farther(left: i64 in Classified, right: i64 in Classified) -> bool {{
    {left} > {right}
}}
machine entry() -> bool {{ farther(issue(8), issue(7)) }}
"#
        )
    };
    let accepted = judge(invocation(&source(
        "(left as -Classified)",
        "(right as -Classified)",
    )))
    .unwrap();
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "{accepted:?}"
    );
    assert_eq!(
        typing_error(&source("left", "(right as -Classified)")),
        "builtin operator `>` requires unqualified operands, but `left` has type \
         `i64 in Classified` with no declared `>`; strip the domain first, e.g. \
         `(left as -Classified)`"
    );
}

#[test]
fn a_removed_domain_can_be_restored_only_on_the_value_that_carried_it() {
    let source = |value| {
        format!(
            r#"
{DOMAIN}
machine rebuild(handle: i64 in Classified) -> i64 in Classified {{
    let plain: i64 = handle as -Classified;
    {value} as +Classified
}}
machine entry() -> i64 in Classified {{ rebuild(issue(7)) }}
"#
        )
    };
    let restored = judge(invocation(&source("plain"))).unwrap();
    assert!(
        matches!(restored, RouteVerdict::Accepted(_)),
        "{restored:?}"
    );

    let other = judge(invocation(&source("7"))).unwrap();
    let RouteVerdict::Rejected { violations, .. } = other else {
        panic!("a separate value must have its own establishment evidence: {other:?}");
    };
    assert!(
        violations.iter().any(|row| row
            .statement
            .contains("not one of the domain's establishment routes")
            && row.site.is_some()),
        "{violations:?}"
    );
}

#[test]
fn incoming_value_facts_never_replace_the_declared_domain_obligation() {
    let refused = judge(invocation(
        r#"
domain i64::Positive requires self > 0;
machine entry() -> i64 in Positive { 0 as +Positive }
"#,
    ))
    .unwrap();
    assert!(
        matches!(refused, RouteVerdict::Rejected { ref unproved, .. }
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::ArrivalInvariant { .. }))),
        "{refused:?}"
    );
}

#[test]
fn partial_removal_does_not_make_a_qualified_clause_operand_plain() {
    let refused = typing_error(&format!(
        r#"
{DOMAIN}
domain i64::Other;
machine consume(handle: i64 in Classified & Other)
requires (handle as -Classified =Other) != 0
{{}}
machine entry(handle: i64 in Classified & Other) {{
    consume(handle);
}}
"#
    ));
    assert!(
        refused.starts_with(
            "builtin operator `!=` requires unqualified operands, but `handle as -Classified"
        ) && refused.contains("has type `i64 in Other`")
            && refused.ends_with("as -Other)`"),
        "{refused}"
    );
}

#[test]
fn a_qualified_result_keeps_its_exact_input_equality_after_removal() {
    let source = |returned| {
        format!(
            r#"
{DOMAIN}
machine relay(handle: i64 in Classified, other: i64 in Classified) -> i64 in Classified
ensures (result as -Classified) == (handle as -Classified)
{{ {returned} }}
machine entry() -> i64 in Classified {{
    let handle: i64 in Classified = issue(7);
    let other: i64 in Classified = issue(8);
    relay(handle, other)
}}
"#
        )
    };
    let accepted = judge(invocation(&source("handle"))).unwrap();
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "{accepted:?}"
    );
    let refused = judge(invocation(&source("other"))).unwrap();
    assert!(
        matches!(refused, RouteVerdict::Rejected { ref unproved, .. }
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))),
        "{refused:?}"
    );
}

#[test]
fn a_qualified_record_field_keeps_its_fact_and_distinct_sibling() {
    let source = |canary| {
        format!(
            r#"
{DOMAIN}
data Packet {{ handle: i64 in Classified; canary: i64; }}
machine consume(packet: Packet) -> i64
requires (packet.handle as -Classified) != -1 && packet.canary == 13
ensures result != -1
{{ packet.handle as -Classified }}
machine entry() -> i64 {{
    let packet: Packet = Packet {{ handle: issue(7), canary: {canary} }};
    consume(packet)
}}
"#
        )
    };
    let accepted = judge(invocation(&source(13))).unwrap();
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "{accepted:?}"
    );
    let refused = judge(invocation(&source(14))).unwrap();
    assert!(
        matches!(refused, RouteVerdict::Rejected { ref unproved, .. }
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))),
        "{refused:?}"
    );

    // A retained field label cannot stand in for the default-domain clause
    // which protects its contents through construction and mutation.
    let mut erased = invocation(&source(13)).unwrap();
    for owner in &mut erased.module.types.structural_types {
        owner.requires.clear();
    }
    let refusal = judge(Ok(erased)).unwrap_err();
    assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
    assert!(
        refusal
            .detail
            .contains("scalar field's default domain lost its declared predicate"),
        "{refusal:?}"
    );
}

#[test]
fn an_exclusive_view_requires_authority_to_restore_an_issued_domain() {
    let source = |body: &str| {
        format!(
            r#"
use {{omega}}/language/core/memory/layout.omg;
use {{omega}}/language/core/types/reflect.omg as reflect;
domain [u16; 2]::Claimed access |layout|::IssuedBy<|reflect|::callable(authorized)>;
machine authorized(path: @mutable [u16; 2] in Claimed) -> [u16; 2] in Claimed {{
    (path as -Claimed)[0] = 0;
    [0, 0] as +Claimed
}}
machine entry(path: @mutable [u16; 2] in Claimed) {{ {body} }}
"#
        )
    };
    let verdict = judge(invocation(&source(
        "let result: [u16; 2] in Claimed = authorized(path);",
    )))
    .unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    let refused = invocation(&source("(path as -Claimed)[0] = 0;")).unwrap_err();
    assert_eq!(refused.reason, RefusalReason::Violation);
    assert!(
        refused
            .detail
            .contains("not one of the domain's establishment routes"),
        "{refused:?}"
    );
}

#[test]
fn a_mutable_reference_that_keeps_its_domain_checks_each_store() {
    let program = |value: u32| {
        format!(
            "domain u32::Small requires self <= 100u32;
        data Cell {{ value: u32 in Small; }}
        machine write(cell: @mutable Cell) {{
            let view: @mutable u32 in Small = @mutable cell.value as =Small;
            $view = {value}u32 as +Small;
        }}
        machine entry() {{
            mutable cell: Cell = Cell {{ value: 0u32 as +Small }};
            write(@mutable cell);
        }}"
        )
    };
    let at_limit = invocation(&program(100)).unwrap();
    assert!(
        !at_limit
            .module
            .types
            .scalar_qualifications
            .domains
            .is_empty()
            && at_limit
                .module
                .types
                .structural_types
                .iter()
                .any(|ty| matches!(
                    ty.shape,
                    terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
                ))
    );
    let accepted = judge(Ok(at_limit)).unwrap();
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "{accepted:?}"
    );
    let rejected = judge(invocation(&program(101))).unwrap();
    assert!(
        matches!(&rejected, RouteVerdict::Rejected { unproved, .. }
            if unproved.iter().any(|failure| matches!(failure.kind, ObligationKind::ArrivalInvariant { .. })
                && failure.statement.contains("domain `u32::Small` requires `self <= 100`"))),
        "{rejected:?}"
    );
}

#[test]
fn mutable_scalar_domain_removal_keeps_its_reference_type() {
    let text = format!(
        r#"
{DOMAIN}
machine clear(value: @mutable i64) {{ $value = 0; }}
machine borrow_remove(value: @mutable i64 in Classified) {{ clear(value as -Classified); }}
machine entry() {{
    mutable handle: i64 in Classified = issue(7);
    borrow_remove(@mutable handle);
}}
"#
    );
    let typed = boundary_calls::typed(&text);
    let cast = typed
        .expression_table
        .expression_entries()
        .find_map(|(_, node)| match node {
            crate::source_state::expression::ExpressionNode::Cast(cast)
                if cast.form.entry().is_some_and(|entry| {
                    entry.kind == language_core::cast_form::CastEntryKind::Remove
                }) && cast.result_type.is_valid()
                    && matches!(
                        typed.type_reference_table.type_reference(cast.result_type),
                        crate::source_state::types::TypeReferenceNode::Reference {
                            access: language_core::ReferenceAccess::Mutable,
                            ..
                        }
                    ) =>
            {
                Some(cast)
            }
            _ => None,
        })
        .expect("the reference removal is accounted");
    assert!(matches!(
        typed.type_reference_table.type_reference(cast.result_type),
        crate::source_state::types::TypeReferenceNode::Reference {
            access: language_core::ReferenceAccess::Mutable,
            ..
        }
    ));
    // Dropping a restricted scalar domain from a mutable reference and writing
    // through it without re-establishing Classified must be refused.
    let verdict = judge(invocation(&text));
    assert!(
        !matches!(verdict, Ok(RouteVerdict::Accepted(_))),
        "unrestored removal of Classified on a mutable scalar reference must not be accepted: {verdict:?}"
    );
}

#[test]
fn old_scalar_inputs_keep_their_qualification_until_an_admitted_cast() {
    let source = |guarantee, returned| {
        format!(
            r#"
{DOMAIN}
machine observe(handle: i64 in Classified) -> i64
ensures {guarantee}
{{ {returned} }}
machine entry() -> i64 {{ observe(issue(7)) }}
"#
        )
    };
    let guarantee = "result == (old(handle) as -Classified)";
    let accepted = judge(invocation(&source(guarantee, "handle as -Classified"))).unwrap();
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "{accepted:?}"
    );

    assert_eq!(
        typing_error(&source("result == old(handle)", "handle as -Classified")),
        "builtin operator `==` requires unqualified operands, but `old(handle)` has type \
         `i64 in Classified` with no declared `==`; strip the domain first, e.g. \
         `(old(handle) as -Classified)`"
    );

    let wrong_value = judge(invocation(&source(guarantee, "0"))).unwrap();
    assert!(
        matches!(wrong_value, RouteVerdict::Rejected { ref unproved, .. }
        if unproved.iter().any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))),
        "{wrong_value:?}"
    );
}

/// A domain's predicates over an array or record formal are that formal's
/// entry clauses, exactly as `requires path[7] == 0` written on the machine
/// would be: the body may use them, and a predicate that says something else
/// proves nothing about the element it does not name.
#[test]
fn a_data_formal_in_a_predicated_domain_assumes_its_predicates() {
    let terminated = |element: u32| {
        format!(
            r#"
domain [u16; 8]::Terminated requires self[{element}] == 0;
machine entry(path: @[u16; 8] in Terminated) -> u16
ensures result == 0
{{
    (path as -Terminated)[7]
}}
"#
        )
    };
    let accepted = judge(invocation(&terminated(7))).unwrap();
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "{accepted:?}"
    );
    let elsewhere = judge(invocation(&terminated(6))).unwrap();
    assert!(
        matches!(elsewhere, RouteVerdict::Rejected { ref unproved, .. }
        if unproved.iter().any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))),
        "{elsewhere:?}"
    );

    let ordered = judge(invocation(
        r#"
data Span { low: u32; high: u32; }
domain Span::Ordered requires self.low <= self.high;
machine entry(span: Span in Ordered) -> u32
ensures result <= span.high
{
    span.low
}
"#,
    ))
    .unwrap();
    assert!(matches!(ordered, RouteVerdict::Accepted(_)), "{ordered:?}");
}

/// A declared borrowed domain contributes its predicates again at normal
/// handback, including when the incoming reference permits mutation.
#[test]
fn a_mutably_borrowed_data_formal_keeps_its_domain_at_handback() {
    let source = r#"
domain [u16; 8]::Terminated requires self[7] == 0;
machine entry(path: @mutable [u16; 8] in Terminated) -> u16 { (path as -Terminated)[7] }
"#;
    let verdict = judge(invocation(source)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    let preserving = source.replace(
        "{ (path as -Terminated)[7] }",
        "{ (path as -Terminated)[7] = 0; (path as -Terminated)[7] }",
    );
    let verdict = judge(invocation(&preserving)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    let invalid = preserving.replace(
        "(path as -Terminated)[7] = 0",
        "(path as -Terminated)[7] = 1",
    );
    let elaboration = invocation(&invalid).unwrap();
    assert!(elaboration.tables.machines.iter().any(|(_, tables)| {
        tables
            .obligations
            .iter()
            .any(|(_, row)| matches!(row.kind, ObligationKind::DataDomain { .. }))
    }));
    let verdict = judge(Ok(elaboration)).unwrap();
    assert!(
        matches!(verdict, RouteVerdict::Rejected {
        ref formations, ref violations, ref unproved, ref unestablished,
        ref conflicts, ref exceeded,
    } if formations.is_empty() && violations.is_empty() && conflicts.is_empty()
        && exceeded.is_empty()
        && (unproved.iter().any(|failure|
            matches!(failure.kind, ObligationKind::DataDomain { .. }))
            || !unestablished.is_empty())),
        "the changed byte must fail restoration of the declared domain: {verdict:?}"
    );
}

#[test]
fn a_mutable_field_view_restores_its_domain_and_preserves_neighbors() {
    let source = r#"
domain [u16; 8]::Terminated requires self[7] == 0;
data Packet {
    before: u16;
    bytes: [u16; 8] in Terminated;
    after: u16;
}
machine entry(packet: @mutable Packet)
requires packet.before == 11 && packet.after == 37
ensures packet.before == 11 && packet.after == 37
{
    (@mutable packet.bytes as -Terminated)[7] = 0;
}
"#;
    let verdict = judge(invocation(source)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    let invalid = source.replace("[7] = 0", "[7] = 1");
    let verdict = judge(invocation(&invalid)).unwrap();
    assert!(
        !matches!(verdict, RouteVerdict::Accepted(_)),
        "the changed field was accepted without restoring Terminated"
    );
    assert!(
        matches!(verdict, RouteVerdict::Rejected {
            ref formations, ref violations, ref unproved, ref unestablished,
            ref conflicts, ref exceeded,
        } if formations.is_empty() && violations.is_empty() && conflicts.is_empty()
            && exceeded.is_empty()
            && (unproved.iter().any(|failure|
                matches!(failure.kind, ObligationKind::DataDomain { .. }))
                || !unestablished.is_empty())),
        "the changed field must fail restoration of Terminated: {verdict:?}"
    );
}

#[test]
fn a_plain_mutable_view_can_read_temporary_contents_before_restoration() {
    let source = r#"
domain [u16; 8]::Terminated requires self[7] == 0;
data Packet { before: u16; bytes: [u16; 8] in Terminated; after: u16; }
machine entry(packet: @mutable Packet) -> u16
requires packet.before == 11 && packet.after == 37
ensures result == 1 && packet.before == 11 && packet.after == 37
{
    let view: @mutable [u16; 8] = @mutable packet.bytes as -Terminated;
    view[7] = 1;
    let seen: u16 = view[7];
    view[7] = 0;
    seen
}
"#;
    let verdict = judge(invocation(source)).unwrap();
    assert!(
        matches!(verdict, RouteVerdict::Accepted(_)),
        "a plain view may read its temporary contents and restore Terminated before handback: {verdict:?}"
    );
}

#[test]
fn a_whole_replacement_through_a_plain_view_restores_the_lenders_domain() {
    let source = |last: u16| {
        format!(
            r#"
domain [u16; 8]::Terminated requires self[7] == 0;
data Packet {{ before: u16; bytes: [u16; 8] in Terminated; after: u16; }}
machine entry(packet: @mutable Packet)
requires packet.before == 11 && packet.after == 37
ensures packet.before == 11 && packet.after == 37
{{
    let view: @mutable [u16; 8] = @mutable packet.bytes as -Terminated;
    $view = [0, 0, 0, 0, 0, 0, 0, {last}];
}}
"#
        )
    };
    let verdict = judge(invocation(&source(0))).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    let verdict = judge(invocation(&source(1))).unwrap();
    assert!(
        !matches!(verdict, RouteVerdict::Accepted(_)),
        "whole replacement was accepted without restoring Terminated"
    );
    assert!(
        matches!(verdict, RouteVerdict::Rejected {
        ref formations, ref violations, ref unproved, ref unestablished,
        ref conflicts, ref exceeded,
    } if formations.is_empty() && violations.is_empty() && conflicts.is_empty()
        && exceeded.is_empty() && unestablished.is_empty()
        && unproved.iter().any(|failure| matches!(failure.kind, ObligationKind::DataDomain { .. }))),
        "the changed replacement must fail the lender's Terminated clause: {verdict:?}"
    );
}

/// A record's own `requires` may remove a field's domain to compare it,
/// exactly as a machine's clause does (domains.md, "Operands": a qualified
/// operand "is cast first"). The cast's operand is the field, typed at the
/// type the record declares for it, and the clause is the record's
/// invariant: a reader of the field may rely on it.
#[test]
fn a_record_clause_casts_its_own_qualified_field() {
    let source = |bound: i64| {
        format!(
            r#"
domain i64::Handle requires self != -1;
data Opened
requires (root as -Handle) != {bound}
{{
    root: i64 in Handle;
}}
machine entry(opened: Opened) -> i64
ensures result != 0
{{
    opened.root as -Handle
}}
"#
        )
    };
    let accepted = judge(invocation(&source(0))).unwrap();
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "{accepted:?}"
    );
    let elsewhere = judge(invocation(&source(5))).unwrap();
    assert!(
        matches!(elsewhere, RouteVerdict::Rejected { ref unproved, .. }
        if unproved.iter().any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))),
        "{elsewhere:?}"
    );
}

/// A field that is a shared reference carries the domain of what it lends:
/// `buffer: @'s [u16; 4] in Terminated` owes `self.buffer[3] == 0`, a fact
/// about the referent, read through one `Referent` step. A shared referent
/// cannot change while it is lent, so the fact holds while the record does.
#[test]
fn a_record_clause_reads_through_a_stored_shared_reference() {
    let source = |element: u32| {
        format!(
            r#"
domain [u16; 4]::Terminated requires self[{element}] == 0;
data Named<'s> {{ buffer: @'s [u16; 4] in Terminated; }}
machine entry(named: @Named) -> u16
ensures result == 0
{{
    (named.buffer as -Terminated)[3]
}}
"#
        )
    };
    let accepted = judge(invocation(&source(3))).unwrap();
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "{accepted:?}"
    );
    let elsewhere = judge(invocation(&source(2))).unwrap();
    assert!(
        matches!(elsewhere, RouteVerdict::Rejected { ref unproved, .. }
        if unproved.iter().any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))),
        "{elsewhere:?}"
    );
}

/// Building such a record establishes the domain on the lent array:
/// `@text as +Terminated` lends `text` and owes `text[3] == 0` on the edge
/// into the block the cast continues in (domains.md, "Domain-only casts":
/// "Has predicates | Prove them for this value."). The array's last element
/// decides it: 0 proves it, 5 leaves the establishment unproved.
#[test]
fn a_stored_referents_domain_is_established_by_its_proved_cast() {
    let source = |last: u16| {
        format!(
            r#"
domain [u16; 4]::Terminated requires self[3] == 0;
data Named<'s> {{ buffer: @'s [u16; 4] in Terminated; }}
machine last(named: @Named) -> u16 ensures result == 0 {{ (named.buffer as -Terminated)[3] }}
machine entry() -> u16 {{
    let text: [u16; 4] = [7, 8, 9, {last}];
    let named: Named = Named {{ buffer: @text as +Terminated }};
    last(@named)
}}
"#
        )
    };
    let accepted = judge(invocation(&source(0))).unwrap();
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "{accepted:?}"
    );
    let unproved = judge(invocation(&source(5))).unwrap();
    assert!(
        matches!(unproved, RouteVerdict::Rejected { ref unproved, .. }
        if unproved.iter().any(|row| matches!(row.kind, ObligationKind::ArrivalInvariant { .. }))),
        "{unproved:?}"
    );
}

#[test]
fn a_joined_array_read_needs_the_termination_fact_from_each_reference() {
    let source = r#"
domain [u16; 4]::Terminated requires self[3] == 0;
data Name<'s> { words: @'s [u16; 4] in Terminated; }
data Attributes<'s> { name: @'s Name<'s>; }
machine final_word(word: u16) -> u16 requires word == 0 { word }
machine entry<'s>(a: @Attributes<'s>, other: @'s [u16; 4] in Terminated, pick: bool) -> u16 {
    let selected: @'s [u16; 4] = match pick {
        true -> a.name.words as -Terminated,
        false -> other as -Terminated
    };
    final_word(selected[3])
}"#;
    let accepted = judge(invocation(source)).unwrap();
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "{accepted:?}"
    );

    let mixed = source
        .replace("other: @'s [u16; 4] in Terminated", "other: @'s [u16; 4]")
        .replace("false -> other as -Terminated", "false -> other");
    let refused = judge(invocation(&mixed)).unwrap();
    assert!(
        matches!(&refused, RouteVerdict::Rejected { unproved, .. }
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))),
        "{refused:?}"
    );
}

/// The same cast on the array itself: `text as +Terminated` owes
/// `text[3] == 0` on the edge into the block the cast continues in, and the
/// formal in the domain then knows it.
#[test]
fn an_arrays_domain_is_established_by_its_proved_cast() {
    let source = |last: u16| {
        format!(
            r#"
domain [u16; 4]::Terminated requires self[3] == 0;
machine last(text: [u16; 4] in Terminated) -> u16 ensures result == 0 {{
    let plain: [u16; 4] = text as -Terminated;
    plain[3]
}}
machine entry() -> u16 {{
    let text: [u16; 4] = [7, 8, 9, {last}];
    last(text as +Terminated)
}}
"#
        )
    };
    let accepted = judge(invocation(&source(0))).unwrap();
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "{accepted:?}"
    );
    let unproved = judge(invocation(&source(5))).unwrap();
    assert!(
        matches!(unproved, RouteVerdict::Rejected { ref unproved, .. }
        if unproved.iter().any(|row| matches!(row.kind, ObligationKind::ArrivalInvariant { .. }))),
        "{unproved:?}"
    );
}

#[test]
fn a_write_through_a_borrowed_array_element_restores_its_record_invariant() {
    let source = r#"
data Room [copy] requires used <= 16 { used: u64; }
data Level { rooms: [Room; 16]; }
machine entry(level: @mutable Level, index: u64)
requires index < 16
{
    let room: @mutable Room = @mutable level.rooms[index];
    room.used = 5;
}
"#;
    let verdict = judge(invocation(source)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    let violates = source.replace("room.used = 5", "room.used = 17");
    let verdict = judge(invocation(&violates)).unwrap();
    assert!(
        matches!(verdict, RouteVerdict::Rejected { ref unproved, .. }
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::DataDomain { .. }))),
        "writing through the element reference must preserve its record invariant: {verdict:?}"
    );
    let other_cell = source.replace(
        "requires index < 16",
        "requires index < 16\nensures level.rooms[0].used == 5",
    );
    let verdict = judge(invocation(&other_cell)).unwrap();
    assert!(
        matches!(verdict, RouteVerdict::Rejected { ref unproved, .. }
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))),
        "writing a selected cell must not supply a different cell's contents: {verdict:?}"
    );
}

#[test]
fn a_variable_byte_index_keeps_its_type_and_restoration_obligation() {
    let source = r#"
use {omega}/language/core/numeric/numeric_policy.omg;
domain [u8; 8]::Terminated requires self[7] == 0;
data Packet { before: u8; bytes: [u8; 8] in Terminated; index: i32 in |numeric_policy|::Wrapping; after: u8; }
machine entry(packet: @mutable Packet)
requires packet.before == 11 && packet.after == 37 && (packet.index as - |numeric_policy|::Wrapping) == 7i32
ensures packet.before == 11 && packet.after == 37
{
    (@mutable packet.bytes as -Terminated)[packet.index as - |numeric_policy|::Wrapping] = 0;
}
"#;
    let verdict = judged_invocation(source);
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    let invalid = source.replace("] = 0", "] = 1");
    let verdict = judged_invocation(&invalid);
    assert!(
        matches!(verdict, RouteVerdict::Rejected {
        ref formations, ref violations, ref unproved, ref unestablished,
        ref conflicts, ref exceeded,
    } if formations.is_empty() && violations.is_empty() && conflicts.is_empty()
        && exceeded.is_empty()
        && (unproved.iter().any(|failure| matches!(failure.kind, ObligationKind::DataDomain { .. }))
            || !unestablished.is_empty())),
        "the changed byte must fail restoration: {verdict:?}"
    );
}

#[test]
fn a_bare_byte_range_borrows_its_array_reference() {
    let source = r#"
domain [u8; 8]::Terminated requires self[7] == 0;
data Packet { bytes: [u8; 8] in Terminated; }
machine observe(bytes: @[u8]) requires bytes.length == 8u64 {}
machine entry(packet: @Packet) {
    observe((@packet.bytes as -Terminated)[..]);
}
"#;
    let verdict = judge(invocation(source)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    let wrong_extent = source.replace("bytes.length == 8u64", "bytes.length == 9u64");
    let verdict = judge(invocation(&wrong_extent)).unwrap();
    assert!(
        matches!(verdict, RouteVerdict::Rejected { ref unproved, .. }
        if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))),
        "the array view must keep its actual extent: {verdict:?}"
    );
}

#[test]
fn fresh_buffer_views_end_before_the_next_loop_iteration() {
    let source = r#"
domain [u8; 8]::Terminated requires self[7] == 0;
data Packet { bytes: [u8; 8] in Terminated; }
machine observe(bytes: @[u8]) requires bytes.length == 8u64 {}
machine entry(packet: @mutable Packet, again: bool) terminates? {
    transition { _ -> blocks? cycle(packet, again) }
    machine cycle(packet: @mutable Packet, again: bool) terminates? {
        (@mutable packet.bytes as -Terminated)[7] = 0;
        observe((@packet.bytes as -Terminated)[..]);
        transition again {
            true -> blocks? cycle(packet, false),
            _ -> blocks? done(packet)
        }
    }
    machine done(packet: @mutable Packet) {}
}
"#;
    let verdict = judge(invocation(source)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

const CYCLIC_BYTE_WRITE: &str = r#"
use {omega}/language/core/numeric/numeric_policy.omg;
domain [u8; 8]::Terminated requires self[7] == 0;
data Packet { bytes: [u8; 8] in Terminated; index: i32 in |numeric_policy|::Wrapping; }
machine observe(bytes: @[u8]) requires bytes.length == 8u64 {}
machine entry(packet: @mutable Packet, again: bool) terminates? {
    transition { _ -> blocks? cycle(packet, again) }
    machine cycle(packet: @mutable Packet, again: bool) terminates? {
        transition (packet.index as - |numeric_policy|::Wrapping) == 7i32 {
            true -> blocks? write(packet, again),
            _ -> blocks? done(packet)
        }
    }
    machine write(packet: @mutable Packet, again: bool) terminates? {
        (@mutable packet.bytes as -Terminated)[packet.index as - |numeric_policy|::Wrapping] = 0;
        observe((@packet.bytes as -Terminated)[..]);
        transition again {
            true -> blocks? cycle(packet, false),
            _ -> blocks? done(packet)
        }
    }
    machine done(packet: @mutable Packet) {}
}
"#;

#[test]
fn a_view_used_after_a_cyclic_byte_write_keeps_its_loan() {
    let source = CYCLIC_BYTE_WRITE;
    let retained = source.replace(
        "        (@mutable packet.bytes as -Terminated)[packet.index as - |numeric_policy|::Wrapping] = 0;",
        "        let held: @[u8] = (@packet.bytes as -Terminated)[..];\n        (@mutable packet.bytes as -Terminated)[packet.index as - |numeric_policy|::Wrapping] = 0;",
    ).replace("observe((@packet.bytes as -Terminated)[..]);", "observe(held);");
    let verdict = judged_invocation(&retained);
    assert!(
        matches!(verdict, RouteVerdict::Rejected { ref conflicts, .. }
        if conflicts.iter().any(|row| row.conflict == crate::LoanConflict::ExclusiveAndShared)),
        "a prior view used after the write must keep its loan: {verdict:?}"
    );
}

#[test]
fn a_scalar_cast_must_establish_each_required_membership_on_its_own_arrival() {
    let text = "domain u16::Stored requires self > 0u16;
                data Kept = u16 in Stored;
                domain Kept::Side;
                machine entry() -> Kept in Side { 7u16 as +Side +Stored }";
    let elaboration = invocation(text).unwrap();
    let mut missing = elaboration.clone();
    let catalog = &mut missing.module.types.scalar_qualifications;
    let stored = catalog
        .domains
        .iter()
        .find(|domain| domain.predicate.is_some())
        .unwrap()
        .id;
    let before = catalog.returns.len();
    catalog.returns.retain(|row| row.domain != stored);
    assert_eq!(before - catalog.returns.len(), 1);
    let refusal = judge(Ok(missing)).unwrap_err();
    assert!(
        refusal.detail.contains("checked establishment completion"),
        "{refusal:?}"
    );
    assert!(matches!(
        judge(Ok(elaboration)).unwrap(),
        RouteVerdict::Accepted(_)
    ));
}

#[test]
fn literal_arms_over_a_policy_qualified_subject_compare_their_carrier_values() {
    // A scalar value pattern tests `subject == literal`. Over `i32 in
    // Wrapping` that test calls the generic `Wrapping::eq_plain_right<T>`,
    // which preparation must apply as it applies the same comparison written
    // in a guard. The arms then check like any transition: the result
    // contract holds, and an arm value outside it fails.
    let source = r#"
use {omega}/language/core/numeric/numeric_policy.omg;
machine entry(value: i32 in |numeric_policy|::Wrapping) -> i32
ensures result == 10i32 || result == 20i32
{
    transition value {
        1 -> 10,
        _ -> 20
    }
}
"#;
    let verdict = judged_invocation(source);
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    let verdict = judged_invocation(&source.replace("1 -> 10", "1 -> 11"));
    assert!(
        matches!(verdict, RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()),
        "an arm value outside the contract must fail it: {verdict:?}"
    );
}

/// A named constant is a value, so a contract can test its membership
/// (`requires LEVEL in Small`) the way it tests a parameter's. A constant
/// outside the domain fails the call requirement, and a constant on another
/// carrier is rejected as ill-formed.
#[test]
fn a_contract_tests_a_named_constants_membership() {
    let source = |carrier, value| {
        format!(
            "domain u16::Small requires self <= 10;
             const LEVEL: {carrier} = {value};
             machine headroom() -> {carrier} requires LEVEL in Small {{ 10 - LEVEL }}
             machine entry() {{ let left: {carrier} = headroom(); }}"
        )
    };
    let accepted = judge(invocation(&source("u16", 7))).unwrap();
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "{accepted:?}"
    );
    let out_of_domain = judge(invocation(&source("u16", 11))).unwrap();
    assert!(
        matches!(out_of_domain, RouteVerdict::Rejected { ref unproved, .. }
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))),
        "a constant outside Small must fail headroom's requirement: {out_of_domain:?}"
    );
    let other_carrier = invocation(&source("u8", 7)).map(|_| ()).unwrap_err();
    assert!(
        other_carrier
            .detail
            .contains("uses a domain declared on another carrier `u16`"),
        "{other_carrier:?}"
    );
}

/// A domain declared on an arithmetic-policy-qualified carrier (such as
/// `u32 in Wrapping`) admits values carrying that policy and rejects values
/// that omit the policy, carry a different policy, or strip the policy while
/// retaining the domain.
#[test]
fn a_domain_on_an_arithmetic_policy_carrier_requires_that_policy() {
    let positive = "
use {omega}/language/core/numeric/numeric_policy.omg;
data WrapU32 = u32 in |numeric_policy|::Wrapping;
domain WrapU32::Marked;

machine consume(value: WrapU32 in Marked) -> u32 {
    value as -Marked - |numeric_policy|::Wrapping
}

machine entry() -> u32 {
    let wrapped: WrapU32 = 7u32 as + |numeric_policy|::Wrapping;
    let marked: WrapU32 in Marked = wrapped as = |numeric_policy|::Wrapping +Marked;
    consume(marked)
}
";
    let typed = boundary_calls::typed(positive);
    let entry = boundary_calls::entry(&typed);
    let prepared = crate::prepare_fixture(typed);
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
        terminal_codec::TerminalPublication::Portable,
    )
    .expect("a domain on a Wrapping-qualified carrier must lower");
    let verdict = crate::tests::entryless::whole_subject_result(crate::judge_compilation(
        compilation.program,
    ))
    .unwrap();
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("a domain on a Wrapping-qualified carrier must be accepted: {verdict:?}");
    };
    let bytes = terminal_codec::encode_module(&accepted.elaboration.module).unwrap();
    let received = terminal_codec::decode_module(&bytes).unwrap();
    terminal_codec::sealing::prepare_received_execution(&received).unwrap();

    let reject_message = |source: &str| match boundary_calls::try_typed(source) {
        Err(diagnostic) => diagnostic.message,
        Ok(typed) => {
            let entry = boundary_calls::entry(&typed);
            let prepared = crate::prepare_fixture(typed);
            match crate::lowering::prepare_compilation(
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
            ) {
                Err(diagnostics) => diagnostics
                    .into_iter()
                    .map(|diagnostic| diagnostic.message)
                    .collect::<Vec<_>>()
                    .join("; "),
                Ok(compilation) => {
                    let verdict = crate::tests::entryless::whole_subject_result(
                        crate::judge_compilation(compilation.program),
                    )
                    .unwrap();
                    match verdict {
                        RouteVerdict::Rejected { violations, .. } if !violations.is_empty() => {
                            violations
                                .into_iter()
                                .map(|violation| violation.statement)
                                .collect::<Vec<_>>()
                                .join("; ")
                        }
                        other => panic!("expected policy refusal, got {other:?}"),
                    }
                }
            }
        }
    };

    let missing_policy = "
use {omega}/language/core/numeric/numeric_policy.omg;
data WrapU32 = u32 in |numeric_policy|::Wrapping;
domain WrapU32::Marked;

machine entry() -> u32 in Marked {
    7u32 as +Marked
}
";
    let missing_err = reject_message(missing_policy);
    assert!(
        missing_err.contains("requires the `Wrapping` arithmetic policy")
            || missing_err.contains("requires membership in `Wrapping`"),
        "{missing_err}"
    );

    let wrong_policy = "
use {omega}/language/core/numeric/numeric_policy.omg;
data WrapU32 = u32 in |numeric_policy|::Wrapping;
domain WrapU32::Marked;

machine entry() -> u32 in |numeric_policy|::Saturating & Marked {
    (7u32 as + |numeric_policy|::Saturating) as = |numeric_policy|::Saturating +Marked
}
";
    let wrong_err = reject_message(wrong_policy);
    assert!(
        wrong_err.contains("requires the `Wrapping` arithmetic policy")
            || wrong_err.contains("requires membership in `Wrapping`"),
        "{wrong_err}"
    );

    let stripped_policy = "
use {omega}/language/core/numeric/numeric_policy.omg;
data WrapU32 = u32 in |numeric_policy|::Wrapping;
domain WrapU32::Marked;

machine entry() -> u32 in Marked {
    let marked: WrapU32 in Marked =
        (7u32 as + |numeric_policy|::Wrapping) as = |numeric_policy|::Wrapping +Marked;
    marked as - |numeric_policy|::Wrapping =Marked
}
";
    let stripped_err = reject_message(stripped_policy);
    assert!(
        stripped_err.contains("requires the `Wrapping` arithmetic policy")
            || stripped_err.contains("requires membership in `Wrapping`"),
        "{stripped_err}"
    );
}

/// A predicated domain declared on an arithmetic-policy-qualified carrier
/// gives `self` that carrier's qualification inside its `requires` clause, so
/// casts like `(self as - |numeric_policy|::Wrapping) != 0u32` establish and
/// transport the predicate and reject values that violate it.
#[test]
fn a_predicated_domain_on_an_arithmetic_policy_carrier_keeps_self_qualification() {
    let positive = "
use {omega}/language/core/numeric/numeric_policy.omg;
data WrapU32 = u32 in |numeric_policy|::Wrapping;
domain WrapU32::NonZeroWrap requires (self as - |numeric_policy|::Wrapping) != 0u32;

machine consume(value: WrapU32 in NonZeroWrap) -> u32
ensures result != 0u32 {
    value as -NonZeroWrap - |numeric_policy|::Wrapping
}

machine entry() -> u32 {
    let wrapped: WrapU32 = 7u32 as + |numeric_policy|::Wrapping;
    let non_zero: WrapU32 in NonZeroWrap = wrapped as = |numeric_policy|::Wrapping +NonZeroWrap;
    consume(non_zero)
}
";
    let typed = boundary_calls::typed(positive);
    let entry = boundary_calls::entry(&typed);
    let prepared = crate::prepare_fixture(typed);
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
        terminal_codec::TerminalPublication::Portable,
    )
    .expect("predicated domain on a Wrapping-qualified carrier must lower");
    let verdict = crate::tests::entryless::whole_subject_result(crate::judge_compilation(
        compilation.program,
    ))
    .unwrap();
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("predicated domain on a Wrapping-qualified carrier must be accepted: {verdict:?}");
    };
    let bytes = terminal_codec::encode_module(&accepted.elaboration.module).unwrap();
    let received = terminal_codec::decode_module(&bytes).unwrap();
    terminal_codec::sealing::prepare_received_execution(&received).unwrap();

    let zero_violates_predicate = positive.replace("7u32", "0u32");
    let rejected = judged_invocation(&zero_violates_predicate);
    assert!(
        matches!(rejected, RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()),
        "zero must fail NonZeroWrap's predicate: {rejected:?}"
    );
}

#[test]
fn computed_integer_width_rejects_qualified_u64_carrier() {
    let positive = "
use {omega}/language/core/numeric/numeric_policy.omg;
machine width() -> u64
ensures result == 16u64 {
    16u64
}

machine entry<const Extra: u64>(value: u<width()>) -> u<width()>
requires Extra <= 16u64 {
    value
}
";
    let typed = boundary_calls::typed(positive);
    let entry = boundary_calls::entry(&typed);
    let elaborated = crate::lowering::elaborate_generic(&typed, entry)
        .expect("plain u64 static call in computed integer width must elaborate");
    let verdict = judge(Ok(elaborated)).expect("source has a valid reconstruction");
    assert!(
        matches!(verdict, RouteVerdict::Accepted(_)),
        "plain u64 static call in computed integer width must be accepted: {verdict:?}"
    );

    for width_expr in ["width()", "width() + Extra"] {
        let qualified_width = format!(
            "
use {{omega}}/language/core/numeric/numeric_policy.omg;
machine width() -> u64 in |numeric_policy|::Wrapping {{
    16u64 as + |numeric_policy|::Wrapping
}}

machine entry<const Extra: u64>(value: u<{width_expr}>) -> u<{width_expr}>
requires Extra <= 16u64 {{
    value
}}
"
        );
        let typed = boundary_calls::typed(&qualified_width);
        let entry = boundary_calls::entry(&typed);
        let refusal = crate::lowering::elaborate_generic(&typed, entry)
            .expect_err("Wrapping-qualified u64 in computed integer width must be rejected");
        assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::Violation,
            "Wrapping-qualified u64 in `{width_expr}` must reject as a Violation: {refusal:?}"
        );
    }
}

#[test]
fn predicate_called_in_clause_rejects_domain_qualified_boolean_result() {
    let positive = "
domain bool::Flag;

machine is_positive(x: u64) -> bool {
    x > 0u64
}

machine entry(x: u64) -> u64
requires is_positive(x)
ensures result > 0u64 {
    x
}
";
    assert!(
        matches!(judged_invocation(positive), RouteVerdict::Accepted(_)),
        "plain bool predicate in clause must be accepted"
    );

    let qualified_bool = "
domain bool::Flag;

machine is_positive(x: u64) -> bool in Flag {
    (x > 0u64) as +Flag
}

machine entry(x: u64) -> u64
requires is_positive(x)
ensures result > 0u64 {
    x
}
";
    let rejected = judged_invocation(qualified_bool);
    assert!(
        matches!(rejected, RouteVerdict::Rejected { ref violations, .. } if !violations.is_empty()),
        "domain-qualified bool predicate in clause must reject as a Violation: {rejected:?}"
    );
}

#[test]
fn declared_measure_body_rejects_qualified_scalar_mismatch() {
    let positive = "
use {omega}/language/core/numeric/numeric_policy.omg;
measure countdown(n: u64) -> u64 { n }

machine entry(n: u64) -> u64
terminates by n -> countdown {
    match n {
        0u64 -> 0u64,
        _ -> entry(n - 1u64),
    }
}
";
    assert!(
        matches!(judged_invocation(positive), RouteVerdict::Accepted(_)),
        "declared measure returning plain u64 must be accepted"
    );

    let qualified_body = "
use {omega}/language/core/numeric/numeric_policy.omg;
measure countdown(n: u64 in |numeric_policy|::Wrapping) -> u64 { n }

machine entry(n: u64 in |numeric_policy|::Wrapping) -> u64
terminates by n -> countdown {
    let plain: u64 = n as - |numeric_policy|::Wrapping;
    match plain {
        0u64 -> 0u64,
        _ -> entry((plain - 1u64) as + |numeric_policy|::Wrapping),
    }
}
";
    let rejected = judged_invocation(qualified_body);
    assert!(
        matches!(
            rejected,
            RouteVerdict::Rejected { ref violations, .. }
                if violations.iter().any(|v| v.statement.contains("declared measure body does not match"))
        ),
        "declared measure body returning Wrapping u64 for plain u64 result must reject as a Violation: {rejected:?}"
    );
}

#[test]
fn computed_array_length_rejects_qualified_integer_carrier() {
    let positive = "
use {omega}/language/core/numeric/numeric_policy.omg;
machine extent() -> u64
ensures result == 4u64 {
    4u64
}

machine entry<const Extra: u64>(buf: @[u8; extent()]) -> u64
requires Extra <= 4u64 {
    buf.length
}
";
    let typed = boundary_calls::typed(positive);
    let entry = boundary_calls::entry(&typed);
    let elaborated = crate::lowering::elaborate_generic(&typed, entry)
        .expect("plain u64 static call in computed array length must elaborate");
    let verdict = judge(Ok(elaborated)).expect("source has a valid reconstruction");
    assert!(
        matches!(verdict, RouteVerdict::Accepted(_)),
        "plain u64 static call in computed array length must be accepted: {verdict:?}"
    );

    let qualified_extent = "
use {omega}/language/core/numeric/numeric_policy.omg;
machine extent() -> u64 in |numeric_policy|::Wrapping {
    4u64 as + |numeric_policy|::Wrapping
}

machine entry<const Extra: u64>(buf: @[u8; extent()]) -> u64
requires Extra <= 4u64 {
    buf.length
}
";
    let typed = boundary_calls::typed(qualified_extent);
    let entry = boundary_calls::entry(&typed);
    let refusal = crate::lowering::elaborate_generic(&typed, entry)
        .expect_err("Wrapping-qualified u64 in computed array length must be rejected");
    assert_eq!(
        refusal.reason,
        terminal_check_tables::RefusalReason::Violation,
        "Wrapping-qualified u64 in computed array length must reject as a Violation: {refusal:?}"
    );
}

#[test]
fn fixed_array_and_contract_indexing_reject_qualified_and_non_integer_indices() {
    let positive = "
domain u64::Slot requires self < 4u64;

machine entry(buf: @[u8; 4], i: u64 in Slot) -> u8
requires buf[i as -Slot] == 7u8 {
    buf[i as -Slot]
}
";
    let accepted = judged_invocation(positive);
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "plain fixed-integer index via explicit cast must be accepted in contract and body: {accepted:?}"
    );

    let qualified_body_index = "
domain u64::Slot requires self < 4u64;

machine entry(buf: @[u8; 4], i: u64 in Slot) -> u8
requires buf[i as -Slot] == 7u8 {
    buf[i]
}
";
    let rejected = judged_invocation(qualified_body_index);
    assert!(
        matches!(
            rejected,
            RouteVerdict::Rejected { ref violations, .. }
                if violations.iter().any(|v| v.statement.contains("array index is not a plain fixed integer"))
        ),
        "qualified u64 index in executable fixed-array indexing must reject as a Violation: {rejected:?}"
    );

    let qualified_contract_index = "
domain u64::Slot requires self < 4u64;

machine entry(buf: @[u8; 4], i: u64 in Slot) -> u8
requires buf[i] == 7u8 {
    buf[i as -Slot]
}
";
    let rejected = judged_invocation(qualified_contract_index);
    assert!(
        matches!(
            rejected,
            RouteVerdict::Rejected { ref violations, .. }
                if violations.iter().any(|v| v.statement.contains("contract array index is not a plain fixed integer"))
        ),
        "qualified u64 index in contract indexing must reject as a Violation: {rejected:?}"
    );

    let boolean_contract_index = "
machine entry(buf: @[u8; 4], flag: bool) -> u8
requires buf[flag] == 7u8 {
    buf[0u64]
}
";
    let rejected = judged_invocation(boolean_contract_index);
    assert!(
        matches!(
            rejected,
            RouteVerdict::Rejected { ref violations, .. }
                if violations.iter().any(|v| v.statement.contains("contract array index is not a plain fixed integer"))
        ),
        "boolean index in contract indexing must reject as a Violation: {rejected:?}"
    );
}
