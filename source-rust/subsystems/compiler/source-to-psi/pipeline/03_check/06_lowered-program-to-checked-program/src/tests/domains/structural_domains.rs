//! A record's domains are part of its lowered type, so the checker judges
//! them without the reader: a ticket stamped by its one issuer, kept in a
//! field, read back out and stripped. Each twin removes or forges one piece
//! of the lowered form and must be refused, though its payload is unchanged.

use crate::tests::*;

const STAMPED: &str = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
data Ticket { number: u32; }
domain Ticket::Stamped access |layout|::IssuedBy<|reflect|::callable(stamp)>;
data Stub { ticket: Ticket in Stamped; count: u32; }
machine stamp(ticket: Ticket) -> Ticket in Stamped { ticket as +Stamped }
machine holder(stub: Stub) -> Ticket in Stamped { stub.ticket }
machine entry() -> u32 {
    let stamped: Ticket in Stamped = stamp(Ticket { number: 7u32 });
    let stub: Stub = Stub { ticket: stamped, count: 1u32 };
    let back: Ticket in Stamped = holder(stub);
    let plain: Ticket = back as -Stamped;
    plain.number
}
"#;

#[test]
fn a_routed_input_membership_follows_the_original_record_through_another_call() {
    let source = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
data Ticket { number: u32; }
domain Ticket::Stamped access |layout|::IssuedBy<|reflect|::callable(stamp)>;
machine stamp(ticket: Ticket) -> Ticket in Stamped { ticket as +Stamped }
machine read(ticket: Ticket) -> u32 requires ticket in Stamped { ticket.number }
trait Reader {
    machine read(ticket: Ticket) -> u32 requires ticket in Stamped;
}
machine forward(ticket: Ticket) -> u32 satisfies Reader::read { read(ticket) }
machine entry() -> u32 { forward(stamp(Ticket { number: 7u32 }) as -Stamped) }
"#;
    assert_unsigned_invocation(source, 7);
    let unissued = source.replace(
        "stamp(Ticket { number: 7u32 }) as -Stamped",
        "Ticket { number: 7u32 }",
    );
    let changed_after_entry = source.replace(
        "{ read(ticket) }",
        "{ mutable copy: Ticket = ticket; copy.number = 9u32; read(copy) }",
    );
    for (name, source, call) in [
        ("unissued", unissued, "forward(Ticket { number: 7u32 })"),
        ("changed after entry", changed_after_entry, "read(copy)"),
    ] {
        let closed =
            terminal_codec::ClosedTerminalModule::new(invocation(&source).unwrap().module).unwrap();
        let received =
            terminal_codec::ClosedTerminalModule::from_semantic_bytes(closed.semantic_bytes())
                .expect_err("the receiver must check the actual input");
        assert!(
            matches!(
                received,
                terminal_codec::CodecError::MalformedStructuralFoundation(
                    "call does not establish the routed membership of its actual input"
                )
            ),
            "{name}: {received:?}"
        );
        assert_routed_input_violation(checked_invocation(&source).unwrap(), &source, call);
    }
}

/// The installed interrupt context helper takes a borrow of its acknowledgement.
/// Keeping that borrow must preserve the issuing receipt on the actual referent.
#[test]
fn a_routed_input_membership_through_a_borrow_uses_its_actual_referent() {
    let source = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
data Receipt { code: u32; }
domain Receipt::Active access |layout|::IssuedBy<|reflect|::callable(issue)>;
machine issue(receipt: Receipt) -> Receipt in Active { receipt as +Active }
machine inspect(receipt: @Receipt) -> u32 requires receipt in Active { receipt.code }
machine entry() -> u32 {
    let active: Receipt in Active = issue(Receipt { code: 5u32 });
    let plain: Receipt = active as -Active;
    let other: Receipt = Receipt { code: 5u32 };
    inspect(@plain)
}
"#;
    let accepted = judge(invocation(source)).unwrap();
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "{accepted:?}"
    );
    let other = source.replace("inspect(@plain)", "inspect(@other)");
    assert_routed_input_violation(
        judge(invocation(&other)).unwrap(),
        &other,
        "inspect(@other)",
    );
}

#[test]
fn normal_return_establishes_membership_only_on_the_supplied_referent() {
    let source = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
data Ticket { number: u32; }
domain Ticket::Stamped access |layout|::IssuedBy<|reflect|::callable(stamp)>;
machine stamp(ticket: Ticket) -> Ticket ensures result in Stamped {
    let tagged: Ticket in Stamped = ticket as +Stamped;
    tagged as -Stamped
}
machine establish(target: @mutable Ticket) ensures target in Stamped {
    $target = stamp(Ticket { number: 11u32 });
}
machine entry() -> u32 {
    mutable target: Ticket = Ticket { number: 11u32 };
    let peer: Ticket = Ticket { number: 11u32 };
    establish(@mutable target);
    let observed: Ticket in Stamped = target as +Stamped;
    observed.number
}
"#;
    assert_unsigned_invocation(source, 11);
    let wrong_root = source.replace("= target as +Stamped", "= peer as +Stamped");
    let RouteVerdict::Rejected { violations, .. } = judge(invocation(&wrong_root)).unwrap() else {
        panic!("the peer was never stamped");
    };
    assert!(violations.iter().any(|violation| {
        violation
            .statement
            .contains("not one of the domain's establishment routes")
    }));
    let unissued = source.replace(
        "= stamp(Ticket { number: 11u32 })",
        "= Ticket { number: 11u32 }",
    );
    let error =
        terminal_semantics::scalar_qualifications::validate(&invocation(&unissued).unwrap().module)
            .unwrap_err();
    assert!(
        format!("{error:?}")
            .contains("normal completion does not establish its promised runtime membership")
    );
}

#[test]
fn service_input_membership_follows_the_ordered_formal_even_with_equal_carriers() {
    let source = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
data Ticket { number: u32; }
domain Ticket::Stamped access |layout|::IssuedBy<|reflect|::callable(issue)>;
machine issue(ticket: Ticket) -> Ticket in Stamped { ticket as +Stamped }
boundary trait Verifier {
    machine read(other: @mutable Ticket, width: u32, checked: Ticket) -> u32
    requires checked in Stamped
    ensures other in Stamped
    reaches none;
}
machine entry() -> u32 {
    mutable other: Ticket = Ticket { number: 7u32 };
    Verifier::read(@mutable other, 4u32, issue(Ticket { number: 7u32 }) as -Stamped)
}
"#;
    let elaboration = invocation(source).unwrap();
    let module = &elaboration.module;
    let boundary = &module.interfaces.boundary_machines[0];
    let method = &module.interfaces.service_schemas[0].surface.methods[0];
    assert_eq!(method.domain_memberships.len(), 2);

    assert_eq!(
        method.domain_memberships[0].subject,
        service_surface::ServiceMembershipSubject::Input(2)
    );
    assert_eq!(
        method.domain_memberships[1].subject,
        service_surface::ServiceMembershipSubject::NormalInput(0)
    );
    terminal_semantics::validate_boundary_memberships(module, boundary, method).unwrap();
    // A different component can assign its second ticket another local place ID.
    let mut provider = boundary.clone();
    let supplied = semantic_vocabulary::PlaceId::new(50).unwrap();
    provider.structural_parameters[1].place = supplied;
    let [terminal_psi::RuntimeDomainMembership::Structural { root, .. }] =
        provider.membership_requires.as_mut_slice()
    else {
        panic!("expected the required record's place")
    };
    *root = supplied;
    assert!(
        terminal_semantics::same_boundary_memberships(module, boundary, module, &provider).unwrap()
    );

    let mut phase = boundary.clone();
    std::mem::swap(
        &mut phase.membership_requires,
        &mut phase.membership_ensures,
    );
    assert!(terminal_semantics::validate_boundary_memberships(module, &phase, method).is_err());
    let mut swapped = boundary.clone();
    let other = swapped.structural_parameters[0].place;
    let [terminal_psi::RuntimeDomainMembership::Structural { root, .. }] =
        swapped.membership_requires.as_mut_slice()
    else {
        panic!("Verifier must require membership on exactly one record argument")
    };
    *root = other;
    assert!(terminal_semantics::validate_boundary_memberships(module, &swapped, method).is_err());
    assert!(
        !terminal_semantics::same_boundary_memberships(module, boundary, module, &swapped).unwrap()
    );
}

#[test]
fn a_raw_entry_cannot_assume_membership_from_the_callers_payload() {
    let source = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
data Ticket { number: u32; }
domain Ticket::Stamped access |layout|::IssuedBy<|reflect|::callable(stamp)>;
machine stamp(ticket: Ticket) -> Ticket in Stamped { ticket as +Stamped }
machine entry(ticket: Ticket) -> u32 requires ticket in Stamped { ticket.number }
"#;
    let module = invocation(source).unwrap().module;
    let entry = module
        .machines
        .iter()
        .find(|machine| !machine.contract.membership_requires.is_empty())
        .unwrap();
    let error =
        terminal_semantics::validate_empty_erased_invocation_inputs(&module, entry.id).unwrap_err();
    assert!(
        error.contains("supplied no evidence of the required input domain memberships"),
        "{error}"
    );
}

#[test]
fn an_unproved_case_binding_identifies_its_subject_and_membership_obligation() {
    let source = r#"
data Packet [copy] { case Data(length: u64); case Empty; }
machine entry(packet: Packet) -> u64 {
    let Packet::Data { length } = packet;
    length
}
"#;
    let verdict = judge(invocation(source)).unwrap();
    let RouteVerdict::Rejected { unproved, .. } = verdict else {
        panic!("expected a membership refusal: {verdict:?}")
    };
    let obligation = unproved
        .iter()
        .find(|row| {
            matches!(
                row.kind,
                terminal_check_tables::obligations::ObligationKind::IrrefutableCase { .. }
            )
        })
        .expect("the case binding must be unproved");
    let diagnostic = obligation.reject_diagnostic();
    assert_eq!(
        diagnostic.refusal_kind,
        Some(diagnostics::CheckingRefusalKind::UnprovedDomainMembership.into())
    );
    let span = diagnostic.source_span.unwrap().span;
    assert_eq!(&source[span.start..span.end], "packet");
}

fn invocation(text: &str) -> Checked<crate::lowering::Elaboration> {
    let typed = boundary_calls::typed(text);
    let entry = boundary_calls::entry(&typed);
    let frozen: crate::source_state::FrozenTypedTrees = typed.into();
    crate::lowering::elaborate_for(
        &frozen,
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
}

fn refused(elaboration: crate::lowering::Elaboration, expected: &str) {
    let refusal = judge(Ok(elaboration)).unwrap_err();
    assert_eq!(
        refusal.reason,
        RefusalReason::ForeignIdentity,
        "{refusal:?}"
    );
    assert!(refusal.detail.contains(expected), "{refusal:?}");
}

/// Invocation code closes as a semantic module but never as a portable
/// artifact. Inspection of its received bytes keeps canonical structure;
/// the checker judgments execution relies on run when the host prepares it
/// (`terminal_codec::sealing::prepare_received_execution`).
fn refused_only_for_execution(module: &terminal_psi::TerminalModule) -> terminal_codec::CodecError {
    let closed = terminal_codec::ClosedTerminalModule::new(module.clone()).unwrap();
    let received =
        terminal_codec::ClosedTerminalModule::from_semantic_bytes(closed.semantic_bytes())
            .expect("inspection checks canonical structure, not execution judgments");
    terminal_codec::sealing::prepare_received_execution(received.module())
        .expect_err("preparation for execution must refuse it")
}

#[test]
fn a_persistent_reference_carries_the_exact_referent_domain() {
    use terminal_interpreter::{
        TerminalExecutionResult, TerminalExecutionStatus, TerminalProgram, TerminalScalarValue,
    };

    let source = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
data Ticket { number: u32; }
domain Ticket::Stamped access |layout|::IssuedBy<|reflect|::callable(stamp)>;
machine stamp(ticket: Ticket) -> Ticket in Stamped { ticket as +Stamped }
machine number(ticket: @Ticket in Stamped) -> u32 { ticket.number }
machine entry() -> u32 {
    let stamped: Ticket in Stamped = stamp(Ticket { number: 7u32 });
    let saved: @Ticket in Stamped = @stamped;
    number(saved)
}
"#;
    let mut elaboration = invocation(source).unwrap();
    let domain = elaboration.module.types.structural_domains[0].id;
    let formed = elaboration
        .module
        .machines
        .iter_mut()
        .flat_map(|machine| &mut machine.blocks)
        .flat_map(|block| &mut block.operations)
        .find(|operation| {
            matches!(
                operation.kind,
                terminal_psi::OperationKind::EstablishReference { .. }
            )
        })
        .expect("source forms the persistent reference");
    let terminal_psi::OperationResult::Structural(result) = &mut formed.result else {
        panic!("forming a reference yields its descriptor");
    };
    assert!(result.qualifications.is_empty());
    assert_eq!(
        result.projected_qualifications,
        [terminal_psi::StructuralPathQualification {
            path: vec![terminal_psi::StructuralPathSegment::Referent],
            domain,
        }]
    );
    result.projected_qualifications.clear();
    let detail = "a reference does not keep its referent's exact domains";
    assert!(matches!(
        refused_only_for_execution(&elaboration.module),
        terminal_codec::CodecError::MalformedStructuralFoundation(reason) if reason == detail
    ));
    refused(elaboration, detail);
    let verdict = judge(invocation(source)).unwrap();
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("the unmodified reference must check: {verdict:?}");
    };
    let publication = accepted.publish_invocation().unwrap();
    let program = TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    let status = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(1_000))
        .unwrap();
    assert!(matches!(
        status,
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
            TerminalScalarValue::Integer {
                value: semantic_vocabulary::IntegerValue::Unsigned(7),
                ..
            }
        ))
    ));
}

#[test]
fn array_element_domains_are_checked_at_establishment_and_at_runtime_index() {
    use terminal_psi::{
        OperationKind, OperationResult, StructuralPathQualification, StructuralPathSegment,
    };

    let source = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
data Ticket { number: u32; }
domain Ticket::Stamped access |layout|::IssuedBy<|reflect|::callable(stamp)>;
machine stamp(ticket: Ticket) -> Ticket in Stamped { ticket as +Stamped }
machine number(ticket: @Ticket in Stamped) -> u32 { ticket.number }
machine select(tickets: @[Ticket in Stamped; 2], index: u64) -> u32
requires index < 2u64
{
    number(@tickets[index])
}
machine entry() -> u32 {
    let tickets: [Ticket in Stamped; 2] = [stamp(Ticket { number: 3u32 }), stamp(Ticket { number: 5u32 })];
    select(@tickets, 1u64)
}
"#;
    let mut elaboration = invocation(source).unwrap();
    let domain = elaboration.module.types.structural_domains[0].id;
    let array = elaboration
        .module
        .machines
        .iter_mut()
        .flat_map(|machine| &mut machine.blocks)
        .flat_map(|block| &mut block.operations)
        .find(|operation| {
            matches!(
                operation.kind,
                OperationKind::EstablishStructuralArray { .. }
            )
        })
        .expect("the source establishes an array");
    let OperationResult::Structural(result) = &mut array.result else {
        panic!("the establishment yields a structural result");
    };
    assert!(result.qualifications.is_empty());
    assert_eq!(
        result.projected_qualifications,
        [StructuralPathQualification {
            path: vec![StructuralPathSegment::AllElements],
            domain,
        }]
    );
    result.projected_qualifications.clear();
    let encoded = terminal_codec::ClosedTerminalModule::new(elaboration.module.clone()).unwrap();
    let detail = "a collection element does not deliver its declared domains";
    let rejected =
        terminal_codec::ClosedTerminalModule::from_semantic_bytes(encoded.semantic_bytes());
    assert!(
        matches!(&rejected, Err(terminal_codec::CodecError::MalformedOperationFoundation { reason, .. })
            if *reason == "structural field store does not restore the selected memberships"),
        "{rejected:?}",
    );
    refused(elaboration, detail);

    assert_unsigned_invocation(source, 5);
}

#[test]
fn collection_windows_keep_domains_only_on_their_declared_element_fields() {
    use terminal_psi::{
        OperationKind, OperationResult, StructuralPathSegment, StructuralTypeShape,
    };

    let source = r#"
data Ticket [copy] { number: u32; }
domain Ticket::Stamped;
data Cell [copy] { stamped: Ticket in Stamped; plain: Ticket; }
data Room [copy] { cells: [Cell; 2]; }
machine inspect(room: Room) -> u64 {
    let window: @[Cell] = @room.cells[1u64..2u64];
    window.length
}
machine entry() -> u64 { mutable room: Room; inspect(room) }
"#;
    assert_unsigned_invocation(source, 1);
    let elaboration = invocation(source).unwrap();
    let (stamped, plain) = elaboration
        .module
        .types
        .structural_types
        .iter()
        .find_map(|row| {
            let StructuralTypeShape::Record { fields, .. } = &row.shape else {
                return None;
            };
            let [stamped, plain] = fields.as_slice() else {
                return None;
            };
            Some((stamped.identity, plain.identity))
        })
        .expect("the cell has two fields of the same carrier");

    for subslice in [false, true] {
        let mut changed = elaboration.clone();
        let operation = changed
            .module
            .machines
            .iter_mut()
            .flat_map(|machine| &mut machine.blocks)
            .flat_map(|block| &mut block.operations)
            .find(|op| {
                if subslice {
                    matches!(op.kind, OperationKind::ElementViewSubslice { .. })
                } else {
                    matches!(op.kind, OperationKind::EstablishElementView { .. })
                }
            })
            .expect("the program forms both a whole view and a window");
        let OperationResult::Structural(result) = &mut operation.result else {
            unreachable!()
        };
        let [membership] = result.projected_qualifications.as_mut_slice() else {
            panic!("each element has one declared domain")
        };
        assert_eq!(
            membership.path,
            [
                StructuralPathSegment::AllElements,
                StructuralPathSegment::Field(stamped)
            ]
        );
        membership.path[1] = StructuralPathSegment::Field(plain);
        refused(
            changed,
            "an element view does not keep its source elements' exact domains",
        );
    }
}

#[test]
fn zeroed_arrays_keep_unrestricted_record_element_domains() {
    let source = r#"
data Ticket { number: u32; }
domain Ticket::Stamped;
machine entry() -> u32 {
    mutable tickets: [Ticket in Stamped; 2];
    tickets[1u64].number
}
"#;
    assert_unsigned_invocation(source, 0);
    let mut incomplete = invocation(source).unwrap();
    let domain = &mut incomplete.module.types.structural_domains[0];
    domain.complete_predicate_theory = false;
    domain.predicate = None;
    refused(
        incomplete,
        "zero provisioning cannot establish a structural domain",
    );
    let zero_valid = source.replace(
        "domain Ticket::Stamped;",
        "domain Ticket::Stamped requires self.number == 0u32;",
    );
    assert_unsigned_invocation(&zero_valid, 0);
    let predicated = source.replace(
        "domain Ticket::Stamped;",
        "domain Ticket::Stamped requires self.number > 0u32;",
    );
    assert!(
        matches!(
            checked_invocation(&predicated).unwrap(),
            RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()
        ),
        "zeroed array whose element domain excludes zero must fail proof checking: {:?}",
        checked_invocation(&predicated)
    );
}

#[test]
fn a_direct_indexed_store_supplies_its_post_store_domain_goal() {
    let source = r#"
data Cell requires count <= 16u64 { count: u64; location: u64; }
data Plan { cells: [Cell; 2]; convention: u64; }
machine reg(word: u64, convention: @u64) -> u64 {
    let observed: u64 = $convention;
    transition observed == 9u64 {
        true -> (word),
        false -> (0u64)
    }
}
machine single(plan: @mutable Plan, ordinal: u64, word: u64)
requires ordinal < 2u64 {
    plan.cells[ordinal].count = 1u64;
    plan.cells[ordinal].location = reg(word, @plan.convention);
}
machine entry() -> u64 {
    mutable plan: Plan;
    plan.convention = 9u64;
    single(@mutable plan, 1u64, 7u64);
    transition plan.cells[1u64].count == 1u64
        && plan.cells[0u64].count == 0u64 && plan.cells[0u64].location == 0u64 {
        true -> (plan.cells[1u64].location),
        false -> (0u64)
    }
}
"#;
    assert_unsigned_invocation(source, 7);
    let rejected = judge(invocation(
        &source.replace(".count = 1u64;", ".count = 17u64;"),
    ))
    .unwrap();
    assert!(
        matches!(&rejected, RouteVerdict::Rejected { unproved, .. }
        if unproved.iter().any(|row| matches!(
            row.kind,
            terminal_check_tables::obligations::ObligationKind::DataDomain { .. },
        ))),
        "{rejected:?}"
    );
}

/// A call to a named conformer needs both its body and its refinement witness.
fn checked_invocation(source: &str) -> Result<RouteVerdict, crate::CompilationRefusal> {
    entryless::whole_subject_result(boundary_calls::compilation_results_of(
        &boundary_calls::typed(source),
    ))
}

fn assert_unsigned_invocation(source: &str, expected: u128) {
    use terminal_interpreter::{
        TerminalExecutionResult, TerminalExecutionStatus, TerminalProgram, TerminalScalarValue,
    };

    let verdict = checked_invocation(source).unwrap();
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("expected an accepted invocation: {verdict:?}");
    };
    let publication = accepted.publish_invocation().unwrap();
    let program = TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    let actual = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(1_000))
        .unwrap();
    assert!(
        matches!(
            actual,
            TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
                TerminalScalarValue::Integer {
                    value: semantic_vocabulary::IntegerValue::Unsigned(value),
                    ..
                }
            )) if value == expected
        ),
        "{actual:?}"
    );
}

#[test]
fn the_lowered_record_type_retains_its_domains_and_casts() {
    let elaboration = invocation(STAMPED).unwrap();
    let module = &elaboration.module;
    assert_eq!(
        module.types.structural_domains.len(),
        1,
        "one record domain"
    );
    assert!(
        module.types.structural_domains[0]
            .establishment_routes
            .is_some(),
        "the issuer restriction survives"
    );
    // The issuer's cast names its route; the erasure names none.
    let changes = &module.types.structural_qualification_changes;
    assert_eq!(changes.len(), 2, "{changes:?}");
    assert_eq!(
        changes
            .iter()
            .filter(|change| !change.establishments.is_empty())
            .count(),
        1
    );
    // A formal of the record holding the qualified field states that
    // field's domain beneath it.
    assert!(module.machines.iter().any(|machine| {
        machine
            .structural_parameters
            .iter()
            .any(|formal| !formal.projected_qualifications.is_empty())
    }));
    let lowered = elaboration.module.clone();
    let verdict = judge(Ok(elaboration)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    // The encoded module keeps the same rows, and artifact ingress, which
    // runs the same judgment, reads them back unchanged.
    let closed = terminal_codec::ClosedTerminalModule::new(lowered.clone()).unwrap();
    let decoded =
        terminal_codec::ClosedTerminalModule::from_semantic_bytes(closed.semantic_bytes()).unwrap();
    let decoded = decoded.module();
    assert_eq!(
        decoded.types.structural_domains,
        lowered.types.structural_domains
    );
    assert_eq!(
        decoded.types.structural_qualification_changes,
        lowered.types.structural_qualification_changes
    );
    for (decoded, lowered) in decoded.machines.iter().zip(&lowered.machines) {
        assert_eq!(decoded.structural_parameters, lowered.structural_parameters);
        assert_eq!(decoded.result, lowered.result);
    }
}

#[test]
fn a_qualified_parameter_does_not_replace_its_cast_edge() {
    let mut elaboration = invocation(STAMPED).unwrap();
    elaboration
        .module
        .types
        .structural_qualification_changes
        .clear();
    refused(
        elaboration,
        "a structural successor does not deliver its parameter's exact domains",
    );
}

#[test]
fn a_routed_cast_needs_its_issuer_route() {
    let mut elaboration = invocation(STAMPED).unwrap();
    for change in &mut elaboration.module.types.structural_qualification_changes {
        change.establishments.clear();
    }
    refused(
        elaboration,
        "a structural cast lacks both an existing membership and an authorized issuer route",
    );
}

#[test]
fn an_unprepared_issuer_set_does_not_blame_the_source_cast() {
    let mut elaboration = invocation(STAMPED).unwrap();
    elaboration.module.types.structural_domains[0].establishment_routes = Some(Vec::new());
    elaboration.module.types.structural_domains[0].access_policy = None;
    for change in &mut elaboration.module.types.structural_qualification_changes {
        change.establishments.clear();
    }
    refused(
        elaboration,
        "a structural cast lacks both an existing membership and an authorized issuer route",
    );
}

#[test]
fn a_denied_cast_names_its_domain_and_exact_source_without_weakening_artifact_checks() {
    let source = STAMPED.replace("|reflect|::callable(stamp)", "|reflect|::callable(holder)");
    let elaboration = invocation(&source).unwrap();
    assert!(matches!(
        refused_only_for_execution(&elaboration.module),
        terminal_codec::CodecError::MalformedStructuralFoundation(
            "a structural cast lacks both an existing membership and an authorized issuer route"
        )
    ));
    let RouteVerdict::Rejected { violations, .. } = judge(Ok(elaboration)).unwrap() else {
        panic!("the unauthorized cast is a rejection of the source program")
    };
    assert_eq!(violations.len(), 1);
    let violation = &violations[0];
    assert!(
        violation
            .statement
            .contains("this cast adds `Ticket::Stamped`")
            && violation
                .statement
                .contains("not one of the domain's establishment routes")
            && violation.statement.contains("in machine `stamp`"),
        "{violation:?}"
    );
    let span = violation
        .site
        .expect("the cast retains its source span")
        .span;
    assert_eq!(&source[span.start..span.end], "+");
    assert_eq!(
        span.start,
        source.find("ticket as +Stamped").unwrap() + "ticket as ".len()
    );
}

#[test]
fn an_empty_issuer_set_permits_no_cast() {
    let mut elaboration = invocation(STAMPED).unwrap();
    elaboration.module.types.structural_domains[0].establishment_routes = Some(Vec::new());
    refused(
        elaboration,
        "a structural cast is not an authorized issuer of its domain",
    );
}

#[test]
fn a_field_membership_cannot_be_dropped_from_one_formal() {
    let mut elaboration = invocation(STAMPED).unwrap();
    let formal = elaboration
        .module
        .machines
        .iter_mut()
        .flat_map(|machine| &mut machine.contract.structural_parameters)
        .find(|formal| !formal.projected_qualifications.is_empty())
        .unwrap();
    formal.projected_qualifications.clear();
    // The body's read of the field and the caller's argument each disagree
    // with the forged formal; whichever machine is judged first refuses it.
    refused(elaboration, "exact domains");
}

#[test]
fn a_move_cannot_carry_an_unchecked_operation_issuer_row() {
    let source = STAMPED
        .replace("machine holder(stub:", "machine transport(ticket: Ticket) -> Ticket in Stamped { stamp(ticket) }\nmachine holder(stub:")
        .replace("stamp(Ticket { number: 7u32 })", "transport(Ticket { number: 7u32 })");
    let mut elaboration = invocation(&source).unwrap();
    let domain = elaboration.module.types.structural_domains[0].id;
    let caller = elaboration
        .module
        .machines
        .iter_mut()
        .find(|machine| {
            machine
                .declaration
                .as_ref()
                .and_then(|declaration| elaboration.module.identities.text(declaration.callable))
                .is_some_and(|identity| identity.contains("transport"))
        })
        .unwrap();
    let operation = caller
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.operations)
        .find(|operation| {
            matches!(
                operation.kind,
                terminal_psi::OperationKind::MoveStructuralValue { .. }
            )
        })
        .expect("the ordinary caller moves the plain ticket to the issuer");
    let terminal_psi::OperationResult::Structural(result) = &mut operation.result else {
        panic!("the move has a structural result");
    };
    assert!(result.qualifications.is_empty() && result.qualification_establishments.is_empty());
    result
        .qualification_establishments
        .push(terminal_psi::ResultQualificationEstablishment { domain, route: 0 });
    let operation = operation.id;
    let encoded = terminal_codec::ClosedTerminalModule::new(elaboration.module.clone()).unwrap();
    let Err(error) =
        terminal_codec::ClosedTerminalModule::from_semantic_bytes(encoded.semantic_bytes())
    else {
        panic!("artifact ingress must refuse the unchecked claim");
    };
    assert!(
        matches!(
            error,
            terminal_codec::CodecError::MalformedOperationFoundation {
                operation: received,
                reason: "owned value transfer requires owned custody and cannot issue authority",
                ..
            } if received == operation
        ),
        "{error:?}"
    );
    refused(
        elaboration,
        "a structural issuer claim on an operation requires a boundary completion",
    );
}

#[test]
fn a_value_match_keeps_each_arriving_records_domain() {
    const SOURCE: &str = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
data Ticket { number: u32; }
domain Ticket::Stamped access |layout|::IssuedBy<|reflect|::callable(stamp)>;
machine stamp(ticket: Ticket) -> Ticket in Stamped { ticket as +Stamped }
machine choose(test: bool, left: Ticket in Stamped, right: Ticket in Stamped) -> Ticket in Stamped {
    let selected: Ticket in Stamped = match test { true -> left, _ -> right };
    selected
}
machine entry() -> u32 {
    let selected: Ticket in Stamped =
        choose(false, stamp(Ticket { number: 3u32 }), stamp(Ticket { number: 5u32 }));
    selected.number
}
"#;
    let elaboration = invocation(SOURCE).unwrap();
    let module = &elaboration.module;
    let domain = module.types.structural_domains[0].id;
    let choose = module
        .machines
        .iter()
        .find(|machine| {
            machine
                .declaration
                .as_ref()
                .and_then(|declaration| module.identities.text(declaration.callable))
                .is_some_and(|identity| identity.contains("choose"))
        })
        .expect("the chosen machine owns the match");
    assert!(
        choose
            .blocks
            .iter()
            .flat_map(|block| &block.structural_parameters)
            .any(|parameter| parameter.qualifications == [domain])
    );
    let verdict = judge(Ok(elaboration)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    let invalid = SOURCE.replace("_ -> right }", "_ -> right as -Stamped }");
    let refusal = invocation(&invalid).unwrap_err();
    assert!(
        refusal.detail.contains("the match's common result type")
            && refusal
                .detail
                .contains("a type gains or loses a domain only"),
        "{refusal:?}"
    );
}

const NORMAL_MEMBERSHIP: &str = r#"// Expected exit: 0
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;

data Ticket { number: u32; }
domain Ticket::Stamped requires self.number > 0u32 access |layout|::IssuedBy<|reflect|::callable(stamp)>;
machine stamp(ticket: Ticket) -> Ticket
requires ticket.number > 0u32
ensures result in Stamped {
    let tagged: Ticket in Stamped = Ticket { number: ticket.number } as +Stamped;
    tagged as -Stamped
}
machine record_value(number: u32) -> u32 requires number > 0u32 {
    let plain: Ticket = stamp(Ticket { number: number });
    let tagged: Ticket in Stamped = plain as +Stamped;
    tagged.number
}
machine other(ticket: Ticket) -> Ticket { ticket }
domain u32::WordStamped access |layout|::IssuedBy<|reflect|::callable(stamp_word)>;
machine stamp_word(number: u32) -> u32 ensures result in WordStamped {
    let tagged: u32 in WordStamped = number as +WordStamped;
    tagged as -WordStamped
}
machine scalar_value(number: u32) -> u32 {
    let plain: u32 = stamp_word(number);
    let tagged: u32 in WordStamped = plain as +WordStamped;
    tagged as -WordStamped
}
machine entry() -> u32 crashes? Trap {
    let first: u32 = record_value(7u32);
    let second: u32 = record_value(11u32);
    let first_word: u32 = scalar_value(7u32);
    let second_word: u32 = scalar_value(11u32);
    transition first == 7u32 && second == 11u32 && first_word == 7u32 && second_word == 11u32 {
        true -> 0u32,
        false -> wrong()
    }
    machine wrong() -> u32 crashes? Trap { crash Trap; }
}
"#;

#[test]
fn normal_result_membership_is_a_fact_without_changing_the_declared_result() {
    let elaboration = invocation(NORMAL_MEMBERSHIP).unwrap();
    let contracts: Vec<_> = elaboration
        .module
        .machines
        .iter()
        .filter(|machine| !machine.contract.membership_ensures.is_empty())
        .collect();
    assert_eq!(contracts.len(), 2);
    for machine in contracts {
        match &machine.result {
            terminal_psi::TerminalMachineResult::Structural(result) => {
                assert!(result.qualifications.is_empty())
            }
            terminal_psi::TerminalMachineResult::Scalar(result) => {
                assert_eq!(result.qualifications, Default::default())
            }
            _ => panic!("membership issuer has an actual runtime result"),
        }
    }
    let verdict = judge(Ok(elaboration)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn normal_result_membership_rejects_missing_facts_and_wrong_subjects() {
    let base = invocation(NORMAL_MEMBERSHIP).unwrap();
    let mut cases = Vec::new();
    let mut missing = invocation(NORMAL_MEMBERSHIP).unwrap();
    for machine in &mut missing.module.machines {
        machine.contract.membership_ensures.retain(|row| {
            !matches!(
                row,
                terminal_psi::RuntimeDomainMembership::Structural { .. }
            )
        });
    }
    for header in &mut missing.module.execution.declaration_contracts {
        header.membership_ensures.retain(|row| {
            !matches!(
                row,
                terminal_psi::RuntimeDomainMembership::Structural { .. }
            )
        });
    }
    cases.push(("missing guarantee", missing));
    let mut wrong = base;
    for machine in &mut wrong.module.machines {
        let parameter = machine
            .structural_parameters
            .first()
            .map(|parameter| parameter.place);
        for membership in &mut machine.contract.membership_ensures {
            if let terminal_psi::RuntimeDomainMembership::Structural { root, .. } = membership {
                *root = parameter.expect("structural issuer has a structural input");
            }
        }
    }
    // The parameter is itself a legal postcondition subject. The retained
    // predicate still belongs to the result and cannot prove the parameter.
    cases.push(("input paired with result predicate", wrong));
    let mut missing_predicate = invocation(NORMAL_MEMBERSHIP).unwrap();
    for machine in &mut missing_predicate.module.machines {
        if machine.contract.membership_ensures.iter().any(|row| {
            matches!(
                row,
                terminal_psi::RuntimeDomainMembership::Structural { .. }
            )
        }) {
            machine.contract.ensures.clear();
        }
    }
    cases.push(("missing independent predicate", missing_predicate));
    let observed: Vec<_> = cases
        .into_iter()
        .map(|(name, elaboration)| (name, judge(Ok(elaboration))))
        .collect();
    for (name, verdict) in &observed {
        eprintln!("{name}: {verdict:?}");
    }
    for (name, verdict) in observed {
        if name == "missing guarantee" {
            let RouteVerdict::Rejected { violations, .. } = verdict.unwrap() else {
                panic!("the caller has no membership to forward")
            };
            assert_eq!(violations.len(), 1);
            assert!(
                violations[0]
                    .statement
                    .contains("not one of the domain's establishment routes"),
                "{name}: {violations:?}"
            );
            let span = violations[0].site.unwrap().span;
            assert_eq!(&NORMAL_MEMBERSHIP[span.start..span.end], "+");
            assert_eq!(
                span.start,
                NORMAL_MEMBERSHIP.find("plain as +Stamped").unwrap() + "plain as ".len()
            );
        } else {
            let refusal = verdict.expect_err(name);
            let expected = match name {
                "input paired with result predicate" | "missing independent predicate" => {
                    "routed membership lost its independent domain predicate"
                }
                _ => unreachable!(),
            };
            assert!(refusal.detail.contains(expected), "{name}: {refusal:?}");
        }
    }
}

#[test]
fn native_normal_membership_matches_the_authored_service_guarantee() {
    let text = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
data Ticket { number: u32; }
domain Ticket::Stamped access |layout|::IssuedBy<|reflect|::callable(Seal::issue)>;
boundary trait Seal {
    machine issue(ticket: Ticket) -> Ticket
    reaches none
    ensures result in Stamped
;
}
machine entry() -> u32 {
    let ticket: Ticket = Seal::issue(Ticket { number: 7u32 });
    let stamped: Ticket in Stamped = ticket as +Stamped;
    stamped.number
}
"#;
    let elaboration = invocation(text).unwrap();
    let module = elaboration.module;
    let boundary = &module.interfaces.boundary_machines[0];
    let method = &module.interfaces.service_schemas[0].surface.methods[0];
    assert_eq!(method.domain_memberships.len(), 1);
    assert!(!boundary.requires_checked_result(
        &module.types.structural_domains,
        &module.types.scalar_qualifications.domains
    ));
    terminal_semantics::validate_boundary_memberships(&module, boundary, method).unwrap();
    let mut missing = boundary.clone();
    missing.membership_ensures.clear();
    let mut changed = module.clone();
    let mut identities = changed.identities.clone().into_builder();
    changed.types.structural_domains[0].identity =
        identities.intern("another-exact-domain-application");
    changed.identities = identities.build();
    let mut changed_commitment = changed.interfaces.boundary_machines[0].clone();
    changed_commitment
        .declaration
        .as_mut()
        .unwrap()
        .source
        .contract = [9; 32];
    let observed = [
        (
            "missing row",
            terminal_semantics::validate_boundary_memberships(&module, &missing, method),
        ),
        (
            "changed domain",
            terminal_semantics::validate_boundary_memberships(
                &changed,
                &changed.interfaces.boundary_machines[0],
                method,
            ),
        ),
        (
            "changed domain and header commitment",
            terminal_semantics::validate_boundary_memberships(
                &changed,
                &changed_commitment,
                method,
            ),
        ),
    ];
    for (name, result) in &observed {
        eprintln!("{name}: {result:?}");
    }
    for (name, result) in observed {
        assert!(
            result
                .unwrap_err()
                .contains("authored domain membership contract"),
            "{name}"
        );
    }
}

#[test]
fn normal_result_membership_survives_field_reads_and_plain_record_copies() {
    let text = NORMAL_MEMBERSHIP
        .replace(
            "data Ticket { number: u32; }",
            "data Ticket { number: u32; canary: u32; }",
        )
        .replace(
            "Ticket { number: ticket.number }",
            "Ticket { number: ticket.number, canary: 41u32 }",
        )
        .replace(
            "Ticket { number: number }",
            "Ticket { number: number, canary: 41u32 }",
        )
        .replace(
            "machine entry()",
            r#"
machine boxed(number: u32) -> Ticket ensures result.number in WordStamped {
    let tagged: u32 in WordStamped = stamp_word(number) as +WordStamped;
    Ticket { number: tagged as -WordStamped, canary: 41u32 }
}
machine projected(number: u32) -> u32 {
    let original: Ticket = boxed(number);
    mutable copied: Ticket = original;
    copied.canary = 99u32;
    let tagged: u32 in WordStamped = copied.number as +WordStamped;
    tagged as -WordStamped
}
machine entry()"#,
        )
        .replace(
            "let first_word: u32 = scalar_value(7u32);",
            "let first_word: u32 = projected(7u32);",
        );
    let verdict = judge(invocation(&text)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn normal_result_membership_does_not_survive_alias_writes_or_value_changes() {
    let alias_write = NORMAL_MEMBERSHIP.replace("machine other(ticket: Ticket)", "machine change(ticket: @mutable Ticket) { ticket.number = 9u32; }\nmachine other(ticket: Ticket)")
        .replace("let plain: Ticket = stamp", "mutable plain: Ticket = stamp")
        .replace("let tagged: Ticket in Stamped = plain as +Stamped;", "change(@mutable plain);\n    let tagged: Ticket in Stamped = plain as +Stamped;");
    let changed_value = NORMAL_MEMBERSHIP.replace(
        "let tagged: u32 in WordStamped = plain as +WordStamped;",
        "let tagged: u32 in WordStamped = (plain ^ 1u32) as +WordStamped;",
    );
    for (source, cast) in [
        (alias_write, "plain as +Stamped"),
        (changed_value, "(plain ^ 1u32) as +WordStamped"),
    ] {
        let RouteVerdict::Rejected { violations, .. } = judge(invocation(&source)).unwrap() else {
            panic!("changing the value invalidates the membership the cast would forward")
        };
        assert_eq!(violations.len(), 1);
        assert!(
            violations[0]
                .statement
                .contains("not one of the domain's establishment routes"),
            "{violations:?}"
        );
        let span = violations[0].site.unwrap().span;
        assert_eq!(&source[span.start..span.end], "+");
        assert_eq!(
            span.start,
            source.find(cast).unwrap() + cast.find('+').unwrap()
        );
    }
}

#[test]
fn normal_result_membership_does_not_authorize_fresh_zero_construction() {
    let text = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
data Ticket { number: u32; }
domain Ticket::Stamped access |layout|::IssuedBy<|reflect|::callable(stamp)>;
machine stamp(ticket: Ticket) -> Ticket in Stamped { ticket as +Stamped }
machine entry() -> u32 {
    let forged: Ticket in Stamped;
    let plain: Ticket = forged as -Stamped;
    plain.number
}
"#;
    let refusal = match invocation(text) {
        Ok(_) => panic!("fresh zero construction needs its own issuer"),
        Err(refusal) => refusal,
    };
    assert!(
        refusal.detail.contains("this cast adds `Ticket::Stamped`")
            && refusal
                .detail
                .contains("not one of the domain's establishment routes"),
        "{refusal:?}"
    );
}

#[test]
fn normal_result_membership_checks_stored_machine_contracts_against_the_target() {
    use terminal_psi::{
        TerminalCallableContract, TerminalCallableEnvelope, TerminalCallableTermination,
        TerminalMachineDescriptor, TerminalMachineDescriptorOrigin,
    };
    let text = NORMAL_MEMBERSHIP
        .replace(
            "machine entry()",
            "machine unmarked(number: u32) -> u32 { number }\nmachine entry()",
        )
        .replace(
            "let first_word: u32 = scalar_value(7u32);",
            "let first_word: u32 = unmarked(7u32);",
        );
    let mut module = invocation(&text).unwrap().module;
    let required = module
        .machines
        .iter()
        .find(|machine| {
            machine
                .contract
                .membership_ensures
                .iter()
                .any(|row| matches!(row, terminal_psi::RuntimeDomainMembership::Scalar { .. }))
        })
        .unwrap();
    let marked = required.id;
    let proof = required.contract.clone();
    let unmarked = module
        .machines
        .iter()
        .find(|machine| {
            machine
                .declaration
                .as_ref()
                .and_then(|declaration| module.identities.text(declaration.callable))
                .is_some_and(|identity| identity.contains("unmarked"))
        })
        .unwrap()
        .id;
    let mut identities = module.identities.clone().into_builder();
    let identity = identities.intern("normal-membership-test-callable");
    let application = identities.intern("normal-membership-test-selection");
    module.identities = identities.build();
    let scalar_result = proof.result.scalar_ref().unwrap();
    module
        .execution
        .callables
        .contracts
        .push(TerminalCallableContract {
            id: semantic_vocabulary::CallableContractId::new(1).unwrap(),
            identity,
            requirement: None,
            scalar_parameters: proof.parameters.clone(),
            parameter_order: proof.parameter_order.clone(),
            structural_parameters: Vec::new(),
            result: terminal_psi::BoundaryMachineResult::Scalar(scalar_result.value_type()),
            proof_result: proof.result.clone(),
            entry_claim_paths: Vec::new(),
            result_claim_paths: Vec::new(),
            result_reference_regions: Vec::new(),
            proof,
            evidence_contract: Vec::new(),
            envelope: TerminalCallableEnvelope {
                service_reach: Vec::new(),
                invocations: Vec::new(),
                suspends: false,
                blocks: false,
                termination: TerminalCallableTermination::NotGuaranteed,
            },
        });
    module
        .execution
        .callables
        .descriptors
        .push(TerminalMachineDescriptor {
            id: semantic_vocabulary::MachineDescriptorId::new(1).unwrap(),
            contract: semantic_vocabulary::CallableContractId::new(1).unwrap(),
            machine: marked,
            origin: TerminalMachineDescriptorOrigin {
                application,
                conformance: None,
                requirement: None,
            },
            refinement_obligations: Vec::new(),
            refinement_evidence: Vec::new(),
        });
    terminal_semantics::scalar_qualifications::validate(&module).unwrap();
    terminal_semantics::calls::callable_refinement::callable_contract_refinement_goals(
        &module,
        semantic_vocabulary::CallableContractId::new(1).unwrap(),
        marked,
    )
    .unwrap();
    let refinement =
        terminal_semantics::calls::callable_refinement::callable_contract_refinement_goals(
            &module,
            semantic_vocabulary::CallableContractId::new(1).unwrap(),
            unmarked,
        );
    assert!(refinement.unwrap_err().contains(
        "selected callable contract does not provide its required normal-result membership"
    ));
    module.execution.callables.descriptors[0].machine = unmarked;
    let error = terminal_semantics::scalar_qualifications::validate(&module).unwrap_err();
    assert!(
        format!("{error:?}")
            .contains("normal completion does not establish its promised runtime membership"),
        "{error:?}"
    );
}

#[test]
fn normal_result_membership_checks_provider_bodies_without_executing_requirements() {
    let text = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
domain u64::Ticked access |layout|::IssuedBy<|reflect|::callable(tick_source)>;
machine tick_source(value: u64) -> u64 ensures result in Ticked {
    let tagged: u64 in Ticked = value as +Ticked;
    tagged as -Ticked
}
boundary trait Service {
    machine tick() -> u64 reaches none ensures result in Ticked;
}
Selected satisfies Service {
    machine tick() -> u64 reaches none { tick_source(29u64) }
}
machine entry() -> u64 reaches Service { Service::tick() }
"#;
    let negative = text.replace("tick_source(29u64)", "29u64");
    let observed = [
        ("checked provider", text),
        ("missing provider fact", negative.as_str()),
    ]
    .map(|(name, source)| {
        let typed = boundary_calls::typed(source);
        let verdict = entryless::judged_typed_result(&typed, false);
        match &verdict {
            Ok(RouteVerdict::Accepted(_)) => eprintln!("{name}: accepted"),
            refusal => eprintln!("{name}: {refusal:?}"),
        }
        (name, verdict)
    });
    let [(positive_name, positive), (negative_name, negative)] = observed;
    assert!(
        matches!(positive.unwrap(), RouteVerdict::Accepted(_)),
        "{positive_name}"
    );
    // A body that breaks its own routed result contract is rejected as a
    // rule violation at that body, not reported as a checker failure.
    let violation = routed_result_violation(negative, negative_name);
    let selected_name = text.rfind("machine tick()").unwrap() + "machine ".len();
    assert_eq!(
        violation.site.unwrap().span.start,
        selected_name,
        "the error must identify the selected body: {violation:?}"
    );
}

/// The one rule violation a routed result its body never established gets.
fn routed_result_violation(
    verdict: Result<RouteVerdict, crate::CompilationRefusal>,
    name: &str,
) -> crate::RuleViolation {
    let Ok(RouteVerdict::Rejected { violations, .. }) = verdict else {
        panic!("{name}: {verdict:?}");
    };
    let [violation] = violations.as_slice() else {
        panic!("{name}: {violations:?}");
    };
    assert!(
        violation
            .statement
            .contains("normal completion does not establish its promised runtime membership"),
        "{name}: {violation:?}"
    );
    violation.clone()
}

#[test]
fn a_pure_result_membership_keeps_its_independent_predicate_proof() {
    let source = r#"
domain u32::Positive requires self > 0u32;
machine entry(value: u32 in Positive) -> u32
ensures result in Positive { value as -Positive }
"#;
    let negative = source.replace("value as -Positive", "0u32");
    let observed = [
        ("predicate established", source),
        ("predicate false", negative.as_str()),
    ]
    .map(|(name, source)| {
        let mut elaboration = invocation(source).unwrap();
        assert_eq!(
            elaboration.module.types.scalar_qualifications.domains.len(),
            1
        );
        let domain = elaboration.module.types.scalar_qualifications.domains[0].id;
        for machine in &mut elaboration.module.machines {
            let result = machine.result.scalar_ref().unwrap();
            machine.contract.membership_ensures.push(
                terminal_psi::RuntimeDomainMembership::Scalar {
                    subject: semantic_vocabulary::ScalarTerm::value(result.id, result.scalar_type),
                    domain,
                },
            );
        }
        let verdict = judge(Ok(elaboration));
        match &verdict {
            Ok(RouteVerdict::Accepted(_)) => eprintln!("{name}: accepted"),
            refusal => eprintln!("{name}: {refusal:?}"),
        }
        (name, verdict)
    });
    let [(name, positive), (negative_name, negative)] = observed;
    assert!(
        matches!(positive.unwrap(), RouteVerdict::Accepted(_)),
        "{name}"
    );
    assert!(
        matches!(negative.unwrap(), RouteVerdict::Rejected { unproved, .. } if !unproved.is_empty()),
        "{negative_name}"
    );
}

#[test]
fn native_scalar_promises_require_their_exact_nominal_issuer() {
    let module = invocation(
        r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
domain u64::Issued access |layout|::IssuedBy<|reflect|::callable(Native::issue)>;
boundary trait Native {
    machine issue() -> u64 reaches none ensures result in Issued;
    machine other() -> u64 reaches none;
}
machine entry() -> u64 {
    let other: u64 = Native::other();
    Native::issue()
}
"#,
    )
    .unwrap()
    .module;
    let own = module
        .interfaces
        .boundary_machines
        .iter()
        .find(|row| !row.membership_ensures.is_empty())
        .unwrap();
    let other = module
        .interfaces
        .boundary_machines
        .iter()
        .find(|row| row.membership_ensures.is_empty())
        .unwrap();
    let requires_checked = |boundary: &terminal_psi::BoundaryMachineDeclaration| {
        boundary.requires_checked_result(
            &module.types.structural_domains,
            &module.types.scalar_qualifications.domains,
        )
    };
    let mut wrong_callable = own.clone();
    wrong_callable.identity = other.identity;
    let mut wrong_owner = own.clone();
    wrong_owner.declaration.as_mut().unwrap().source.state =
        other.declaration.as_ref().unwrap().source.state.clone();
    let mut missing = own.clone();
    missing.declaration = None;
    let observed = [
        ("own requirement", requires_checked(own), false),
        ("another callable", requires_checked(&wrong_callable), true),
        (
            "another nominal owner",
            requires_checked(&wrong_owner),
            true,
        ),
        ("missing declaration", requires_checked(&missing), true),
    ];
    for boundary in [own, other] {
        let source = &boundary.declaration.as_ref().unwrap().source;
        eprintln!(
            "callable: {:?}; nominal requirement: {:?}; semantic declaration: {:?}",
            module.identities.text(boundary.identity),
            module.identities.text(source.state.identity()),
            module.identities.text(source.semantic_declaration)
        );
    }
    for (name, actual, _) in &observed {
        eprintln!("{name}: requires checked body = {actual}");
    }
    for (name, actual, expected) in observed {
        assert_eq!(actual, expected, "{name}");
    }
}

#[test]
fn a_cast_proves_each_clause_when_it_adds_two_record_domains() {
    let source = r#"
data Ticket { number: u32; }
domain Ticket::Digit requires self.number >= 1u32 && self.number <= 9u32;
domain Ticket::Small requires self.number <= 5u32;
machine entry() -> u32 {
    let checked: Ticket in Digit & Small = Ticket { number: 4u32 } as +Digit +Small;
    (checked as -Digit -Small).number
}
"#;
    assert_unsigned_invocation(source, 4);
    for invalid in ["0u32", "7u32"] {
        let input = source.replace("number: 4u32", &format!("number: {invalid}"));
        assert!(
            matches!(checked_invocation(&input).unwrap(), RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()),
            "{input}"
        );
    }
}

#[test]
fn exclusive_domain_weakening_recast_requires_checked_handback() {
    let routed = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
data Region { value: u32; }
domain Region::Granted access |layout|::IssuedBy<|reflect|::callable(grant)>;
domain Region::Reserved access |layout|::IssuedBy<|reflect|::callable(reserve)>;
data Holder { region: Region in Granted & Reserved; }

machine grant(value: u32) -> Region in Granted {
    Region { value: value } as +Granted
}

machine reserve(region: Region in Granted) -> Region in Granted & Reserved {
    region as =Granted +Reserved
}

machine probe(region: @mutable Region in Granted) -> u32
requires region in Reserved
ensures region in Reserved
{
    region.value
}

machine entry() -> u32 {
    mutable holder: Holder = Holder { region: reserve(grant(42u32)) };
    probe((@mutable holder.region) as @mutable Region in Granted)
}
"#;
    assert_unsigned_invocation(routed, 42);

    // Negative twin 1: omitting `ensures region in Reserved` fails routed handback.
    let missing_ensures = routed.replace("ensures region in Reserved\n", "");
    assert!(
        matches!(
            checked_invocation(&missing_ensures).unwrap(),
            RouteVerdict::Rejected { .. }
        ),
        "weakening a routed domain without checked ensures must reject: {:?}",
        checked_invocation(&missing_ensures)
    );

    // Predicated domain: weakening `@mutable Region in NonZero` to `@mutable Region`
    // is accepted when the callee's `ensures` proves `NonZero` back at handback,
    // and rejected when `ensures` is omitted.
    let predicated = r#"
data Region { value: u32; }
domain Region::NonZero requires self.value > 0u32;
data Holder { region: Region in NonZero; }

machine bump(region: @mutable Region) -> u32
requires region.value > 0u32 && region.value < 100u32
ensures region.value > 0u32
{
    region.value = region.value + 1u32;
    region.value
}

machine entry() -> u32 {
    mutable holder: Holder = Holder { region: Region { value: 41u32 } as +NonZero };
    let next: u32 = bump((@mutable holder.region) as @mutable Region);
    next
}
"#;
    assert_unsigned_invocation(predicated, 42);

    let missing_pred_ensures = predicated.replace("ensures region.value > 0u32\n", "");
    assert!(
        matches!(
            checked_invocation(&missing_pred_ensures).unwrap(),
            RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()
        ),
        "weakening a predicated domain without checked ensures must reject: {:?}",
        checked_invocation(&missing_pred_ensures)
    );
}

#[test]
fn zero_initialized_locals_establish_field_domains_with_checked_issuer_evidence() {
    // 1. Record field, nested record, first sum case payload, fixed array,
    //    child domain, and direct qualified scalar/record locals all construct
    //    with checked issuer evidence inside their authorized issuer.
    let positive = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
data Token { id: u32; }
domain Token::Issued access |layout|::IssuedByAny<3, [|reflect|::callable(make_outer), |reflect|::callable(make_choice), |reflect|::callable(make_direct)]>;
domain Token::Audited requires self.id == 0u32 access |layout|::IssuedBy<|reflect|::callable(make_outer)>;

domain u32::ZeroStamped requires self == 0u32 access |layout|::IssuedByAny<2, [|reflect|::callable(make_outer), |reflect|::callable(make_scalar)]>;

data Holder {
    token: Token in Issued;
    audited: Token in Issued & Audited;
    count: u32 in ZeroStamped;
    pair: [Token in Issued; 2];
}
data Outer { inner: Holder; tag: u32; }
data Choice { case First(token: Token in Issued); case Second; }
data SafeChoice { case Empty; case Holding(token: Token in Issued); }

machine make_outer() -> Outer
ensures result.inner.token.id == 0u32
    && result.inner.audited.id == 0u32
    && (result.inner.count as -ZeroStamped) == 0u32
    && result.inner.pair[1u64].id == 0u32
    && result.tag == 0u32
{
    mutable outer: Outer;
    outer
}

machine make_choice() -> Choice {
    let choice: Choice;
    choice
}

machine make_scalar() -> u32 in ZeroStamped ensures (result as -ZeroStamped) == 0u32 {
    mutable scalar: u32 in ZeroStamped;
    scalar
}

machine make_direct() -> Token in Issued ensures result.id == 0u32 {
    mutable direct: Token in Issued;
    direct
}

machine make_safe() -> u32 ensures result == 0u32 {
    let safe: SafeChoice;
    let empty_arr: [Token in Issued; 0];
    match safe {
        SafeChoice::Empty -> 0u32,
        SafeChoice::Holding { token } -> token.id,
    }
}

machine entry() -> u32 {
    let outer: Outer = make_outer();
    let choice: Choice = make_choice();
    let scalar: u32 in ZeroStamped = make_scalar();
    let direct: Token in Issued = make_direct();
    let from_choice: u32 = match choice {
        Choice::First { token } -> match token.id == 0u32 {
            true -> 0u32,
            false -> 1u32,
        },
        Choice::Second -> 1u32,
    };
    outer.inner.token.id
        + outer.inner.audited.id
        + (outer.inner.count as -ZeroStamped)
        + outer.inner.pair[1u64].id
        + outer.tag
        + from_choice
        + (scalar as -ZeroStamped)
        + direct.id
        + make_safe()
}
"#;
    assert_unsigned_invocation(positive, 0);

    // Verify every constructed structural field carries checked issuer evidence
    // (`establishments` non-empty) and tampering with it is refused by stage 06.
    let lowered = invocation(positive).unwrap();
    let issuer_id = lowered
        .module
        .machines
        .iter()
        .find(|machine| {
            machine.contract.declaration.as_ref().is_some_and(|decl| {
                lowered
                    .module
                    .identities
                    .text(decl.semantic_declaration)
                    .is_some_and(|name| name.contains("make_outer"))
            })
        })
        .expect("make_outer machine")
        .id;
    let issuer_changes: Vec<_> = lowered
        .module
        .types
        .structural_qualification_changes
        .iter()
        .filter(|change| change.machine == issuer_id)
        .collect();
    assert!(
        issuer_changes.len() >= 4
            && issuer_changes
                .iter()
                .all(|change| !change.establishments.is_empty()),
        "each zero-constructed routed record field must carry checked issuer evidence: {issuer_changes:?}"
    );
    let mut tampered = lowered;
    tampered
        .module
        .types
        .structural_qualification_changes
        .iter_mut()
        .find(|change| change.machine == issuer_id)
        .unwrap()
        .establishments
        .clear();
    refused(
        tampered,
        "a structural cast lacks both an existing membership and an authorized issuer route",
    );

    // 2. Negative twin: unauthorized machine cannot zero-initialize a local
    //    holding a field whose domain requires another issuer.
    let unauthorized_record = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
data Token { id: u32; }
domain Token::Issued access |layout|::IssuedBy<|reflect|::callable(mint)>;
data Holder { token: Token in Issued; }
machine mint() -> Holder { let h: Holder; h }
machine entry() -> u32 {
    let forged: Holder;
    forged.token.id
}
"#;
    let err = invocation(unauthorized_record).unwrap_err();
    assert!(
        err.detail
            .contains("not one of the domain's establishment routes"),
        "{err:?}"
    );

    // 3. Negative twin: unauthorized machine cannot zero-initialize a local
    //    holding a scalar field whose domain requires another issuer.
    let unauthorized_scalar = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
domain u32::Stamped access |layout|::IssuedBy<|reflect|::callable(mint)>;
data Box { value: u32 in Stamped; }
machine mint() -> Box { let b: Box; b }
machine entry() -> u32 {
    let forged: Box;
    forged.value as -Stamped
}
"#;
    let err = invocation(unauthorized_scalar).unwrap_err();
    assert!(
        err.detail
            .contains("not one of the domain's establishment routes"),
        "{err:?}"
    );

    // 4. Negative twin: zero-initializing a local whose field domain excludes
    //    zero fails proof checking even inside the authorized issuer.
    let excludes_zero = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
domain u32::PosStamped requires self > 0u32 access |layout|::IssuedBy<|reflect|::callable(make_box)>;
data Box { value: u32 in PosStamped; }
machine make_box() -> Box {
    let b: Box;
    b
}
machine entry() -> u32 {
    let b: Box = make_box();
    b.value as -PosStamped
}
"#;
    assert!(
        matches!(
            checked_invocation(excludes_zero).unwrap(),
            RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()
        ),
        "zero-initialized field whose domain excludes zero must fail proof checking"
    );

    // 5. Negative twin: zero-initializing a local with a first sum case payload
    //    whose domain requires another issuer is rejected.
    let unauthorized_sum = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
data Token { id: u32; }
domain Token::Issued access |layout|::IssuedBy<|reflect|::callable(mint)>;
data Choice { case First(token: Token in Issued); case Second; }
machine mint() -> Choice { let c: Choice; c }
machine entry() -> u32 {
    let c: Choice;
    match c {
        Choice::First { token } -> token.id,
        Choice::Second -> 0u32,
    }
}
"#;
    let err = invocation(unauthorized_sum).unwrap_err();
    assert!(
        err.detail
            .contains("not one of the domain's establishment routes"),
        "{err:?}"
    );
}

#[test]
fn repairs_after_partial_writes_to_qualified_locals_and_formals() {
    // 1. Partial writes + repair on a qualified local.
    let qualified_local = r#"
data Pair { left: u32; right: u32; }
domain Pair::Balanced requires embed(self.left) <= embed(self.right) + 1 && embed(self.right) <= embed(self.left) + 1;
machine entry() -> u32 {
    mutable p: Pair in Balanced = Pair { left: 5u32, right: 5u32 } as +Balanced;
    p.left = 10u32;
    p.right = p.left + 1u32;
    p.right
}
"#;
    assert_unsigned_invocation(qualified_local, 11);
    let unrepaired_local =
        qualified_local.replace("p.right = p.left + 1u32;", "p.right = p.left + 5u32;");
    assert!(
        matches!(
            checked_invocation(&unrepaired_local).unwrap(),
            RouteVerdict::Rejected { ref unproved, .. }
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::DataDomain { .. }))
        ),
        "unrepaired partial write on qualified local must reject"
    );

    // 2. Partial writes + repair on a qualified @mutable formal.
    let qualified_formal = r#"
data Pair { left: u32; right: u32; }
domain Pair::Balanced requires embed(self.left) <= embed(self.right) + 1 && embed(self.right) <= embed(self.left) + 1;
machine shift(p: @mutable Pair in Balanced)
requires p.left <= 100u32 && p.right <= 100u32
{
    p.left = p.left + 10u32;
    p.right = p.left + 1u32;
}
machine entry() -> u32 {
    mutable p: Pair in Balanced = Pair { left: 5u32, right: 5u32 } as +Balanced;
    shift(@mutable p);
    p.right
}
"#;
    assert_unsigned_invocation(qualified_formal, 16);
    let unrepaired_formal =
        qualified_formal.replace("p.right = p.left + 1u32;", "p.right = p.left + 5u32;");
    assert!(
        matches!(
            checked_invocation(&unrepaired_formal).unwrap(),
            RouteVerdict::Rejected { ref unproved, .. }
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::DataDomain { .. }))
        ),
        "unrepaired partial write on qualified formal must reject"
    );

    // 3. Partial writes + repair through a qualified local mutable reference.
    let qualified_local_ref = r#"
data Pair { left: u32; right: u32; }
domain Pair::Balanced requires embed(self.left) <= embed(self.right) + 1 && embed(self.right) <= embed(self.left) + 1;
machine shift(p: @mutable Pair in Balanced)
requires p.left <= 100u32 && p.right <= 100u32
{
    let r: @mutable Pair in Balanced = p;
    r.left = r.left + 10u32;
    r.right = r.left + 1u32;
}
machine entry() -> u32 {
    mutable p: Pair in Balanced = Pair { left: 5u32, right: 5u32 } as +Balanced;
    shift(@mutable p);
    p.right
}
"#;
    assert_unsigned_invocation(qualified_local_ref, 16);
    let unrepaired_ref =
        qualified_local_ref.replace("r.right = r.left + 1u32;", "r.right = r.left + 5u32;");
    assert!(
        matches!(
            checked_invocation(&unrepaired_ref).unwrap(),
            RouteVerdict::Rejected { ref unproved, .. }
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::DataDomain { .. }))
        ),
        "unrepaired partial write through qualified local reference must reject"
    );

    // 4. Minimal p1/p2 pair: setting `right = left + 1` proves both the named
    //    domain `Balanced` and the equivalent direct arithmetic postcondition.
    let p1_named = r#"
data Pair { left: u32; right: u32; }
domain Pair::Balanced requires embed(self.left) <= embed(self.right) + 1 && embed(self.right) <= embed(self.left) + 1;
machine step_named(p: @mutable Pair)
requires p.left == p.right && p.left <= 100u32
ensures p in Balanced
{
    p.right = p.left + 1u32;
}
machine step_direct(p: @mutable Pair)
requires p.left == p.right && p.left <= 100u32
ensures embed(p.left) <= embed(p.right) + 1 && embed(p.right) <= embed(p.left) + 1
{
    p.right = p.left + 1u32;
}
machine entry() -> u32 {
    mutable a: Pair = Pair { left: 5u32, right: 5u32 };
    mutable b: Pair = Pair { left: 5u32, right: 5u32 };
    step_named(@mutable a);
    step_direct(@mutable b);
    a.right + b.right
}
"#;
    assert_unsigned_invocation(p1_named, 12);

    // 5. a5 repair-helper composition on both a qualified formal and a qualified
    //    local, with an unrelated pure `reaches none` call during the open window.
    let a5_composition = r#"
data Pair { left: u32; right: u32; }
domain Pair::Balanced requires embed(self.left) <= embed(self.right) + 1 && embed(self.right) <= embed(self.left) + 1;
machine break_step(p: @mutable Pair)
requires p.left <= 100u32
ensures p.left <= 110u32
{
    p.left = p.left + 10u32;
}
machine repair_step(p: @mutable Pair)
requires p.left <= 110u32
ensures p in Balanced && p.left <= 110u32 && p.right <= 111u32
{
    p.right = p.left + 1u32;
}
machine pure_side(x: u32) -> u32
requires x <= 100u32
ensures result == x + 1u32
reaches none
{
    x + 1u32
}
machine compose_formal(p: @mutable Pair in Balanced) -> u32
requires p.left <= 50u32
ensures p.left <= 60u32 && p.right <= 61u32 && result == 42u32
{
    break_step(p as -Balanced);
    let side: u32 = pure_side(41u32);
    repair_step(p as -Balanced);
    side
}
machine entry() -> u32 {
    mutable p: Pair in Balanced = Pair { left: 5u32, right: 5u32 } as +Balanced;
    let s: u32 = compose_formal(@mutable p);
    break_step(@mutable p as -Balanced);
    repair_step(@mutable p as -Balanced);
    s + p.right
}
"#;
    // Wait: make break_step preserve exact upper bound for compose_formal:
    let a5_composition = a5_composition
        .replace(
            "ensures p.left <= 110u32",
            "ensures p.left == old(p.left) + 10u32",
        )
        .replace(
            "ensures p in Balanced && p.left <= 110u32 && p.right <= 111u32",
            "ensures p in Balanced && p.left == old(p.left) && p.right == old(p.left) + 1u32",
        );
    assert_unsigned_invocation(&a5_composition, 68);

    // Negative twin 5a: repair helper missing `ensures p in Balanced` rejects.
    let missing_guarantee = a5_composition.replace(
        "ensures p in Balanced && p.left == old(p.left) && p.right == old(p.left) + 1u32",
        "ensures p.left == old(p.left)",
    );
    let missing_verdict = checked_invocation(&missing_guarantee).unwrap();
    assert!(
        matches!(
            missing_verdict,
            RouteVerdict::Rejected { ref unproved, .. }
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::DataDomain { .. }))
        ),
        "repair helper without Balanced guarantee must reject: {missing_verdict:?}"
    );

    // Negative twin 5b: read-only observer during open window rejects.
    let read_only_observer = a5_composition.replace(
        "let side: u32 = pure_side(41u32);",
        "let side: u32 = observe_pair(p as -Balanced);",
    ) + "\nmachine observe_pair(p: @Pair) -> u32 reaches none { p.left }\n";
    assert!(
        matches!(
            checked_invocation(&read_only_observer).unwrap(),
            RouteVerdict::Rejected { ref unproved, .. }
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::DataDomain { .. }))
        ),
        "read-only observer of broken qualified value during open window must reject"
    );

    // Negative twin 5c: boundary/capability call during open window rejects.
    let boundary_during_window = format!(
        "boundary trait Host {{ machine ping() -> u32 reaches Host; }}\n{}",
        a5_composition.replace(
            "let side: u32 = pure_side(41u32);",
            "let side: u32 = Host::ping();",
        )
    );
    assert!(
        matches!(
            checked_invocation(&boundary_during_window).unwrap(),
            RouteVerdict::Rejected { ref unproved, .. }
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::DataDomain { .. }))
        ),
        "boundary call during open domain window must reject"
    );

    // Negative twin 5d: invalid default-domain entry is never bypassed by a repair helper.
    let default_domain_entry = r#"
data Strict requires embed(self.left) <= embed(self.right) { left: u32; right: u32; }
machine repair_strict(s: @mutable Strict)
ensures embed(s.left) <= embed(s.right)
{
    s.right = s.left;
}
machine entry() -> u32 {
    mutable s: Strict = Strict { left: 2u32, right: 5u32 };
    s.left = 10u32;
    repair_strict(@mutable s);
    s.right
}
"#;
    assert!(
        matches!(
            checked_invocation(default_domain_entry).unwrap(),
            RouteVerdict::Rejected { ref unproved, .. }
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::DataDomain { .. }))
        ),
        "passing a value with broken default domain to a repair helper must still reject"
    );
}

#[test]
fn provider_boundary_checked_result_provenance_admits_unconditional_issuer_domains_and_refuses_predicated_domains()
 {
    // Positive 1: a provider boundary returning an unconditional structural
    // domain owned by another issuer (`classify`) is admitted at the call site
    // because `requires_checked_result` gates native/host admission.
    let direct_issuer = r#"
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;
data Ticket { number: u32; }
domain Ticket::Classified access |layout|::IssuedBy<|reflect|::callable(classify)>;
machine classify(ticket: Ticket) -> Ticket in Classified { ticket as +Ticket::Classified }
boundary trait TicketBridge {
    machine make(number: u32) -> Ticket in Classified reaches none;
}
machine entry() -> u32 reaches TicketBridge {
    let ticket: Ticket in Ticket::Classified = TicketBridge::make(7u32);
    ticket.number
}
"#;
    let accepted = match checked_invocation(direct_issuer).unwrap() {
        RouteVerdict::Accepted(accepted) => accepted,
        verdict => panic!("expected unconditional issuer-gated result to check: {verdict:?}"),
    };
    let module = &accepted.elaboration.module;
    let boundary = module
        .interfaces
        .boundary_machines
        .iter()
        .find(|row| {
            module
                .identities
                .text(row.identity)
                .is_some_and(|text| text.contains("TicketBridge") && text.contains("make"))
        })
        .expect("TicketBridge::make boundary");
    assert!(
        boundary.requires_checked_result(
            &module.types.structural_domains,
            &module.types.scalar_qualifications.domains,
        ),
        "native/host admission must still require a checked provider"
    );

    // Positive 2: an inherited child domain (`Classified::Ready`) inherits
    // `Classified`'s issuer route and is likewise gated by `requires_checked_result`.
    let inherited_issuer = r#"
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;
data Ticket { number: u32; }
domain Ticket::Classified access |layout|::IssuedBy<|reflect|::callable(classify)>;
domain Ticket::Classified::Ready;
machine classify(ticket: Ticket) -> Ticket in Classified { ticket as +Ticket::Classified }
boundary trait TicketBridge {
    machine make(number: u32) -> Ticket in Classified::Ready reaches none;
}
machine entry() -> u32 reaches TicketBridge {
    let ticket: Ticket in Ticket::Classified::Ready = TicketBridge::make(7u32);
    ticket.number
}
"#;
    let accepted = match checked_invocation(inherited_issuer).unwrap() {
        RouteVerdict::Accepted(accepted) => accepted,
        verdict => panic!("expected inherited issuer-gated result to check: {verdict:?}"),
    };
    let module = &accepted.elaboration.module;
    let boundary = module
        .interfaces
        .boundary_machines
        .iter()
        .find(|row| {
            module
                .identities
                .text(row.identity)
                .is_some_and(|text| text.contains("TicketBridge") && text.contains("make"))
        })
        .expect("TicketBridge::make boundary");
    assert!(boundary.requires_checked_result(
        &module.types.structural_domains,
        &module.types.scalar_qualifications.domains,
    ));

    // Negative twin: a non-trivial predicate domain without an issuer-only
    // unconditional closure is still refused at the boundary call site.
    let predicated_domain = r#"
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;
data Ticket { number: u32; }
domain Ticket::Positive requires self.number > 0u32 access |layout|::IssuedBy<|reflect|::callable(classify)>;
machine classify(ticket: Ticket) -> Ticket in Positive requires ticket.number > 0u32 { ticket as +Ticket::Positive }
boundary trait TicketBridge {
    machine make(number: u32) -> Ticket in Positive reaches none;
}
machine entry() -> u32 reaches TicketBridge {
    let ticket: Ticket in Ticket::Positive = TicketBridge::make(7u32);
    ticket.number
}
"#;
    let RouteVerdict::FallBack(refusal) = checked_invocation(predicated_domain).unwrap() else {
        panic!("predicated structural result domain must still be refused");
    };
    assert!(
        refusal
            .detail
            .contains("boundary call needs its structural qualification proof"),
        "{refusal:?}"
    );
}

#[test]
fn authorized_boundary_issuer_admits_unconditional_content_domain_result() {
    let source = r#"
use {omega}/language/core/memory/content.omg as algebra;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/math/nat.omg as nat;
use {omega}/language/core/types/reflect.omg as reflect;
data ByteUnit {}
data Buffer { value: u64; }
domain Buffer::Owned access |layout|::IssuedBy<|reflect|::callable(Custody::acquire)>;
machine Owned::measure(subject: @Buffer) -> |algebra|::CountedQuantity<ByteUnit>
satisfies |algebra|::Content<Buffer, |algebra|::CountedQuantity<ByteUnit>>::project {
    |algebra|::CountedQuantity { magnitude: |nat|::Nat::Succ { prev: |nat|::Nat::Zero } }
}
boundary trait Custody {
    machine acquire() -> Buffer in Buffer::Owned reaches none;
    machine unissued() -> Buffer in Buffer::Owned reaches none;
}
machine entry() -> u64 reaches Custody {
    let buffer: Buffer in Buffer::Owned = Custody::acquire();
    buffer.value
}
"#;
    assert!(
        matches!(checked_invocation(source), Ok(RouteVerdict::Accepted(_))),
        "directly authorized issuer of content-bearing domain must check: {:?}",
        checked_invocation(source)
    );
    let unauthorized = source.replace("Custody::acquire()", "Custody::unissued()");
    let RouteVerdict::FallBack(refusal) = checked_invocation(&unauthorized).unwrap() else {
        panic!("unauthorized boundary returning a content-bearing domain must still refuse");
    };
    assert!(
        refusal
            .detail
            .contains("boundary call needs its structural qualification proof"),
        "{refusal:?}"
    );
}

/// An exact-machine issuer establishes its own declared result provenance on a
/// bare result (authority.md, "Requirement and exact-machine routes"), while an
/// unlisted machine returning a bare result without a cast is rejected.
#[test]
fn a_routed_result_without_its_cast_is_rejected() {
    let text = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
data Folder { id: u32; }
domain Folder::Writable access |layout|::IssuedBy<|reflect|::callable(default_folder)>;
machine default_folder() -> Folder ensures result in Writable {
    let issued: Folder in Writable = Folder { id: 3u32 } as +Writable;
    issued as -Writable
}
machine entry() -> u32 { default_folder().id }
"#;
    let typed = boundary_calls::typed(text);
    let accepted = entryless::judged_typed_result(&typed, false);
    assert!(
        matches!(accepted, Ok(RouteVerdict::Accepted(_))),
        "{accepted:?}"
    );
    // The authorized exact machine also establishes provenance on a bare result.
    let bare_exact = text.replace(
        "let issued: Folder in Writable = Folder { id: 3u32 } as +Writable;\n    issued as -Writable",
        "Folder { id: 3u32 }",
    );
    assert_ne!(bare_exact, text);
    let typed = boundary_calls::typed(&bare_exact);
    let accepted = entryless::judged_typed_result(&typed, false);
    assert!(
        matches!(accepted, Ok(RouteVerdict::Accepted(_))),
        "exact issuer bare result: {accepted:?}"
    );
    // An unlisted machine is not authorized by `IssuedBy<callable(default_folder)>`
    // and is rejected at its own body when returning a bare result.
    let unlisted = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
data Folder { id: u32; }
domain Folder::Writable access |layout|::IssuedBy<|reflect|::callable(default_folder)>;
machine default_folder() -> Folder ensures result in Writable { Folder { id: 3u32 } }
machine other_folder() -> Folder ensures result in Writable { Folder { id: 3u32 } }
machine entry() -> u32 { other_folder().id }
"#;
    let typed = boundary_calls::typed(unlisted);
    let violation = routed_result_violation(
        entryless::judged_typed_result(&typed, false),
        "unlisted issuer",
    );
    let other = unlisted.find("machine other_folder").unwrap() + "machine ".len();
    assert_eq!(violation.site.unwrap().span.start, other, "{violation:?}");
}

#[test]
fn uncalled_routed_provider_in_package_checks_boundary_permission_and_refuses_missing_or_direct_access()
 {
    let source = r#"
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;
data Cursor { handle: u64; secret: u64; }
domain Cursor::Open access |layout|::IssuedBy<|reflect|::callable(CursorFs::open_dir)>;
data ReadDir [linear] { cursor: Cursor in Cursor::Open; }
boundary trait CursorFs {
    machine open_dir() -> ReadDir reaches none;
    machine close_dir(d: ReadDir) -> u64 reaches none;
}
CursorProvider satisfies CursorFs {
    machine open_dir() -> ReadDir {
        ReadDir { cursor: Cursor { handle: 7u64, secret: 9u64 } as +Cursor::Open }
    }
    machine close_dir(d: ReadDir) -> u64 {
        let h: u64 = d.cursor.handle;
        let ReadDir { cursor } = move d;
        h
    }
}
machine entry() -> u64 { 0u64 }
"#;
    let checked_closure = |text: &str| {
        let typed = crate::prepare_fixture(boundary_calls::typed(text));
        let trees = typed.trees();
        let find_sym = |name: &str| {
            trees
                .traits()
                .iter()
                .map(|d| (d.name.as_str(), d.symbol))
                .chain(
                    trees
                        .conformances()
                        .iter()
                        .map(|d| (trees.symbols.name(d.symbol), d.symbol)),
                )
                .find(|(declared, _)| *declared == name)
                .unwrap()
                .1
        };
        let supplies = [crate::lowering::Supply {
            slot: find_sym("CursorFs"),
            provider: find_sym("CursorProvider"),
        }];
        let entries = [crate::tests::build_purpose::symbol(trees, "entry")];
        let subjects = [Some(crate::tests::build_purpose::package())];
        let prepared = crate::lowering::prepare_compilation(
            &typed,
            crate::lowering::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &entries,
                subjects: &subjects,
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &supplies,
            },
            terminal_codec::TerminalPublication::Portable,
        )
        .expect("fixture must lower to checker input");
        let verdicts = crate::judge_compilation(prepared.program);
        let Ok(RouteVerdict::Accepted(closure)) = verdicts.into_iter().next().unwrap() else {
            panic!("runtime closure did not accept");
        };
        closure
    };
    let accepted = checked_closure(source);
    let mut module = accepted.elaboration.module.clone();
    module.entry = None;
    let close_route = {
        let open_schema = module
            .types
            .structural_domains
            .iter()
            .find(|domain| {
                module
                    .identities
                    .text(domain.identity)
                    .is_some_and(|name| name.contains("Open"))
            })
            .and_then(|domain| domain.access_policy.as_ref())
            .map(|policy| policy.schema.source_revision().to_vec())
            .expect("Cursor::Open schema");
        let close_boundary = module
            .interfaces
            .boundary_machines
            .iter()
            .find(|row| {
                module
                    .identities
                    .text(row.identity)
                    .is_some_and(|text| text.contains("close_dir"))
            })
            .expect("CursorFs::close_dir boundary");
        let close_decl = close_boundary
            .declaration
            .as_ref()
            .expect("close_dir boundary declaration");
        let close_desc = (
            true,
            [
                module
                    .identities
                    .text(close_decl.source.semantic_declaration)
                    .expect("semantic declaration")
                    .as_bytes()
                    .to_vec(),
                module
                    .identities
                    .text(close_boundary.identity)
                    .expect("callable identity")
                    .as_bytes()
                    .to_vec(),
                open_schema,
            ],
        );
        vec![(
            close_desc,
            terminal_psi::StructuralEstablishmentRoute::BoundaryRequirement {
                declaration: close_decl.source.state.clone(),
                requirement_identity: close_boundary.identity,
            },
        )]
    };
    let (handle_identity, secret_identity) = module
        .types
        .structural_types
        .iter()
        .find_map(|ty| {
            let terminal_psi::StructuralTypeShape::Record { fields, .. } = &ty.shape else {
                return None;
            };
            let handle = fields
                .iter()
                .find(|f| module.identities.text(f.identity) == Some("handle"))?;
            let secret = fields
                .iter()
                .find(|f| module.identities.text(f.identity) == Some("secret"))?;
            Some((handle.identity, secret.identity))
        })
        .expect("Cursor handle and secret fields");
    let open_domain = module
        .types
        .structural_domains
        .iter_mut()
        .find(|domain| {
            module
                .identities
                .text(domain.identity)
                .is_some_and(|name| name.contains("Open"))
        })
        .expect("Cursor::Open domain");
    let policy = open_domain
        .access_policy
        .as_mut()
        .expect("Cursor::Open access policy");
    let handle_node = policy
        .schema
        .fields()
        .find(|(_, f)| f.name == "handle")
        .expect("handle schema node")
        .0;
    let secret_node = policy
        .schema
        .fields()
        .find(|(_, f)| f.name == "secret")
        .expect("secret schema node")
        .0;
    policy.readers.push((
        (
            handle_node,
            Some(vec![terminal_psi::StructuralPathSegment::Field(
                handle_identity,
            )]),
        ),
        close_route,
    ));
    policy.readers.push((
        (
            secret_node,
            Some(vec![terminal_psi::StructuralPathSegment::Field(
                secret_identity,
            )]),
        ),
        Vec::new(),
    ));
    policy.readers.sort_by_key(|((node, _), _)| *node);

    let candidate = module
        .interfaces
        .provider_candidates
        .iter()
        .find(|row| {
            module
                .identities
                .text(row.requirement_identity)
                .is_some_and(|text| text.contains("close_dir"))
        })
        .expect("CursorFs::close_dir candidate")
        .clone();
    let [schema] = module.interfaces.service_schemas.as_slice() else {
        panic!("expected one published service schema");
    };
    let package = crate::tests::build_purpose::package();
    module
        .interfaces
        .provider_selections
        .push(terminal_psi::TerminalProviderSelection {
            target: "windows_x86_64".to_owned(),
            composition_mode: semantic_vocabulary::source_selections::CompositionMode::Fused,
            schema_declaration: schema.declaration,
            schema_application: schema.application,
            provider_declaration: candidate.provider_declaration.identity(),
            provider_identity: candidate.provider_identity,
            provider_application: None,
            provider_package: Some(package),
            provider_custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody::Package(
                package,
            ),
        });

    terminal_semantics::structural_qualifications::validate(&module)
        .expect("uncalled routed provider in a package satisfies its boundary reader policy");

    // Negative twin 1: clearing the boundary reader permission must refuse the
    // uncalled routed provider rather than skipping its check.
    let mut missing_permission = module.clone();
    for domain in &mut missing_permission.types.structural_domains {
        if let Some(policy) = &mut domain.access_policy {
            for (_, readers) in &mut policy.readers {
                readers.clear();
            }
        }
    }
    let denied = terminal_semantics::structural_qualifications::validate(&missing_permission)
        .expect_err("routed provider without boundary permission must still be refused");
    assert_eq!(
        denied.detail,
        "this function is not allowed to read this value"
    );

    // Negative twin 2: a direct helper outside the boundary route is refused.
    let direct = source.replace(
        "machine entry() -> u64 { 0u64 }",
        "machine direct(d: ReadDir) -> u64 { let h: u64 = d.cursor.handle; let ReadDir { cursor } = move d; h }\nmachine entry() -> u64 { direct(CursorFs::open_dir()) }",
    );
    let accepted_direct = checked_closure(&direct);
    let mut direct_module = accepted_direct.elaboration.module.clone();
    direct_module.types.structural_domains = module.types.structural_domains.clone();
    let direct_denied = terminal_semantics::structural_qualifications::validate(&direct_module)
        .expect_err("direct unauthorized helper must be refused");
    assert_eq!(
        direct_denied.detail,
        "this function is not allowed to read this value"
    );

    // Negative twin 3: reading an unpermitted field inside the uncalled routed
    // provider is refused.
    let secret = source.replace("d.cursor.handle", "d.cursor.secret");
    let accepted_secret = checked_closure(&secret);
    let mut secret_module = accepted_secret.elaboration.module.clone();
    secret_module.entry = None;
    secret_module.types.structural_domains = module.types.structural_domains.clone();
    secret_module.interfaces.provider_selections = module.interfaces.provider_selections.clone();
    let secret_denied = terminal_semantics::structural_qualifications::validate(&secret_module)
        .expect_err("routed provider reading unpermitted field must be refused");
    assert_eq!(
        secret_denied.detail,
        "this function is not allowed to read this value"
    );
}

#[test]
fn domain_type_parameter_bounds_check_non_carrier_and_rigid_arguments() {
    let assert_rejected_bound = |name: &str, source: &str, expected: &str| {
        let verdict = checked_invocation(source).unwrap_or_else(|refused| {
            panic!("{name}: expected language rejection, got {refused:?}")
        });
        let RouteVerdict::Rejected { violations, .. } = verdict else {
            panic!("{name}: expected rejected verdict, got {verdict:?}");
        };
        assert!(
            violations.iter().any(|v| v.statement.contains(expected)),
            "{name}: expected `{expected}` in {violations:?}"
        );
    };

    let positive_copy = r#"
data CopyTag [copy] { v: u32; }
domain<Value [copy]> u32::CopyTagged<Value> requires self > 0u32;
machine entry() -> u32 {
    let a: u32 in CopyTagged<CopyTag> = 3u32 as +CopyTagged<CopyTag>;
    let b: u32 in CopyTagged<u32> = 4u32 as +CopyTagged<u32>;
    (a as -CopyTagged<CopyTag>) + (b as -CopyTagged<u32>)
}
"#;
    assert_unsigned_invocation(positive_copy, 7);

    for (name, decl, arg) in [
        ("affine", "data AffineTag { v: u32; }", "AffineTag"),
        ("linear", "data LinearTag [linear] { v: u32; }", "LinearTag"),
    ] {
        let negative = format!(
            r#"
{decl}
domain<Value [copy]> u32::CopyTagged<Value> requires self > 0u32;
machine entry() -> u32 {{
    let a: u32 in CopyTagged<{arg}> = 3u32 as +CopyTagged<{arg}>;
    a as -CopyTagged<{arg}>
}}
"#
        );
        assert_rejected_bound(
            name,
            &negative,
            "requires a `copy` type argument for parameter `Value`",
        );
    }

    let positive_linear = r#"
data LinearTag [linear] { v: u32; }
domain<Value [linear]> u32::LinearTagged<Value> requires self > 0u32;
machine entry() -> u32 {
    let a: u32 in LinearTagged<LinearTag> = 9u32 as +LinearTagged<LinearTag>;
    a as -LinearTagged<LinearTag>
}
"#;
    assert_unsigned_invocation(positive_linear, 9);

    for (name, decl, arg) in [
        ("scalar", "", "u32"),
        ("copy", "data CopyTag [copy] { v: u32; }", "CopyTag"),
        ("affine", "data AffineTag { v: u32; }", "AffineTag"),
    ] {
        let negative = format!(
            r#"
{decl}
domain<Value [linear]> u32::LinearTagged<Value> requires self > 0u32;
machine entry() -> u32 {{
    let a: u32 in LinearTagged<{arg}> = 9u32 as +LinearTagged<{arg}>;
    a as -LinearTagged<{arg}>
}}
"#
        );
        assert_rejected_bound(
            name,
            &negative,
            "requires a `linear` type argument for parameter `Value`",
        );
    }

    // Wrapped carrier: parameter `T` sits inside `Wrap<T>` rather than being the whole carrier.
    let positive_wrapped = r#"
data CopyTag [copy] { v: u32; }
data Wrap<T> { item: T; }
domain<T [copy]> Wrap<T>::CopyItem<T>;
machine entry() -> u32 {
    let w: Wrap<CopyTag> in CopyItem<CopyTag> =
        Wrap::<CopyTag> { item: CopyTag { v: 11u32 } } as +CopyItem<CopyTag>;
    let plain: Wrap<CopyTag> = w as -CopyItem<CopyTag>;
    plain.item.v
}
"#;
    assert_unsigned_invocation(positive_wrapped, 11);

    let negative_wrapped = positive_wrapped.replace("data CopyTag [copy]", "data CopyTag");
    assert_rejected_bound(
        "wrapped affine",
        &negative_wrapped,
        "requires a `copy` type argument for parameter `T`",
    );

    // Multi-parameter family checking both a bounded carrier and a bounded index parameter.
    let positive_paired = r#"
data CopyBox [copy] { v: u32; }
data LinearTag [linear] { id: u32; }
domain<T [copy], U [linear]> T::Paired<U>;
machine entry() -> u32 {
    let b: CopyBox in Paired<LinearTag> = CopyBox { v: 13u32 } as +Paired<LinearTag>;
    let plain: CopyBox = b as -Paired<LinearTag>;
    plain.v
}
"#;
    assert_unsigned_invocation(positive_paired, 13);

    let negative_paired_index =
        positive_paired.replace("data LinearTag [linear]", "data LinearTag");
    assert_rejected_bound(
        "paired non-linear index",
        &negative_paired_index,
        "requires a `linear` type argument for parameter `U`",
    );

    let negative_paired_carrier = positive_paired.replace("data CopyBox [copy]", "data CopyBox");
    assert_rejected_bound(
        "paired affine carrier",
        &negative_paired_carrier,
        "admits only a `copy` carrier",
    );

    // Generic machine forwarding a rigid type parameter into a bounded domain parameter.
    let positive_rigid = r#"
data CopyTag [copy] { v: u32; }
domain<Value [copy]> u32::CopyTagged<Value>;
machine unwrap<U [copy]>(x: u32 in CopyTagged<U>) -> u32 { x as -CopyTagged<U> }
machine entry() -> u32 {
    let x: u32 in CopyTagged<CopyTag> = 5u32 as +CopyTagged<CopyTag>;
    unwrap::<CopyTag>(x)
}
"#;
    assert_unsigned_invocation(positive_rigid, 5);

    let negative_rigid = positive_rigid.replace("unwrap<U [copy]>", "unwrap<U>");
    assert_rejected_bound(
        "unbounded rigid",
        &negative_rigid,
        "requires a `copy` type argument for parameter `Value`",
    );
}

#[test]
fn scalar_domain_patterns_work_in_transition_and_match_with_facts_and_psi_execution() {
    // 1. `transition` with scalar domain patterns (`u32::Small` alias, `u32::Positive`) proves
    //    `x > 0` on each matched arm so `20u32 / x` and `100u32 / x` are safe, and agrees under Terminal Psi.
    let transition_positive = r#"
domain u32::Positive requires self > 0;
domain u32::AtMostTen requires self <= 10;
domain u32::Small = u32::Positive & u32::AtMostTen;

machine divide_or_zero(x: u32) -> u32 ensures result <= 100u32 {
    transition x {
        u32::Small -> 20u32 / x,
        u32::Positive -> 100u32 / x,
        _ -> 99u32
    }
}
machine entry() -> u32 {
    divide_or_zero(4u32) + divide_or_zero(20u32) + divide_or_zero(0u32)
}
"#;
    // 20/4 = 5, 100/20 = 5, 0 -> 99 => total 109.
    assert_unsigned_invocation(transition_positive, 109);

    // Negative twin: dividing by `x` in the fallback `_` arm must be rejected as unproved.
    let transition_negative_fallback = transition_positive.replace("_ -> 99u32", "_ -> 20u32 / x");
    let rejected = checked_invocation(&transition_negative_fallback).unwrap();
    assert!(
        matches!(rejected, RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()),
        "division in fallback arm without Positive proof must be rejected: {rejected:?}"
    );

    // 2. `match` with scalar domain patterns (plain subject, row guard, and already-qualified subject).
    let match_positive = r#"
domain u32::Positive requires self > 0;
domain u32::AtMostTen requires self <= 10;

machine score(x: u32) -> u32 ensures result <= 100u32 {
    match x {
        u32::Positive if x <= 5u32 -> 20u32 / x,
        u32::Positive -> 40u32 / x,
        _ -> 7u32
    }
}
machine refine_positive(x: u32 in Positive) -> u32 ensures result <= 100u32 {
    match x {
        u32::AtMostTen -> (x as -Positive) + 1u32,
        _ -> 50u32
    }
}
machine entry() -> u32 {
    let p: u32 in Positive = 6u32 as +Positive;
    let q: u32 in Positive = 15u32 as +Positive;
    score(4u32) + score(8u32) + score(0u32) + refine_positive(p) + refine_positive(q)
}
"#;
    // score(4)=5, score(8)=5, score(0)=7, refine(6)=7, refine(15)=50 => total 74.
    assert_unsigned_invocation(match_positive, 74);

    // Negative twin: dividing by `x` in `match` fallback `_` arm must be rejected as unproved.
    let match_negative_fallback = match_positive.replace("_ -> 7u32", "_ -> 20u32 / x");
    let rejected_match = checked_invocation(&match_negative_fallback).unwrap();
    assert!(
        matches!(rejected_match, RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()),
        "division in match fallback arm must be rejected: {rejected_match:?}"
    );

    // Negative twin: domain pattern declared on `i32` applied to a `u32` subject must be rejected.
    let wrong_carrier = r#"
domain i32::PosI32 requires self > 0;
machine bad(x: u32) -> u32 {
    match x {
        i32::PosI32 -> 1u32,
        _ -> 0u32
    }
}
machine entry() -> u32 { bad(1u32) }
"#;
    let wrong_carrier_verdict = checked_invocation(wrong_carrier).unwrap();
    assert!(
        matches!(wrong_carrier_verdict, RouteVerdict::Rejected { ref violations, .. } if !violations.is_empty()),
        "domain pattern declared on another scalar carrier must be rejected: {wrong_carrier_verdict:?}"
    );
}

#[test]
fn unfolded_pure_boolean_machine_records_runtime_call_congruence_with_negative_twins() {
    let positive = include_str!(
        "../../../../../../../../../../samples/spec/language/abstract_signature_call/local/main.omg"
    );
    let negative = include_str!(
        "../../../../../../../../../../samples/spec/language/abstract_signature_call/invalid_local/main.omg"
    );
    let accepted = crate::tests::build_purpose::judge_build(&format!(
        "{positive}\nmachine build_entry() crashes? Trap {{ main(); }}\n"
    ))
    .unwrap();
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "abstract_signature_call/local positive failed: {accepted:?}"
    );
    let rejected = crate::tests::build_purpose::judge_build(&format!(
        "{negative}\nmachine build_entry() crashes? Trap {{ main(); }}\n"
    ))
    .unwrap();
    assert!(
        matches!(rejected, RouteVerdict::Rejected { .. }),
        "abstract_signature_call/invalid_local must be rejected: {rejected:?}"
    );

    let guarded = r#"
machine is_positive(x: u64) -> bool {
    x > 0u64
}
machine use_positive(x: u64) -> u64 requires is_positive(x) {
    100u64 / x
}
machine entry(x: u64) -> u64 {
    transition is_positive(x) {
        true -> use_positive(x),
        false -> 0u64
    }
}
"#;
    let guarded_verdict = checked_invocation(guarded).unwrap();
    assert!(
        matches!(guarded_verdict, RouteVerdict::Accepted(_)),
        "guarding on an unfolded pure Boolean machine must prove its contract: {guarded_verdict:?}"
    );

    let wrong_arm = guarded.replace(
        "true -> use_positive(x),\n        false -> 0u64",
        "true -> 0u64,\n        false -> use_positive(x)",
    );
    let wrong_arm_verdict = checked_invocation(&wrong_arm).unwrap();
    assert!(
        matches!(wrong_arm_verdict, RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()),
        "false arm of an unfolded pure Boolean machine must not prove its contract: {wrong_arm_verdict:?}"
    );
}
