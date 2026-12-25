// Golden-byte regression tests verifying that domain, quotient, and access
// lifecycle declarations re-encode identically to recorded artifact fixtures.

use access_admission::PlacementSnapshot;
use access_vocabulary::BoundaryReach;
use layout_plans::LayoutPlanReport;
use psi_declaration_encoding::{
    CodecError,
    access::lifecycles::{decode_access_lifecycle_catalog, encode_access_lifecycle_catalog},
    domains::Domain,
    encode_quotient_catalog, encode_structural_domain_declaration,
    fields::Field,
    quotients::decode_quotient_catalog,
    wire::Reader,
};
use semantic_vocabulary::{
    BoundaryMachineId, DomainSemanticId, StructuralDomainId, StructuralFieldId, StructuralTypeId,
};
use terminal_psi::{
    TerminalAccessLifecycleExecution, TerminalAccessLifecycleOperation,
    TerminalAccessLifecyclePlan, TerminalAccessOwner, TerminalAccessStorage, TerminalIdentityIndex,
};

// The Psi artifact writer at 296ef7ad0bf produced these records. Native program
// identities must retain their bytes when the declarations are written again.
#[test]
fn structural_domain_identity_keeps_its_predicate_and_membership() {
    let bytes = include_bytes!("fixtures/identity/domain.bin");
    let mut reader = Reader::new(bytes);
    let domain = Domain::read(&mut reader).unwrap();
    assert_eq!(reader.remaining(), 0);
    assert!(domain.predicate.is_some());
    assert_eq!(
        domain.required_memberships,
        Some(vec![DomainSemanticId::new(6).unwrap()])
    );
    assert_eq!(
        encode_structural_domain_declaration(&domain).unwrap(),
        bytes
    );
}

#[test]
fn quotient_identity_keeps_its_representation_and_relation() {
    let bytes = include_bytes!("fixtures/identity/quotients.bin");
    let catalog = decode_quotient_catalog(bytes).unwrap();
    assert_eq!(catalog.representations[0].formation.relation.as_ref(), "=");
    assert_eq!(encode_quotient_catalog(&catalog).unwrap(), bytes);
}

#[test]
fn retired_access_lifecycle_fixture_fails_closed_and_view_plan_round_trips() {
    // `fixtures/identity/access.bin` encodes the retired `Initialize` (tag 0)
    // lifecycle removed by PR #26137 and must fail closed at decode time.
    let legacy_bytes = include_bytes!("fixtures/identity/access.bin");
    assert_eq!(
        decode_access_lifecycle_catalog(legacy_bytes),
        Err(CodecError::InvalidTag("access lifecycle operation", 0)),
    );

    // Live `View` plans round-trip canonically and reject non-empty content domains.
    let placement = PlacementSnapshot {
        layout: LayoutPlanReport {
            schema_report_fingerprint: 1,
            entries: Vec::new(),
            offsets: Some(Vec::new()),
            size: Some(0),
            align: 1,
        },
        access: Vec::new(),
        reach: BoundaryReach::from_services(Vec::new()),
    }
    .validate()
    .unwrap();
    let mut plans = vec![TerminalAccessLifecyclePlan {
        boundary: BoundaryMachineId::new(1).unwrap(),
        target: None,
        operation: TerminalAccessLifecycleOperation::View,
        execution: TerminalAccessLifecycleExecution::SelectedProvider,
        schema: StructuralTypeId::new(2).unwrap(),
        image_fields: vec![StructuralFieldId::new(3).unwrap()],
        storage: TerminalAccessStorage {
            carrier: StructuralTypeId::new(13).unwrap(),
            owner: TerminalAccessOwner::Extent,
            base: StructuralFieldId::new(4).unwrap(),
            length: StructuralFieldId::new(5).unwrap(),
            granted: StructuralDomainId::new(6).unwrap(),
            vacant: None,
            resident: None,
        },
        policy_identity: TerminalIdentityIndex(7),
        policy_plan_machine_identity: TerminalIdentityIndex(8),
        schema_identity: TerminalIdentityIndex(9),
        placement,
    }];
    let encoded = encode_access_lifecycle_catalog(&plans).unwrap();
    let decoded = decode_access_lifecycle_catalog(&encoded).unwrap();
    assert_eq!(decoded, plans);
    assert_eq!(
        decoded[0].storage.carrier,
        StructuralTypeId::new(13).unwrap()
    );
    plans[0].storage.vacant = Some(StructuralDomainId::new(10).unwrap());
    assert_eq!(
        encode_access_lifecycle_catalog(&plans),
        Err(CodecError::NonCanonicalEncoding),
    );
}
