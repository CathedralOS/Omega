// Support test module for `providers::selections`: pins the published v6
// `SelectedProviderPlanFacts` closure digest, custody ordering for numeric
// declarations, and multi-row local bindings sharing one declared requirement.

use crate::plans::ProviderBinding;
use component_description::retained_plan::ProviderPlanInput;

use crate::plans::selected_plan_fixture::selected_plan;

#[test]
fn selection_identity_matches_the_published_v6_digest() {
    let empty = crate::selections::SelectedProviderPlanFacts::default();
    let selected =
        crate::selections::SelectedProviderPlanFacts::from_selected_plans(vec![selected_plan()])
            .unwrap();
    for facts in [&empty, &selected] {
        assert_eq!(
            facts.report_fingerprint().to_le_bytes(),
            facts.identity_digest().as_bytes()[..8]
        );
        for (index, (plan, key)) in facts.plans_with_report_fingerprints().enumerate() {
            assert_eq!(
                key.to_le_bytes(),
                facts.plan_digests()[index].as_bytes()[..8]
            );
            assert_eq!(key, plan.report_fingerprint());
        }
        let mut stale = facts.recovery_candidate();
        stale.report_fingerprint ^= 1;
        assert!(stale.validate().is_err());
    }
    assert_eq!(
        wire::digest_encoder::hex(empty.identity_digest().as_bytes()),
        "9dc5575919c534d6a04a6209cbf188df9a8f5295f8c25ce681f37b95d86a5193"
    );
    assert_eq!(
        wire::digest_encoder::hex(selected.identity_digest().as_bytes()),
        "7ce007d2b017a9bbf50f7a76d98c44cbbafca0a9ba0b03dd91572b46effbee72"
    );
}

#[test]
fn direct_and_settled_joins_preserve_plan_order_and_evidence() {
    use super::SelectedProviderPlanFacts;
    let plan = |index: u8| {
        let mut plan = selected_plan();
        plan.name = format!("provider-{index:02}").into_boxed_str();
        let package = semantic_vocabulary::PackageKeyIdentity::from_digest([index; 32]);
        let surface = std::sync::Arc::make_mut(&mut plan.schema.declaration);
        surface.trait_package_identity = package;
        surface.receiver_applications[0].trait_package_identity = package;
        plan
    };
    let initial = SelectedProviderPlanFacts::from_selected_plans(vec![plan(3)]).unwrap();
    let mut collision = plan(3);
    collision.name = "other".into();
    assert!(
        initial
            .clone()
            .with_direct_boundary_plans(vec![collision])
            .is_err()
    );
    let joined = initial
        .with_direct_boundary_plans(vec![plan(4), plan(1)])
        .unwrap()
        .with_toolchain_settled_plan(plan(2))
        .unwrap();
    let together =
        SelectedProviderPlanFacts::from_selected_plans((1..=4).rev().map(plan).collect()).unwrap();
    assert_eq!(joined.plans(), together.plans());
    assert_eq!(joined.identity_digest(), together.identity_digest());
    for (index, (member, key)) in joined.plans_with_report_fingerprints().enumerate() {
        assert_eq!(member.report_fingerprint(), key);
        assert_eq!(joined.plan_digests()[index], member.identity_digest());
        assert_eq!(
            joined.plan_schema_digests()[index],
            member.schema_identity_digest()
        );
        assert_eq!(joined.plan_by_exact_evidence(key, member), Some(member));
        assert_eq!(
            joined.is_toolchain_settled(member),
            member.name.as_ref() == "provider-02"
        );
    }
    assert_eq!(joined.recovery_candidate().validate().unwrap(), joined);
}

#[test]
fn selected_custody_binds_numeric_declarations_in_canonical_row_order() {
    let mut plan = selected_plan();
    plan.provider_declaration = Some("SelectedMap".into());
    plan.rows[0].binding = ProviderBinding::CompilerIntrinsic {
        machine: "Catalog::consume".into(),
    };
    let declaration = std::sync::Arc::make_mut(&mut plan.schema.declaration);
    let requirement = declaration.identities.intern("Boundary::produce(opaque)");
    let mut method = declaration.methods[0].clone();
    method.name = "produce".into();
    method.requirement_identity = requirement;
    method.declared_type_signature = [0x72; 32];
    declaration.methods[0].declared_type_signature = [0x31; 32];
    declaration.methods.push(method);
    declaration.receiver_applications[0]
        .requirement_identities
        .push(requirement);
    let mut row = plan.rows[0].clone();
    row.method = "produce".into();
    row.requirement_identity = plan.identities.intern("Boundary::produce(opaque)");
    row.declared_requirement_identity = row.requirement_identity;
    row.binding = ProviderBinding::CompilerIntrinsic {
        machine: "Catalog::produce".into(),
    };
    plan.rows.push(row);
    plan.row_numeric_realizations = vec![
        Some("ConsumeDeclaration".into()),
        Some("ProduceDeclaration".into()),
    ];
    let preimage = plan.identity_preimage();
    let input = ProviderPlanInput::read(&preimage, plan.identity_digest().as_bytes()).unwrap();
    assert_eq!(
        input
            .rows
            .iter()
            .map(|row| row.declared_requirement)
            .collect::<Vec<_>>(),
        ["Boundary::consume(opaque)", "Boundary::produce(opaque)"],
    );
    let facts = |plan| {
        crate::selections::SelectedProviderPlanFacts::from_selected_plans(vec![plan]).unwrap()
    };
    let selected = facts(plan.clone());
    let mut reordered = plan.clone();
    reordered.rows.reverse();
    reordered.row_numeric_realizations.reverse();
    assert_eq!(
        selected.identity_digest(),
        facts(reordered).identity_digest()
    );
    let mut substituted = plan.clone();
    substituted.row_numeric_realizations.swap(0, 1);
    assert_eq!(plan.identity_digest(), substituted.identity_digest());
    assert_ne!(
        selected.identity_digest(),
        facts(substituted).identity_digest()
    );
    plan.row_numeric_realizations.pop();
    assert!(
        crate::selections::SelectedProviderPlanFacts::from_selected_plans(vec![plan])
            .unwrap_err()
            .contains("incomplete external row declarations")
    );
}

#[test]
fn exact_local_rows_share_a_schema_without_sharing_bindings() {
    let mut plan = selected_plan();
    let declared = plan.rows[0].requirement_identity;
    plan.rows[0].requirement_identity = plan.identities.intern("Boundary::consume<First>(opaque)");
    plan.rows[0].calling_signature = semantic_vocabulary::CallingSignatureId::new(11);
    plan.rows[0].binding = ProviderBinding::Syscall { number: 1 };
    let mut second = plan.rows[0].clone();
    second.requirement_identity = plan.identities.intern("Boundary::consume<Second>(opaque)");
    second.calling_signature = semantic_vocabulary::CallingSignatureId::new(12);
    second.binding = ProviderBinding::Syscall { number: 2 };
    plan.rows.push(second);
    assert!(plan.validate_against_schema().is_empty());
    let facts =
        crate::selections::SelectedProviderPlanFacts::from_selected_plans(vec![plan.clone()])
            .unwrap();
    for (identity, number) in [
        ("Boundary::consume<First>(opaque)", 1),
        ("Boundary::consume<Second>(opaque)", 2),
    ] {
        let (_, row) = facts.selected_requirement_row(identity).unwrap();
        assert_eq!(row.binding, ProviderBinding::Syscall { number });
        assert_eq!(row.declared_requirement_identity, declared);
    }
    assert!(
        facts
            .selected_requirement_row("Boundary::consume<Dormant>(opaque)")
            .is_none()
    );
    assert!(
        facts
            .selected_requirement_row("Boundary::consume(opaque)")
            .is_none()
    );
    let bytes = plan.identity_preimage();
    let input = ProviderPlanInput::read(&bytes, plan.identity_digest().as_bytes()).unwrap();
    assert_eq!(input.rows.len(), 2);
    assert!(input.rows.iter().all(
        |row| row.declared_requirement == "Boundary::consume(opaque)"
            && row.calling_signature.is_some()
    ));
    let mut changed = plan.clone();
    changed.rows[0].binding = ProviderBinding::CompilerIntrinsic {
        machine: "Unrelated::operation".into(),
    };
    assert!(!changed.validate_candidate_against_schema().is_empty());
    assert!(
        ProviderPlanInput::read(
            &changed.identity_preimage(),
            changed.identity_digest().as_bytes()
        )
        .is_err()
    );
    let mut wrong_declaration = plan.clone();
    wrong_declaration.rows[0].declared_requirement_identity = wrong_declaration
        .identities
        .intern("Other::consume(opaque)");
    assert!(
        !wrong_declaration
            .validate_candidate_against_schema()
            .is_empty()
    );
    assert!(
        ProviderPlanInput::read(
            &wrong_declaration.identity_preimage(),
            wrong_declaration.identity_digest().as_bytes()
        )
        .is_err()
    );
    let mut duplicate = plan.clone();
    duplicate.rows.push(duplicate.rows[0].clone());
    assert!(!duplicate.validate_candidate_against_schema().is_empty());
    let mut missing = plan;
    missing.rows[0].calling_signature = None;
    assert!(!missing.validate_candidate_against_schema().is_empty());
}
