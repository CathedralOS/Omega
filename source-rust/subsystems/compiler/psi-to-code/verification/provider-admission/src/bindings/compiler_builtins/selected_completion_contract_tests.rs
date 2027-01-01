// Unit tests verifying that `boundary_contract_matches_selected_schema` rejoins
// exact selected rows, completion kinds, and domain promises without wildcards.

use super::*;
use build_providers::plans::{ProviderBinding, ProviderPlanRow, ServiceMethod};
use semantic_vocabulary::BoundaryMachineId;
use terminal_psi::{
    BoundaryDeclarationRole, BoundaryMachineResult, NominalDeclarationIdentity,
    TerminalIdentityIndex,
};

fn declaration() -> BoundaryMachineDeclaration {
    BoundaryMachineDeclaration {
        id: BoundaryMachineId::new(1).unwrap(),
        declaration: None,
        numeric_intrinsic: None,
        role: BoundaryDeclarationRole::Callable,
        kind: semantic_vocabulary::BoundaryRequirementKind::Trait,
        completion: BoundaryCompletion::NormalReturn,
        unconditional_termination: true,
        identity: TerminalIdentityIndex::ABSENT,
        owner: NominalDeclarationIdentity::new(TerminalIdentityIndex::ABSENT),
        attachment: None,
        parameter_order: Vec::new(),
        scalar_parameters: Vec::new(),
        scalar_secret_parameters: Vec::new(),
        crash_routes: Vec::new(),
        structural_parameters: Vec::new(),
        result: BoundaryMachineResult::Unit,
        result_lifetimes: None,
        requires: Vec::new(),
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        normal_qualifications: Vec::new(),
        scalar_domain_requirements: Vec::new(),
        scalar_requires: Vec::new(),
        scalar_ensures: Vec::new(),
        reference_outputs: Vec::new(),
        program_local_root_introductions: Vec::new(),
        content_guarantees: Vec::new(),
        fixed_service_reach: Vec::new(),
        service_reach_is_installation_bound: false,
        owning_service: None,
        published_synchronous_entries: Vec::new(),
        published_service_ceiling: Vec::new(),
    }
}

#[test]
fn exact_selected_rows_rejoin_declared_completion_without_wildcards() {
    // This unit checks completion and returned-domain promises; actual ABI and
    // artifact custody are checked by the source-free native control.
    let module = terminal_psi::TerminalModule::declarations();
    let mut plan = ProviderPlan::default();
    let declared = plan.identities.intern("Boundary::invoke");
    let first = plan.identities.intern("Boundary::invoke<First>");
    let second = plan.identities.intern("Boundary::invoke<Second>");
    let surface = std::sync::Arc::make_mut(&mut plan.schema.declaration);
    surface.identities.intern("unrelated schema coordinate");
    let method = surface.identities.intern("Boundary::invoke");
    assert_ne!(
        declared, method,
        "row and schema IDs belong to different tables"
    );
    surface.methods.push(ServiceMethod {
        requirement_identity: method,
        completion: BoundaryCompletion::NormalReturn,
        terminates_guarantee: true,
        ..Default::default()
    });
    plan.rows = [first, second]
        .map(|requirement_identity| ProviderPlanRow {
            method: "invoke".into(),
            requirement_identity,
            declared_requirement_identity: declared,
            calling_signature: semantic_vocabulary::CallingSignatureId::new(1),
            requirement_lifetime_partition: Vec::new(),
            admitted_same_stack_bytes: 0,
            binding: ProviderBinding::Syscall { number: 60 },
        })
        .to_vec();
    let original = declaration();
    for selected in ["Boundary::invoke<First>", "Boundary::invoke<Second>"] {
        assert!(boundary_contract_matches_selected_schema(
            &module, &original, &plan, selected
        ));
    }
    assert!(!boundary_contract_matches_selected_schema(
        &module,
        &original,
        &plan,
        "Boundary::invoke<Other>"
    ));
    assert!(
        !boundary_contract_matches_selected_schema(&module, &original, &plan, "Boundary::invoke"),
        "a template is not an implicit selected local application"
    );
    let mut changed = plan.clone();
    changed.rows.push(changed.rows[0].clone());
    assert!(!boundary_contract_matches_selected_schema(
        &module,
        &original,
        &changed,
        "Boundary::invoke<First>"
    ));
    let mut changed = plan.clone();
    changed.rows[0].declared_requirement_identity = changed.identities.intern("Other::invoke");
    assert!(!boundary_contract_matches_selected_schema(
        &module,
        &original,
        &changed,
        "Boundary::invoke<First>"
    ));
    let mut changed = plan.clone();
    std::sync::Arc::make_mut(&mut changed.schema.declaration)
        .methods
        .clear();
    assert!(!boundary_contract_matches_selected_schema(
        &module,
        &original,
        &changed,
        "Boundary::invoke<First>"
    ));
    let mut changed = plan.clone();
    let surface = std::sync::Arc::make_mut(&mut changed.schema.declaration);
    surface.methods.push(surface.methods[0].clone());
    assert!(!boundary_contract_matches_selected_schema(
        &module,
        &original,
        &changed,
        "Boundary::invoke<First>"
    ));
    let mut extra_promise = original.clone();
    extra_promise
        .membership_ensures
        .push(terminal_psi::RuntimeDomainMembership::Scalar {
            subject: semantic_vocabulary::ScalarTerm::value(
                semantic_vocabulary::ValueId::new(1).unwrap(),
                semantic_vocabulary::ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ),
            ),
            domain: semantic_vocabulary::ScalarDomainId::new(1).unwrap(),
        });
    assert!(!boundary_contract_matches_selected_schema(
        &module,
        &extra_promise,
        &plan,
        "Boundary::invoke<First>"
    ));
    let mut extra_schema_promise = plan.clone();
    std::sync::Arc::make_mut(&mut extra_schema_promise.schema.declaration).methods[0]
        .domain_memberships
        .push(service_surface::ServiceDomainMembership {
            subject: service_surface::ServiceMembershipSubject::NormalResult,
            path: Vec::new(),
            domain: "another-domain-application".into(),
        });
    assert!(!boundary_contract_matches_selected_schema(
        &module,
        &original,
        &extra_schema_promise,
        "Boundary::invoke<First>"
    ));
    let mut changed = original.clone();
    changed.unconditional_termination = false;
    assert!(!boundary_contract_matches_selected_schema(
        &module,
        &changed,
        &plan,
        "Boundary::invoke<First>"
    ));
    changed = original.clone();
    changed.completion = BoundaryCompletion::External(ExternalCompletionKind::ProcessExit);
    assert!(!boundary_contract_matches_selected_schema(
        &module,
        &changed,
        &plan,
        "Boundary::invoke<First>"
    ));
    let mut ordinary = plan;
    ordinary.rows.truncate(1);
    ordinary.rows[0].requirement_identity = declared;
    ordinary.rows[0].calling_signature = None;
    assert!(boundary_contract_matches_selected_schema(
        &module,
        &original,
        &ordinary,
        "Boundary::invoke"
    ));
}
