// Unit tests for `access_lifecycles::selected_profile_call` verifying exact
// caller, operation invocation site, and boundary matching.

use super::*;
use semantic_vocabulary::{BoundaryMachineId, EdgeId};
use terminal_psi::{
    NominalDeclarationIdentity, OperationResult, ProviderCandidateConformance, ProviderRefinement,
    ProviderSignature, TerminalIdentityIndex,
};

fn call() -> InstalledProviderCallEvidence {
    let identity = TerminalIdentityIndex(1);
    let boundary = BoundaryMachineId::new(7).unwrap();
    InstalledProviderCallEvidence {
        caller: MachineId::new(3).unwrap(),
        invocation_site: InvocationSite::Operation(OperationId::new(11).unwrap()),
        boundary,
        provider: ProviderCandidateConformance {
            boundary,
            requirement_identity: identity,
            source_requirement_identity: identity,
            declaration_application: TerminalIdentityIndex(0),
            receiving_application: TerminalIdentityIndex(0),
            receiving_region_arguments: vec![],
            provider_identity: identity,
            provider_declaration: NominalDeclarationIdentity::new(identity),
            candidate_identity: identity,
            source_candidate_identity: identity,
            source_candidate_package_identity: None,
            candidate: MachineId::new(4).unwrap(),
            signature: ProviderSignature::empty(),
            refinement: ProviderRefinement::empty(),
        },
        result: OperationResult::Unit,
        scalar_arguments: vec![],
        structural_arguments: vec![],
        completion_claim_sources: vec![],
        completion_receipts: vec![],
    }
}

#[test]
fn profile_binding_requires_the_exact_selected_call_occurrence() {
    let call = call();
    let caller = call.caller;
    let operation = call.invocation_site.operation().unwrap();
    let boundary = call.boundary;
    assert!(
        selected_profile_call(std::slice::from_ref(&call), caller, operation, boundary).is_ok()
    );
    assert!(selected_profile_call(&[], caller, operation, boundary).is_err());
    assert!(
        selected_profile_call(&[call.clone(), call.clone()], caller, operation, boundary).is_err()
    );
    let mut changed = call.clone();
    changed.caller = MachineId::new(5).unwrap();
    assert!(selected_profile_call(&[changed], caller, operation, boundary).is_err());
    let mut changed = call.clone();
    changed.boundary = BoundaryMachineId::new(8).unwrap();
    assert!(selected_profile_call(&[changed], caller, operation, boundary).is_err());
    let mut changed = call.clone();
    changed.invocation_site = InvocationSite::Operation(OperationId::new(12).unwrap());
    assert!(selected_profile_call(&[changed], caller, operation, boundary).is_err());
    let mut changed = call;
    changed.invocation_site = InvocationSite::ExternalCompletion(EdgeId::new(11).unwrap());
    assert!(selected_profile_call(&[changed], caller, operation, boundary).is_err());
}
