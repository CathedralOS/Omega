// Runtime domain membership dataflow over Terminal Psi.
//
// We track exact scalar and structural domain memberships on live values and
// canonical storage paths independently of their declared types. Each machine
// runs a forward meet-at-join pass (`analysis.rs`) over the shared
// borrowed-storage descriptor graph: `contracts.rs` and `inputs.rs` rebase
// call-site requirements and termination premises onto actual arguments,
// `domains.rs` resolves domain implication closures and storage dependency
// sets (value image plus contained referents), `state.rs` maintains the sorted
// `Facts` lattice and write-invalidation rules, and `promises.rs` checks that
// every normal return establishes its promised memberships unless satisfied by
// a pure predicate, exact issuer, or content-conservation law. `service.rs`
// projects boundary memberships into portable service-surface coordinates.

// These are checking-time proof facts, not declared defaults or runtime
// custody owners. Descriptor origins alone never establish membership, and
// pure-predicate domains stay ordinary postconditions without inventing extra
// issuer obligations.

mod analysis;
mod contracts;
mod domains;
mod inputs;
mod promises;
mod service;
mod state;
#[cfg(test)]
mod tests;
mod validation;

#[cfg(test)]
pub(crate) use analysis::analyze;
pub use analysis::{
    BodyMemberships, MembershipTest, TestedMembership, test_memberships_in,
    test_memberships_in_storage,
};
pub(crate) use analysis::{
    MembershipFacts, PreparedMembershipHeaders, analyze_bodies, analyze_bodies_from, analyze_from,
    prepare_membership_headers,
};
pub(crate) use inputs::refinement as input_membership_refinement;
pub(crate) use promises::normal_membership_refinement;
#[cfg(test)]
use promises::normal_result_membership_refinement;
pub use service::{same_boundary_memberships, service_memberships, validate_boundary_memberships};
pub(crate) use state::{MembershipError, MembershipFailure};

#[cfg(test)]
use analysis::{analyze_observations, capture_return};
use contracts::{
    Event, NormalSubjects, SubjectBinding, bind_result, call_contract, call_premises,
    is_result_subject, operation_event, parameter_declarations, result_binding,
    scalar_declarations, structural_declaration,
};
use domains::{
    Domain, declared_scalar_domains, domain_supplies, introduce, observe, required_domains,
};
use promises::{ReturnPromise, bind_return_fact, prepare_promises};
use state::{Dependencies, Dependency, DependencySet, Fact, Facts, Judged, Subject, unavailable};
use validation::{
    boundary_binding, seed_entry, transport_scalar_bindings, validate_headers, validate_predicates,
    validate_roster,
};

use semantic_vocabulary::{
    ContentPlaceVersion, EdgeId, MachineId, PlaceId, ScalarDomainId, ScalarTerm, ScalarType,
    StructuralDomainId, StructuralTypeId, ValueId,
};
use terminal_psi::{
    CallSite, Operation, OperationResult, RuntimeDomainMembership, StructuralParameterDeclaration,
    StructuralPathQualification, TargetMachineCallable, TerminalMachine, TerminalModule,
    ValueDeclaration,
};

use crate::descriptors::descriptor_lifetimes::{
    DescriptorLocation, DescriptorPathSegment, DescriptorPosition, StructuralTypeIndex,
};
use crate::descriptors::row_source::DescriptorRowSource;

pub(crate) fn purge_thread_local_scratch() {
    analysis::purge_thread_local_scratch();
}
