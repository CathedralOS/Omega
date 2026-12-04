//! Membership facts follow exact runtime values independently of their
//! declared types. Storage transfers and invalidations come from the shared
//! storage graph; descriptor origins alone do not establish membership.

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
pub use analysis::{BodyMemberships, MembershipTest, TestedMembership, test_memberships_in};
pub(crate) use analysis::{MembershipFacts, analyze_bodies, analyze_bodies_from, analyze_from};
pub(crate) use inputs::refinement as input_membership_refinement;
pub(crate) use promises::normal_membership_refinement;
#[cfg(test)]
use promises::normal_result_membership_refinement;
pub use service::{same_boundary_memberships, validate_boundary_memberships};
pub(crate) use state::{MembershipError, MembershipFailure};

#[cfg(test)]
use analysis::{analyze_observations, capture_return};
use contracts::{
    Event, NormalSubjects, SubjectBinding, bind_result, call_contract, call_premises, is_result_subject,
    operation_event, parameter_declarations, result_binding, scalar_declarations,
    structural_declaration,
};
use domains::{
    Domain, declared_scalar_domains, domain_supplies, introduce, observe, required_domains,
};
use promises::{ReturnPromise, bind_return_fact, prepare_promises};
use state::{Dependencies, Dependency, Fact, Facts, Judged, Subject, unavailable};
use validation::{
    boundary_binding, seed_entry, transport_scalar_bindings, validate_headers, validate_predicates,
    validate_roster,
};

use std::collections::{BTreeMap, BTreeSet};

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
    DescriptorLocation, DescriptorPathSegment, DescriptorPosition, canonical_descriptor_location,
    descriptor_location,
};
use crate::descriptors::row_source::DescriptorRowSource;
