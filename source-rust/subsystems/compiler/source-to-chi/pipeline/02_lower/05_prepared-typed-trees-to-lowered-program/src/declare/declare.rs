// Publishes declaration identities, domain-separated contract commitments, and
// monomorphic conformance applications for bodyless boundaries and checked machines.
//
// The module splits into three submodules plus `direct_application`:
// - `boundary_sources` holds the reader-resolved identity coordinates and computes
//   the domain-separated SHA commitments (`checked_declaration` and
//   `provider_declaration`) over portable identities rather than module-local slots.
// - `boundaries` lowers `BoundaryNamespace` rows into `BoundaryMachineDeclaration`
//   entries on `TerminalModule`, attaching result lifetimes, reference outputs, and
//   content guarantees.
// - `commitment_types` finds the structural rows a contract clause can name, so a
//   commitment never scans the whole catalogue for one identity.
// - `direct_application` packages a nongeneric conformance realization together with
//   its commitment and report fingerprint so issued domains can check the evidence.

// Scope boundary: this module publishes declaration rows and commitments without
// resolving providers or executing bodies. Provider selection binds concrete
// implementations to these boundary requirements in a later pass.

pub(crate) mod boundary_sources;
pub(crate) use boundary_sources::{BoundaryDeclarationSource, provider_declaration};
pub(crate) mod boundaries;
pub(crate) mod commitment_types;

use std::sync::Arc;
use terminal_psi::NominalDeclarationIdentity;
use terminal_psi::{
    ClosedConformanceApplication, ClosedConformanceCallableResult,
    ClosedConformanceRealizationCallable, ClosedConformanceRow, ClosedConformanceSchema,
    ClosedConformanceSchemaKind,
};
use terminal_psi::{TargetMachineCallable, TerminalIdentityTableBuilder};

/// A monomorphic realization keeps both the requirement identity and the callable
/// that discharges it. This is also the evidence checked for issued domains.
pub(crate) fn direct_application(
    machine: &terminal_psi::TerminalMachine,
    identities: &TerminalIdentityTableBuilder,
    callable: terminal_psi::TerminalIdentityIndex,
    result: ClosedConformanceCallableResult,
    declaration_identity: terminal_psi::TerminalIdentityIndex,
    trait_identity: terminal_psi::TerminalIdentityIndex,
    requirement_declaration: NominalDeclarationIdentity,
    public_requirement_identity: terminal_psi::TerminalIdentityIndex,
    requirement_identity: terminal_psi::TerminalIdentityIndex,
    definition: Vec<u8>,
    trait_lifetime_arguments: Vec<Arc<str>>,
    trait_arguments: Vec<Arc<str>>,
) -> ClosedConformanceApplication {
    let schema = ClosedConformanceSchema {
        requirement_declaration: requirement_declaration.clone(),
        declaring_trait_identity: trait_identity,
        public_requirement_identity,
        requirement_identity,
        realization_identity: declaration_identity,
        definition,
        kind: ClosedConformanceSchemaKind::Nongeneric,
        lifetime_parameter_count: 0,
        parameter_kinds: Vec::new(),
        finite_tuples: None,
    };
    let row = ClosedConformanceRow {
        requirement_declaration,
        declaring_trait_identity: trait_identity,
        public_requirement_identity,
        family_tuple: Vec::new(),
        requirement_identity,
        realization_identity: declaration_identity,
        realization_callable_identity: Some(callable),
    };
    let mut application = ClosedConformanceApplication {
        owner: machine.id,
        declaration_identity,
        telescope: Vec::new(),
        trait_identity,
        trait_lifetime_arguments,
        trait_arguments,
        realization_callables: vec![ClosedConformanceRealizationCallable {
            source_callable_identity: callable,
            callable: TargetMachineCallable::Machine(machine.id),
            result,
        }],
        schemas: vec![schema],
        static_applications: vec![terminal_psi::ClosedConformanceStaticApplication {
            public_requirement_identity,
            realization_identity: declaration_identity,
            source_callable_identity: callable,
            callable: TargetMachineCallable::Machine(machine.id),
            application_commitment: None,
            method_arguments: Vec::new(),
        }],
        rows: vec![row],
        report_fingerprint: 0,
        commitment: Default::default(),
    };
    application.commitment = terminal_psi::closed_conformance_application_commitment(
        identities.as_table(),
        &application,
    );
    application.report_fingerprint =
        terminal_psi::closed_conformance_application_report_fingerprint(
            identities.as_table(),
            &application,
        );
    application
}
