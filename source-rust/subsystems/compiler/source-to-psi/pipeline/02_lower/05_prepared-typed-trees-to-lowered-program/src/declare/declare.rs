pub(crate) mod boundary_sources;
pub(crate) use boundary_sources::{BoundaryDeclarationSource, provider_declaration};
pub(crate) mod boundaries;

use terminal_psi::NominalDeclarationIdentity;
use terminal_psi::{
    ClosedConformanceApplication, ClosedConformanceCallableResult,
    ClosedConformanceRealizationCallable, ClosedConformanceRow, ClosedConformanceSchema,
    ClosedConformanceSchemaKind,
};
use terminal_psi::{TargetMachineCallable, TerminalIdentityTableBuilder};

/// A monomorphic realization keeps both the requirement identity and the callable
/// that discharges it. This is also the evidence checked for issued domains.
#[allow(clippy::too_many_arguments)]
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
    trait_lifetime_arguments: Vec<String>,
    trait_arguments: Vec<String>,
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
        static_applications: Vec::new(),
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
