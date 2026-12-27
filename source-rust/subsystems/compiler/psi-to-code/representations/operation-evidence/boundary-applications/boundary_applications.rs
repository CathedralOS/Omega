#![deny(clippy::wildcard_enum_match_arm)]
// Boundary-operator application coverage pairing published Terminal Psi demands
// with their native realizations and by-value opaque representation commitments.
//
// When a Terminal module invokes boundary operators, `TerminalBoundaryApplicationDemands`
// records every required operation. `TerminalBoundaryApplicationCoverage` binds
// those demands one-to-one with `TerminalBoundaryApplicationRealizations`
// (checked bodies, specialized bodies, compiler intrinsics, or native bindings),
// computes compact domain-separated BLAKE3 `OperatorApplicationCoverageRef`
// digests over each `(terminal, demand, realization)` pair, and attaches any
// `BoundaryOpaqueRepresentationApplications` for by-value opaque edges.
// `validate_for_terminal` replays the entire binding and rejects any drift.
//
// Scope boundary: this module records and verifies coverage bindings only; it
// does not select providers, specialize bodies, or emit call instructions.
// `source_guards_tests.rs` enforces that native boundary records carry interned
// identity indices rather than raw `String` identity fields.
#![forbid(unsafe_code)]

pub mod coverage;
pub mod opaque_applications;
pub mod realization;
#[cfg(test)]
mod source_guards_tests;

pub use coverage::OperatorApplicationCoverageRef;
pub use opaque_applications::{
    BoundaryOpaqueRepresentationApplication, BoundaryOpaqueRepresentationApplications,
};
pub use realization::{
    BoundaryApplicationRealization, BoundaryApplicationRealizationCompanion,
    TerminalBoundaryApplicationRealizations,
};
use terminal_psi::TerminalBoundaryApplicationDemands;

use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq)]
struct TerminalBoundaryApplicationCoverageData {
    demands: TerminalBoundaryApplicationDemands,
    realizations: TerminalBoundaryApplicationRealizations, // Aligned 1:1 with `demands.rows()` by `terminal_operation`.
    references: Arc<[OperatorApplicationCoverageRef]>, // Reconstructed and checked against `(demands, realizations)` on validation.
    opaque_applications: opaque_applications::BoundaryOpaqueRepresentationApplications,
}

#[derive(Debug, Clone, Eq)]
pub struct TerminalBoundaryApplicationCoverage(Arc<TerminalBoundaryApplicationCoverageData>);

impl PartialEq for TerminalBoundaryApplicationCoverage {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0) || self.0 == other.0
    }
}

impl TerminalBoundaryApplicationCoverage {
    pub fn new(
        demands: TerminalBoundaryApplicationDemands,
        realizations: TerminalBoundaryApplicationRealizations,
    ) -> Result<Self, &'static str> {
        let references = realizations.coverage_references(&demands)?;
        Ok(Self(Arc::new(TerminalBoundaryApplicationCoverageData {
            demands,
            realizations,
            references: references.into(),
            opaque_applications:
                opaque_applications::BoundaryOpaqueRepresentationApplications::EMPTY,
        })))
    }

    pub fn with_opaque_applications(
        mut self,
        applications: opaque_applications::BoundaryOpaqueRepresentationApplications,
    ) -> Self {
        Arc::make_mut(&mut self.0).opaque_applications = applications;
        self
    }

    pub fn validate_for_terminal(
        &self,
        terminal: terminal_psi::TerminalPsiIdentity,
    ) -> Result<(), &'static str> {
        self.0.demands.validate_for_terminal(terminal)?;
        self.0.realizations.validate_for_demands(&self.0.demands)?;
        if !self
            .0
            .realizations
            .matches_coverage_references_validated(&self.0.demands, &self.0.references)
        {
            return Err("boundary application coverage references do not replay");
        }
        Ok(())
    }

    pub fn demands(&self) -> &TerminalBoundaryApplicationDemands {
        &self.0.demands
    }

    pub fn realizations(&self) -> &TerminalBoundaryApplicationRealizations {
        &self.0.realizations
    }

    pub fn references(&self) -> &[OperatorApplicationCoverageRef] {
        &self.0.references
    }

    pub fn opaque_applications(
        &self,
    ) -> &opaque_applications::BoundaryOpaqueRepresentationApplications {
        &self.0.opaque_applications
    }

    pub fn into_parts(
        self,
    ) -> (
        TerminalBoundaryApplicationDemands,
        TerminalBoundaryApplicationRealizations,
        opaque_applications::BoundaryOpaqueRepresentationApplications,
    ) {
        let data = Arc::unwrap_or_clone(self.0);
        (data.demands, data.realizations, data.opaque_applications)
    }
}
