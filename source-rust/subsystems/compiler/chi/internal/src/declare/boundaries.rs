// Pure bodyless boundary machine declaration inputs shared across the Chi
// handoff boundary.

use arena::IdTable;
use semantic_vocabulary::{BoundaryCompletion, BoundaryMachineId};
use symbols::SymbolHandle;
use terminal_psi::CheckedBoundaryExecution;

use crate::{Outcome, Signature};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GeneratedAccessorBoundary {
    pub identity: std::sync::Arc<str>, // Interned callable identity for the generated accessor boundary.
    pub owner_identity: std::sync::Arc<str>, // Interned nominal identity of the owning data type.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryResultLifetimeInput {
    pub position: usize,
    pub referent: bool,
    pub stored: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct BoundarySource {
    pub source: SymbolHandle, // Invalid handle marks an anonymous provider-backed boundary; valid handle requires `execution`.
    pub kind: semantic_vocabulary::BoundaryRequirementKind, // Distinguishes standalone boundary machines from trait requirement slots.
    pub signature: Signature, // Authored parameter/result types, contracts, and effect ceilings.
    pub envelope: crate::publication::reach::SourceEnvelope, // Operational envelope (suspension, blocking, termination) before service resolution.
    pub completion: BoundaryCompletion, // Normal return vs. external completion (e.g., process exit).
    pub owning_service: Option<semantic_vocabulary::ServiceId>, // Present only when this boundary is a method on a declared service trait.
    pub service_reach_is_installation_bound: bool, // True when authored `reaches <= ...` defers concrete reach to the selected provider.
    pub declaration: crate::declare::BoundaryDeclarationSource, // Source-level nominal and callable metadata for provider declaration emission.
    pub accessor: Option<GeneratedAccessorBoundary>, // When `Some`, publishes a lightweight compiler-generated accessor without provider metadata.
    /// Source formal positions whose declared types carry a lifetime the
    /// result type names (lifetimes.md, "Returned views"). `None` when the
    /// declaration names no result lifetime; `Some(empty)` when the result's
    /// lifetimes are caller-chosen.
    pub result_lifetime_inputs: Option<Vec<BoundaryResultLifetimeInput>>,
    /// A returned type parameter instantiated as a reference comes from
    /// the elements of the array, independently of the array borrow.
    pub returns_stored_element: bool,
    /// Compiler-owned execution identity for sealed Core boundary intrinsics.
    pub execution: Option<CheckedBoundaryExecution>,
}

#[derive(Debug, Clone, Default)]
pub struct BoundaryNamespace {
    pub rows: IdTable<BoundaryMachineId, BoundarySource>, // Indexed 1:1 by `BoundaryMachineId`; published in table order into `TerminalModule`.
}

impl BoundaryNamespace {
    pub fn row(&self, boundary: BoundaryMachineId) -> Option<&BoundarySource> {
        self.rows.get(boundary)
    }

    pub fn signature(&self, boundary: BoundaryMachineId) -> Option<&Signature> {
        Some(&self.row(boundary)?.signature)
    }

    pub fn completion(&self, boundary: BoundaryMachineId) -> Option<BoundaryCompletion> {
        Some(self.row(boundary)?.completion)
    }

    pub fn outcome(&self, boundary: BoundaryMachineId) -> Option<Outcome> {
        let source = self.row(boundary)?;
        let crash_routes = match &source.signature.crashes {
            crate::body::CrashCeiling::Authored(routes) => routes.clone(),
            crate::body::CrashCeiling::DeclaredNone => Vec::new(),
            crate::body::CrashCeiling::Inferred => return None,
        };
        Some(Outcome {
            operational: [source.envelope.suspends, source.envelope.blocks],
            completes_normally: matches!(source.completion, BoundaryCompletion::NormalReturn),
            crash_routes,
            service_reach: match &source.signature.reaches {
                crate::Ceiling::Authored(row) => row.clone(),
                crate::Ceiling::Inferred => return None,
            },
            synchronous_entries: match &source.signature.invokes {
                crate::Ceiling::Authored(row) => row.clone(),
                crate::Ceiling::Inferred => return None,
            },
        })
    }
}
