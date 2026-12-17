//! Static schemas retain open bounds explicitly. Their conformance questions
//! name real selected bodies, independently of runtime callable construction.

use arena::IdTable;
use semantic_vocabulary::MachineId;
use semantic_vocabulary::ServiceReachId;
use symbols::SymbolHandle;
use terminal_check_tables::Checked;
use terminal_psi::{TerminalCallableTermination, TerminalModule};

use crate::Signature;
use crate::publication::identity as foreign;
use crate::publication::reach::{ServiceMap, SourceInvocation};

pub use terminal_check_tables::contracts::{
    StaticCallableEnvelope, StaticConformanceQuestion, StaticImplementation,
    StaticProviderCandidate, StaticRequirementInstance, StaticRequirementSchema,
    StaticSchemaQuestion, StaticServiceCeiling,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum SourceServiceCeiling {
    Open,
    Closed(Vec<ServiceReachId>),
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct StaticSourceEnvelope {
    pub service_reach: SourceServiceCeiling,
    pub invocations: Vec<SourceInvocation>,
    pub suspends: bool,
    pub blocks: bool,
    pub termination: TerminalCallableTermination,
}
impl StaticSourceEnvelope {
    pub(crate) fn publish(
        &self,
        context: MachineId,
        services: &ServiceMap,
    ) -> Checked<StaticCallableEnvelope> {
        let service_reach = match &self.service_reach {
            SourceServiceCeiling::Open => StaticServiceCeiling::Open,
            SourceServiceCeiling::Closed(row) => {
                StaticServiceCeiling::Closed(services.row(context, row)?)
            }
        };
        let invocations = if self.invocations.is_empty() {
            Vec::new()
        } else {
            let mut invocations = self
                .invocations
                .iter()
                .map(|invocation| invocation.try_map_service(|id| services.service(context, *id)))
                .collect::<Checked<Vec<_>>>()?;
            if invocations.len() > 1 {
                if !invocations.is_sorted() {
                    invocations.sort();
                }
                invocations.dedup();
            }
            invocations
        };
        Ok(StaticCallableEnvelope {
            service_reach,
            invocations,
            suspends: self.suspends,
            blocks: self.blocks,
            termination: self.termination.clone(),
        })
    }
    fn service_roots(&self, roots: &mut Vec<ServiceReachId>) {
        if let SourceServiceCeiling::Closed(row) = &self.service_reach {
            roots.extend_from_slice(row);
        }
        roots.extend(
            self.invocations
                .iter()
                .filter_map(|invocation| invocation.service().copied()),
        );
    }
}
#[derive(Debug, Clone)]
pub(crate) struct SourceSchemaRequirement {
    pub instance: Option<(MachineId, Option<SymbolHandle>)>,
    pub declaration: SymbolHandle,
    pub abstract_types: u32,
    /// `None` for a template requirement (`StaticRequirementSchema::signature`).
    pub signature: Option<Signature>,
    pub envelope: StaticSourceEnvelope,
}
#[derive(Debug, Clone)]
pub(crate) struct SourceSchema {
    pub declaration: SymbolHandle,
    pub requirements: Vec<SourceSchemaRequirement>,
    pub bindings: Vec<SourceRecordBinding>,
}
#[derive(Debug, Clone)]
pub(crate) struct SourceRecordBinding {
    pub account: terminal_check_tables::contracts::StaticRecordBinding,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SourceImplementation {
    Machine(MachineId),
    Parameter(terminal_psi::static_reach::StaticReachParameter),
    Requirement(MachineId),
    Native(SymbolHandle),
}
#[derive(Debug, Clone)]
pub(crate) struct SourceConformance {
    pub declaration: SymbolHandle,
    pub requirement: SymbolHandle,
    pub application: String,
    pub implementation: SourceImplementation,
    /// Checking formals supplied by the selected machine application after its ordinary inputs.
    pub captured_scalars: Vec<semantic_vocabulary::ScalarType>,
    pub signature: Signature,
    pub envelope: StaticSourceEnvelope,
    pub provider: Option<StaticProviderCandidate<SymbolHandle>>,
}
#[derive(Debug, Clone, Copy)]
struct RecordBindingLocation {
    parameter: SymbolHandle,
    schema: SymbolHandle,
    binding: usize,
}

#[derive(Debug, Clone, Default)]
pub(crate) struct StaticContracts {
    pub schemas: Vec<SourceSchema>,
    pub conformances: Vec<SourceConformance>,
    pub formed: Vec<FormedConformance>,
    /// Only prepared record binders are indexed; scalar formals need no rows.
    record_bindings: Vec<RecordBindingLocation>,
    record_binding_slots: Vec<Option<usize>>,
}

#[derive(Debug, Clone)]
pub(crate) struct FormedConformance {
    pub declaration: SymbolHandle,
    pub application: Option<String>,
    pub questions: std::ops::Range<usize>,
}

impl StaticContracts {
    pub(crate) fn conformance_position(
        &self,
        declaration: SymbolHandle,
        application: Option<&str>,
    ) -> Result<usize, usize> {
        self.formed.binary_search_by(|row| {
            (symbol_key(row.declaration), row.application.as_deref())
                .cmp(&(symbol_key(declaration), application))
        })
    }

    pub(crate) fn conformance_questions(
        &self,
        declaration: SymbolHandle,
        application: Option<&str>,
    ) -> Option<&[SourceConformance]> {
        let row = self.conformance_position(declaration, application).ok()?;
        self.conformances.get(self.formed[row].questions.clone())
    }
}

fn symbol_key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

fn symbol_key_hash(key: (u32, u32)) -> usize {
    let arena_bits = u64::from(key.0);
    let generation_bits = u64::from(key.1);
    let mut mixed = arena_bits ^ (generation_bits << 17) ^ (generation_bits >> 11);
    mixed ^= mixed >> 30;
    mixed ^= (mixed & 0xFFFF_FFFF) << 27;
    mixed ^= mixed >> 31;
    mixed as usize
}
