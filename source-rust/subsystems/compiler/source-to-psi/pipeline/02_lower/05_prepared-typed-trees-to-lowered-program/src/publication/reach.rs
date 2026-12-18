//! Source-side callable reach envelope retained for side-table lowering.

use semantic_vocabulary::ServiceReachId;
use terminal_psi::TerminalCallableTermination;

pub(crate) type SourceInvocation = semantic_vocabulary::SynchronousInvocation<ServiceReachId>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SourceEnvelope {
    pub service_reach: Vec<ServiceReachId>,
    pub invocations: Vec<SourceInvocation>,
    pub suspends: bool,
    pub blocks: bool,
    pub termination: TerminalCallableTermination,
}

#[derive(Debug, Clone, Default)]
pub(crate) struct ServiceMap;

impl ServiceMap {
    pub(crate) fn identity(&self, _id: semantic_vocabulary::ServiceId) -> Option<&str> {
        None
    }

    pub(crate) fn service(
        &self,
        _context: semantic_vocabulary::MachineId,
        _service: ServiceReachId,
    ) -> terminal_check_tables::Checked<semantic_vocabulary::ServiceId> {
        Err(crate::publication::identity(
            _context,
            "legacy service lookup removed",
        ))
    }

    pub(crate) fn envelope(
        &self,
        context: semantic_vocabulary::MachineId,
        envelope: &SourceEnvelope,
    ) -> terminal_check_tables::Checked<terminal_psi::TerminalCallableEnvelope> {
        Ok(terminal_psi::TerminalCallableEnvelope {
            service_reach: Vec::new(),
            invocations: envelope
                .invocations
                .iter()
                .map(|entry| entry.try_map_service(|service| self.service(context, *service)))
                .collect::<terminal_check_tables::Checked<_>>()?,
            suspends: envelope.suspends,
            blocks: envelope.blocks,
            termination: envelope.termination.clone(),
        })
    }

    pub(crate) fn row(
        &self,
        _context: semantic_vocabulary::MachineId,
        _row: &[ServiceReachId],
    ) -> terminal_check_tables::Checked<Vec<semantic_vocabulary::ServiceId>> {
        Ok(Vec::new())
    }
}
