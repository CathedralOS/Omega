// Retains source-side callable reach envelopes for side-table lowering and
// translates them into TerminalCallableEnvelope.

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

impl SourceEnvelope {
    /// Applied service IDs come from the resolved signature and publication
    /// tables. A source ID here has no binding and cannot be discarded.
    pub(crate) fn lower(
        &self,
        context: semantic_vocabulary::MachineId,
    ) -> terminal_check_tables::Checked<terminal_psi::TerminalCallableEnvelope> {
        if !self.service_reach.is_empty() {
            return Err(crate::publication::identity(
                context,
                "unresolved callable service reach",
            ));
        }
        Ok(terminal_psi::TerminalCallableEnvelope {
            service_reach: Vec::new(),
            invocations: self
                .invocations
                .iter()
                .map(|entry| {
                    entry.try_map_service(|_| {
                        Err(crate::publication::identity(
                            context,
                            "unresolved callable service invocation",
                        ))
                    })
                })
                .collect::<terminal_check_tables::Checked<_>>()?,
            suspends: self.suspends,
            blocks: self.blocks,
            termination: self.termination.clone(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn callable_envelope_refuses_unresolved_service_reach_and_invocations() {
        let machine = semantic_vocabulary::MachineId::new(1).unwrap();
        let service = ServiceReachId(1);
        let mut envelope = SourceEnvelope {
            service_reach: Vec::new(),
            invocations: vec![SourceInvocation::Parameter(0)],
            suspends: false,
            blocks: false,
            termination: TerminalCallableTermination::NotGuaranteed,
        };
        assert_eq!(
            envelope.lower(machine).unwrap().invocations,
            [terminal_psi::TerminalCallableInvocation::Parameter(0)]
        );
        envelope.service_reach.push(service);
        assert!(envelope.lower(machine).is_err());
        envelope.service_reach.clear();
        envelope
            .invocations
            .push(SourceInvocation::Service(service));
        assert!(envelope.lower(machine).is_err());
    }
}
