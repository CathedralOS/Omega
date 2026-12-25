// Native stack obligations extend the verified portable description.
use component_description::records::*;
use semantic_vocabulary::MachineId;
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct StackDemandFacts {
    pub entry: MachineId, // Selected entry machine whose static call-graph stack closure is being bound.
    pub ceiling_bytes: u64, // Static stack ceiling in bytes for the selected entry closure.
    pub stack_alignment: u32, // Required ABI stack alignment in bytes at entry.
    pub hosted_foreign_frames: usize, // Hosted foreign bindings whose unbounded frames run above `ceiling_bytes`.
}

impl StackDemandFacts {
    pub(super) fn obligation(self) -> InstallationObligation {
        let mut identity = format!(
            "stack-provision:{}:{}:{}",
            self.entry.get(),
            self.ceiling_bytes,
            self.stack_alignment,
        );
        let detail = if self.hosted_foreign_frames == 0 {
            "provision the exact selected-entry stack closure under a fresh profile"
        } else {
            use std::fmt::Write;
            let _ = write!(&mut identity, ":hosted-{}", self.hosted_foreign_frames);
            "provision the exact selected-entry stack closure and run it on a hosted stack \
             with headroom for its hosted foreign frames"
        };
        InstallationObligation {
            kind: ObligationKind::StackProvision,
            identity: identity.into(),
            detail: detail.into(),
        }
    }
}
