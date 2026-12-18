// Per-visit park identity (`TerminalSuspension` / `ParkOccurrence`) distinguishing concurrent or repeated visits to the same park site.

use crate::{TerminalEffectWait, TerminalInterpretError};
use std::num::NonZeroU64;

/// Observing this occurrence does not establish a reply or provider readiness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalSuspension {
    pub site: TerminalEffectWait,
    pub(crate) occurrence: ParkOccurrence, // Distinguishes this specific visit from other activations or re-entries at `site`.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ParkOccurrence {
    namespace: u64, // Execution's exposure namespace, separating independent activations without a global counter.
    visit: NonZeroU64, // Monotonically increasing visit number within `namespace`.
}

impl ParkOccurrence {
    pub(crate) fn fresh(
        namespace: Option<u64>,
        last: &mut u64,
    ) -> Result<Self, TerminalInterpretError> {
        // Reuse the execution's namespace. Stepping independent producers
        // needs neither a process-wide counter per item nor a table of visits.
        let namespace = namespace.ok_or(TerminalInterpretError::StructuralIdentityExhausted)?;
        let visit = last
            .checked_add(1)
            .and_then(NonZeroU64::new)
            .ok_or(TerminalInterpretError::StructuralIdentityExhausted)?;
        *last = visit.get();
        Ok(Self { namespace, visit })
    }
}
