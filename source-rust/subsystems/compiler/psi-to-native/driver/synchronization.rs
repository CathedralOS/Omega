//! Screen the immutable input before native lowering. A lowered call still
//! needs provider admission. This check cannot authorize a binding or attest
//! to the generated instructions.

use diagnostics::{Diagnostic, NativeRefusalKind};
use semantic_vocabulary::MachineId;
use terminal_psi::{TargetMachineCallable, TerminalModule};

pub(super) fn admit(module: &TerminalModule, reached: &[MachineId]) -> Result<(), Vec<Diagnostic>> {
    // A cohort or exported component may have no default entry. The
    // execution scope has already selected its roots. Any member suffices
    // for the module membership check because we scan *every* body. This
    // never selects or changes the actual entry.
    let root = module
        .entry
        .or_else(|| reached.first().copied().map(TargetMachineCallable::Machine));
    if let Some((machine, tag)) = terminal_codec::first_unreviewed_row(module, root) {
        return Err(vec![
            Diagnostic::error(format!(
                "native synchronization admission refused machine {machine}, tag {tag}"
            ))
            .with_refusal_kind(NativeRefusalKind::NativeInputAdmissionFailed),
        ]);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_empty_component_has_no_authorized_root() {
        assert!(admit(&TerminalModule::declarations(), &[]).is_err());
    }
}
