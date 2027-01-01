// Delegates Stage 06 scalar secrecy flow enforcement to the shared
// `terminal_semantics::secret_flow` validator and maps violations onto
// Stage 06 source-located refusals.

use crate::refusal;
use crate::verdict::Roster;
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{Checked, Construct, RefusalReason};
use terminal_semantics::secret_flow::{SecretFlowSite, validate_module};

pub(crate) fn validate(elaboration: &Elaboration) -> Checked<()> {
    if let Err(violation) = validate_module(&elaboration.module) {
        let machine = violation
            .machine
            .or_else(|| elaboration.module.machines.first().map(|m| m.id))
            .expect("secret flow violation in empty module");
        let construct = match violation.site {
            SecretFlowSite::Operation(op_id) => Construct::Operation(op_id),
            SecretFlowSite::Block(block_id) => Construct::Block(block_id),
            SecretFlowSite::Module => Construct::Machine,
        };
        return Err(Roster::of(elaboration).locate(refusal(
            RefusalReason::Violation,
            machine,
            construct,
            violation.detail,
        )));
    }
    Ok(())
}
