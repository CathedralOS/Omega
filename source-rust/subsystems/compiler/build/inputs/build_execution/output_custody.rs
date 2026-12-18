// Settles declared `BuildOutput::require` obligations against completed
// receipts and sealed regular files in staged-output custody.

use super::filesystem_scope::BUILD_OUTPUT_ROOT_IDENTITY;
use super::observations::BuildRequiredOutputSettlement;
use build_consent::build_output::{BuildStagedOutputEntryKind, BuildStagedOutputTree};
use diagnostics::Diagnostic;

// Every declared obligation must pass five checks in order — Output-root
// ownership, `Completed` state, exact receipt-to-obligation match, zero
// post-completion mutations, and a sealed regular file in `staged_output_tree`
// — failing closed with `OutputCustodyInvalid` on any mismatch.
pub(super) fn settle_build_output_obligations(
    obligations: &[build_consent::filesystem_authority::BuildOutputObligation],
    receipts: &[build_consent::filesystem_authority::BuildOutputReceipt],
    staged_output_tree: Option<&BuildStagedOutputTree>,
    machine_name: &str,
) -> Result<Vec<BuildRequiredOutputSettlement>, Vec<Diagnostic>> {
    if obligations.is_empty() {
        return Ok(Vec::new());
    }
    let mut settlements = Vec::with_capacity(obligations.len());
    for (index, obligation) in obligations.iter().enumerate() {
        let name = || String::from_utf8_lossy(obligation.relative_path());
        if obligation.root() != BUILD_OUTPUT_ROOT_IDENTITY {
            return Err(vec![Diagnostic::error(format!(
                "build-time evaluation of `{machine_name}` issued required output `{}` outside the compiler-issued Output root",
                name()
            )).with_refusal_kind(diagnostics::BuildRefusalKind::OutputCustodyInvalid)]);
        }
        let build_consent::filesystem_authority::BuildOutputObligationState::Completed {
            receipt: receipt_index,
            ..
        } = obligation.state()
        else {
            let message = match obligation.state() {
                build_consent::filesystem_authority::BuildOutputObligationState::Pending => {
                    format!(
                        "required output `{}` of `{machine_name}` was declared but never completed",
                        name()
                    )
                }
                build_consent::filesystem_authority::BuildOutputObligationState::Failed {
                    diagnostic,
                    ..
                } => {
                    format!(
                        "required output `{}` of `{machine_name}` failed: {}",
                        name(),
                        String::from_utf8_lossy(diagnostic)
                    )
                }
                build_consent::filesystem_authority::BuildOutputObligationState::Completed {
                    ..
                } => {
                    unreachable!("completed obligations settle")
                }
            };
            return Err(vec![Diagnostic::error(message).with_refusal_kind(
                diagnostics::BuildRefusalKind::OutputCustodyInvalid,
            )]);
        };
        let Some(receipt) = receipts.get(*receipt_index) else {
            return Err(
                vec![Diagnostic::error(format!(
                "build-time evaluation of `{machine_name}` did not complete required output `{}`",
                name()
            )).with_refusal_kind(diagnostics::BuildRefusalKind::OutputCustodyInvalid)],
            );
        };
        if receipt.obligation() != index || receipt.root() != obligation.root() {
            return Err(vec![Diagnostic::error(format!(
                "build-time evaluation of `{machine_name}` completed required output `{}` against a different output than it declared",
                name()
            )).with_refusal_kind(diagnostics::BuildRefusalKind::OutputCustodyInvalid)]);
        }
        if !obligation.post_completion_mutations().is_empty() {
            return Err(vec![Diagnostic::error(format!(
                "required output `{}` of `{machine_name}` was mutated after its completion was accepted",
                name()
            )).with_refusal_kind(diagnostics::BuildRefusalKind::OutputCustodyInvalid)]);
        }
        match staged_output_tree.and_then(|tree| tree.sealed_entry(receipt.relative_path())) {
            Some(entry) if matches!(entry.kind(), BuildStagedOutputEntryKind::File { .. }) => {}
            Some(_) => {
                return Err(vec![Diagnostic::error(format!(
                    "required output `{}` of `{machine_name}` is not a sealed regular file in staged-output custody",
                    name()
                )).with_refusal_kind(diagnostics::BuildRefusalKind::OutputCustodyInvalid)]);
            }
            None => {
                return Err(vec![Diagnostic::error(format!(
                    "required output `{}` of `{machine_name}` was completed without sealed staged-output custody",
                    name()
                )).with_refusal_kind(diagnostics::BuildRefusalKind::OutputCustodyInvalid)]);
            }
        }
        settlements.push(BuildRequiredOutputSettlement {
            relative_path: obligation.relative_path().to_vec(),
            staged_file: receipt.relative_path().to_vec(),
            sealed_attempt_ordinal: u64::try_from(receipt.sealed_at()).map_err(|_| {
                vec![Diagnostic::error(format!(
                    "internal compiler error: build-time evaluation of `{machine_name}` produced an out-of-range output index"
                )).with_refusal_kind(diagnostics::BuildRefusalKind::OutputCustodyInvalid)]
            })?,
        });
    }
    Ok(settlements)
}
