//! Gather the inputs needed by the body and runtime drivers. Stage 01 selects
//! the root execution. Entry memory, requested installation assumptions
//! and completed scalar values are checked against the retained publication and target.

pub(crate) mod components;
pub(crate) mod published_application;
pub(crate) mod scalars;

use super::request::NativeCompileRequest;
use diagnostics::Diagnostic;
use installation_conditions::InstallationEnvironmentAssumption;
use target_bound_program::PreparedNativeExecution;
use target_bound_proposal::{RetainedTerminalArtifact, TerminalNativeRealizationProposal};

pub(crate) struct PreparedNativeCompilation<'input> {
    pub(crate) retained: &'input RetainedTerminalArtifact,
    pub(crate) request: NativeCompileRequest<'input>,
    pub(crate) execution: PreparedNativeExecution,
    pub(crate) private_entry_ram: Vec<psi_entry_memory::CheckedPrivateEntryRamRecipe>,
    pub(crate) scalars: Option<psi_scalar_applications::AdmittedScalarApplications>,
}

pub(crate) struct CheckedTargetInputs {
    execution: PreparedNativeExecution,
    scalars: Option<psi_scalar_applications::AdmittedScalarApplications>,
}

/// A selected entry determines which providers and layout-dependent constants it uses.
pub(crate) fn check_target_inputs(
    retained: &RetainedTerminalArtifact,
    receipts: &mut Vec<provider_realization::scalar_applications::EvaluationReceipt>,
) -> Result<CheckedTargetInputs, Vec<Diagnostic>> {
    let proposal = retained.native_realization_proposal();
    let execution =
        provider_realization::bind(provider_realization::ProgramExecutionPreparation {
            proposal,
            authorization: retained.authorization(),
        })?;
    let scalars = scalars::complete(
        retained.shared_artifact(),
        proposal,
        execution.scope().reach().scalar_application_demand(),
        receipts,
    )?;
    Ok(CheckedTargetInputs { execution, scalars })
}

pub(crate) fn prepare<'input>(
    retained: &'input RetainedTerminalArtifact,
    request: NativeCompileRequest<'input>,
) -> Result<PreparedNativeCompilation<'input>, Vec<Diagnostic>> {
    let artifact = retained.shared_artifact();
    let proposal = retained.native_realization_proposal();
    validate_installation_environment_inputs(artifact, proposal, request.installation_assumptions)?;
    let CheckedTargetInputs { execution, scalars } =
        check_target_inputs(retained, request.scalar_receipts)?;
    let entry = proposal.scope_source().root().semantic_entry();
    let mut recipes = Vec::with_capacity(request.private_entry_ram.len());
    for initializer in request.private_entry_ram {
        let row = artifact
            .semantic_module()
            .access
            .access_view_inputs
            .iter()
            .find(|row| row.machine == entry && row.position == initializer.position)
            .ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "private entry RAM initializer answers no declared entry position",
                    )
                    .with_refusal_kind(diagnostics::NativeRefusalKind::PrivateEntryRamInvalid),
                ]
            })?;
        let recipe = psi_entry_memory::admit_private_entry_ram(
            artifact.view(),
            execution.scope().reach().layouts(),
            entry,
            &psi_entry_memory::PrivateEntryRamRecipe {
                input: row.clone(),
                contents: initializer.contents.clone(),
            },
        )
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::PrivateEntryRamInvalid),
            ]
        })?;
        recipes.push(recipe);
    }
    Ok(PreparedNativeCompilation {
        retained,
        request,
        execution,
        private_entry_ram: recipes,
        scalars,
    })
}

const SEEN_INSTALLATION_INLINE_LIMIT: usize = 16;

fn mix_installation_pair(entry_raw: u64, operation_raw: u64) -> usize {
    let mut mixed = entry_raw
        .wrapping_mul(0x9e37_79b9_7f4a_7c15)
        .wrapping_add(operation_raw.rotate_left(29));
    mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    (mixed ^ (mixed >> 31)) as usize
}

enum SeenInstallationPairs {
    Inline {
        entries: [(u64, u64); SEEN_INSTALLATION_INLINE_LIMIT],
        len: usize,
    },
    Table {
        slots: Vec<Option<(u64, u64)>>,
        len: usize,
    },
}

impl Default for SeenInstallationPairs {
    fn default() -> Self {
        Self::Inline {
            entries: [(0, 0); SEEN_INSTALLATION_INLINE_LIMIT],
            len: 0,
        }
    }
}

impl SeenInstallationPairs {
    fn insert_into_slots(slots: &mut [Option<(u64, u64)>], pair: (u64, u64)) -> bool {
        let mask = slots.len() - 1;
        let mut slot_index = mix_installation_pair(pair.0, pair.1) & mask;
        loop {
            match slots[slot_index] {
                Some(existing) if existing == pair => return false,
                Some(_) => slot_index = (slot_index + 1) & mask,
                None => {
                    slots[slot_index] = Some(pair);
                    return true;
                }
            }
        }
    }

    fn insert_unique(&mut self, entry_raw: u64, operation_raw: u64) -> bool {
        let pair = (entry_raw, operation_raw);
        match self {
            Self::Inline { entries, len } => {
                if entries[..*len].contains(&pair) {
                    return false;
                }
                if *len < SEEN_INSTALLATION_INLINE_LIMIT {
                    entries[*len] = pair;
                    *len += 1;
                    return true;
                }
                let mut slots = vec![None; 64];
                for &existing in &entries[..*len] {
                    let _ = Self::insert_into_slots(&mut slots, existing);
                }
                let _ = Self::insert_into_slots(&mut slots, pair);
                let next_len = *len + 1;
                *self = Self::Table {
                    slots,
                    len: next_len,
                };
                true
            }
            Self::Table { slots, len } => {
                if (*len + 1) * 4 >= slots.len() * 3 {
                    let mut grown = vec![None; slots.len() * 2];
                    for existing in slots.iter().flatten().copied() {
                        let _ = Self::insert_into_slots(&mut grown, existing);
                    }
                    *slots = grown;
                }
                if Self::insert_into_slots(slots, pair) {
                    *len += 1;
                    true
                } else {
                    false
                }
            }
        }
    }
}

fn validate_installation_environment_inputs(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    proposal: &TerminalNativeRealizationProposal,
    assumptions: &[InstallationEnvironmentAssumption],
) -> Result<(), Vec<Diagnostic>> {
    if assumptions.is_empty() {
        return Ok(());
    }
    let fail = |reason: &str| {
        vec![
            Diagnostic::error(format!("installation environment assumption: {reason}"))
                .with_refusal_kind(diagnostics::NativeRefusalKind::InstallationAssumptionInvalid),
        ]
    };
    let artifact_identity = artifact.view().identity();
    let target_profile = proposal.target_profile();
    let entry = proposal.scope_source().root().semantic_entry();
    let callbacks = &proposal.occurrences().callbacks;
    let interrupt_registrations = &artifact
        .semantic_module()
        .interfaces
        .installed_interrupt_registrations;
    let mut bootstrap = SeenInstallationPairs::default();
    let mut delivery = SeenInstallationPairs::default();
    for assumption in assumptions {
        assumption.validate_description().map_err(fail)?;
        if assumption.psi() != artifact_identity || assumption.profile() != target_profile {
            return Err(fail("program or target differs from the reviewed interval"));
        }
        if assumption.entry() != entry
            && !callbacks
                .iter()
                .any(|row| row.callback_thunk_artifact().entry() == assumption.entry())
        {
            return Err(fail(
                "entry is neither the selected program entry nor an advertised private entry",
            ));
        }
        if !interrupt_registrations
            .iter()
            .any(|row| row.operation == assumption.installation())
        {
            return Err(fail("interval names no retained interrupt installation"));
        }
        let seen_pairs = match assumption {
            InstallationEnvironmentAssumption::Bootstrap(_) => &mut bootstrap,
            InstallationEnvironmentAssumption::InterruptDelivery(_) => &mut delivery,
        };
        if !seen_pairs.insert_unique(assumption.entry().get(), assumption.installation().get()) {
            return Err(fail("installation repeats one kind of platform assumption"));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::SeenInstallationPairs;

    #[test]
    fn seen_installation_pairs_detects_duplicates_inline_and_spilled() {
        let mut seen = SeenInstallationPairs::default();
        for pair_index in 1u64..=24u64 {
            assert!(seen.insert_unique(pair_index, pair_index * 10));
        }
        assert!(!seen.insert_unique(1, 10));
        assert!(!seen.insert_unique(20, 200));
        assert!(seen.insert_unique(20, 201));
    }
}
