//! Gather the inputs needed by the body and runtime drivers. Stage 01 selects
//! the root execution. Entry memory, requested installation assumptions
//! and completed scalar values are checked against the retained publication and target.

// Mechanism (Notes Last Updated: 2026-12-18)
//
// We own Stage 01 input preparation before `driver::produce_inner` lowers to
// abstract operations:
//   1. `published_application` receives source-built, side-table, or saved Psi
//      publications into a `NativeProgram`, verifying independent component
//      suppliers via `components::verify`.
//   2. `prepare` validates any caller-supplied `InstallationEnvironmentAssumption`
//      against the artifact identity, target profile, advertised entry/callback
//      machines, and retained interrupt registrations — rejecting duplicate
//      bootstrap or interrupt-delivery assumptions per `(entry, installation)`
//      pair (`SeenInstallationPairs`).
//   3. `check_target_inputs` binds the root execution scope and completes all
//      target-dependent scalar applications and conditions (`scalars::complete`).
//   4. Finally, `prepare` resolves each `PrivateEntryRamInitialization` against
//      the entry machine's declared access-view inputs (`AccessViewInputIndex`)
//      and admits its checked recipe.

// Scope Boundary
//
// We validate and prepare per-invocation inputs against the retained Psi
// artifact and target proposal. We never lower Psi operations, emit component
// images, or perform provider/authority admission — those happen downstream in
// `driver::produce_inner`.

pub(crate) mod components;
pub(crate) mod published_application;
pub(crate) mod scalars;

use super::request::NativeCompileRequest;
use diagnostics::Diagnostic;
use installation_conditions::InstallationEnvironmentAssumption;
use target_bound_program::PreparedNativeExecution;
use target_bound_proposal::{RetainedTerminalArtifact, TerminalNativeRealizationProposal};

pub(crate) struct PreparedNativeCompilation<'input> {
    pub(crate) authorization: psi_authorization::AdmittedTerminalArtifact,
    pub(crate) proposal: &'input TerminalNativeRealizationProposal,
    pub(crate) request: NativeCompileRequest<'input>,
    pub(crate) execution: PreparedNativeExecution,
    pub(crate) private_entry_ram: Vec<psi_entry_memory::CheckedPrivateEntryRamRecipe>, // Admitted against `execution`'s layouts and entry access-view inputs.
    pub(crate) scalars: Option<psi_scalar_applications::AdmittedScalarApplications>, // `None` only when both reach demand and module scalar conditions are empty.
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
    check_target_inputs_parts(
        retained.authorization(),
        retained.native_realization_proposal(),
        receipts,
    )
}

fn check_target_inputs_parts(
    authorization: &psi_authorization::AdmittedTerminalArtifact,
    proposal: &TerminalNativeRealizationProposal,
    receipts: &mut Vec<provider_realization::scalar_applications::EvaluationReceipt>,
) -> Result<CheckedTargetInputs, Vec<Diagnostic>> {
    let execution =
        provider_realization::bind(provider_realization::ProgramExecutionPreparation {
            proposal,
            authorization,
        })?;
    let scalars = scalars::complete(
        authorization.shared_artifact(),
        proposal,
        execution.scope().reach().scalar_application_demand(),
        receipts,
    )?;
    Ok(CheckedTargetInputs { execution, scalars })
}

pub(crate) fn prepare<'input>(
    authorization: psi_authorization::AdmittedTerminalArtifact,
    proposal: &'input TerminalNativeRealizationProposal,
    request: NativeCompileRequest<'input>,
) -> Result<PreparedNativeCompilation<'input>, Vec<Diagnostic>> {
    let artifact = authorization.shared_artifact();
    validate_installation_environment_inputs(artifact, proposal, request.installation_assumptions)?;
    let CheckedTargetInputs { execution, scalars } =
        check_target_inputs_parts(&authorization, proposal, request.scalar_receipts)?;
    let entry = proposal.scope_source().root().semantic_entry();
    let access_view_index = AccessViewInputIndex::new(
        &artifact.semantic_module().access.access_view_inputs,
        request.private_entry_ram.len(),
    );
    let mut recipes = Vec::with_capacity(request.private_entry_ram.len());
    for initializer in request.private_entry_ram {
        let row = access_view_index
            .find(entry, initializer.position)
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
        authorization,
        proposal,
        request,
        execution,
        private_entry_ram: recipes,
        scalars,
    })
}

enum AccessViewInputIndex<'a> {
    Linear(&'a [terminal_psi::TerminalAccessViewInput]),
    DirectSorted(&'a [terminal_psi::TerminalAccessViewInput]),
    Sorted {
        rows: &'a [terminal_psi::TerminalAccessViewInput],
        order: Vec<((semantic_vocabulary::MachineId, u32), usize)>,
    },
}

impl<'a> AccessViewInputIndex<'a> {
    fn new(rows: &'a [terminal_psi::TerminalAccessViewInput], query_count: usize) -> Self {
        if query_count <= 1 || rows.len() <= 4 {
            return Self::Linear(rows);
        }
        if rows.is_sorted_by_key(|row| (row.machine, row.position)) {
            return Self::DirectSorted(rows);
        }
        let mut order: Vec<_> = rows
            .iter()
            .enumerate()
            .map(|(row_index, row)| ((row.machine, row.position), row_index))
            .collect();
        order.sort_by_key(|(key, _)| *key);
        Self::Sorted { rows, order }
    }

    fn find(
        &self,
        machine: semantic_vocabulary::MachineId,
        position: u32,
    ) -> Option<&'a terminal_psi::TerminalAccessViewInput> {
        let target = (machine, position);
        match self {
            Self::Linear(rows) => rows
                .iter()
                .find(|row| row.machine == machine && row.position == position),
            Self::DirectSorted(rows) => {
                let row_position = rows.partition_point(|row| (row.machine, row.position) < target);
                rows.get(row_position)
                    .filter(|row| row.machine == machine && row.position == position)
            }
            Self::Sorted { rows, order } => {
                let row_position = order.partition_point(|(key, _)| *key < target);
                order
                    .get(row_position)
                    .filter(|(key, _)| *key == target)
                    .map(|&(_, row_index)| &rows[row_index])
            }
        }
    }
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

// Small-buffer open-addressing set for `(entry, installation)` duplicate checks:
// stays stack-allocated up to 16 pairs and spills to a power-of-two table at
// 75% load factor so common small assumption lists never allocate.
enum SeenInstallationPairs {
    Inline {
        entries: [(u64, u64); SEEN_INSTALLATION_INLINE_LIMIT],
        len: usize, // Number of initialized prefix slots in `entries`.
    },
    Table {
        slots: Vec<Option<(u64, u64)>>, // Length is always a power of two >= 64.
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

enum SortedMembershipSet<'a, K, T> {
    Linear(&'a [T]),
    DirectSorted(&'a [T]),
    Sorted(Vec<K>),
}

impl<'a, K: Copy + Ord, T> SortedMembershipSet<'a, K, T> {
    fn new(slice: &'a [T], query_count: usize, key_of: impl Fn(&T) -> K) -> Self {
        if query_count <= 1 || slice.len() <= 4 {
            return Self::Linear(slice);
        }
        if slice.is_sorted_by_key(&key_of) {
            return Self::DirectSorted(slice);
        }
        let mut keys: Vec<K> = slice.iter().map(key_of).collect();
        keys.sort_unstable();
        keys.dedup();
        Self::Sorted(keys)
    }

    fn contains(&self, target: K, key_of: impl Fn(&T) -> K) -> bool {
        match self {
            Self::Linear(slice) => slice.iter().any(|item| key_of(item) == target),
            Self::DirectSorted(slice) => slice.binary_search_by_key(&target, key_of).is_ok(),
            Self::Sorted(keys) => keys.binary_search(&target).is_ok(),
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
    let callback_entries = SortedMembershipSet::new(callbacks, assumptions.len(), |row| {
        row.callback_thunk_artifact().entry()
    });
    let registration_ops =
        SortedMembershipSet::new(interrupt_registrations, assumptions.len(), |row| {
            row.operation
        });
    let mut bootstrap = SeenInstallationPairs::default();
    let mut delivery = SeenInstallationPairs::default();
    for assumption in assumptions {
        assumption.validate_description().map_err(fail)?;
        if assumption.psi() != artifact_identity || assumption.profile() != target_profile {
            return Err(fail("program or target differs from the reviewed interval"));
        }
        if assumption.entry() != entry
            && !callback_entries.contains(assumption.entry(), |row| {
                row.callback_thunk_artifact().entry()
            })
        {
            return Err(fail(
                "entry is neither the selected program entry nor an advertised private entry",
            ));
        }
        if !registration_ops.contains(assumption.installation(), |row| row.operation) {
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
    use super::{SeenInstallationPairs, SortedMembershipSet};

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

    #[test]
    fn sorted_membership_set_agrees_across_all_modes() {
        let sorted = [1u32, 3, 5, 5, 9];
        let unsorted = [9u32, 1, 5, 3, 5];

        let linear = SortedMembershipSet::new(&unsorted, 1, |&k| k);
        assert!(matches!(linear, SortedMembershipSet::Linear(_)));

        let direct = SortedMembershipSet::new(&sorted, 4, |&k| k);
        assert!(matches!(direct, SortedMembershipSet::DirectSorted(_)));

        let indexed = SortedMembershipSet::new(&unsorted, 4, |&k| k);
        assert!(matches!(indexed, SortedMembershipSet::Sorted(_)));

        for key in 0u32..=10 {
            let expected = unsorted.contains(&key);
            assert_eq!(linear.contains(key, |&k| k), expected);
            assert_eq!(direct.contains(key, |&k| k), expected);
            assert_eq!(indexed.contains(key, |&k| k), expected);
        }
    }
}
