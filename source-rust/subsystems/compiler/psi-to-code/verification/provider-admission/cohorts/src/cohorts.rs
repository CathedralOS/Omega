// Defines sealed callback and installed-interrupt cohort records and the
// `AdmittedInstalledEntryExecution` guard that re-verifies parent installation custody.

use std::sync::Arc;

use crate::issuer::ProviderCohortIssuer;
use calling_conventions::NativePlace;
use semantic_vocabulary::{MachineId, OperationId};
use terminal_psi::TerminalPsiIdentity;

use crate::placements::NativeCallbackPlacement;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeCallbackArgumentProposal {
    pub registrar_invokes_callback: bool,
    pub registrar_machine: MachineId,
    pub terminal_operation: OperationId,
    pub placement_index: usize,
    pub callback_function: function_identity::MachineFunctionIdentity,
    pub destination: NativePlace,
    pub field_placements: Option<calling_conventions::PrivateCallbackPlacements>,
    pub application: calling_conventions::NativeParameterApplication,
    pub registrar_boundary_entry_plan: calling_conventions::BoundaryEntryPlan,
    pub registrar_context: calling_conventions::CallbackMaterializationContext,
    pub registrar_application_commitment: [u8; 32], // Nonempty compiler-origin application-v3 commitment projection.
    pub registrar_application: calling_conventions::BoundaryCallingApplication,
    pub binder: calling_conventions::StaticMachineBinderId,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstalledInterruptNativeEntryProposal {
    pub machine: MachineId,
    pub operation: OperationId,
    pub placement_index: usize,
    pub callback_function: function_identity::MachineFunctionIdentity,
    pub placement: NativeCallbackPlacement,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedCallbackEntry {
    contract: Arc<bound_installations::BoundCallbackEntry>,
}

impl AdmittedCallbackEntry {
    pub fn issue(
        _: ProviderCohortIssuer,
        contract: Arc<bound_installations::BoundCallbackEntry>,
    ) -> Self {
        Self { contract }
    }

    pub fn shared_contract(&self) -> &Arc<bound_installations::BoundCallbackEntry> {
        &self.contract
    }
}

impl std::ops::Deref for AdmittedCallbackEntry {
    type Target = bound_installations::BoundCallbackEntry;

    fn deref(&self) -> &Self::Target {
        &self.contract
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedInstalledInterruptEntry {
    proposal: InstalledInterruptNativeEntryProposal,
    entry: AdmittedCallbackEntry,
}

impl AdmittedInstalledInterruptEntry {
    pub fn admit(
        _: ProviderCohortIssuer,
        proposal: InstalledInterruptNativeEntryProposal,
        entry: AdmittedCallbackEntry,
    ) -> Self {
        Self { proposal, entry }
    }

    pub fn entry(&self) -> &AdmittedCallbackEntry {
        &self.entry
    }
}

impl std::ops::Deref for AdmittedInstalledInterruptEntry {
    type Target = InstalledInterruptNativeEntryProposal;
    fn deref(&self) -> &Self::Target {
        &self.proposal
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedInstalledInterruptScope {
    facts: Arc<bound_installations::BoundInterruptInstallation>,
}

impl AdmittedInstalledInterruptScope {
    pub fn issue(
        _: ProviderCohortIssuer,
        facts: Arc<bound_installations::BoundInterruptInstallation>,
    ) -> Self {
        Self { facts }
    }

    pub fn shared_facts(&self) -> &Arc<bound_installations::BoundInterruptInstallation> {
        &self.facts
    }
}

impl std::ops::Deref for AdmittedInstalledInterruptScope {
    type Target = bound_installations::BoundInterruptInstallation;

    fn deref(&self) -> &Self::Target {
        &self.facts
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedInstalledInterruptHelper {
    installation_machine: MachineId,
    installation: OperationId,
    machine: MachineId,
    callback_application: u32,
    operation: OperationId,
    kind: language_core::static_interrupts::StaticInterruptOperation,
}

impl AdmittedInstalledInterruptHelper {
    pub fn issue(
        _: ProviderCohortIssuer,
        installation_machine: MachineId,
        installation: OperationId,
        machine: MachineId,
        callback_application: u32,
        operation: OperationId,
        kind: language_core::static_interrupts::StaticInterruptOperation,
    ) -> Self {
        Self {
            installation_machine,
            installation,
            machine,
            callback_application,
            operation,
            kind,
        }
    }

    pub const fn installation_machine(&self) -> MachineId {
        self.installation_machine
    }

    pub const fn machine(&self) -> MachineId {
        self.machine
    }

    pub const fn installation(&self) -> OperationId {
        self.installation
    }

    pub const fn callback_application(&self) -> u32 {
        self.callback_application
    }

    pub const fn operation(&self) -> OperationId {
        self.operation
    }

    pub const fn kind(&self) -> language_core::static_interrupts::StaticInterruptOperation {
        self.kind
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedNativeCallbackArgument {
    proposal: NativeCallbackArgumentProposal,
    entry: AdmittedCallbackEntry,
}

impl AdmittedNativeCallbackArgument {
    pub fn admit(
        _: ProviderCohortIssuer,
        proposal: NativeCallbackArgumentProposal,
        entry: AdmittedCallbackEntry,
    ) -> Self {
        Self { proposal, entry }
    }

    pub fn entry(&self) -> &AdmittedCallbackEntry {
        &self.entry
    }
}

impl std::ops::Deref for AdmittedNativeCallbackArgument {
    type Target = NativeCallbackArgumentProposal;
    fn deref(&self) -> &Self::Target {
        &self.proposal
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedNativeCallbackCohort {
    psi: TerminalPsiIdentity, // Exact artifact identity this cohort was admitted against.
    callbacks: Arc<[AdmittedNativeCallbackArgument]>, // Scoped to one executable occurrence; non-empty only via `ProviderCohortIssuer`.
}

impl AdmittedNativeCallbackCohort {
    pub fn empty(psi: TerminalPsiIdentity) -> Self {
        Self {
            psi,
            callbacks: Arc::from([]),
        }
    }

    pub fn issue(
        _: ProviderCohortIssuer,
        psi: TerminalPsiIdentity,
        callbacks: Arc<[AdmittedNativeCallbackArgument]>,
    ) -> Self {
        Self { psi, callbacks }
    }

    pub const fn psi(&self) -> TerminalPsiIdentity {
        self.psi
    }

    pub fn callbacks(&self) -> &[AdmittedNativeCallbackArgument] {
        &self.callbacks
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedInstalledInterruptCohort {
    psi: TerminalPsiIdentity, // Exact artifact identity this cohort was admitted against.
    entries: Arc<[AdmittedInstalledInterruptEntry]>,
    scopes: Arc<[AdmittedInstalledInterruptScope]>,
    helpers: Arc<[AdmittedInstalledInterruptHelper]>,
}

impl AdmittedInstalledInterruptCohort {
    pub fn empty(psi: TerminalPsiIdentity) -> Self {
        Self {
            psi,
            entries: Arc::from([]),
            scopes: Arc::from([]),
            helpers: Arc::from([]),
        }
    }

    pub fn issue(
        _: ProviderCohortIssuer,
        psi: TerminalPsiIdentity,
        entries: Arc<[AdmittedInstalledInterruptEntry]>,
        scopes: Arc<[AdmittedInstalledInterruptScope]>,
        helpers: Arc<[AdmittedInstalledInterruptHelper]>,
    ) -> Self {
        Self {
            psi,
            entries,
            scopes,
            helpers,
        }
    }

    pub const fn psi(&self) -> TerminalPsiIdentity {
        self.psi
    }

    pub fn entries(&self) -> &[AdmittedInstalledInterruptEntry] {
        &self.entries
    }

    pub fn scopes(&self) -> &[AdmittedInstalledInterruptScope] {
        &self.scopes
    }

    pub fn helpers(&self) -> &[AdmittedInstalledInterruptHelper] {
        &self.helpers
    }
}

/// An installed private entry runs at CPL0 only after the parent's CPU check
/// and publication. Final composition retains and checks the same installing
/// scope and entry through this record before exposing the body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedInstalledEntryExecution {
    scope: Arc<AdmittedInstalledInterruptScope>,
    entry: AdmittedInstalledInterruptEntry,
}

impl AdmittedInstalledEntryExecution {
    pub fn for_entry(
        scope: Arc<AdmittedInstalledInterruptScope>,
        entry: &AdmittedInstalledInterruptEntry,
        current: &AdmittedInstalledInterruptCohort,
    ) -> Result<Self, &'static str> {
        Self::check_current(&scope, entry, current)?;
        Ok(Self {
            scope,
            entry: entry.clone(),
        })
    }

    pub fn require_current(
        &self,
        current: &AdmittedInstalledInterruptCohort,
    ) -> Result<(), &'static str> {
        Self::check_current(&self.scope, &self.entry, current)
    }

    fn check_current(
        scope: &AdmittedInstalledInterruptScope,
        entry: &AdmittedInstalledInterruptEntry,
        current: &AdmittedInstalledInterruptCohort,
    ) -> Result<(), &'static str> {
        if current.psi() != entry.entry().psi()
            || entry.machine != scope.machine()
            || entry.operation != scope.operation()
            || entry.entry().target().architecture != target::Architecture::X86_64
            || scope
                .interrupt_delivery_assumption()
                .is_none_or(|assumption| {
                    assumption.psi != current.psi() || assumption.installation != scope.operation()
                })
            || scope.bootstrap_assumption().is_none_or(|assumption| {
                assumption.psi != current.psi() || assumption.installation != scope.operation()
            })
        {
            return Err("installed execution changed its program, target or parent interval");
        }
        let mut entries = current
            .entries()
            .iter()
            .filter(|candidate| candidate.placement_index == entry.placement_index);
        if entries.next() != Some(entry) || entries.next().is_some() {
            return Err("installed execution has no exact unique current entry");
        }
        let mut scopes = current.scopes().iter().filter(|candidate| {
            candidate.machine() == scope.machine() && candidate.operation() == scope.operation()
        });
        let Some(received) = scopes.next() else {
            return Err("installed execution lost its current installation");
        };
        if scopes.next().is_some()
            || received.service() != scope.service()
            || received.boundary() != scope.boundary()
            || received.arguments() != scope.arguments()
            || received.table_type() != scope.table_type()
            || received.context_type() != scope.context_type()
            || received.validator() != scope.validator()
            || received.work() != scope.work()
            || received.completion() != scope.completion()
            || received.acknowledgement_application() != scope.acknowledgement_application()
            || !all_entries_contained(
                received.acknowledgement_entries(),
                scope.acknowledgement_entries(),
                |entry| {
                    (
                        entry.application,
                        entry.gate_byte_offset,
                        entry.machine,
                        entry.has_error_code,
                    )
                },
            )
            || !all_entries_contained(received.fatal_entries(), scope.fatal_entries(), |entry| {
                (entry.application, entry.gate_byte_offset, entry.machine)
            })
            || received
                .context_anchor()
                .is_some_and(|anchor| Some(anchor) != scope.context_anchor())
            || (!received.installation_assumptions().is_empty()
                && received.installation_assumptions() != scope.installation_assumptions())
        {
            return Err("installed execution substituted its parent installation");
        }
        Ok(())
    }

    pub fn scope(&self) -> &AdmittedInstalledInterruptScope {
        &self.scope
    }

    pub fn entry(&self) -> &AdmittedInstalledInterruptEntry {
        &self.entry
    }
}

// Linear scan for <= 8 entries; above that, binary-search directly if already
// sorted by `key_of`, otherwise sort a temporary key slice to avoid O(n^2).
fn all_entries_contained<T, K>(
    needles: &[T],
    haystack: &[T],
    key_of: impl Fn(&T) -> K + Copy,
) -> bool
where
    T: PartialEq,
    K: Ord,
{
    if needles.is_empty() || needles == haystack {
        return true;
    }
    if haystack.is_empty() {
        return false;
    }
    if haystack.len() <= 8 {
        return needles.iter().all(|needle| haystack.contains(needle));
    }
    if haystack
        .windows(2)
        .all(|pair| key_of(&pair[0]) <= key_of(&pair[1]))
    {
        return needles.iter().all(|needle| {
            let key = key_of(needle);
            haystack.binary_search_by_key(&key, key_of).is_ok()
        });
    }
    let mut keys: Vec<K> = haystack.iter().map(key_of).collect();
    keys.sort_unstable();
    needles
        .iter()
        .all(|needle| keys.binary_search(&key_of(needle)).is_ok())
}

#[cfg(test)]
mod tests {
    use super::all_entries_contained;

    #[test]
    fn all_entries_contained_handles_sorted_and_unsorted_slices() {
        let sorted: Vec<u32> = (1..=32).collect();
        let needles_ok: Vec<u32> = vec![32, 1, 17, 8];
        let needles_bad: Vec<u32> = vec![32, 1, 99];
        assert!(all_entries_contained(&needles_ok, &sorted, |&v| v));
        assert!(!all_entries_contained(&needles_bad, &sorted, |&v| v));

        let mut reversed = sorted.clone();
        reversed.reverse();
        assert!(all_entries_contained(&needles_ok, &reversed, |&v| v));
        assert!(!all_entries_contained(&needles_bad, &reversed, |&v| v));
    }
}
