// We carry the verified interrupt tables, handler entries, arrival-token
// helper verdicts, and measured stack requirements for one program (`psi`).
// Provider cohort checks issue the admitted entries; installation admission
// joins them to a program, verifies surviving handler placements and measured
// stacks, and projects them into `BoundInstallations` so instruction
// selection, frame binding, and image publication can read them without
// retaining earlier IR or repeating admission proofs.
//
// Lookup helpers (`installation`, `require`, `stack_requirement`) enforce
// uniqueness and fail closed whenever an operation has zero or multiple
// matching rows. `installation_entries` avoids allocating a `Vec` for the
// common 0- or 1-entry case and skips sorting when entries are already in
// ascending `application` order.
//
// We intentionally keep this crate as a plain record-and-lookup boundary with
// no proof-checking logic of its own; all authorization and stack-geometry
// validation belongs to `installation-admission`.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]
use calling_conventions::{BoundaryEntryPlan, NativePlace, PrivateCallbackPlacements};
use function_identity::MachineFunctionIdentity;
use installation_conditions::InstalledInterruptStackRequirement;
use language_core::static_interrupts::StaticInterruptOperation;
use semantic_vocabulary::{BoundaryMachineId, MachineId, OperationId, ServiceId, StructuralTypeId};
use std::sync::Arc;
use target::NativeTarget;
use terminal_psi::{StructuralArgument, TerminalPsiIdentity};

/// Verified interrupt installation records for one program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundInstallations {
    /// Program these installations were verified for.
    pub psi: TerminalPsiIdentity,
    /// One entry per accepted installation request.
    pub installations: Vec<Arc<BoundInterruptInstallation>>,
    /// Handler entries written into each installation's table.
    pub entries: Vec<BoundInterruptEntry>,
    /// Check results for each arrival-token helper operation.
    pub helpers: Vec<BoundInterruptHelper>,
    /// Installed entry this program runs as, when compiling a handler body.
    pub installed_entry: Option<BoundInstalledEntry>,
    /// Measured stack needed per installed handler `(operation, placement_index)`.
    pub stack_requirements: Vec<InstalledInterruptStackRequirement>,
}

/// One installation request and the table it fills.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundInterruptInstallation {
    pub machine: MachineId,
    pub service: ServiceId,
    pub operation: OperationId,
    pub boundary: BoundaryMachineId,
    pub arguments: Vec<StructuralArgument>,
    pub table_type: StructuralTypeId,
    pub context_type: StructuralTypeId,
    pub validator: MachineId,
    pub work: MachineId,
    pub acknowledgement_application: u32,
    pub acknowledgement_entries: Vec<BoundAcknowledgementInterruptEntry>,
    pub fatal_entries: Vec<BoundFatalInterruptEntry>,
    pub context_anchor: Option<BoundInterruptContextAnchor>,
    pub completion: MachineId,
    pub installation_assumptions: Vec<installation_conditions::InstallationEnvironmentAssumption>,
}

impl BoundInterruptInstallation {
    pub fn bootstrap_assumption(
        &self,
    ) -> Option<&installation_conditions::BootstrapEnvironmentAssumption> {
        self.installation_assumptions
            .iter()
            .find_map(|row| row.bootstrap())
    }

    pub fn interrupt_delivery_assumption(
        &self,
    ) -> Option<&installation_conditions::X86InterruptDeliveryAssumption> {
        self.installation_assumptions
            .iter()
            .find_map(|row| row.interrupt_delivery())
    }

    pub fn installation_assumptions(
        &self,
    ) -> &[installation_conditions::InstallationEnvironmentAssumption] {
        &self.installation_assumptions
    }

    pub fn context_anchor(&self) -> Option<&BoundInterruptContextAnchor> {
        self.context_anchor.as_ref()
    }

    pub const fn machine(&self) -> MachineId {
        self.machine
    }
    pub const fn service(&self) -> ServiceId {
        self.service
    }
    pub const fn operation(&self) -> OperationId {
        self.operation
    }
    pub const fn boundary(&self) -> BoundaryMachineId {
        self.boundary
    }
    pub fn arguments(&self) -> &[StructuralArgument] {
        &self.arguments
    }
    pub const fn table_type(&self) -> StructuralTypeId {
        self.table_type
    }
    pub const fn context_type(&self) -> StructuralTypeId {
        self.context_type
    }
    pub const fn validator(&self) -> MachineId {
        self.validator
    }
    pub const fn work(&self) -> MachineId {
        self.work
    }
    pub const fn completion(&self) -> MachineId {
        self.completion
    }
    pub const fn acknowledgement_application(&self) -> u32 {
        self.acknowledgement_application
    }
    pub fn acknowledgement_entries(&self) -> &[BoundAcknowledgementInterruptEntry] {
        &self.acknowledgement_entries
    }
    #[inline]
    pub fn is_acknowledgement_application(&self, application: u32) -> bool {
        self.acknowledgement_application == application
            || self
                .acknowledgement_entries
                .iter()
                .any(|entry| entry.application == application)
    }
    pub fn fatal_entries(&self) -> &[BoundFatalInterruptEntry] {
        &self.fatal_entries
    }
}

/// Returns whether x86-64 architectural delivery pushes an error code for `vector`.
// Bitmask of x86-64 exception vectors that push a hardware error code:
// #DF(8), #TS(10), #NP(11), #SS(12), #GP(13), #PF(14), #AC(17), #CP(21), #VC(29), #SX(30).
#[inline]
pub const fn x86_vector_has_error_code(vector: u32) -> bool {
    const ERROR_CODE_MASK: u32 = (1 << 8)
        | (1 << 10)
        | (1 << 11)
        | (1 << 12)
        | (1 << 13)
        | (1 << 14)
        | (1 << 17)
        | (1 << 21)
        | (1 << 29)
        | (1 << 30);
    vector < 32 && ((ERROR_CODE_MASK >> vector) & 1) != 0
}

/// Acknowledgement-bearing handler entry accepted by an installation and its gate offset.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundAcknowledgementInterruptEntry {
    pub application: u32,
    pub gate_byte_offset: u32,
    pub machine: MachineId,
    pub has_error_code: bool,
}

impl BoundAcknowledgementInterruptEntry {
    pub const fn application(&self) -> u32 {
        self.application
    }
    pub const fn gate_byte_offset(&self) -> u32 {
        self.gate_byte_offset
    }
    pub const fn machine(&self) -> MachineId {
        self.machine
    }
    pub const fn has_error_code(&self) -> bool {
        self.has_error_code
    }
}

/// Fatal handler entry accepted by an installation and its gate offset.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundFatalInterruptEntry {
    pub application: u32,
    pub gate_byte_offset: u32,
    pub machine: MachineId,
}

impl BoundFatalInterruptEntry {
    pub const fn application(&self) -> u32 {
        self.application
    }
    pub const fn gate_byte_offset(&self) -> u32 {
        self.gate_byte_offset
    }
    pub const fn machine(&self) -> MachineId {
        self.machine
    }
}

/// Where the acknowledgement entry finds its installation context.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundInterruptContextAnchor {
    pub application: u32,
    pub function: MachineFunctionIdentity,
    pub destination: NativePlace,
    pub gate_byte_offset: u32,
    pub table_bytes: u32,
}

impl BoundInterruptContextAnchor {
    pub const fn application(&self) -> u32 {
        self.application
    }
    pub const fn function(&self) -> MachineFunctionIdentity {
        self.function
    }
    pub fn destination(&self) -> &NativePlace {
        &self.destination
    }
    pub const fn gate_byte_offset(&self) -> u32 {
        self.gate_byte_offset
    }
    pub const fn table_bytes(&self) -> u32 {
        self.table_bytes
    }
}

/// One handler entry an installation writes into its table.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundInterruptEntry {
    pub machine: MachineId,
    pub operation: OperationId,
    pub placement_index: usize,
    pub application: u32,
    pub callback_function: MachineFunctionIdentity,
    /// Table field receiving the entry address, or `None` if not stored in a table field.
    pub table_placements: Option<PrivateCallbackPlacements>,
    pub callback: Arc<BoundCallbackEntry>,
}

/// Accepted callback body behind a handler entry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundCallbackEntry {
    pub psi: TerminalPsiIdentity,
    pub target: NativeTarget,
    pub machine: MachineId,
    pub inbound: BoundaryEntryPlan,
    pub inbound_ordinals: Vec<u32>,
}

impl BoundCallbackEntry {
    pub const fn psi(&self) -> TerminalPsiIdentity {
        self.psi
    }
    pub const fn target(&self) -> NativeTarget {
        self.target
    }
    pub const fn machine(&self) -> MachineId {
        self.machine
    }
    pub fn inbound(&self) -> &BoundaryEntryPlan {
        &self.inbound
    }
    pub fn inbound_ordinals(&self) -> &[u32] {
        &self.inbound_ordinals
    }
}

/// Check result for one arrival-token helper: its accepted kind or refusal reason.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundInterruptHelper {
    pub machine: MachineId,
    pub operation: OperationId,
    pub kind: StaticInterruptOperation,
    pub refusal: Option<&'static str>,
}

/// The installed entry a handler body is compiled as.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundInstalledEntry {
    pub psi: TerminalPsiIdentity,
    pub target: NativeTarget,
    pub machine: MachineId,
}

impl BoundInstallations {
    /// Empty installation set for a program with no interrupt installations.
    pub const fn empty(psi: TerminalPsiIdentity) -> Self {
        Self {
            psi,
            installations: Vec::new(),
            entries: Vec::new(),
            helpers: Vec::new(),
            installed_entry: None,
            stack_requirements: Vec::new(),
        }
    }

    /// Returns the single installation accepted for `operation`.
    pub fn installation(
        &self,
        operation: (MachineId, OperationId),
    ) -> Result<&BoundInterruptInstallation, &'static str> {
        let mut rows = self
            .installations
            .iter()
            .filter(|row| (row.machine, row.operation) == operation);
        match (rows.next(), rows.next()) {
            (Some(row), None) => Ok(row),
            _ => Err("installation does not have exactly one admitted scope"),
        }
    }

    /// Returns handler entries accepted for `operation` in application order.
    pub fn installation_entries(
        &self,
        operation: (MachineId, OperationId),
    ) -> impl Iterator<Item = &BoundInterruptEntry> + '_ {
        let mut first: Option<&BoundInterruptEntry> = None;
        let mut entries: Vec<&BoundInterruptEntry> = Vec::new();
        let mut already_sorted = true;
        let mut last_application = 0u32;
        for entry in &self.entries {
            if (entry.machine, entry.operation) != operation {
                continue;
            }
            if entries.is_empty() {
                if let Some(prior) = first {
                    entries.push(prior);
                    entries.push(entry);
                    already_sorted = prior.application <= entry.application;
                    last_application = entry.application;
                } else {
                    first = Some(entry);
                }
            } else {
                if already_sorted && entry.application < last_application {
                    already_sorted = false;
                }
                last_application = entry.application;
                entries.push(entry);
            }
        }
        if entries.is_empty() {
            match first {
                None => InstallationEntriesIter::Empty,
                Some(entry) => InstallationEntriesIter::Single(Some(entry)),
            }
        } else {
            if !already_sorted {
                entries.sort_by_key(|entry| entry.application);
            }
            InstallationEntriesIter::Many(entries.into_iter())
        }
    }

    /// Accepts `operation` as an arrival-token helper only if verified as `kind`.
    pub fn require(
        &self,
        operation: (MachineId, OperationId),
        kind: StaticInterruptOperation,
    ) -> Result<(), &'static str> {
        if kind == StaticInterruptOperation::Install {
            return Err("an installation operation is not an arrival token helper");
        }
        let mut rows = self
            .helpers
            .iter()
            .filter(|row| (row.machine, row.operation) == operation);
        let (Some(helper), None) = (rows.next(), rows.next()) else {
            return Err("interrupt helper has no admitted installation association");
        };
        if helper.kind != kind {
            return Err("interrupt helper association has a changed kind or duplicate root");
        }
        helper.refusal.map_or(Ok(()), Err)
    }

    /// Returns the unique measured stack requirement for a handler entry, if any.
    pub fn stack_requirement(
        &self,
        operation: (MachineId, OperationId),
        placement_index: usize,
    ) -> Option<&InstalledInterruptStackRequirement> {
        let mut rows = self.stack_requirements.iter().filter(|row| {
            (
                (row.installation_machine, row.operation),
                row.placement_index,
            ) == (operation, placement_index)
        });
        match (rows.next(), rows.next()) {
            (Some(row), None) => Some(row),
            _ => None,
        }
    }
}

enum InstallationEntriesIter<'a> {
    Empty,
    Single(Option<&'a BoundInterruptEntry>),
    Many(std::vec::IntoIter<&'a BoundInterruptEntry>),
}

impl<'a> Iterator for InstallationEntriesIter<'a> {
    type Item = &'a BoundInterruptEntry;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Empty => None,
            Self::Single(slot) => slot.take(),
            Self::Many(iter) => iter.next(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn psi() -> TerminalPsiIdentity {
        TerminalPsiIdentity {
            vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
            program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([1; 32]),
        }
    }

    #[test]
    fn a_helper_is_accepted_only_as_the_kind_admission_answered() {
        let operation = OperationId::new(3).unwrap();
        let mut bound = BoundInstallations::empty(psi());
        assert!(
            bound
                .require(
                    (MachineId::new(1).unwrap(), operation),
                    StaticInterruptOperation::Context
                )
                .is_err(),
            "an operation admission never answered is refused"
        );
        bound.helpers.push(BoundInterruptHelper {
            machine: MachineId::new(1).unwrap(),
            operation,
            kind: StaticInterruptOperation::Context,
            refusal: None,
        });
        bound.helpers.push(BoundInterruptHelper {
            machine: MachineId::new(2).unwrap(),
            operation,
            kind: StaticInterruptOperation::BeginCompletion,
            refusal: None,
        });
        assert_eq!(
            bound.require(
                (MachineId::new(1).unwrap(), operation),
                StaticInterruptOperation::Context
            ),
            Ok(())
        );
        assert!(
            bound
                .require(
                    (MachineId::new(2).unwrap(), operation),
                    StaticInterruptOperation::Context
                )
                .is_err()
        );
        assert!(
            bound
                .require(
                    (MachineId::new(1).unwrap(), operation),
                    StaticInterruptOperation::Install
                )
                .is_err()
        );
        bound.helpers[0].refusal = Some("refused by admission");
        assert_eq!(
            bound.require(
                (MachineId::new(1).unwrap(), operation),
                StaticInterruptOperation::Context
            ),
            Err("refused by admission")
        );
    }

    #[test]
    fn x86_error_code_bitmask_matches_architectural_vectors() {
        let expected = [8u32, 10, 11, 12, 13, 14, 17, 21, 29, 30];
        let mut count = 0usize;
        for vector in 0u32..256 {
            let actual = x86_vector_has_error_code(vector);
            assert_eq!(actual, expected.contains(&vector), "vector {vector}");
            if actual {
                count += 1;
            }
        }
        assert_eq!(count, expected.len());
    }
}
