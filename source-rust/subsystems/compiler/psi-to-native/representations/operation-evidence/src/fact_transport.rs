//! Zero-copy `Arc`-backed native semantic fact transport side-tables,
//! entry-contract provenance records, general validated sealed-site facts,
//! many-to-one physical carrier provenance sets, and stage-boundary accounting
//! over [`ProvedValueRanges`].
//!
//! Default compilation leaves `ProvedValueRanges`'s side-table as `None`,
//! paying zero heap allocations and zero traversal cost.

use std::fmt;
use std::sync::Arc;

use semantic_vocabulary::fact_transport::{
    BoundaryDisposition, CompilerImplementation, FactBoundaryAccountingReport, FactBoundaryLedger,
    FactConsumerUse, FactFamily, FactSubjectIdentity, FactTransportValidationError,
    FactValidityScope, SliceSpan, StageBoundary, SupportingEvidenceKind, UNASSIGNED_CARRIER_ID,
    UNASSIGNED_SITE_ID, validate_boundary_ledger,
};
use semantic_vocabulary::{
    BlockId, ContractId, EdgeId, MachineId, ObligationId, OperationId, ValueId,
};
use terminal_psi::ExecutionSite;
use wire::digest_encoder::DomainDigestEncoder;

use crate::value_ranges::{ProvedValueRanges, ValueOrder, ValueRange};

const ENTRY_RANGE_PROVENANCE_DOMAIN: &[u8] = b"omega.entry-contract-range-provenance.v1\0";
const ENTRY_ORDER_PROVENANCE_DOMAIN: &[u8] = b"omega.entry-contract-order-provenance.v1\0";
const DECLARED_CARRIER_CLAUSE_DOMAIN: &[u8] = b"omega.declared-carrier-range-clause.v1\0";
const PROVED_PARAMETER_RANGE_WITNESS_DOMAIN: &[u8] = b"omega.proved-param-range-witness.v1\0";
const PROVED_RETURN_RANGE_WITNESS_DOMAIN: &[u8] = b"omega.proved-return-range-witness.v1\0";
const PROVED_PARAMETER_ORDER_WITNESS_DOMAIN: &[u8] = b"omega.proved-param-order-witness.v1\0";
const SEALED_SITE_MUTATION_WITNESS_DOMAIN: &[u8] = b"omega.sealed-site-mutation-witness.v1\0";
const CARRIER_PROOF_DISPOSITION_WITNESS_DOMAIN: &[u8] =
    b"omega.carrier-proof-disposition-witness.v1\0";
const CARRIER_SUBJECT_WITNESS_DOMAIN: &[u8] = b"omega.carrier-subject-witness.v1\0";
const BOUNDARY_LEDGER_WITNESS_DOMAIN: &[u8] = b"omega.boundary-ledger-witness.v1\0";

const MAX_CARRIER_HANDLE: u32 = (1u32 << 30) - 1;
const VIRTUAL_REGISTER_TAG_BITS: u32 = 0x0000_0000;
const SELECTED_INSTRUCTION_TAG_BITS: u32 = 0x4000_0000;
const ECLASS_TAG_BITS: u32 = 0x8000_0000;

/// Exact clause source within `MachineContract` that established an entry bound
/// or parameter order relation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EntryContractClauseOrigin {
    /// `MachineContract::requires[clause_index]`
    Requires { clause_index: u32 },
    /// `MachineContract::source_checked_requires[clause_index]`
    SourceCheckedRequires { clause_index: u32 },
    /// `MachineContract::ensures[clause_index]` (scalar return bound only)
    Ensures {
        clause_index: u32,
        obligation: ObligationId,
    },
    /// Declared scalar carrier type of the formal parameter or scalar return.
    DeclaredCarrierType,
}

impl EntryContractClauseOrigin {
    fn encode_into(self, encoder: &mut DomainDigestEncoder) {
        match self {
            Self::Requires { clause_index } => {
                encoder.byte(0);
                encoder.u32(clause_index);
            }
            Self::SourceCheckedRequires { clause_index } => {
                encoder.byte(1);
                encoder.u32(clause_index);
            }
            Self::Ensures {
                clause_index,
                obligation,
            } => {
                encoder.byte(2);
                encoder.u32(clause_index);
                encoder.u64(obligation.get());
            }
            Self::DeclaredCarrierType => {
                encoder.byte(3);
            }
        }
    }
}

/// Independently verifiable link from a `MachineContract` clause to a proved
/// `ProvedValueRanges` interval on an immutable SSA entry parameter (or scalar return).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EntryContractRangeProvenance {
    pub machine: MachineId,
    pub contract: ContractId,
    pub value: ValueId,
    pub clause_origin: EntryContractClauseOrigin,
    /// Domain-separated BLAKE3 digest of the originating clause proposition.
    pub clause_digest: [u8; 32],
    /// Closed interval established by this clause or declared carrier type.
    pub proved_range: ValueRange,
    /// Canonical digest binding all fields above so downstream verifiers detect tampering.
    pub provenance_identity: [u8; 32],
}

impl EntryContractRangeProvenance {
    pub fn new(
        machine: MachineId,
        contract: ContractId,
        value: ValueId,
        clause_origin: EntryContractClauseOrigin,
        clause_digest: [u8; 32],
        proved_range: ValueRange,
    ) -> Self {
        let provenance_identity = Self::compute_identity(
            machine,
            contract,
            value,
            clause_origin,
            clause_digest,
            proved_range,
        );
        Self {
            machine,
            contract,
            value,
            clause_origin,
            clause_digest,
            proved_range,
            provenance_identity,
        }
    }

    /// Constructs canonical range provenance backed by the declared scalar
    /// carrier type of a formal parameter or scalar return.
    pub fn for_declared_carrier(
        machine: MachineId,
        contract: ContractId,
        value: ValueId,
        proved_range: ValueRange,
    ) -> Self {
        let clause_digest =
            Self::declared_carrier_clause_digest(machine, contract, value, proved_range);
        Self::new(
            machine,
            contract,
            value,
            EntryContractClauseOrigin::DeclaredCarrierType,
            clause_digest,
            proved_range,
        )
    }

    fn declared_carrier_clause_digest(
        machine: MachineId,
        contract: ContractId,
        value: ValueId,
        proved_range: ValueRange,
    ) -> [u8; 32] {
        let mut clause_encoder = DomainDigestEncoder::new(DECLARED_CARRIER_CLAUSE_DOMAIN);
        clause_encoder.u64(machine.get());
        clause_encoder.u64(contract.get());
        clause_encoder.u64(value.get());
        clause_encoder.raw(&proved_range.min.to_le_bytes());
        clause_encoder.raw(&proved_range.max.to_le_bytes());
        clause_encoder.finish()
    }

    pub fn has_canonical_identity(&self) -> bool {
        if self.clause_digest == [0u8; 32] || self.proved_range.min > self.proved_range.max {
            return false;
        }
        if matches!(
            self.clause_origin,
            EntryContractClauseOrigin::Requires {
                clause_index: UNASSIGNED_CARRIER_ID
            } | EntryContractClauseOrigin::SourceCheckedRequires {
                clause_index: UNASSIGNED_CARRIER_ID
            } | EntryContractClauseOrigin::Ensures {
                clause_index: UNASSIGNED_CARRIER_ID,
                ..
            }
        ) {
            return false;
        }
        if matches!(
            self.clause_origin,
            EntryContractClauseOrigin::DeclaredCarrierType
        ) && self.clause_digest
            != Self::declared_carrier_clause_digest(
                self.machine,
                self.contract,
                self.value,
                self.proved_range,
            )
        {
            return false;
        }
        self.provenance_identity
            == Self::compute_identity(
                self.machine,
                self.contract,
                self.value,
                self.clause_origin,
                self.clause_digest,
                self.proved_range,
            )
    }

    /// Returns target-independent supporting evidence (Firewall C).
    pub const fn supporting_evidence(&self) -> SupportingEvidenceKind {
        match self.clause_origin {
            EntryContractClauseOrigin::Requires { clause_index }
            | EntryContractClauseOrigin::SourceCheckedRequires { clause_index }
            | EntryContractClauseOrigin::Ensures { clause_index, .. } => {
                SupportingEvidenceKind::CheckedContractClause(clause_index)
            }
            EntryContractClauseOrigin::DeclaredCarrierType => {
                SupportingEvidenceKind::SealedObligation(self.provenance_identity)
            }
        }
    }

    fn compute_identity(
        machine: MachineId,
        contract: ContractId,
        value: ValueId,
        clause_origin: EntryContractClauseOrigin,
        clause_digest: [u8; 32],
        proved_range: ValueRange,
    ) -> [u8; 32] {
        let mut encoder = DomainDigestEncoder::new(ENTRY_RANGE_PROVENANCE_DOMAIN);
        encoder.u64(machine.get());
        encoder.u64(contract.get());
        encoder.u64(value.get());
        clause_origin.encode_into(&mut encoder);
        encoder.raw(&clause_digest);
        encoder.raw(&proved_range.min.to_le_bytes());
        encoder.raw(&proved_range.max.to_le_bytes());
        encoder.finish()
    }

    fn sort_key(
        &self,
    ) -> (
        MachineId,
        ValueId,
        ContractId,
        EntryContractClauseOrigin,
        [u8; 32],
        i128,
        i128,
        [u8; 32],
    ) {
        (
            self.machine,
            self.value,
            self.contract,
            self.clause_origin,
            self.clause_digest,
            self.proved_range.min,
            self.proved_range.max,
            self.provenance_identity,
        )
    }
}

/// Independently verifiable link from a `MachineContract::requires` or
/// `source_checked_requires` clause to a `ProvedValueRanges::parameter_order` pair.
/// Canonicalized with `left <= right`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EntryContractOrderProvenance {
    pub machine: MachineId,
    pub contract: ContractId,
    pub left: ValueId,
    pub right: ValueId,
    pub clause_origin: EntryContractClauseOrigin,
    pub clause_digest: [u8; 32],
    pub proved_order: ValueOrder,
    pub provenance_identity: [u8; 32],
}

impl EntryContractOrderProvenance {
    /// Canonicalizes `(left, right)` so `left <= right`, reversing `proved_order`
    /// when swapping operands.
    pub fn new(
        machine: MachineId,
        contract: ContractId,
        left: ValueId,
        right: ValueId,
        clause_origin: EntryContractClauseOrigin,
        clause_digest: [u8; 32],
        proved_order: ValueOrder,
    ) -> Self {
        let (canonical_left, canonical_right, canonical_order) = if left <= right {
            (left, right, proved_order)
        } else {
            (right, left, proved_order.reversed())
        };
        let provenance_identity = Self::compute_identity(
            machine,
            contract,
            canonical_left,
            canonical_right,
            clause_origin,
            clause_digest,
            canonical_order,
        );
        Self {
            machine,
            contract,
            left: canonical_left,
            right: canonical_right,
            clause_origin,
            clause_digest,
            proved_order: canonical_order,
            provenance_identity,
        }
    }

    pub fn has_canonical_identity(&self) -> bool {
        if self.left >= self.right
            || self.clause_digest == [0u8; 32]
            || self.proved_order.raw_bits() == 0
        {
            return false;
        }
        if matches!(
            self.clause_origin,
            EntryContractClauseOrigin::Requires {
                clause_index: UNASSIGNED_CARRIER_ID
            } | EntryContractClauseOrigin::SourceCheckedRequires {
                clause_index: UNASSIGNED_CARRIER_ID
            } | EntryContractClauseOrigin::Ensures {
                clause_index: UNASSIGNED_CARRIER_ID,
                ..
            } | EntryContractClauseOrigin::DeclaredCarrierType
        ) {
            return false;
        }
        self.provenance_identity
            == Self::compute_identity(
                self.machine,
                self.contract,
                self.left,
                self.right,
                self.clause_origin,
                self.clause_digest,
                self.proved_order,
            )
    }

    /// Returns target-independent supporting evidence (Firewall C).
    pub const fn supporting_evidence(&self) -> SupportingEvidenceKind {
        match self.clause_origin {
            EntryContractClauseOrigin::Requires { clause_index }
            | EntryContractClauseOrigin::SourceCheckedRequires { clause_index }
            | EntryContractClauseOrigin::Ensures { clause_index, .. } => {
                SupportingEvidenceKind::CheckedContractClause(clause_index)
            }
            EntryContractClauseOrigin::DeclaredCarrierType => {
                SupportingEvidenceKind::SealedObligation(self.provenance_identity)
            }
        }
    }

    fn compute_identity(
        machine: MachineId,
        contract: ContractId,
        left: ValueId,
        right: ValueId,
        clause_origin: EntryContractClauseOrigin,
        clause_digest: [u8; 32],
        proved_order: ValueOrder,
    ) -> [u8; 32] {
        let mut encoder = DomainDigestEncoder::new(ENTRY_ORDER_PROVENANCE_DOMAIN);
        encoder.u64(machine.get());
        encoder.u64(contract.get());
        encoder.u64(left.get());
        encoder.u64(right.get());
        clause_origin.encode_into(&mut encoder);
        encoder.raw(&clause_digest);
        encoder.byte(proved_order.raw_bits());
        encoder.finish()
    }

    fn sort_key(
        &self,
    ) -> (
        MachineId,
        ValueId,
        ValueId,
        ContractId,
        EntryContractClauseOrigin,
        [u8; 32],
        u8,
        [u8; 32],
    ) {
        (
            self.machine,
            self.left,
            self.right,
            self.contract,
            self.clause_origin,
            self.clause_digest,
            self.proved_order.raw_bits(),
            self.provenance_identity,
        )
    }
}

/// Execution site that owns a validated `PSIOEVD\0` seal in native lowering.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SealedSiteOwner {
    Operation(OperationId),
    Edge(EdgeId),
    Terminator(BlockId),
}

impl SealedSiteOwner {
    const fn site_coordinate(self) -> u64 {
        match self {
            Self::Operation(operation) => operation.get(),
            Self::Edge(edge) => edge.get(),
            Self::Terminator(block) => block.get(),
        }
    }
}

impl From<ExecutionSite> for SealedSiteOwner {
    fn from(site: ExecutionSite) -> Self {
        match site {
            ExecutionSite::Operation(operation) => Self::Operation(operation),
            ExecutionSite::Block(block) => Self::Terminator(block),
        }
    }
}

/// General validated sealed obligation fact carried from native admission into
/// native lowering and optimization without collapsing to `u64 < u64` only.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct SealedSiteFact {
    pub machine: MachineId,
    pub owner: SealedSiteOwner,
    pub obligation: ObligationId,
    /// Exact `AcceptedObligationFactIdentity` bytes (`[u8; 32]`).
    pub accepted_fact: [u8; 32],
    pub fact_family: FactFamily,
    pub subject: FactSubjectIdentity,
    pub validity_scope: FactValidityScope,
}

/// Provenance for obligations that are not sealed operation checks. A call
/// requirement or a guarantee belongs to its contract, even if no machine
/// instruction implements it. A reconstructed check is never proof authority.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ObligationOrigin {
    Reconstructed {
        owner: SealedSiteOwner,
        accepted_fact: [u8; 32],
    },
    CallRequirement {
        site: semantic_vocabulary::InvocationSite,
        clause: usize,
    },
    Guarantee {
        contract: ContractId,
        clause: usize,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct RetainedObligation {
    pub machine: MachineId,
    pub obligation: ObligationId,
    pub origin: ObligationOrigin,
}

/// Dense `u32` handle identifying a physical or selected carrier without
/// importing `selected-instructions` or `aegraph` types into `operation-evidence`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PhysicalCarrier {
    VirtualRegister(u32),
    SelectedInstruction(u32),
    EClass(u32),
}

impl PhysicalCarrier {
    /// Encodes this carrier into a tagged `u32` suitable for
    /// `BoundaryDisposition::RetainedAsProvenance`. Returns `UNASSIGNED_CARRIER_ID`
    /// if the raw handle exceeds the 30-bit payload budget.
    pub const fn encoded_carrier_id(self) -> u32 {
        match self {
            Self::VirtualRegister(handle) if handle <= MAX_CARRIER_HANDLE => {
                VIRTUAL_REGISTER_TAG_BITS | handle
            }
            Self::SelectedInstruction(handle) if handle <= MAX_CARRIER_HANDLE => {
                SELECTED_INSTRUCTION_TAG_BITS | handle
            }
            Self::EClass(handle) if handle <= MAX_CARRIER_HANDLE => ECLASS_TAG_BITS | handle,
            _ => UNASSIGNED_CARRIER_ID,
        }
    }
}

/// One independent semantic proof identity retained on a physical carrier
/// across CSE, copy folding, specialization, or e-graph extraction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RetainedProofIdentity {
    pub obligation: ObligationId,
    /// Exact `AcceptedObligationFactIdentity` bytes (`[u8; 32]`).
    pub accepted_fact: [u8; 32],
    /// Original Psi operation site, if operation-scoped.
    pub operation: Option<OperationId>,
    /// Index into the owning carrier's `subjects` slice (`UNASSIGNED_CARRIER_ID` if unbound).
    pub subject_index: u32,
    /// Explicit boundary disposition (never `UnexplainedLoss`).
    pub disposition: BoundaryDisposition,
}

impl RetainedProofIdentity {
    fn sort_key(
        &self,
    ) -> (
        ObligationId,
        [u8; 32],
        Option<OperationId>,
        u32,
        BoundaryDisposition,
    ) {
        (
            self.obligation,
            self.accepted_fact,
            self.operation,
            self.subject_index,
            self.disposition,
        )
    }
}

/// Flat CSR index row mapping one `(machine, carrier)` to its contiguous slices
/// of semantic subjects and retained proof identities.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PhysicalCarrierEntry {
    pub machine: MachineId,
    pub carrier: PhysicalCarrier,
    pub subject_offset: u32,
    pub subject_len: u32,
    pub proof_offset: u32,
    pub proof_len: u32,
}

/// Zero-copy borrowed view of all semantic subjects and independent proof
/// identities realized by one physical carrier.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PhysicalCarrierOrigins<'table> {
    pub machine: MachineId,
    pub carrier: PhysicalCarrier,
    pub subjects: &'table [FactSubjectIdentity],
    pub proofs: &'table [RetainedProofIdentity],
}

/// Structural or canonical-identity violation detected in a [`NativeFactTransportTable`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FactTransportIntegrityError {
    DuplicateMachineFacts {
        machine: MachineId,
    },
    DuplicateParameterRange {
        machine: MachineId,
        value: ValueId,
    },
    InvalidParameterRange {
        machine: MachineId,
        value: ValueId,
        range: ValueRange,
    },
    InvalidReturnRange {
        machine: MachineId,
        range: ValueRange,
    },
    InvalidSealedIndexOrder {
        machine: MachineId,
        operation: OperationId,
        obligation: ObligationId,
    },
    InvalidEntryRangeProvenance {
        machine: MachineId,
        value: ValueId,
    },
    InvalidEntryOrderProvenance {
        machine: MachineId,
        left: ValueId,
        right: ValueId,
    },
    InvalidSealedSiteFact {
        machine: MachineId,
        obligation: ObligationId,
    },
    InvalidPhysicalCarrierHandle {
        machine: MachineId,
        carrier: PhysicalCarrier,
    },
    InvalidCarrierSliceBounds {
        machine: MachineId,
        carrier: PhysicalCarrier,
    },
    EmptyCarrierEntry {
        machine: MachineId,
        carrier: PhysicalCarrier,
    },
    MissingMultiOriginProofIdentity {
        machine: MachineId,
        carrier: PhysicalCarrier,
    },
    InvalidCarrierSubject {
        machine: MachineId,
        carrier: PhysicalCarrier,
        subject: FactSubjectIdentity,
    },
    InvalidCarrierProof {
        machine: MachineId,
        carrier: PhysicalCarrier,
        obligation: ObligationId,
    },
    InvalidBoundaryLedger {
        ledger_index: usize,
        errors: Vec<FactTransportValidationError>,
    },
}

impl fmt::Display for FactTransportIntegrityError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{self:?}")
    }
}

/// Immutable, zero-copy `Arc`-backed native fact-transport side-table attached
/// optionally to [`ProvedValueRanges`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct NativeFactTransportTable {
    entry_range_provenance: Arc<[EntryContractRangeProvenance]>,
    entry_order_provenance: Arc<[EntryContractOrderProvenance]>,
    sealed_site_facts: Arc<[SealedSiteFact]>,
    obligation_origins: Arc<[RetainedObligation]>,
    carrier_entries: Arc<[PhysicalCarrierEntry]>,
    carrier_subjects: Arc<[FactSubjectIdentity]>,
    carrier_proofs: Arc<[RetainedProofIdentity]>,
    boundary_ledgers: Arc<[FactBoundaryLedger]>,
}

impl NativeFactTransportTable {
    pub fn is_empty(&self) -> bool {
        self.entry_range_provenance.is_empty()
            && self.entry_order_provenance.is_empty()
            && self.sealed_site_facts.is_empty()
            && self.obligation_origins.is_empty()
            && self.carrier_entries.is_empty()
            && self.boundary_ledgers.is_empty()
    }

    pub fn entry_range_provenance(
        &self,
        machine: MachineId,
        value: ValueId,
    ) -> &[EntryContractRangeProvenance] {
        let start = self
            .entry_range_provenance
            .partition_point(|row| (row.machine, row.value) < (machine, value));
        let tail = &self.entry_range_provenance[start..];
        let count = tail.partition_point(|row| row.machine == machine && row.value == value);
        &tail[..count]
    }

    pub fn machine_entry_range_provenance(
        &self,
        machine: MachineId,
    ) -> &[EntryContractRangeProvenance] {
        let start = self
            .entry_range_provenance
            .partition_point(|row| row.machine < machine);
        let tail = &self.entry_range_provenance[start..];
        let count = tail.partition_point(|row| row.machine == machine);
        &tail[..count]
    }

    pub fn all_entry_range_provenance(&self) -> &[EntryContractRangeProvenance] {
        &self.entry_range_provenance
    }

    pub fn entry_order_provenance(
        &self,
        machine: MachineId,
        left: ValueId,
        right: ValueId,
    ) -> &[EntryContractOrderProvenance] {
        let (canonical_left, canonical_right) = if left <= right {
            (left, right)
        } else {
            (right, left)
        };
        let start = self.entry_order_provenance.partition_point(|row| {
            (row.machine, row.left, row.right) < (machine, canonical_left, canonical_right)
        });
        let tail = &self.entry_order_provenance[start..];
        let count = tail.partition_point(|row| {
            row.machine == machine && row.left == canonical_left && row.right == canonical_right
        });
        &tail[..count]
    }

    pub fn all_entry_order_provenance(&self) -> &[EntryContractOrderProvenance] {
        &self.entry_order_provenance
    }

    pub fn obligation_origins(&self) -> &[RetainedObligation] {
        &self.obligation_origins
    }

    pub fn with_obligation_origins(mut self, mut rows: Vec<RetainedObligation>) -> Self {
        rows.extend_from_slice(&self.obligation_origins);
        rows.sort_unstable();
        rows.dedup();
        self.obligation_origins = rows.into();
        self
    }

    /// Add accepted site proofs without discarding entry, carrier or boundary evidence.
    /// Leave distinct owners of a shared obligation as separate records.
    pub fn with_sealed_site_facts(mut self, mut sites: Vec<SealedSiteFact>) -> Self {
        sites.extend_from_slice(&self.sealed_site_facts);
        sites.sort_unstable();
        sites.dedup();
        self.sealed_site_facts = sites.into();
        self
    }

    pub fn sealed_site_facts(&self, machine: MachineId) -> &[SealedSiteFact] {
        let start = self
            .sealed_site_facts
            .partition_point(|fact| fact.machine < machine);
        let tail = &self.sealed_site_facts[start..];
        let count = tail.partition_point(|fact| fact.machine == machine);
        &tail[..count]
    }

    pub fn all_sealed_site_facts(&self) -> &[SealedSiteFact] {
        &self.sealed_site_facts
    }

    pub fn carrier_origins(
        &self,
        machine: MachineId,
        carrier: PhysicalCarrier,
    ) -> Option<PhysicalCarrierOrigins<'_>> {
        let entry_index = self
            .carrier_entries
            .binary_search_by_key(&(machine, carrier), |entry| (entry.machine, entry.carrier))
            .ok()?;
        self.carrier_origins_for_entry(&self.carrier_entries[entry_index])
    }

    pub fn machine_carrier_entries(&self, machine: MachineId) -> &[PhysicalCarrierEntry] {
        let start = self
            .carrier_entries
            .partition_point(|entry| entry.machine < machine);
        let tail = &self.carrier_entries[start..];
        let count = tail.partition_point(|entry| entry.machine == machine);
        &tail[..count]
    }

    pub fn all_carrier_entries(&self) -> &[PhysicalCarrierEntry] {
        &self.carrier_entries
    }

    pub fn carrier_origins_for_entry(
        &self,
        entry: &PhysicalCarrierEntry,
    ) -> Option<PhysicalCarrierOrigins<'_>> {
        let subject_range = SliceSpan::new(entry.subject_offset, entry.subject_len)
            .range_checked(self.carrier_subjects.len())?;
        let proof_range = SliceSpan::new(entry.proof_offset, entry.proof_len)
            .range_checked(self.carrier_proofs.len())?;
        Some(PhysicalCarrierOrigins {
            machine: entry.machine,
            carrier: entry.carrier,
            subjects: &self.carrier_subjects[subject_range],
            proofs: &self.carrier_proofs[proof_range],
        })
    }

    pub fn boundary_ledgers(&self) -> &[FactBoundaryLedger] {
        &self.boundary_ledgers
    }

    /// Independently re-verifies every canonical provenance digest, sealed-site
    /// coordinate, CSR carrier bound, multi-origin proof retention, and embedded
    /// stage-boundary ledger.
    pub fn verify_canonical_identities(&self) -> Result<(), FactTransportIntegrityError> {
        for row in self.entry_range_provenance.iter() {
            if !row.has_canonical_identity() {
                return Err(FactTransportIntegrityError::InvalidEntryRangeProvenance {
                    machine: row.machine,
                    value: row.value,
                });
            }
        }

        for row in self.entry_order_provenance.iter() {
            if !row.has_canonical_identity() {
                return Err(FactTransportIntegrityError::InvalidEntryOrderProvenance {
                    machine: row.machine,
                    left: row.left,
                    right: row.right,
                });
            }
        }

        for site_fact in self.sealed_site_facts.iter() {
            if site_fact.accepted_fact == [0u8; 32]
                || !site_fact.subject.is_valid_coordinate()
                || site_fact.subject.is_multi_subject()
                || !site_fact.validity_scope.is_valid_coordinate()
            {
                return Err(FactTransportIntegrityError::InvalidSealedSiteFact {
                    machine: site_fact.machine,
                    obligation: site_fact.obligation,
                });
            }
        }

        for entry in self.carrier_entries.iter() {
            if entry.carrier.encoded_carrier_id() == UNASSIGNED_CARRIER_ID {
                return Err(FactTransportIntegrityError::InvalidPhysicalCarrierHandle {
                    machine: entry.machine,
                    carrier: entry.carrier,
                });
            }
            let Some(subject_range) = SliceSpan::new(entry.subject_offset, entry.subject_len)
                .range_checked(self.carrier_subjects.len())
            else {
                return Err(FactTransportIntegrityError::InvalidCarrierSliceBounds {
                    machine: entry.machine,
                    carrier: entry.carrier,
                });
            };
            let Some(proof_range) = SliceSpan::new(entry.proof_offset, entry.proof_len)
                .range_checked(self.carrier_proofs.len())
            else {
                return Err(FactTransportIntegrityError::InvalidCarrierSliceBounds {
                    machine: entry.machine,
                    carrier: entry.carrier,
                });
            };
            let subjects = &self.carrier_subjects[subject_range];
            let proofs = &self.carrier_proofs[proof_range];
            if subjects.is_empty() && proofs.is_empty() {
                return Err(FactTransportIntegrityError::EmptyCarrierEntry {
                    machine: entry.machine,
                    carrier: entry.carrier,
                });
            }
            if subjects.len() > 1 && proofs.is_empty() {
                return Err(
                    FactTransportIntegrityError::MissingMultiOriginProofIdentity {
                        machine: entry.machine,
                        carrier: entry.carrier,
                    },
                );
            }
            for &subject in subjects {
                if !subject.is_valid_coordinate() || subject.is_multi_subject() {
                    return Err(FactTransportIntegrityError::InvalidCarrierSubject {
                        machine: entry.machine,
                        carrier: entry.carrier,
                        subject,
                    });
                }
            }
            let expected_carrier_id = entry.carrier.encoded_carrier_id();
            for proof in proofs {
                let valid_subject_index = proof.subject_index == UNASSIGNED_CARRIER_ID
                    || (proof.subject_index as usize) < subjects.len();
                let valid_disposition = match proof.disposition {
                    BoundaryDisposition::UnexplainedLoss => false,
                    BoundaryDisposition::LegitimatelyInvalidated { barrier_site, .. } => {
                        barrier_site != UNASSIGNED_SITE_ID
                    }
                    BoundaryDisposition::Discharged { witness_site, .. } => {
                        witness_site != UNASSIGNED_SITE_ID
                    }
                    BoundaryDisposition::RetainedAsProvenance { physical_carrier } => {
                        physical_carrier == expected_carrier_id
                    }
                    BoundaryDisposition::Preserved => true,
                    BoundaryDisposition::Translated { new_subject, .. } => {
                        new_subject.is_valid_coordinate() && !new_subject.is_multi_subject()
                    }
                };
                if proof.accepted_fact == [0u8; 32] || !valid_subject_index || !valid_disposition {
                    return Err(FactTransportIntegrityError::InvalidCarrierProof {
                        machine: entry.machine,
                        carrier: entry.carrier,
                        obligation: proof.obligation,
                    });
                }
            }
        }

        for (ledger_index, ledger) in self.boundary_ledgers.iter().enumerate() {
            if let Err(errors) = validate_boundary_ledger(ledger) {
                return Err(FactTransportIntegrityError::InvalidBoundaryLedger {
                    ledger_index,
                    errors,
                });
            }
        }

        Ok(())
    }
}

#[derive(Debug)]
struct PendingCarrierBatch {
    machine: MachineId,
    carrier: PhysicalCarrier,
    subjects: Vec<FactSubjectIdentity>,
    proofs: Vec<RetainedProofIdentity>,
}

/// Deterministic builder for [`NativeFactTransportTable`]. Returns `None` when
/// empty so unused compilations allocate zero heap bytes.
#[derive(Debug, Default)]
pub struct NativeFactTransportBuilder {
    entry_range_provenance: Vec<EntryContractRangeProvenance>,
    entry_order_provenance: Vec<EntryContractOrderProvenance>,
    sealed_site_facts: Vec<SealedSiteFact>,
    pending_carriers: Vec<PendingCarrierBatch>,
    boundary_ledgers: Vec<FactBoundaryLedger>,
}

impl NativeFactTransportBuilder {
    pub fn push_entry_range_provenance(&mut self, row: EntryContractRangeProvenance) {
        self.entry_range_provenance.push(row);
    }

    pub fn push_entry_order_provenance(&mut self, row: EntryContractOrderProvenance) {
        self.entry_order_provenance.push(row);
    }

    pub fn push_sealed_site_fact(&mut self, fact: SealedSiteFact) {
        self.sealed_site_facts.push(fact);
    }

    /// Appends one or more semantic subjects and independent proof identities
    /// realized by `(machine, carrier)`. Multiple pushes for the same
    /// `(machine, carrier)` are merged deterministically on `build()` without maps.
    pub fn push_carrier_origin(
        &mut self,
        machine: MachineId,
        carrier: PhysicalCarrier,
        subjects: &[FactSubjectIdentity],
        proofs: &[RetainedProofIdentity],
    ) {
        if subjects.is_empty() && proofs.is_empty() {
            return;
        }
        self.pending_carriers.push(PendingCarrierBatch {
            machine,
            carrier,
            subjects: subjects.to_vec(),
            proofs: proofs.to_vec(),
        });
    }

    pub fn push_boundary_ledger(&mut self, ledger: FactBoundaryLedger) {
        self.boundary_ledgers.push(ledger);
    }

    pub fn build(mut self) -> Option<Arc<NativeFactTransportTable>> {
        if self.entry_range_provenance.is_empty()
            && self.entry_order_provenance.is_empty()
            && self.sealed_site_facts.is_empty()
            && self.pending_carriers.is_empty()
            && self.boundary_ledgers.is_empty()
        {
            return None;
        }

        self.entry_range_provenance
            .sort_unstable_by_key(EntryContractRangeProvenance::sort_key);
        self.entry_range_provenance.dedup();

        self.entry_order_provenance
            .sort_unstable_by_key(EntryContractOrderProvenance::sort_key);
        self.entry_order_provenance.dedup();

        self.sealed_site_facts.sort_unstable();
        self.sealed_site_facts.dedup();

        self.pending_carriers
            .sort_by_key(|batch| (batch.machine, batch.carrier));

        let mut carrier_entries = Vec::new();
        let mut carrier_subjects = Vec::new();
        let mut carrier_proofs = Vec::new();
        let mut subject_index_remap: Vec<u32> = Vec::new();

        let mut batch_cursor = 0usize;
        while batch_cursor < self.pending_carriers.len() {
            let group_machine = self.pending_carriers[batch_cursor].machine;
            let group_carrier = self.pending_carriers[batch_cursor].carrier;
            let mut group_end = batch_cursor + 1;
            while group_end < self.pending_carriers.len()
                && self.pending_carriers[group_end].machine == group_machine
                && self.pending_carriers[group_end].carrier == group_carrier
            {
                group_end += 1;
            }

            let group_batches = &self.pending_carriers[batch_cursor..group_end];
            let total_subjects: usize =
                group_batches.iter().map(|batch| batch.subjects.len()).sum();
            let total_proofs: usize = group_batches.iter().map(|batch| batch.proofs.len()).sum();
            let mut merged_subjects: Vec<FactSubjectIdentity> = Vec::with_capacity(total_subjects);
            let mut merged_proofs: Vec<RetainedProofIdentity> = Vec::with_capacity(total_proofs);

            let single_batch_already_sorted = group_batches.len() == 1
                && group_batches[0]
                    .subjects
                    .windows(2)
                    .all(|pair| pair[0] < pair[1]);

            if single_batch_already_sorted {
                let batch = &group_batches[0];
                merged_subjects.extend_from_slice(&batch.subjects);
                let subject_count = merged_subjects.len();
                for &(mut proof) in &batch.proofs {
                    if proof.subject_index != UNASSIGNED_CARRIER_ID
                        && (proof.subject_index as usize) >= subject_count
                    {
                        proof.subject_index = UNASSIGNED_CARRIER_ID - 1;
                    }
                    merged_proofs.push(proof);
                }
            } else {
                for batch in group_batches {
                    merged_subjects.extend_from_slice(&batch.subjects);
                }
                if merged_subjects.len() > 1
                    && !merged_subjects.windows(2).all(|pair| pair[0] < pair[1])
                {
                    merged_subjects.sort_unstable();
                    merged_subjects.dedup();
                }
                let _ = u32::try_from(merged_subjects.len())
                    .expect("carrier subject count exceeds u32 capacity");

                for batch in group_batches {
                    subject_index_remap.clear();
                    subject_index_remap.reserve(batch.subjects.len());
                    for subject in &batch.subjects {
                        let sorted_index = merged_subjects
                            .binary_search(subject)
                            .expect("merged subjects must contain every batch subject");
                        subject_index_remap.push(sorted_index as u32);
                    }
                    for &(mut proof) in &batch.proofs {
                        if proof.subject_index != UNASSIGNED_CARRIER_ID {
                            proof.subject_index = subject_index_remap
                                .get(proof.subject_index as usize)
                                .copied()
                                .unwrap_or(UNASSIGNED_CARRIER_ID - 1);
                        }
                        merged_proofs.push(proof);
                    }
                }
            }

            if merged_proofs.len() > 1
                && !merged_proofs
                    .windows(2)
                    .all(|pair| pair[0].sort_key() < pair[1].sort_key())
            {
                merged_proofs.sort_unstable_by_key(RetainedProofIdentity::sort_key);
                merged_proofs.dedup();
            }

            let subject_offset = u32::try_from(carrier_subjects.len())
                .expect("carrier subject arena exceeds u32 capacity");
            let subject_len = u32::try_from(merged_subjects.len())
                .expect("carrier subject slice exceeds u32 capacity");
            let proof_offset = u32::try_from(carrier_proofs.len())
                .expect("carrier proof arena exceeds u32 capacity");
            let proof_len = u32::try_from(merged_proofs.len())
                .expect("carrier proof slice exceeds u32 capacity");

            carrier_subjects.extend_from_slice(&merged_subjects);
            carrier_proofs.extend_from_slice(&merged_proofs);
            carrier_entries.push(PhysicalCarrierEntry {
                machine: group_machine,
                carrier: group_carrier,
                subject_offset,
                subject_len,
                proof_offset,
                proof_len,
            });

            batch_cursor = group_end;
        }

        Some(Arc::new(NativeFactTransportTable {
            entry_range_provenance: Arc::from(self.entry_range_provenance),
            entry_order_provenance: Arc::from(self.entry_order_provenance),
            sealed_site_facts: Arc::from(self.sealed_site_facts),
            obligation_origins: Arc::default(),
            carrier_entries: Arc::from(carrier_entries),
            carrier_subjects: Arc::from(carrier_subjects),
            carrier_proofs: Arc::from(carrier_proofs),
            boundary_ledgers: Arc::from(self.boundary_ledgers),
        }))
    }
}

fn parameter_range_witness_digest(
    machine: MachineId,
    value: ValueId,
    range: ValueRange,
) -> [u8; 32] {
    let mut encoder = DomainDigestEncoder::new(PROVED_PARAMETER_RANGE_WITNESS_DOMAIN);
    encoder.u64(machine.get());
    encoder.u64(value.get());
    encoder.raw(&range.min.to_le_bytes());
    encoder.raw(&range.max.to_le_bytes());
    encoder.finish()
}

fn return_range_witness_digest(machine: MachineId, range: ValueRange) -> [u8; 32] {
    let mut encoder = DomainDigestEncoder::new(PROVED_RETURN_RANGE_WITNESS_DOMAIN);
    encoder.u64(machine.get());
    encoder.raw(&range.min.to_le_bytes());
    encoder.raw(&range.max.to_le_bytes());
    encoder.finish()
}

fn parameter_order_witness_digest(
    machine: MachineId,
    left: ValueId,
    right: ValueId,
    order: ValueOrder,
) -> [u8; 32] {
    let mut encoder = DomainDigestEncoder::new(PROVED_PARAMETER_ORDER_WITNESS_DOMAIN);
    encoder.u64(machine.get());
    encoder.u64(left.get());
    encoder.u64(right.get());
    encoder.byte(order.raw_bits());
    encoder.finish()
}

fn distinct_nonzero_digest(mut digest: [u8; 32], avoid: [u8; 32]) -> [u8; 32] {
    if digest == avoid {
        digest[0] ^= 0x01;
    }
    if digest == [0u8; 32] {
        digest[0] = 0x01;
        if digest == avoid {
            digest[0] = 0x02;
        }
    }
    digest
}

fn encode_validity_scope(encoder: &mut DomainDigestEncoder, scope: FactValidityScope) {
    match scope {
        FactValidityScope::MachineEntry => encoder.byte(0),
        FactValidityScope::BlockDominated(site) => {
            encoder.byte(1);
            encoder.u64(site);
        }
        FactValidityScope::BranchEdge(site) => {
            encoder.byte(2);
            encoder.u64(site);
        }
        FactValidityScope::PostOperation(site) => {
            encoder.byte(3);
            encoder.u64(site);
        }
        FactValidityScope::LoopInvariant(site) => {
            encoder.byte(4);
            encoder.u64(site);
        }
        FactValidityScope::LoanLifetime(site) => {
            encoder.byte(5);
            encoder.u64(site);
        }
        FactValidityScope::InvariantWindow(site) => {
            encoder.byte(6);
            encoder.u64(site);
        }
    }
}

fn encode_subject_identity(encoder: &mut DomainDigestEncoder, subject: FactSubjectIdentity) {
    match subject {
        FactSubjectIdentity::SsaValue(value_id) => {
            encoder.byte(0);
            encoder.u64(value_id);
        }
        FactSubjectIdentity::ExactStorageVersion {
            storage_target_id,
            storage_version,
        } => {
            encoder.byte(1);
            encoder.u64(storage_target_id);
            encoder.u64(storage_version);
        }
        FactSubjectIdentity::OperationSite {
            block_id,
            operation_id,
        } => {
            encoder.byte(2);
            encoder.u64(block_id);
            encoder.u64(operation_id);
        }
        FactSubjectIdentity::EdgeSite(edge_id) => {
            encoder.byte(3);
            encoder.u64(edge_id);
        }
        FactSubjectIdentity::TerminatorSite(terminator_id) => {
            encoder.byte(4);
            encoder.u64(terminator_id);
        }
        FactSubjectIdentity::MultiSubject(subject_set) => {
            encoder.byte(5);
            encoder.u32(subject_set.offset);
            encoder.u32(subject_set.count);
        }
    }
}

fn encode_boundary_disposition(
    encoder: &mut DomainDigestEncoder,
    disposition: BoundaryDisposition,
) {
    match disposition {
        BoundaryDisposition::Preserved => encoder.byte(0),
        BoundaryDisposition::Translated {
            new_subject,
            proof_rule,
        } => {
            encoder.byte(1);
            encode_subject_identity(encoder, new_subject);
            encoder.byte(proof_rule as u8);
        }
        BoundaryDisposition::LegitimatelyInvalidated {
            reason,
            barrier_site,
        } => {
            encoder.byte(2);
            encoder.byte(reason as u8);
            encoder.u64(barrier_site);
        }
        BoundaryDisposition::Discharged {
            reason,
            witness_site,
        } => {
            encoder.byte(3);
            encoder.byte(reason as u8);
            encoder.u64(witness_site);
        }
        BoundaryDisposition::RetainedAsProvenance { physical_carrier } => {
            encoder.byte(4);
            encoder.u32(physical_carrier);
        }
        BoundaryDisposition::UnexplainedLoss => encoder.byte(5),
    }
}

fn mutated_sealed_site_witness_digest(candidate: &SealedSiteFact, avoid: [u8; 32]) -> [u8; 32] {
    let mut encoder = DomainDigestEncoder::new(SEALED_SITE_MUTATION_WITNESS_DOMAIN);
    encoder.u64(candidate.machine.get());
    encoder.u64(candidate.obligation.get());
    encoder.raw(&candidate.accepted_fact);
    encoder.byte(candidate.fact_family.bit_index());
    encode_subject_identity(&mut encoder, candidate.subject);
    encode_validity_scope(&mut encoder, candidate.validity_scope);
    distinct_nonzero_digest(encoder.finish(), avoid)
}

fn mutated_carrier_proof_disposition_digest(
    candidate: &RetainedProofIdentity,
    avoid: [u8; 32],
) -> [u8; 32] {
    let mut encoder = DomainDigestEncoder::new(CARRIER_PROOF_DISPOSITION_WITNESS_DOMAIN);
    encoder.u64(candidate.obligation.get());
    encoder.raw(&candidate.accepted_fact);
    encoder.u32(candidate.subject_index);
    encode_boundary_disposition(&mut encoder, candidate.disposition);
    distinct_nonzero_digest(encoder.finish(), avoid)
}

fn carrier_subject_witness_digest(
    machine: MachineId,
    carrier: PhysicalCarrier,
    subject: FactSubjectIdentity,
) -> [u8; 32] {
    let mut encoder = DomainDigestEncoder::new(CARRIER_SUBJECT_WITNESS_DOMAIN);
    encoder.u64(machine.get());
    encoder.u32(carrier.encoded_carrier_id());
    encode_subject_identity(&mut encoder, subject);
    distinct_nonzero_digest(encoder.finish(), [0u8; 32])
}

fn boundary_ledger_witness_digest(ledger: &FactBoundaryLedger) -> [u8; 32] {
    let mut encoder = DomainDigestEncoder::new(BOUNDARY_LEDGER_WITNESS_DOMAIN);
    encoder.byte(match ledger.compiler_implementation {
        CompilerImplementation::Rust => 0,
        CompilerImplementation::Omega => 1,
    });
    encoder.byte(ledger.boundary.from_stage.canonical_tag());
    encoder.byte(ledger.boundary.to_stage.canonical_tag());
    encoder.u64(ledger.machine_id);
    encoder.u16(ledger.inventoried_families_mask);
    encoder.u64(ledger.facts.len() as u64);
    encoder.u64(ledger.consumer_uses.len() as u64);
    encoder.u64(ledger.avoidable_rediscovery_count);
    encoder.u64(ledger.denominators.supported_cases);
    encoder.u64(ledger.denominators.unsupported_cases);
    encoder.u64(ledger.denominators.unresolved_cases);
    encoder.u64(ledger.denominators.inapplicable_cases);
    distinct_nonzero_digest(encoder.finish(), [0u8; 32])
}

fn non_matching_leaf_subject(avoid: FactSubjectIdentity) -> FactSubjectIdentity {
    let fallback = FactSubjectIdentity::TerminatorSite(0);
    if avoid != fallback {
        fallback
    } else {
        FactSubjectIdentity::TerminatorSite(1)
    }
}

fn sorted_subjects_is_subset(
    required: &[FactSubjectIdentity],
    available: &[FactSubjectIdentity],
) -> bool {
    if required.len() > available.len() {
        return false;
    }
    let mut available_index = 0usize;
    for required_subject in required {
        while available_index < available.len() && &available[available_index] < required_subject {
            available_index += 1;
        }
        if available_index == available.len() || &available[available_index] != required_subject {
            return false;
        }
        available_index += 1;
    }
    true
}

fn find_downstream_carrier_proof(
    upstream_origins: PhysicalCarrierOrigins<'_>,
    upstream_proof: &RetainedProofIdentity,
    downstream_origins: PhysicalCarrierOrigins<'_>,
) -> Option<RetainedProofIdentity> {
    let proofs = downstream_origins.proofs;
    let exact_start = proofs.partition_point(|candidate| {
        (
            candidate.obligation,
            candidate.accepted_fact,
            candidate.operation,
        ) < (
            upstream_proof.obligation,
            upstream_proof.accepted_fact,
            upstream_proof.operation,
        )
    });
    for candidate in &proofs[exact_start..] {
        if candidate.obligation != upstream_proof.obligation
            || candidate.accepted_fact != upstream_proof.accepted_fact
            || candidate.operation != upstream_proof.operation
        {
            break;
        }
        if carrier_proof_matches_exact(
            upstream_origins,
            upstream_proof,
            downstream_origins,
            candidate,
        ) {
            return Some(*candidate);
        }
    }

    let obligation_start =
        proofs.partition_point(|candidate| candidate.obligation < upstream_proof.obligation);
    for candidate in &proofs[obligation_start..] {
        if candidate.obligation != upstream_proof.obligation {
            break;
        }
        if candidate.operation == upstream_proof.operation {
            return Some(*candidate);
        }
    }
    None
}

fn carrier_proof_matches_exact(
    upstream_origins: PhysicalCarrierOrigins<'_>,
    upstream_proof: &RetainedProofIdentity,
    downstream_origins: PhysicalCarrierOrigins<'_>,
    downstream_proof: &RetainedProofIdentity,
) -> bool {
    if downstream_proof.obligation != upstream_proof.obligation
        || downstream_proof.accepted_fact != upstream_proof.accepted_fact
        || downstream_proof.operation != upstream_proof.operation
        || downstream_proof.disposition != upstream_proof.disposition
    {
        return false;
    }
    match (
        upstream_proof.subject_index == UNASSIGNED_CARRIER_ID,
        downstream_proof.subject_index == UNASSIGNED_CARRIER_ID,
    ) {
        (true, true) => true,
        (false, false) => {
            let upstream_bound = upstream_origins
                .subjects
                .get(upstream_proof.subject_index as usize);
            let downstream_bound = downstream_origins
                .subjects
                .get(downstream_proof.subject_index as usize);
            upstream_bound.is_some() && upstream_bound == downstream_bound
        }
        _ => false,
    }
}

fn first_accounted_machine_id(upstream: &ProvedValueRanges) -> u64 {
    if let Some((machine, _, _)) = upstream.machine_facts_iter().next() {
        return machine.get();
    }
    if let Some(order) = upstream.all_sealed_index_orders().first() {
        return order.machine.get();
    }
    if let Some(table) = upstream.fact_transport() {
        if let Some(row) = table.all_entry_range_provenance().first() {
            return row.machine.get();
        }
        if let Some(row) = table.all_entry_order_provenance().first() {
            return row.machine.get();
        }
        if let Some(fact) = table.all_sealed_site_facts().first() {
            return fact.machine.get();
        }
        if let Some(entry) = table.all_carrier_entries().first() {
            return entry.machine.get();
        }
        if let Some(ledger) = table.boundary_ledgers().first() {
            return ledger.machine_id;
        }
    }
    0
}

/// Accounts every established semantic fact in `upstream` against `downstream`
/// across `boundary`, recording `Preserved`, `RetainedAsProvenance`,
/// `UnexplainedLoss`, and downstream `FactConsumerUse` receipts for independent
/// anti-escape-hatch verification.
pub(crate) fn account_proved_value_ranges_boundary(
    upstream: &ProvedValueRanges,
    downstream: &ProvedValueRanges,
    boundary: StageBoundary,
) -> FactBoundaryLedger {
    let primary_machine = first_accounted_machine_id(upstream);
    let mut ledger =
        FactBoundaryLedger::new(CompilerImplementation::Rust, boundary, primary_machine, 0);
    let mut observed_family_mask: u16 = 0;

    // 1. Machine parameter ranges, return ranges, and parameter order relations.
    for (machine_id, ranges, orders) in upstream.machine_facts_iter() {
        for &(value_id, upstream_range) in &ranges.parameters {
            observed_family_mask |= FactFamily::ArithmeticRange.bit_mask();
            let subject = FactSubjectIdentity::SsaValue(value_id.get());
            let upstream_evidence = SupportingEvidenceKind::SealedObligation(
                parameter_range_witness_digest(machine_id, value_id, upstream_range),
            );
            let downstream_range = downstream
                .machine(machine_id)
                .and_then(|downstream_ranges| downstream_ranges.parameter(value_id));
            match downstream_range {
                Some(observed_range) => {
                    let fact_id = ledger.push_fact(
                        boundary.from_stage,
                        FactFamily::ArithmeticRange,
                        subject,
                        FactValidityScope::MachineEntry,
                        upstream_evidence,
                        SliceSpan::EMPTY,
                        BoundaryDisposition::Preserved,
                    );
                    let observed_evidence = SupportingEvidenceKind::SealedObligation(
                        parameter_range_witness_digest(machine_id, value_id, observed_range),
                    );
                    ledger.push_consumer_use(FactConsumerUse {
                        fact_id,
                        use_site: value_id.get(),
                        use_scope: FactValidityScope::MachineEntry,
                        crossed_barrier_site: UNASSIGNED_SITE_ID,
                        observed_subject: subject,
                        observed_evidence,
                    });
                }
                None => {
                    ledger.push_fact(
                        boundary.from_stage,
                        FactFamily::ArithmeticRange,
                        subject,
                        FactValidityScope::MachineEntry,
                        upstream_evidence,
                        SliceSpan::EMPTY,
                        BoundaryDisposition::UnexplainedLoss,
                    );
                }
            }
        }

        if let Some(upstream_return) = ranges.return_range {
            observed_family_mask |= FactFamily::ArithmeticRange.bit_mask();
            let subject = FactSubjectIdentity::TerminatorSite(machine_id.get());
            let upstream_evidence = SupportingEvidenceKind::SealedObligation(
                return_range_witness_digest(machine_id, upstream_return),
            );
            let downstream_return = downstream
                .machine(machine_id)
                .and_then(|downstream_ranges| downstream_ranges.return_range);
            match downstream_return {
                Some(observed_return) => {
                    let fact_id = ledger.push_fact(
                        boundary.from_stage,
                        FactFamily::ArithmeticRange,
                        subject,
                        FactValidityScope::MachineEntry,
                        upstream_evidence,
                        SliceSpan::EMPTY,
                        BoundaryDisposition::Preserved,
                    );
                    let observed_evidence = SupportingEvidenceKind::SealedObligation(
                        return_range_witness_digest(machine_id, observed_return),
                    );
                    ledger.push_consumer_use(FactConsumerUse {
                        fact_id,
                        use_site: machine_id.get(),
                        use_scope: FactValidityScope::MachineEntry,
                        crossed_barrier_site: UNASSIGNED_SITE_ID,
                        observed_subject: subject,
                        observed_evidence,
                    });
                }
                None => {
                    ledger.push_fact(
                        boundary.from_stage,
                        FactFamily::ArithmeticRange,
                        subject,
                        FactValidityScope::MachineEntry,
                        upstream_evidence,
                        SliceSpan::EMPTY,
                        BoundaryDisposition::UnexplainedLoss,
                    );
                }
            }
        }

        for &((left, right), upstream_order) in orders {
            observed_family_mask |= FactFamily::RelationalOrderEquality.bit_mask();
            let subject = if left == right {
                FactSubjectIdentity::SsaValue(left.get())
            } else {
                let pair_set = ledger.push_multi_subject_set(&[
                    FactSubjectIdentity::SsaValue(left.get()),
                    FactSubjectIdentity::SsaValue(right.get()),
                ]);
                FactSubjectIdentity::MultiSubject(pair_set)
            };
            let upstream_evidence = SupportingEvidenceKind::SealedObligation(
                parameter_order_witness_digest(machine_id, left, right, upstream_order),
            );
            match downstream.parameter_order(machine_id, left, right) {
                Some(observed_order) => {
                    let fact_id = ledger.push_fact(
                        boundary.from_stage,
                        FactFamily::RelationalOrderEquality,
                        subject,
                        FactValidityScope::MachineEntry,
                        upstream_evidence,
                        SliceSpan::EMPTY,
                        BoundaryDisposition::Preserved,
                    );
                    let observed_evidence = SupportingEvidenceKind::SealedObligation(
                        parameter_order_witness_digest(machine_id, left, right, observed_order),
                    );
                    ledger.push_consumer_use(FactConsumerUse {
                        fact_id,
                        use_site: left.get(),
                        use_scope: FactValidityScope::MachineEntry,
                        crossed_barrier_site: UNASSIGNED_SITE_ID,
                        observed_subject: subject,
                        observed_evidence,
                    });
                }
                None => {
                    ledger.push_fact(
                        boundary.from_stage,
                        FactFamily::RelationalOrderEquality,
                        subject,
                        FactValidityScope::MachineEntry,
                        upstream_evidence,
                        SliceSpan::EMPTY,
                        BoundaryDisposition::UnexplainedLoss,
                    );
                }
            }
        }
    }

    // 2. Site-scoped SealedIndexOrder facts.
    for order in upstream.all_sealed_index_orders() {
        observed_family_mask |= FactFamily::RelationalOrderEquality.bit_mask();
        let subject = FactSubjectIdentity::OperationSite {
            block_id: order.machine.get(),
            operation_id: order.operation.get(),
        };
        let scope = FactValidityScope::PostOperation(order.operation.get());
        let upstream_evidence = SupportingEvidenceKind::SealedObligation(order.accepted_fact);
        let downstream_orders = downstream.sealed_index_orders(order.machine);
        let downstream_match = downstream_orders
            .binary_search(order)
            .ok()
            .map(|found_index| &downstream_orders[found_index])
            .or_else(|| {
                let start_index = downstream_orders.partition_point(|candidate| {
                    (candidate.operation, candidate.obligation)
                        < (order.operation, order.obligation)
                });
                downstream_orders.get(start_index).filter(|candidate| {
                    candidate.operation == order.operation
                        && candidate.obligation == order.obligation
                })
            });
        match downstream_match {
            Some(candidate) => {
                let fact_id = ledger.push_fact(
                    boundary.from_stage,
                    FactFamily::RelationalOrderEquality,
                    subject,
                    scope,
                    upstream_evidence,
                    SliceSpan::EMPTY,
                    BoundaryDisposition::Preserved,
                );
                let observed_subject =
                    if candidate.index == order.index && candidate.length == order.length {
                        subject
                    } else {
                        FactSubjectIdentity::ExactStorageVersion {
                            storage_target_id: candidate.index.get(),
                            storage_version: candidate.length.get(),
                        }
                    };
                ledger.push_consumer_use(FactConsumerUse {
                    fact_id,
                    use_site: order.operation.get(),
                    use_scope: scope,
                    crossed_barrier_site: UNASSIGNED_SITE_ID,
                    observed_subject,
                    observed_evidence: SupportingEvidenceKind::SealedObligation(
                        candidate.accepted_fact,
                    ),
                });
            }
            None => {
                ledger.push_fact(
                    boundary.from_stage,
                    FactFamily::RelationalOrderEquality,
                    subject,
                    scope,
                    upstream_evidence,
                    SliceSpan::EMPTY,
                    BoundaryDisposition::UnexplainedLoss,
                );
            }
        }
    }

    // 3. Attached NativeFactTransportTable entries (when present on upstream).
    if let Some(upstream_table) = upstream.fact_transport() {
        account_native_transport_table(
            &mut ledger,
            &mut observed_family_mask,
            upstream_table,
            downstream.fact_transport(),
            boundary,
        );
    }

    ledger.inventoried_families_mask = observed_family_mask;
    ledger.denominators.supported_cases = ledger.facts.len() as u64;
    ledger
}

fn account_native_transport_table(
    ledger: &mut FactBoundaryLedger,
    observed_family_mask: &mut u16,
    upstream_table: &NativeFactTransportTable,
    downstream_table: Option<&NativeFactTransportTable>,
    boundary: StageBoundary,
) {
    for row in upstream_table.all_entry_range_provenance() {
        *observed_family_mask |= FactFamily::ArithmeticRange.bit_mask();
        let subject = FactSubjectIdentity::SsaValue(row.value.get());
        let upstream_evidence = SupportingEvidenceKind::SealedObligation(row.provenance_identity);
        let downstream_row = downstream_table.and_then(|table| {
            let candidates = table.entry_range_provenance(row.machine, row.value);
            let row_sort_key = row.sort_key();
            candidates
                .binary_search_by_key(&row_sort_key, EntryContractRangeProvenance::sort_key)
                .ok()
                .map(|found_index| &candidates[found_index])
                .or_else(|| {
                    let digest_start = candidates.partition_point(|candidate| {
                        (
                            candidate.contract,
                            candidate.clause_origin,
                            candidate.clause_digest,
                        ) < (row.contract, row.clause_origin, row.clause_digest)
                    });
                    candidates.get(digest_start).filter(|candidate| {
                        candidate.contract == row.contract
                            && candidate.clause_origin == row.clause_origin
                            && candidate.clause_digest == row.clause_digest
                    })
                })
                .or_else(|| {
                    let origin_start = candidates.partition_point(|candidate| {
                        (candidate.contract, candidate.clause_origin)
                            < (row.contract, row.clause_origin)
                    });
                    candidates.get(origin_start).filter(|candidate| {
                        candidate.contract == row.contract
                            && candidate.clause_origin == row.clause_origin
                    })
                })
        });
        match downstream_row {
            Some(candidate) => {
                let fact_id = ledger.push_fact(
                    boundary.from_stage,
                    FactFamily::ArithmeticRange,
                    subject,
                    FactValidityScope::MachineEntry,
                    upstream_evidence,
                    SliceSpan::EMPTY,
                    BoundaryDisposition::Preserved,
                );
                let observed_evidence = if candidate == row {
                    upstream_evidence
                } else {
                    let recomputed = EntryContractRangeProvenance::compute_identity(
                        candidate.machine,
                        candidate.contract,
                        candidate.value,
                        candidate.clause_origin,
                        candidate.clause_digest,
                        candidate.proved_range,
                    );
                    let digest = if candidate.provenance_identity != row.provenance_identity {
                        candidate.provenance_identity
                    } else {
                        distinct_nonzero_digest(recomputed, row.provenance_identity)
                    };
                    SupportingEvidenceKind::SealedObligation(digest)
                };
                ledger.push_consumer_use(FactConsumerUse {
                    fact_id,
                    use_site: row.value.get(),
                    use_scope: FactValidityScope::MachineEntry,
                    crossed_barrier_site: UNASSIGNED_SITE_ID,
                    observed_subject: subject,
                    observed_evidence,
                });
            }
            None => {
                ledger.push_fact(
                    boundary.from_stage,
                    FactFamily::ArithmeticRange,
                    subject,
                    FactValidityScope::MachineEntry,
                    upstream_evidence,
                    SliceSpan::EMPTY,
                    BoundaryDisposition::UnexplainedLoss,
                );
            }
        }
    }

    for row in upstream_table.all_entry_order_provenance() {
        *observed_family_mask |= FactFamily::RelationalOrderEquality.bit_mask();
        let subject = if row.left == row.right {
            FactSubjectIdentity::SsaValue(row.left.get())
        } else {
            let pair_set = ledger.push_multi_subject_set(&[
                FactSubjectIdentity::SsaValue(row.left.get()),
                FactSubjectIdentity::SsaValue(row.right.get()),
            ]);
            FactSubjectIdentity::MultiSubject(pair_set)
        };
        let upstream_evidence = SupportingEvidenceKind::SealedObligation(row.provenance_identity);
        let downstream_row = downstream_table.and_then(|table| {
            let candidates = table.entry_order_provenance(row.machine, row.left, row.right);
            let row_sort_key = row.sort_key();
            candidates
                .binary_search_by_key(&row_sort_key, EntryContractOrderProvenance::sort_key)
                .ok()
                .map(|found_index| &candidates[found_index])
                .or_else(|| {
                    let digest_start = candidates.partition_point(|candidate| {
                        (
                            candidate.contract,
                            candidate.clause_origin,
                            candidate.clause_digest,
                        ) < (row.contract, row.clause_origin, row.clause_digest)
                    });
                    candidates.get(digest_start).filter(|candidate| {
                        candidate.contract == row.contract
                            && candidate.clause_origin == row.clause_origin
                            && candidate.clause_digest == row.clause_digest
                    })
                })
                .or_else(|| {
                    let origin_start = candidates.partition_point(|candidate| {
                        (candidate.contract, candidate.clause_origin)
                            < (row.contract, row.clause_origin)
                    });
                    candidates.get(origin_start).filter(|candidate| {
                        candidate.contract == row.contract
                            && candidate.clause_origin == row.clause_origin
                    })
                })
        });
        match downstream_row {
            Some(candidate) => {
                let fact_id = ledger.push_fact(
                    boundary.from_stage,
                    FactFamily::RelationalOrderEquality,
                    subject,
                    FactValidityScope::MachineEntry,
                    upstream_evidence,
                    SliceSpan::EMPTY,
                    BoundaryDisposition::Preserved,
                );
                let observed_evidence = if candidate == row {
                    upstream_evidence
                } else {
                    let recomputed = EntryContractOrderProvenance::compute_identity(
                        candidate.machine,
                        candidate.contract,
                        candidate.left,
                        candidate.right,
                        candidate.clause_origin,
                        candidate.clause_digest,
                        candidate.proved_order,
                    );
                    let digest = if candidate.provenance_identity != row.provenance_identity {
                        candidate.provenance_identity
                    } else {
                        distinct_nonzero_digest(recomputed, row.provenance_identity)
                    };
                    SupportingEvidenceKind::SealedObligation(digest)
                };
                ledger.push_consumer_use(FactConsumerUse {
                    fact_id,
                    use_site: row.left.get(),
                    use_scope: FactValidityScope::MachineEntry,
                    crossed_barrier_site: UNASSIGNED_SITE_ID,
                    observed_subject: subject,
                    observed_evidence,
                });
            }
            None => {
                ledger.push_fact(
                    boundary.from_stage,
                    FactFamily::RelationalOrderEquality,
                    subject,
                    FactValidityScope::MachineEntry,
                    upstream_evidence,
                    SliceSpan::EMPTY,
                    BoundaryDisposition::UnexplainedLoss,
                );
            }
        }
    }

    for site_fact in upstream_table.all_sealed_site_facts() {
        *observed_family_mask |= site_fact.fact_family.bit_mask();
        let upstream_evidence = SupportingEvidenceKind::SealedObligation(site_fact.accepted_fact);
        let downstream_fact = downstream_table.and_then(|table| {
            let candidates = table.sealed_site_facts(site_fact.machine);
            candidates
                .binary_search(site_fact)
                .ok()
                .map(|found_index| &candidates[found_index])
                .or_else(|| {
                    let start_index = candidates.partition_point(|candidate| {
                        (candidate.owner, candidate.obligation)
                            < (site_fact.owner, site_fact.obligation)
                    });
                    candidates.get(start_index).filter(|candidate| {
                        candidate.owner == site_fact.owner
                            && candidate.obligation == site_fact.obligation
                    })
                })
        });
        match downstream_fact {
            Some(candidate) => {
                let fact_id = ledger.push_fact(
                    boundary.from_stage,
                    site_fact.fact_family,
                    site_fact.subject,
                    site_fact.validity_scope,
                    upstream_evidence,
                    SliceSpan::EMPTY,
                    BoundaryDisposition::Preserved,
                );
                let observed_evidence = if candidate.accepted_fact != site_fact.accepted_fact {
                    SupportingEvidenceKind::SealedObligation(candidate.accepted_fact)
                } else if candidate.fact_family != site_fact.fact_family
                    || candidate.validity_scope != site_fact.validity_scope
                {
                    SupportingEvidenceKind::SealedObligation(mutated_sealed_site_witness_digest(
                        candidate,
                        site_fact.accepted_fact,
                    ))
                } else {
                    upstream_evidence
                };
                ledger.push_consumer_use(FactConsumerUse {
                    fact_id,
                    use_site: site_fact.owner.site_coordinate(),
                    use_scope: candidate.validity_scope,
                    crossed_barrier_site: UNASSIGNED_SITE_ID,
                    observed_subject: candidate.subject,
                    observed_evidence,
                });
            }
            None => {
                ledger.push_fact(
                    boundary.from_stage,
                    site_fact.fact_family,
                    site_fact.subject,
                    site_fact.validity_scope,
                    upstream_evidence,
                    SliceSpan::EMPTY,
                    BoundaryDisposition::UnexplainedLoss,
                );
            }
        }
    }

    for entry in upstream_table.all_carrier_entries() {
        let Some(origins) = upstream_table.carrier_origins_for_entry(entry) else {
            continue;
        };
        let carrier_id = entry.carrier.encoded_carrier_id();
        let downstream_origins =
            downstream_table.and_then(|table| table.carrier_origins(entry.machine, entry.carrier));

        if origins.proofs.is_empty() {
            for &subject in origins.subjects {
                *observed_family_mask |= FactFamily::OperationSafetyObligation.bit_mask();
                let upstream_evidence = SupportingEvidenceKind::SealedObligation(
                    carrier_subject_witness_digest(entry.machine, entry.carrier, subject),
                );
                match downstream_origins {
                    Some(candidate_origins) => {
                        let fact_id = ledger.push_fact(
                            boundary.from_stage,
                            FactFamily::OperationSafetyObligation,
                            subject,
                            FactValidityScope::MachineEntry,
                            upstream_evidence,
                            SliceSpan::EMPTY,
                            BoundaryDisposition::RetainedAsProvenance {
                                physical_carrier: carrier_id,
                            },
                        );
                        let observed_subject =
                            if candidate_origins.subjects.binary_search(&subject).is_ok() {
                                subject
                            } else {
                                candidate_origins
                                    .subjects
                                    .first()
                                    .copied()
                                    .filter(|&observed| observed != subject)
                                    .unwrap_or_else(|| non_matching_leaf_subject(subject))
                            };
                        ledger.push_consumer_use(FactConsumerUse {
                            fact_id,
                            use_site: entry.machine.get(),
                            use_scope: FactValidityScope::MachineEntry,
                            crossed_barrier_site: UNASSIGNED_SITE_ID,
                            observed_subject,
                            observed_evidence: upstream_evidence,
                        });
                    }
                    None => {
                        ledger.push_fact(
                            boundary.from_stage,
                            FactFamily::OperationSafetyObligation,
                            subject,
                            FactValidityScope::MachineEntry,
                            upstream_evidence,
                            SliceSpan::EMPTY,
                            BoundaryDisposition::UnexplainedLoss,
                        );
                    }
                }
            }
            continue;
        }

        let carrier_preserves_all_subjects = downstream_origins.is_some_and(|candidate_origins| {
            sorted_subjects_is_subset(origins.subjects, candidate_origins.subjects)
        });

        for proof in origins.proofs {
            *observed_family_mask |= FactFamily::OperationSafetyObligation.bit_mask();
            let bound_upstream_subject = if proof.subject_index != UNASSIGNED_CARRIER_ID {
                origins.subjects.get(proof.subject_index as usize).copied()
            } else {
                None
            };
            let subject = if let Some(bound_subject) = bound_upstream_subject {
                bound_subject
            } else if origins.subjects.len() == 1 {
                origins.subjects[0]
            } else if origins.subjects.len() > 1 {
                let merged_set = ledger.push_multi_subject_set(origins.subjects);
                FactSubjectIdentity::MultiSubject(merged_set)
            } else {
                FactSubjectIdentity::OperationSite {
                    block_id: entry.machine.get(),
                    operation_id: proof
                        .operation
                        .map_or(proof.obligation.get(), OperationId::get),
                }
            };
            let scope = proof
                .operation
                .map_or(FactValidityScope::MachineEntry, |site| {
                    FactValidityScope::PostOperation(site.get())
                });
            let upstream_evidence = SupportingEvidenceKind::SealedObligation(proof.accepted_fact);
            let downstream_proof = downstream_origins.and_then(|candidate_origins| {
                find_downstream_carrier_proof(origins, proof, candidate_origins)
                    .map(|candidate| (candidate_origins, candidate))
            });
            match downstream_proof {
                Some((candidate_origins, candidate)) => {
                    let fact_id = ledger.push_fact(
                        boundary.from_stage,
                        FactFamily::OperationSafetyObligation,
                        subject,
                        scope,
                        upstream_evidence,
                        SliceSpan::EMPTY,
                        BoundaryDisposition::RetainedAsProvenance {
                            physical_carrier: carrier_id,
                        },
                    );
                    let observed_subject = if let Some(bound_subject) = bound_upstream_subject {
                        let candidate_bound = if candidate.subject_index != UNASSIGNED_CARRIER_ID {
                            candidate_origins
                                .subjects
                                .get(candidate.subject_index as usize)
                                .copied()
                        } else {
                            None
                        };
                        if candidate_bound == Some(bound_subject) && carrier_preserves_all_subjects
                        {
                            bound_subject
                        } else if let Some(other_bound) =
                            candidate_bound.filter(|&observed| observed != bound_subject)
                        {
                            other_bound
                        } else {
                            non_matching_leaf_subject(bound_subject)
                        }
                    } else if origins.subjects.len() > 1 {
                        if candidate.subject_index == UNASSIGNED_CARRIER_ID
                            && carrier_preserves_all_subjects
                        {
                            subject
                        } else if !candidate_origins.subjects.is_empty() {
                            let mismatched_set =
                                ledger.push_multi_subject_set(candidate_origins.subjects);
                            FactSubjectIdentity::MultiSubject(mismatched_set)
                        } else {
                            let fallback_set = ledger.push_multi_subject_set(&[
                                FactSubjectIdentity::TerminatorSite(entry.machine.get()),
                            ]);
                            FactSubjectIdentity::MultiSubject(fallback_set)
                        }
                    } else if origins.subjects.len() == 1 {
                        let single_subject = origins.subjects[0];
                        let matches_single_subject = carrier_preserves_all_subjects
                            && (candidate.subject_index == UNASSIGNED_CARRIER_ID
                                || candidate_origins
                                    .subjects
                                    .get(candidate.subject_index as usize)
                                    == Some(&single_subject));
                        if matches_single_subject {
                            single_subject
                        } else {
                            candidate_origins
                                .subjects
                                .first()
                                .copied()
                                .filter(|&observed| observed != single_subject)
                                .unwrap_or_else(|| non_matching_leaf_subject(single_subject))
                        }
                    } else if candidate.subject_index == UNASSIGNED_CARRIER_ID
                        && candidate_origins.subjects.is_empty()
                    {
                        subject
                    } else {
                        candidate_origins
                            .subjects
                            .first()
                            .copied()
                            .filter(|&observed| observed != subject)
                            .unwrap_or_else(|| non_matching_leaf_subject(subject))
                    };
                    let observed_evidence = if candidate.accepted_fact != proof.accepted_fact {
                        SupportingEvidenceKind::SealedObligation(candidate.accepted_fact)
                    } else if candidate.disposition != proof.disposition {
                        SupportingEvidenceKind::SealedObligation(
                            mutated_carrier_proof_disposition_digest(
                                &candidate,
                                proof.accepted_fact,
                            ),
                        )
                    } else {
                        upstream_evidence
                    };
                    ledger.push_consumer_use(FactConsumerUse {
                        fact_id,
                        use_site: proof
                            .operation
                            .map_or(proof.obligation.get(), OperationId::get),
                        use_scope: scope,
                        crossed_barrier_site: UNASSIGNED_SITE_ID,
                        observed_subject,
                        observed_evidence,
                    });
                }
                None => {
                    ledger.push_fact(
                        boundary.from_stage,
                        FactFamily::OperationSafetyObligation,
                        subject,
                        scope,
                        upstream_evidence,
                        SliceSpan::EMPTY,
                        BoundaryDisposition::UnexplainedLoss,
                    );
                }
            }
        }
    }

    for (ledger_index, upstream_ledger) in upstream_table.boundary_ledgers().iter().enumerate() {
        let valid_ledger_mask = upstream_ledger.inventoried_families_mask & FactFamily::ALL_MASK;
        let covered_family_mask = if valid_ledger_mask != 0 {
            valid_ledger_mask
        } else {
            FactFamily::OperationSafetyObligation.bit_mask()
        };
        *observed_family_mask |= covered_family_mask;
        let machine_site = if upstream_ledger.machine_id == UNASSIGNED_SITE_ID {
            0
        } else {
            upstream_ledger.machine_id
        };
        let upstream_digest = boundary_ledger_witness_digest(upstream_ledger);
        let upstream_evidence = SupportingEvidenceKind::SealedObligation(upstream_digest);
        let downstream_match = downstream_table.and_then(|table| {
            let mut key_match = None;
            for candidate in table.boundary_ledgers() {
                if candidate == upstream_ledger {
                    return Some(candidate);
                }
                if key_match.is_none()
                    && candidate.compiler_implementation == upstream_ledger.compiler_implementation
                    && candidate.boundary == upstream_ledger.boundary
                    && candidate.machine_id == upstream_ledger.machine_id
                {
                    key_match = Some(candidate);
                }
            }
            key_match
        });
        let observed_evidence = downstream_match.map(|candidate| {
            if candidate == upstream_ledger {
                upstream_evidence
            } else {
                SupportingEvidenceKind::SealedObligation(distinct_nonzero_digest(
                    boundary_ledger_witness_digest(candidate),
                    upstream_digest,
                ))
            }
        });
        for family in FactFamily::ALL {
            if (covered_family_mask & family.bit_mask()) == 0 {
                continue;
            }
            let operation_coordinate = (ledger_index as u64)
                .saturating_mul(FactFamily::ALL.len() as u64)
                .saturating_add(u64::from(family.bit_index()))
                .min(UNASSIGNED_SITE_ID - 1);
            let subject = FactSubjectIdentity::OperationSite {
                block_id: machine_site,
                operation_id: operation_coordinate,
            };
            match observed_evidence {
                Some(evidence) => {
                    let fact_id = ledger.push_fact(
                        boundary.from_stage,
                        family,
                        subject,
                        FactValidityScope::MachineEntry,
                        upstream_evidence,
                        SliceSpan::EMPTY,
                        BoundaryDisposition::Preserved,
                    );
                    ledger.push_consumer_use(FactConsumerUse {
                        fact_id,
                        use_site: machine_site,
                        use_scope: FactValidityScope::MachineEntry,
                        crossed_barrier_site: UNASSIGNED_SITE_ID,
                        observed_subject: subject,
                        observed_evidence: evidence,
                    });
                }
                None => {
                    ledger.push_fact(
                        boundary.from_stage,
                        family,
                        subject,
                        FactValidityScope::MachineEntry,
                        upstream_evidence,
                        SliceSpan::EMPTY,
                        BoundaryDisposition::UnexplainedLoss,
                    );
                }
            }
        }
    }
}

fn map_integrity_error_to_validation_errors(
    error: FactTransportIntegrityError,
) -> Vec<FactTransportValidationError> {
    match error {
        FactTransportIntegrityError::DuplicateMachineFacts { machine } => {
            vec![
                FactTransportValidationError::InvalidSupportingEvidenceWitness {
                    fact_id: 0,
                    evidence_kind: SupportingEvidenceKind::CheckedStorageVersion(machine.get()),
                },
            ]
        }
        FactTransportIntegrityError::DuplicateParameterRange { value, .. }
        | FactTransportIntegrityError::InvalidParameterRange { value, .. } => {
            vec![
                FactTransportValidationError::InvalidSupportingEvidenceWitness {
                    fact_id: 0,
                    evidence_kind: SupportingEvidenceKind::CheckedStorageVersion(value.get()),
                },
            ]
        }
        FactTransportIntegrityError::InvalidReturnRange { machine, .. } => {
            vec![
                FactTransportValidationError::InvalidSupportingEvidenceWitness {
                    fact_id: 0,
                    evidence_kind: SupportingEvidenceKind::CheckedStorageVersion(machine.get()),
                },
            ]
        }
        FactTransportIntegrityError::InvalidSealedIndexOrder { .. } => {
            vec![
                FactTransportValidationError::InvalidSupportingEvidenceWitness {
                    fact_id: 0,
                    evidence_kind: SupportingEvidenceKind::SealedObligation([0u8; 32]),
                },
            ]
        }
        FactTransportIntegrityError::InvalidEntryRangeProvenance { value, .. } => {
            vec![
                FactTransportValidationError::InvalidSupportingEvidenceWitness {
                    fact_id: 0,
                    evidence_kind: SupportingEvidenceKind::CheckedStorageVersion(value.get()),
                },
            ]
        }
        FactTransportIntegrityError::InvalidEntryOrderProvenance { left, .. } => {
            vec![
                FactTransportValidationError::InvalidSupportingEvidenceWitness {
                    fact_id: 0,
                    evidence_kind: SupportingEvidenceKind::CheckedStorageVersion(left.get()),
                },
            ]
        }
        FactTransportIntegrityError::InvalidSealedSiteFact { .. } => {
            vec![
                FactTransportValidationError::InvalidSupportingEvidenceWitness {
                    fact_id: 0,
                    evidence_kind: SupportingEvidenceKind::SealedObligation([0u8; 32]),
                },
            ]
        }
        FactTransportIntegrityError::InvalidPhysicalCarrierHandle { .. }
        | FactTransportIntegrityError::InvalidCarrierSliceBounds { .. }
        | FactTransportIntegrityError::EmptyCarrierEntry { .. }
        | FactTransportIntegrityError::MissingMultiOriginProofIdentity { .. } => {
            vec![FactTransportValidationError::MissingPhysicalCarrier { fact_id: 0 }]
        }
        FactTransportIntegrityError::InvalidCarrierSubject { subject, .. } => {
            vec![FactTransportValidationError::InvalidSubjectCoordinate {
                fact_id: 0,
                subject,
            }]
        }
        FactTransportIntegrityError::InvalidCarrierProof { .. } => {
            vec![
                FactTransportValidationError::InvalidSupportingEvidenceWitness {
                    fact_id: 0,
                    evidence_kind: SupportingEvidenceKind::SealedObligation([0u8; 32]),
                },
            ]
        }
        FactTransportIntegrityError::InvalidBoundaryLedger { errors, .. } => errors,
    }
}

/// Verifies both canonical side-table integrity (upstream and downstream) and
/// stage-boundary fact accounting conservation with zero silent loss or tampering.
pub(crate) fn verify_proved_value_ranges_boundary(
    upstream: &ProvedValueRanges,
    downstream: &ProvedValueRanges,
    boundary: StageBoundary,
) -> Result<FactBoundaryAccountingReport, Vec<FactTransportValidationError>> {
    let mut errors = Vec::new();
    if let Err(integrity_error) = upstream.verify_transport_integrity() {
        errors.extend(map_integrity_error_to_validation_errors(integrity_error));
    }
    if let Err(integrity_error) = downstream.verify_transport_integrity() {
        errors.extend(map_integrity_error_to_validation_errors(integrity_error));
    }
    let ledger = account_proved_value_ranges_boundary(upstream, downstream, boundary);
    match validate_boundary_ledger(&ledger) {
        Ok(report) if errors.is_empty() => Ok(report),
        Ok(_) => Err(errors),
        Err(ledger_errors) => {
            errors.extend(ledger_errors);
            Err(errors)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value_ranges::{MachineValueRanges, SealedIndexOrder};
    use semantic_vocabulary::fact_transport::FactOriginStage;

    fn non_zero_machine(raw: u64) -> MachineId {
        MachineId::new(raw).expect("non-zero machine id")
    }

    fn non_zero_contract(raw: u64) -> ContractId {
        ContractId::new(raw).expect("non-zero contract id")
    }

    fn non_zero_value(raw: u64) -> ValueId {
        ValueId::new(raw).expect("non-zero value id")
    }

    fn non_zero_operation(raw: u64) -> OperationId {
        OperationId::new(raw).expect("non-zero operation id")
    }

    fn non_zero_obligation(raw: u64) -> ObligationId {
        ObligationId::new(raw).expect("non-zero obligation id")
    }

    fn closed_range(min: i128, max: i128) -> ValueRange {
        ValueRange::new(min, max).expect("valid closed interval")
    }

    fn sample_digest(seed: u8) -> [u8; 32] {
        let mut digest = [0u8; 32];
        for (byte_index, slot) in digest.iter_mut().enumerate() {
            *slot = seed.wrapping_add(byte_index as u8).max(1);
        }
        digest
    }

    #[test]
    fn empty_builder_allocates_nothing_and_proved_ranges_stays_none() {
        let built = NativeFactTransportBuilder::default().build();
        assert!(built.is_none());
        let empty = ProvedValueRanges::empty();
        assert!(empty.is_empty());
        assert!(empty.fact_transport().is_none());
        assert!(empty.verify_transport_integrity().is_ok());
    }

    #[test]
    fn entry_range_and_order_provenance_canonicalize_and_reject_tampering() {
        let machine = non_zero_machine(11);
        let contract = non_zero_contract(22);
        let first_value = non_zero_value(100);
        let second_value = non_zero_value(200);

        let range_row = EntryContractRangeProvenance::new(
            machine,
            contract,
            first_value,
            EntryContractClauseOrigin::Requires { clause_index: 0 },
            sample_digest(5),
            closed_range(0, 64),
        );
        assert!(range_row.has_canonical_identity());
        assert_eq!(
            range_row.supporting_evidence(),
            SupportingEvidenceKind::CheckedContractClause(0)
        );

        // Pass operands in reversed order (200, 100) with LESS; canonical form must swap and reverse.
        let order_row = EntryContractOrderProvenance::new(
            machine,
            contract,
            second_value,
            first_value,
            EntryContractClauseOrigin::SourceCheckedRequires { clause_index: 1 },
            sample_digest(9),
            ValueOrder::LESS,
        );
        assert_eq!(order_row.left, first_value);
        assert_eq!(order_row.right, second_value);
        assert_eq!(order_row.proved_order, ValueOrder::LESS.reversed());
        assert!(order_row.has_canonical_identity());

        let mut builder = NativeFactTransportBuilder::default();
        builder.push_entry_range_provenance(range_row);
        builder.push_entry_order_provenance(order_row);
        let table = builder.build().expect("non-empty builder yields table");
        assert!(table.verify_canonical_identities().is_ok());
        assert_eq!(
            table.entry_range_provenance(machine, first_value),
            &[range_row]
        );
        assert_eq!(
            table.entry_order_provenance(machine, second_value, first_value),
            &[order_row]
        );

        // Tamper proved_range without updating provenance_identity -> must fail closed.
        let mut tampered_row = range_row;
        tampered_row.proved_range = closed_range(0, 1024);
        assert!(!tampered_row.has_canonical_identity());
        let mut tampered_builder = NativeFactTransportBuilder::default();
        tampered_builder.push_entry_range_provenance(tampered_row);
        let tampered_table = tampered_builder.build().expect("table");
        assert_eq!(
            tampered_table.verify_canonical_identities(),
            Err(FactTransportIntegrityError::InvalidEntryRangeProvenance {
                machine,
                value: first_value,
            })
        );

        // Tamper proved_order without updating provenance_identity -> must fail closed.
        let mut tampered_order = order_row;
        tampered_order.proved_order = ValueOrder::EQUAL;
        assert!(!tampered_order.has_canonical_identity());
        let mut tampered_order_builder = NativeFactTransportBuilder::default();
        tampered_order_builder.push_entry_order_provenance(tampered_order);
        let tampered_order_table = tampered_order_builder.build().expect("table");
        assert_eq!(
            tampered_order_table.verify_canonical_identities(),
            Err(FactTransportIntegrityError::InvalidEntryOrderProvenance {
                machine,
                left: first_value,
                right: second_value,
            })
        );
    }

    #[test]
    fn many_to_one_carrier_origins_preserve_both_independent_proof_identities() {
        let machine = non_zero_machine(1138);
        let carrier = PhysicalCarrier::VirtualRegister(7);
        let first_subject = FactSubjectIdentity::OperationSite {
            block_id: 1,
            operation_id: 53,
        };
        let second_subject = FactSubjectIdentity::OperationSite {
            block_id: 1,
            operation_id: 110,
        };
        let first_proof = RetainedProofIdentity {
            obligation: non_zero_obligation(1),
            accepted_fact: sample_digest(53),
            operation: Some(non_zero_operation(53)),
            subject_index: 0,
            disposition: BoundaryDisposition::RetainedAsProvenance {
                physical_carrier: carrier.encoded_carrier_id(),
            },
        };
        let second_proof = RetainedProofIdentity {
            obligation: non_zero_obligation(2),
            accepted_fact: sample_digest(110),
            operation: Some(non_zero_operation(110)),
            subject_index: 0,
            disposition: BoundaryDisposition::RetainedAsProvenance {
                physical_carrier: carrier.encoded_carrier_id(),
            },
        };

        let mut builder = NativeFactTransportBuilder::default();
        builder.push_carrier_origin(machine, carrier, &[first_subject], &[first_proof]);
        builder.push_carrier_origin(machine, carrier, &[second_subject], &[second_proof]);
        let table = builder.build().expect("merged carrier table");
        assert!(table.verify_canonical_identities().is_ok());

        let origins = table
            .carrier_origins(machine, carrier)
            .expect("merged carrier origins");
        assert_eq!(origins.subjects, &[first_subject, second_subject]);
        assert_eq!(origins.proofs.len(), 2);
        assert_eq!(origins.proofs[0].obligation, non_zero_obligation(1));
        assert_eq!(origins.proofs[0].subject_index, 0);
        assert_eq!(origins.proofs[1].obligation, non_zero_obligation(2));
        assert_eq!(origins.proofs[1].subject_index, 1);

        // Dropping the second independent proof identity across a boundary must fail closed.
        let mut dropped_builder = NativeFactTransportBuilder::default();
        dropped_builder.push_carrier_origin(machine, carrier, &[first_subject], &[first_proof]);
        let upstream = ProvedValueRanges::empty().with_fact_transport(Some(table));
        let downstream = ProvedValueRanges::empty().with_fact_transport(dropped_builder.build());
        let boundary = StageBoundary::new(
            FactOriginStage::NativeSelect05,
            FactOriginStage::NativeOptimize06,
        );
        let errors = upstream
            .verify_transport_boundary(&downstream, boundary)
            .expect_err("dropping second independent proof identity on shared carrier must fail");
        assert!(errors.iter().any(|error| matches!(
            error,
            FactTransportValidationError::UnexplainedFactLoss {
                fact_family: FactFamily::OperationSafetyObligation,
                ..
            }
        )));
    }

    #[test]
    fn boundary_verification_passes_identical_ranges_and_catches_drop_and_mutation() {
        let machine = non_zero_machine(1);
        let contract = non_zero_contract(1);
        let parameter_value = non_zero_value(10);
        let index_value = non_zero_value(11);
        let length_value = non_zero_value(12);
        let operation = non_zero_operation(30);
        let obligation = non_zero_obligation(40);
        let boundary = StageBoundary::new(
            FactOriginStage::NativeAdmit00,
            FactOriginStage::NativeTargetLower04,
        );

        let mut transport_builder = NativeFactTransportBuilder::default();
        transport_builder.push_entry_range_provenance(EntryContractRangeProvenance::new(
            machine,
            contract,
            parameter_value,
            EntryContractClauseOrigin::Requires { clause_index: 0 },
            sample_digest(13),
            closed_range(0, 100),
        ));
        transport_builder.push_sealed_site_fact(SealedSiteFact {
            machine,
            owner: SealedSiteOwner::Operation(operation),
            obligation,
            accepted_fact: sample_digest(41),
            fact_family: FactFamily::OperationSafetyObligation,
            subject: FactSubjectIdentity::OperationSite {
                block_id: 1,
                operation_id: 30,
            },
            validity_scope: FactValidityScope::PostOperation(30),
        });
        let transport_table = transport_builder.build();

        let mut upstream = ProvedValueRanges::from_entries(vec![(
            machine,
            MachineValueRanges {
                parameters: vec![(parameter_value, closed_range(0, 100))],
                return_range: Some(closed_range(1, 10)),
            },
        )])
        .with_fact_transport(transport_table);
        upstream.set_sealed_index_orders(vec![SealedIndexOrder {
            machine,
            operation,
            obligation,
            accepted_fact: sample_digest(77),
            index: index_value,
            length: length_value,
        }]);

        // Identical downstream passes cleanly.
        let downstream_clean = upstream.clone();
        let report = upstream
            .verify_transport_boundary(&downstream_clean, boundary)
            .expect("identical transport should pass");
        assert!(report.is_accounting_clean());
        assert_eq!(report.facts_in, 5);
        assert_eq!(report.preserved, 5);

        // Dropping SealedIndexOrder fails closed with UnexplainedFactLoss.
        let mut downstream_dropped_seal = upstream.clone();
        downstream_dropped_seal.set_sealed_index_orders(Vec::new());
        let dropped_errors = upstream
            .verify_transport_boundary(&downstream_dropped_seal, boundary)
            .expect_err("dropped SealedIndexOrder must fail");
        assert!(dropped_errors.iter().any(|error| matches!(
            error,
            FactTransportValidationError::UnexplainedFactLoss {
                fact_family: FactFamily::RelationalOrderEquality,
                ..
            }
        )));

        // Widening a parameter ValueRange fails closed with SilentEvidenceSubstitution.
        let mut downstream_widened = ProvedValueRanges::from_entries(vec![(
            machine,
            MachineValueRanges {
                parameters: vec![(parameter_value, closed_range(0, 999))],
                return_range: Some(closed_range(1, 10)),
            },
        )])
        .with_fact_transport(upstream.fact_transport().cloned().map(Arc::new));
        downstream_widened.set_sealed_index_orders(vec![SealedIndexOrder {
            machine,
            operation,
            obligation,
            accepted_fact: sample_digest(77),
            index: index_value,
            length: length_value,
        }]);
        let widened_errors = upstream
            .verify_transport_boundary(&downstream_widened, boundary)
            .expect_err("mutated ValueRange must fail");
        assert!(widened_errors.iter().any(|error| matches!(
            error,
            FactTransportValidationError::SilentEvidenceSubstitution { .. }
        )));
    }

    #[test]
    fn merged_carrier_preserves_out_of_bounds_subject_index_and_rejects_invalid_translated_proof() {
        let machine = non_zero_machine(404);
        let carrier = PhysicalCarrier::EClass(9);
        let first_subject = FactSubjectIdentity::SsaValue(1);
        let second_subject = FactSubjectIdentity::SsaValue(2);

        // Batch 1 has 1 subject (index 0) but proof references OOB index 1.
        // Merging batch 2 (adding a second subject) must NOT turn index 1 valid.
        let bad_index_proof = RetainedProofIdentity {
            obligation: non_zero_obligation(10),
            accepted_fact: sample_digest(10),
            operation: Some(non_zero_operation(10)),
            subject_index: 1,
            disposition: BoundaryDisposition::RetainedAsProvenance {
                physical_carrier: carrier.encoded_carrier_id(),
            },
        };
        let valid_second_proof = RetainedProofIdentity {
            obligation: non_zero_obligation(11),
            accepted_fact: sample_digest(11),
            operation: Some(non_zero_operation(11)),
            subject_index: 0,
            disposition: BoundaryDisposition::RetainedAsProvenance {
                physical_carrier: carrier.encoded_carrier_id(),
            },
        };
        let mut oob_builder = NativeFactTransportBuilder::default();
        oob_builder.push_carrier_origin(machine, carrier, &[first_subject], &[bad_index_proof]);
        oob_builder.push_carrier_origin(machine, carrier, &[second_subject], &[valid_second_proof]);
        let oob_table = oob_builder.build().expect("non-empty builder yields table");
        assert_eq!(
            oob_table.verify_canonical_identities(),
            Err(FactTransportIntegrityError::InvalidCarrierProof {
                machine,
                carrier,
                obligation: non_zero_obligation(10),
            })
        );

        // A Translated disposition with UNASSIGNED_SITE_ID coordinate must also fail closed.
        let invalid_translated_proof = RetainedProofIdentity {
            obligation: non_zero_obligation(12),
            accepted_fact: sample_digest(12),
            operation: Some(non_zero_operation(12)),
            subject_index: 0,
            disposition: BoundaryDisposition::Translated {
                new_subject: FactSubjectIdentity::SsaValue(UNASSIGNED_SITE_ID),
                proof_rule: semantic_vocabulary::fact_transport::TranslationBasis::IdentityRemap,
            },
        };
        let mut invalid_translated_builder = NativeFactTransportBuilder::default();
        invalid_translated_builder.push_carrier_origin(
            machine,
            carrier,
            &[first_subject],
            &[invalid_translated_proof],
        );
        let invalid_translated_table = invalid_translated_builder
            .build()
            .expect("non-empty builder yields table");
        assert_eq!(
            invalid_translated_table.verify_canonical_identities(),
            Err(FactTransportIntegrityError::InvalidCarrierProof {
                machine,
                carrier,
                obligation: non_zero_obligation(12),
            })
        );
    }

    #[test]
    fn shared_carrier_canonical_sort_and_unbound_subject_drop_and_substitution_fail() {
        let machine = non_zero_machine(500);
        let carrier = PhysicalCarrier::EClass(3);
        let subject_one = FactSubjectIdentity::SsaValue(1);
        let subject_two = FactSubjectIdentity::SsaValue(2);
        let subject_other = FactSubjectIdentity::SsaValue(999);
        let unbound_proof = RetainedProofIdentity {
            obligation: non_zero_obligation(7),
            accepted_fact: sample_digest(7),
            operation: Some(non_zero_operation(7)),
            subject_index: UNASSIGNED_CARRIER_ID,
            disposition: BoundaryDisposition::RetainedAsProvenance {
                physical_carrier: carrier.encoded_carrier_id(),
            },
        };
        let boundary = StageBoundary::new(
            FactOriginStage::NativeSelect05,
            FactOriginStage::NativeOptimize06,
        );

        let mut upstream_builder = NativeFactTransportBuilder::default();
        upstream_builder.push_carrier_origin(
            machine,
            carrier,
            &[subject_one, subject_two],
            &[unbound_proof],
        );
        let upstream = ProvedValueRanges::empty().with_fact_transport(upstream_builder.build());

        // Probe 07C: Reordering the exact same subject set must canonicalize and pass.
        let mut reordered_builder = NativeFactTransportBuilder::default();
        reordered_builder.push_carrier_origin(
            machine,
            carrier,
            &[subject_two, subject_one],
            &[unbound_proof],
        );
        let reordered = ProvedValueRanges::empty().with_fact_transport(reordered_builder.build());
        assert!(
            upstream
                .verify_transport_boundary(&reordered, boundary)
                .is_ok()
        );

        // Probe 07A: Shrinking [S1, S2] -> [S1] with unbound proof must fail closed.
        let mut dropped_builder = NativeFactTransportBuilder::default();
        dropped_builder.push_carrier_origin(machine, carrier, &[subject_one], &[unbound_proof]);
        let dropped = ProvedValueRanges::empty().with_fact_transport(dropped_builder.build());
        let drop_errors = upstream
            .verify_transport_boundary(&dropped, boundary)
            .expect_err("dropping second subject from shared carrier must fail");
        assert!(drop_errors.iter().any(|error| matches!(
            error,
            FactTransportValidationError::SilentSubjectSubstitution { .. }
        )));

        // Probe 07B: Substituting [S1, S2] -> [S1, S999] with bound subject_index=0 must fail.
        let mut bound_proof = unbound_proof;
        bound_proof.subject_index = 0;
        let mut substituted_builder = NativeFactTransportBuilder::default();
        substituted_builder.push_carrier_origin(
            machine,
            carrier,
            &[subject_one, subject_other],
            &[bound_proof],
        );
        let substituted =
            ProvedValueRanges::empty().with_fact_transport(substituted_builder.build());
        let substitute_errors = upstream
            .verify_transport_boundary(&substituted, boundary)
            .expect_err("substituting second subject on shared carrier must fail");
        assert!(substitute_errors.iter().any(|error| matches!(
            error,
            FactTransportValidationError::SilentSubjectSubstitution { .. }
        )));
    }

    #[test]
    fn sealed_site_family_scope_and_carrier_proof_disposition_tampering_fail() {
        let machine = non_zero_machine(600);
        let operation = non_zero_operation(60);
        let obligation = non_zero_obligation(61);
        let boundary = StageBoundary::new(
            FactOriginStage::NativeTargetLower04,
            FactOriginStage::NativeSelect05,
        );

        let base_site_fact = SealedSiteFact {
            machine,
            owner: SealedSiteOwner::Operation(operation),
            obligation,
            accepted_fact: sample_digest(61),
            fact_family: FactFamily::OwnershipCleanup,
            subject: FactSubjectIdentity::OperationSite {
                block_id: 1,
                operation_id: 60,
            },
            validity_scope: FactValidityScope::MachineEntry,
        };
        let mut upstream_site_builder = NativeFactTransportBuilder::default();
        upstream_site_builder.push_sealed_site_fact(base_site_fact);
        let upstream_site =
            ProvedValueRanges::empty().with_fact_transport(upstream_site_builder.build());

        // Probe 09: Mutating fact_family on SealedSiteFact must fail closed.
        let mut mutated_family = base_site_fact;
        mutated_family.fact_family = FactFamily::SynchronizationEffect;
        let mut family_builder = NativeFactTransportBuilder::default();
        family_builder.push_sealed_site_fact(mutated_family);
        let downstream_family =
            ProvedValueRanges::empty().with_fact_transport(family_builder.build());
        let family_errors = upstream_site
            .verify_transport_boundary(&downstream_family, boundary)
            .expect_err("SealedSiteFact fact_family mutation must fail");
        assert!(family_errors.iter().any(|error| matches!(
            error,
            FactTransportValidationError::SilentEvidenceSubstitution { .. }
        )));

        // Probe 10: Narrowing/corrupting validity_scope under Preserved must fail closed.
        let mut mutated_scope = base_site_fact;
        mutated_scope.validity_scope = FactValidityScope::PostOperation(99_999);
        let mut scope_builder = NativeFactTransportBuilder::default();
        scope_builder.push_sealed_site_fact(mutated_scope);
        let downstream_scope =
            ProvedValueRanges::empty().with_fact_transport(scope_builder.build());
        let scope_errors = upstream_site
            .verify_transport_boundary(&downstream_scope, boundary)
            .expect_err("SealedSiteFact validity_scope mutation must fail");
        assert!(scope_errors.iter().any(|error| matches!(
            error,
            FactTransportValidationError::SilentEvidenceSubstitution { .. }
        )));

        // Probe 08: Mutating RetainedProofIdentity.disposition must fail closed.
        let carrier = PhysicalCarrier::VirtualRegister(12);
        let subject = FactSubjectIdentity::SsaValue(12);
        let upstream_proof = RetainedProofIdentity {
            obligation,
            accepted_fact: sample_digest(62),
            operation: Some(operation),
            subject_index: 0,
            disposition: BoundaryDisposition::Preserved,
        };
        let mut upstream_carrier_builder = NativeFactTransportBuilder::default();
        upstream_carrier_builder.push_carrier_origin(
            machine,
            carrier,
            &[subject],
            &[upstream_proof],
        );
        let upstream_carrier =
            ProvedValueRanges::empty().with_fact_transport(upstream_carrier_builder.build());

        let mut tampered_proof = upstream_proof;
        tampered_proof.disposition = BoundaryDisposition::Discharged {
            reason: semantic_vocabulary::fact_transport::DischargeReason::ProvenDeadSiteEliminated,
            witness_site: 999,
        };
        let mut tampered_carrier_builder = NativeFactTransportBuilder::default();
        tampered_carrier_builder.push_carrier_origin(
            machine,
            carrier,
            &[subject],
            &[tampered_proof],
        );
        let downstream_carrier =
            ProvedValueRanges::empty().with_fact_transport(tampered_carrier_builder.build());
        let disposition_errors = upstream_carrier
            .verify_transport_boundary(&downstream_carrier, boundary)
            .expect_err("RetainedProofIdentity disposition mutation must fail");
        assert!(disposition_errors.iter().any(|error| matches!(
            error,
            FactTransportValidationError::SilentEvidenceSubstitution { .. }
        )));
    }

    #[test]
    fn empty_carrier_zero_proof_carrier_and_identity_hardening_are_enforced() {
        let machine = non_zero_machine(700);
        let contract = non_zero_contract(701);
        let first_value = non_zero_value(10);
        let carrier = PhysicalCarrier::VirtualRegister(4);
        let other_carrier = PhysicalCarrier::VirtualRegister(5);
        let boundary = StageBoundary::new(
            FactOriginStage::NativeSelect05,
            FactOriginStage::NativeOptimize06,
        );

        // Probe 06A: Empty push_carrier_origin allocates nothing; manually built empty entry fails.
        let mut empty_push_builder = NativeFactTransportBuilder::default();
        empty_push_builder.push_carrier_origin(machine, carrier, &[], &[]);
        assert!(empty_push_builder.build().is_none());

        let manual_empty_table = NativeFactTransportTable {
            carrier_entries: Arc::from([PhysicalCarrierEntry {
                machine,
                carrier,
                subject_offset: 0,
                subject_len: 0,
                proof_offset: 0,
                proof_len: 0,
            }]),
            ..NativeFactTransportTable::default()
        };
        assert_eq!(
            manual_empty_table.verify_canonical_identities(),
            Err(FactTransportIntegrityError::EmptyCarrierEntry { machine, carrier })
        );

        // Non-panicking carrier_origins_for_entry on out-of-bounds PhysicalCarrierEntry.
        let out_of_bounds_entry = PhysicalCarrierEntry {
            machine,
            carrier,
            subject_offset: 99,
            subject_len: 5,
            proof_offset: 0,
            proof_len: 0,
        };
        assert!(
            NativeFactTransportTable::default()
                .carrier_origins_for_entry(&out_of_bounds_entry)
                .is_none()
        );

        // Probe 06B: Single-subject zero-proof carrier drop and mutation must fail closed.
        let mut zero_proof_builder = NativeFactTransportBuilder::default();
        zero_proof_builder.push_carrier_origin(
            machine,
            carrier,
            &[FactSubjectIdentity::SsaValue(10)],
            &[],
        );
        let zero_proof_upstream =
            ProvedValueRanges::empty().with_fact_transport(zero_proof_builder.build());
        assert!(
            zero_proof_upstream
                .verify_transport_boundary(&zero_proof_upstream, boundary)
                .is_ok()
        );
        let drop_zero_proof_errors = zero_proof_upstream
            .verify_transport_boundary(&ProvedValueRanges::empty(), boundary)
            .expect_err("dropping single-subject zero-proof carrier must fail");
        assert!(drop_zero_proof_errors.iter().any(|error| matches!(
            error,
            FactTransportValidationError::UnexplainedFactLoss { .. }
        )));
        let mut mutated_zero_proof_builder = NativeFactTransportBuilder::default();
        mutated_zero_proof_builder.push_carrier_origin(
            machine,
            carrier,
            &[FactSubjectIdentity::SsaValue(99)],
            &[],
        );
        let mutated_zero_proof =
            ProvedValueRanges::empty().with_fact_transport(mutated_zero_proof_builder.build());
        let mutate_zero_proof_errors = zero_proof_upstream
            .verify_transport_boundary(&mutated_zero_proof, boundary)
            .expect_err("mutating single-subject zero-proof carrier must fail");
        assert!(mutate_zero_proof_errors.iter().any(|error| matches!(
            error,
            FactTransportValidationError::SilentSubjectSubstitution { .. }
        )));

        // Probe 04: Translated with MultiSubject on RetainedProofIdentity must fail.
        let mut multi_translated_builder = NativeFactTransportBuilder::default();
        multi_translated_builder.push_carrier_origin(
            machine,
            carrier,
            &[FactSubjectIdentity::SsaValue(1)],
            &[RetainedProofIdentity {
                obligation: non_zero_obligation(1),
                accepted_fact: sample_digest(1),
                operation: None,
                subject_index: 0,
                disposition: BoundaryDisposition::Translated {
                    new_subject: FactSubjectIdentity::MultiSubject(
                        semantic_vocabulary::fact_transport::MultiSubjectSet::new(0, 1),
                    ),
                    proof_rule:
                        semantic_vocabulary::fact_transport::TranslationBasis::IdentityRemap,
                },
            }],
        );
        assert!(matches!(
            multi_translated_builder
                .build()
                .expect("table")
                .verify_canonical_identities(),
            Err(FactTransportIntegrityError::InvalidCarrierProof { .. })
        ));

        // Probe 05: Mismatched or invalid-tag physical_carrier on RetainedAsProvenance must fail.
        for bad_carrier_id in [other_carrier.encoded_carrier_id(), 0xC000_0000] {
            let mut mismatched_carrier_builder = NativeFactTransportBuilder::default();
            mismatched_carrier_builder.push_carrier_origin(
                machine,
                carrier,
                &[FactSubjectIdentity::SsaValue(1)],
                &[RetainedProofIdentity {
                    obligation: non_zero_obligation(2),
                    accepted_fact: sample_digest(2),
                    operation: None,
                    subject_index: 0,
                    disposition: BoundaryDisposition::RetainedAsProvenance {
                        physical_carrier: bad_carrier_id,
                    },
                }],
            );
            assert!(matches!(
                mismatched_carrier_builder
                    .build()
                    .expect("table")
                    .verify_canonical_identities(),
                Err(FactTransportIntegrityError::InvalidCarrierProof { .. })
            ));
        }

        // Probe 01: Forged DeclaredCarrierType clause_digest must fail has_canonical_identity().
        let forged_declared = EntryContractRangeProvenance::new(
            machine,
            contract,
            first_value,
            EntryContractClauseOrigin::DeclaredCarrierType,
            sample_digest(99),
            closed_range(0, 255),
        );
        assert!(!forged_declared.has_canonical_identity());
        let valid_declared = EntryContractRangeProvenance::for_declared_carrier(
            machine,
            contract,
            first_value,
            closed_range(0, 255),
        );
        assert!(valid_declared.has_canonical_identity());

        // Probe 02: Self-order left == right must fail has_canonical_identity().
        let self_order = EntryContractOrderProvenance::new(
            machine,
            contract,
            first_value,
            first_value,
            EntryContractClauseOrigin::Requires { clause_index: 0 },
            sample_digest(4),
            ValueOrder::LESS,
        );
        assert!(!self_order.has_canonical_identity());
    }

    #[test]
    fn multi_row_reflexivity_and_deterministic_sort_key_dedup_hold_across_all_five_tables() {
        let machine = non_zero_machine(800);
        let contract_one = non_zero_contract(1);
        let contract_two = non_zero_contract(2);
        let value_one = non_zero_value(10);
        let value_two = non_zero_value(20);
        let value_three = non_zero_value(30);
        let operation = non_zero_operation(80);
        let obligation = non_zero_obligation(81);
        let carrier = PhysicalCarrier::SelectedInstruction(8);
        let boundary = StageBoundary::new(
            FactOriginStage::NativeTargetLower04,
            FactOriginStage::NativeSelect05,
        );

        // Probe 03: Dedup with interleaved contracts (1, 2, 1) must deduplicate to 2 rows.
        let range_contract_one = EntryContractRangeProvenance::new(
            machine,
            contract_one,
            value_one,
            EntryContractClauseOrigin::Requires { clause_index: 0 },
            sample_digest(1),
            closed_range(0, 100),
        );
        let range_contract_one_second_clause = EntryContractRangeProvenance::new(
            machine,
            contract_one,
            value_one,
            EntryContractClauseOrigin::Requires { clause_index: 0 },
            sample_digest(2),
            closed_range(10, 50),
        );
        let range_contract_two = EntryContractRangeProvenance::new(
            machine,
            contract_two,
            value_one,
            EntryContractClauseOrigin::Requires { clause_index: 0 },
            sample_digest(1),
            closed_range(0, 100),
        );
        let order_contract_one = EntryContractOrderProvenance::new(
            machine,
            contract_one,
            value_one,
            value_two,
            EntryContractClauseOrigin::Requires { clause_index: 0 },
            sample_digest(3),
            ValueOrder::LESS,
        );
        let order_contract_one_second = EntryContractOrderProvenance::new(
            machine,
            contract_one,
            value_one,
            value_two,
            EntryContractClauseOrigin::Requires { clause_index: 0 },
            sample_digest(4),
            ValueOrder::LESS_OR_EQUAL,
        );
        let order_contract_two = EntryContractOrderProvenance::new(
            machine,
            contract_two,
            value_one,
            value_two,
            EntryContractClauseOrigin::Requires { clause_index: 0 },
            sample_digest(3),
            ValueOrder::LESS,
        );

        let mut dedup_builder = NativeFactTransportBuilder::default();
        dedup_builder.push_entry_range_provenance(range_contract_one);
        dedup_builder.push_entry_range_provenance(range_contract_two);
        dedup_builder.push_entry_range_provenance(range_contract_one);
        dedup_builder.push_entry_order_provenance(order_contract_one);
        dedup_builder.push_entry_order_provenance(order_contract_two);
        dedup_builder.push_entry_order_provenance(order_contract_one);
        let dedup_table = dedup_builder.build().expect("dedup table");
        assert_eq!(dedup_table.all_entry_range_provenance().len(), 2);
        assert_eq!(dedup_table.all_entry_order_provenance().len(), 2);

        // Probes 11A-11E: Identical upstream == downstream with 2 rows sharing coarse key
        // across all 5 tables must satisfy reflexivity.
        let mut builder = NativeFactTransportBuilder::default();
        builder.push_entry_range_provenance(range_contract_one);
        builder.push_entry_range_provenance(range_contract_one_second_clause);
        builder.push_entry_order_provenance(order_contract_one);
        builder.push_entry_order_provenance(order_contract_one_second);
        builder.push_sealed_site_fact(SealedSiteFact {
            machine,
            owner: SealedSiteOwner::Operation(operation),
            obligation,
            accepted_fact: sample_digest(11),
            fact_family: FactFamily::OwnershipCleanup,
            subject: FactSubjectIdentity::OperationSite {
                block_id: 1,
                operation_id: 80,
            },
            validity_scope: FactValidityScope::PostOperation(80),
        });
        builder.push_sealed_site_fact(SealedSiteFact {
            machine,
            owner: SealedSiteOwner::Operation(operation),
            obligation,
            accepted_fact: sample_digest(12),
            fact_family: FactFamily::OperationSafetyObligation,
            subject: FactSubjectIdentity::OperationSite {
                block_id: 1,
                operation_id: 80,
            },
            validity_scope: FactValidityScope::PostOperation(80),
        });
        builder.push_carrier_origin(
            machine,
            carrier,
            &[
                FactSubjectIdentity::SsaValue(10),
                FactSubjectIdentity::SsaValue(20),
            ],
            &[
                RetainedProofIdentity {
                    obligation,
                    accepted_fact: sample_digest(21),
                    operation: Some(operation),
                    subject_index: 0,
                    disposition: BoundaryDisposition::RetainedAsProvenance {
                        physical_carrier: carrier.encoded_carrier_id(),
                    },
                },
                RetainedProofIdentity {
                    obligation,
                    accepted_fact: sample_digest(22),
                    operation: Some(operation),
                    subject_index: 1,
                    disposition: BoundaryDisposition::Preserved,
                },
            ],
        );

        let mut reflexive = ProvedValueRanges::empty().with_fact_transport(builder.build());
        reflexive.set_sealed_index_orders(vec![
            SealedIndexOrder {
                machine,
                operation,
                obligation,
                accepted_fact: sample_digest(31),
                index: value_one,
                length: value_two,
            },
            SealedIndexOrder {
                machine,
                operation,
                obligation,
                accepted_fact: sample_digest(32),
                index: value_two,
                length: value_three,
            },
        ]);
        let report = reflexive
            .verify_transport_boundary(&reflexive, boundary)
            .expect("multi-row tables must satisfy reflexivity");
        assert!(report.is_accounting_clean());
        assert_eq!(report.facts_in, 10);
    }

    #[test]
    fn core_proved_value_ranges_integrity_unsorted_params_is_empty_and_boundary_ledgers_hold() {
        let machine = non_zero_machine(900);
        let value_one = non_zero_value(1);
        let value_two = non_zero_value(2);
        let operation = non_zero_operation(90);
        let obligation = non_zero_obligation(91);
        let boundary = StageBoundary::new(
            FactOriginStage::NativeTargetLower04,
            FactOriginStage::NativeSelect05,
        );

        // is_empty() handles explicitly attached empty NativeFactTransportTable.
        let attached_empty = ProvedValueRanges::empty()
            .with_fact_transport(Some(Arc::new(NativeFactTransportTable::default())));
        assert!(attached_empty.is_empty());

        // Probe 12A: Zero accepted_fact on SealedIndexOrder must fail verify_transport_integrity.
        let mut zero_seal_downstream = ProvedValueRanges::empty();
        zero_seal_downstream.set_sealed_index_orders(vec![SealedIndexOrder {
            machine,
            operation,
            obligation,
            accepted_fact: [0u8; 32],
            index: value_one,
            length: value_two,
        }]);
        assert!(matches!(
            zero_seal_downstream.verify_transport_integrity(),
            Err(FactTransportIntegrityError::InvalidSealedIndexOrder { .. })
        ));
        assert!(
            ProvedValueRanges::empty()
                .verify_transport_boundary(&zero_seal_downstream, boundary)
                .is_err()
        );

        // Probe 12B: Inverted ValueRange { min > max } must fail verify_transport_integrity.
        let inverted_param = ProvedValueRanges::from_entries(vec![(
            machine,
            MachineValueRanges {
                parameters: vec![(value_one, ValueRange { min: 100, max: 0 })],
                return_range: None,
            },
        )]);
        assert!(matches!(
            inverted_param.verify_transport_integrity(),
            Err(FactTransportIntegrityError::InvalidParameterRange { .. })
        ));
        let inverted_return = ProvedValueRanges::from_entries(vec![(
            machine,
            MachineValueRanges {
                parameters: Vec::new(),
                return_range: Some(ValueRange { min: 50, max: 10 }),
            },
        )]);
        assert!(matches!(
            inverted_return.verify_transport_integrity(),
            Err(FactTransportIntegrityError::InvalidReturnRange { .. })
        ));

        // Probe 12C: Unsorted parameters passed to from_entries are sorted and reflexive.
        let unsorted_input = ProvedValueRanges::from_entries(vec![(
            machine,
            MachineValueRanges {
                parameters: vec![
                    (value_two, closed_range(0, 20)),
                    (value_one, closed_range(0, 10)),
                ],
                return_range: None,
            },
        )]);
        assert!(
            unsorted_input
                .verify_transport_boundary(&unsorted_input, boundary)
                .is_ok()
        );

        // Probe 12D: Dropping embedded boundary_ledgers downstream must fail closed.
        let embedded_ledger = FactBoundaryLedger::new(
            CompilerImplementation::Rust,
            boundary,
            machine.get(),
            FactFamily::ArithmeticRange.bit_mask(),
        );
        let mut ledger_builder = NativeFactTransportBuilder::default();
        ledger_builder.push_boundary_ledger(embedded_ledger);
        let upstream_with_ledger =
            ProvedValueRanges::empty().with_fact_transport(ledger_builder.build());
        assert!(
            upstream_with_ledger
                .verify_transport_boundary(&upstream_with_ledger, boundary)
                .is_ok()
        );
        let dropped_ledger_errors = upstream_with_ledger
            .verify_transport_boundary(&ProvedValueRanges::empty(), boundary)
            .expect_err("dropping embedded boundary_ledgers downstream must fail");
        assert!(dropped_ledger_errors.iter().any(|error| matches!(
            error,
            FactTransportValidationError::UnexplainedFactLoss { .. }
        )));
    }

    #[test]
    fn multi_family_embedded_boundary_ledger_accounts_all_families_on_preserve_merge_and_drop() {
        let machine = non_zero_machine(950);
        let boundary = StageBoundary::new(
            FactOriginStage::NativeTargetLower04,
            FactOriginStage::NativeSelect05,
        );

        let all_family_ledger = FactBoundaryLedger::new(
            CompilerImplementation::Rust,
            boundary,
            machine.get(),
            FactFamily::ALL_MASK,
        );
        let mut builder = NativeFactTransportBuilder::default();
        builder.push_boundary_ledger(all_family_ledger);
        let ranges = ProvedValueRanges::empty().with_fact_transport(builder.build());

        let single_report = ranges
            .verify_transport_boundary(&ranges, boundary)
            .expect("clean 9-family embedded ledger must pass");
        assert!(single_report.is_accounting_clean());
        assert_eq!(single_report.facts_in, 9);
        assert_eq!(single_report.preserved, 9);
        assert_eq!(
            single_report.inventoried_families_mask,
            FactFamily::ALL_MASK
        );
        assert_eq!(single_report.accounted_families_mask, FactFamily::ALL_MASK);
        assert_eq!(single_report.inventoried_families_total, 9);
        assert_eq!(single_report.inventoried_families_accounted, 9);

        let mut merged_corpus_report = single_report;
        merged_corpus_report
            .merge_same_boundary(&single_report)
            .expect("merging two clean 9/9 reports must succeed");
        assert!(merged_corpus_report.is_accounting_clean());
        assert_eq!(
            merged_corpus_report.inventoried_families_mask,
            FactFamily::ALL_MASK
        );
        assert_eq!(
            merged_corpus_report.accounted_families_mask,
            FactFamily::ALL_MASK
        );
        assert_eq!(merged_corpus_report.inventoried_families_total, 9);
        assert_eq!(merged_corpus_report.inventoried_families_accounted, 9);

        // Dropping the 9-family embedded ledger must mark all 9 families unexplained.
        let dropped_ledger =
            ranges.account_transport_boundary(&ProvedValueRanges::empty(), boundary);
        let dropped_summary =
            semantic_vocabulary::fact_transport::summarize_boundary_ledger(&dropped_ledger);
        assert_eq!(dropped_summary.unexplained_loss, 9);
        assert_eq!(
            dropped_summary.inventoried_families_mask,
            FactFamily::ALL_MASK
        );
        assert_eq!(dropped_summary.accounted_families_mask, 0);
        assert_eq!(dropped_summary.inventoried_families_accounted, 0);
        let dropped_errors = ranges
            .verify_transport_boundary(&ProvedValueRanges::empty(), boundary)
            .expect_err("dropping 9-family embedded ledger must fail");
        for family in FactFamily::ALL {
            assert!(dropped_errors.iter().any(|error| matches!(
                error,
                FactTransportValidationError::UnexplainedFactLoss { fact_family, .. }
                    if *fact_family == family
            )));
        }
    }

    #[test]
    fn duplicate_machine_duplicate_parameter_declared_carrier_order_and_self_index_order_fail() {
        let machine = non_zero_machine(960);
        let contract = non_zero_contract(961);
        let first_value = non_zero_value(10);
        let second_value = non_zero_value(20);
        let operation = non_zero_operation(962);
        let obligation = non_zero_obligation(963);
        let boundary = StageBoundary::new(
            FactOriginStage::NativeTargetLower04,
            FactOriginStage::NativeSelect05,
        );

        // Minor N1: Duplicate MachineId in ProvedValueRanges::from_entries must fail integrity.
        let duplicate_machine = ProvedValueRanges::from_entries(vec![
            (
                machine,
                MachineValueRanges {
                    parameters: vec![(first_value, closed_range(0, 10))],
                    return_range: None,
                },
            ),
            (
                machine,
                MachineValueRanges {
                    parameters: vec![(first_value, closed_range(0, 20))],
                    return_range: None,
                },
            ),
        ]);
        assert_eq!(
            duplicate_machine.verify_transport_integrity(),
            Err(FactTransportIntegrityError::DuplicateMachineFacts { machine })
        );
        assert!(
            duplicate_machine
                .verify_transport_boundary(&duplicate_machine, boundary)
                .is_err()
        );

        // Minor N1: Duplicate parameter ValueId in one machine must fail integrity.
        let duplicate_parameter = ProvedValueRanges::from_entries(vec![(
            machine,
            MachineValueRanges {
                parameters: vec![
                    (first_value, closed_range(0, 10)),
                    (first_value, closed_range(0, 20)),
                ],
                return_range: None,
            },
        )]);
        assert_eq!(
            duplicate_parameter.verify_transport_integrity(),
            Err(FactTransportIntegrityError::DuplicateParameterRange {
                machine,
                value: first_value,
            })
        );
        assert!(
            duplicate_parameter
                .verify_transport_boundary(&duplicate_parameter, boundary)
                .is_err()
        );

        // Minor N2: EntryContractOrderProvenance with DeclaredCarrierType must fail.
        let declared_carrier_order = EntryContractOrderProvenance::new(
            machine,
            contract,
            first_value,
            second_value,
            EntryContractClauseOrigin::DeclaredCarrierType,
            sample_digest(44),
            ValueOrder::LESS,
        );
        assert!(!declared_carrier_order.has_canonical_identity());
        let mut order_builder = NativeFactTransportBuilder::default();
        order_builder.push_entry_order_provenance(declared_carrier_order);
        assert_eq!(
            order_builder
                .build()
                .expect("table")
                .verify_canonical_identities(),
            Err(FactTransportIntegrityError::InvalidEntryOrderProvenance {
                machine,
                left: first_value,
                right: second_value,
            })
        );

        // Minor N2: SealedIndexOrder with index == length must fail verify_transport_integrity.
        let mut self_index_order = ProvedValueRanges::empty();
        self_index_order.set_sealed_index_orders(vec![SealedIndexOrder {
            machine,
            operation,
            obligation,
            accepted_fact: sample_digest(55),
            index: first_value,
            length: first_value,
        }]);
        assert_eq!(
            self_index_order.verify_transport_integrity(),
            Err(FactTransportIntegrityError::InvalidSealedIndexOrder {
                machine,
                operation,
                obligation,
            })
        );
        assert!(
            self_index_order
                .verify_transport_boundary(&self_index_order, boundary)
                .is_err()
        );
    }

    #[test]
    fn multi_batch_carrier_merge_sorts_dedups_and_reconciles_proofs() {
        let machine = MachineId::new(17).expect("machine");
        let carrier = PhysicalCarrier::VirtualRegister(9);
        let subj_a = FactSubjectIdentity::SsaValue(1);
        let subj_b = FactSubjectIdentity::SsaValue(2);
        let subj_c = FactSubjectIdentity::SsaValue(3);
        let ob1 = ObligationId::new(11).expect("obligation");
        let ob2 = ObligationId::new(22).expect("obligation");
        let op1 = Some(OperationId::new(31).expect("operation"));
        let op2 = Some(OperationId::new(32).expect("operation"));

        let mut builder = NativeFactTransportBuilder::default();
        builder.push_carrier_origin(
            machine,
            carrier,
            &[subj_c, subj_a],
            &[
                RetainedProofIdentity {
                    obligation: ob2,
                    accepted_fact: sample_digest(2),
                    operation: op2,
                    subject_index: 0,
                    disposition: BoundaryDisposition::RetainedAsProvenance {
                        physical_carrier: carrier.encoded_carrier_id(),
                    },
                },
                RetainedProofIdentity {
                    obligation: ob1,
                    accepted_fact: sample_digest(1),
                    operation: op1,
                    subject_index: 1,
                    disposition: BoundaryDisposition::RetainedAsProvenance {
                        physical_carrier: carrier.encoded_carrier_id(),
                    },
                },
            ],
        );
        builder.push_carrier_origin(
            machine,
            carrier,
            &[subj_b, subj_a],
            &[
                RetainedProofIdentity {
                    obligation: ob1,
                    accepted_fact: sample_digest(1),
                    operation: op1,
                    subject_index: 1,
                    disposition: BoundaryDisposition::RetainedAsProvenance {
                        physical_carrier: carrier.encoded_carrier_id(),
                    },
                },
                RetainedProofIdentity {
                    obligation: ob1,
                    accepted_fact: sample_digest(3),
                    operation: op2,
                    subject_index: 0,
                    disposition: BoundaryDisposition::RetainedAsProvenance {
                        physical_carrier: carrier.encoded_carrier_id(),
                    },
                },
            ],
        );
        let table = builder.build().expect("merged carrier table");
        table
            .verify_canonical_identities()
            .expect("merged carrier table must verify canonically");
        let origins = table
            .carrier_origins(machine, carrier)
            .expect("carrier origins");
        assert_eq!(origins.subjects, &[subj_a, subj_b, subj_c]);
        assert_eq!(origins.proofs.len(), 3);
        assert_eq!(origins.proofs[0].subject_index, 0);
        assert_eq!(origins.proofs[1].subject_index, 1);
        assert_eq!(origins.proofs[2].subject_index, 2);

        assert!(sorted_subjects_is_subset(
            &[subj_a, subj_c],
            &[subj_a, subj_b, subj_c]
        ));
        assert!(!sorted_subjects_is_subset(
            &[subj_a, subj_c],
            &[subj_a, subj_b]
        ));
    }
}
