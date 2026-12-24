// Opt-in `Arc`-backed entry-contract provenance, sealed-site facts, CSR physical-carrier origin sets, and stage-boundary fact accounting over `ProvedValueRanges`.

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

// Top 2 bits of a `u32` tag the carrier kind (`00` vreg, `01` selected
// instruction, `10` e-class), leaving 30 bits for the raw handle and reserving
// `0b11...` (including `UNASSIGNED_CARRIER_ID`) as invalid/unassigned.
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
        let (tag_bits, handle) = match self {
            Self::VirtualRegister(handle) => (VIRTUAL_REGISTER_TAG_BITS, handle),
            Self::SelectedInstruction(handle) => (SELECTED_INSTRUCTION_TAG_BITS, handle),
            Self::EClass(handle) => (ECLASS_TAG_BITS, handle),
        };
        if handle <= MAX_CARRIER_HANDLE {
            tag_bits | handle
        } else {
            UNASSIGNED_CARRIER_ID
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
    entry_range_provenance: Arc<[EntryContractRangeProvenance]>, // Sorted by `EntryContractRangeProvenance::sort_key` for binary-search lookup.
    entry_order_provenance: Arc<[EntryContractOrderProvenance]>, // Sorted by `EntryContractOrderProvenance::sort_key` with `left < right`.
    sealed_site_facts: Arc<[SealedSiteFact]>, // Sorted by `Ord` so per-machine queries partition cleanly.
    obligation_origins: Arc<[RetainedObligation]>,
    carrier_entries: Arc<[PhysicalCarrierEntry]>, // Sorted by `(machine, carrier)`; CSR index into `carrier_subjects` and `carrier_proofs`.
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

    #[cfg(test)]
    pub fn push_entry_order_provenance(&mut self, row: EntryContractOrderProvenance) {
        self.entry_order_provenance.push(row);
    }

    #[cfg(test)]
    pub fn push_sealed_site_fact(&mut self, fact: SealedSiteFact) {
        self.sealed_site_facts.push(fact);
    }

    /// Appends one or more semantic subjects and independent proof identities
    /// realized by `(machine, carrier)`. Multiple pushes for the same
    /// `(machine, carrier)` are merged deterministically on `build()` without maps.
    #[cfg(test)]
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

    #[cfg(test)]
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
                    // Keep out-of-bounds indices invalid (`UNASSIGNED_CARRIER_ID - 1`)
                    // rather than letting a later merged batch accidentally make them in-bounds.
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

mod accounting;
#[cfg(test)]
mod tests;

#[cfg(test)]
pub(crate) use accounting::account_proved_value_ranges_boundary;
#[cfg(test)]
use accounting::sorted_subjects_is_subset;
pub(crate) use accounting::verify_proved_value_ranges_boundary;
