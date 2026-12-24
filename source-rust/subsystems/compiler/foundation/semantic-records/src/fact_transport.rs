// We define the opt-in stage-boundary semantic fact accounting ledger,
// anti-escape-hatch validator, and canonical `fact_accounting_v1` line codec
// shared across source checking, Psi publication, native lowering, optimization,
// and independent verification. Every table uses flat dense-ID slices and `u16`
// bitmasks with zero map/set containers and zero default-build runtime cost.
//
// `validate_boundary_ledger` checks one `FactBoundaryLedger` deterministically:
// 1. Firewall A: no boundary, fact origin, or transform step may touch
//    `FactOriginStage::PsiOptimize` (Stage 06 re-verifies optimized Psi fresh).
// 2. Firewall C: `TargetSpecificDerivation` evidence cannot appear at
//    target-independent stages or cross out of one without an explicit
//    `TargetLoweringLegalization` translation step.
// 3. No escape hatches: `UNASSIGNED_SITE_ID` / `UNASSIGNED_CARRIER_ID`
//    sentinels, all-zero proof digests, blank rule names, and `UnexplainedLoss`
//    all fail closed.
// 4. Continuity: transform steps move forward in stage order, never widen
//    `FactValidityScope`, never silently swap evidence or drop leaves from a
//    `MultiSubject` set, and consumer uses cannot cross invalidation barriers
//    or reuse dead-discharged facts.
// 5. Conservation: `facts_in` must equal the exact `u128` sum of the six
//    disposition counters, preventing `u64` wrap-around laundering.

// This module only models, validates, summarizes, merges, and serializes opt-in
// boundary ledgers. It does not run compiler passes, emit facts automatically,
// or cryptographically verify proof seals (it checks non-zero witness presence
// and lineage continuity).

use std::fmt;
use std::ops::Range;
use std::sync::Arc;

/// Explicit sentinel for an unassigned `u64` semantic or site coordinate.
/// Rejecting this sentinel on required barrier, witness, subject, or scope
/// coordinates prevents escape-hatch dispositions.
pub const UNASSIGNED_SITE_ID: u64 = u64::MAX;

/// Explicit sentinel for an unassigned `u32` carrier, clause, or derivation handle.
pub const UNASSIGNED_CARRIER_ID: u32 = u32::MAX;

/// Canonical version tag emitted on every machine-parseable accounting report line.
pub const FACT_ACCOUNTING_REPORT_VERSION: u32 = 1;

const REPORT_LINE_PREFIX: &str = "fact_accounting_v1";

/// Contiguous slice span into a flat dense arena (`offset..offset + count`).
#[derive(
    Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record,
)]
pub struct SliceSpan {
    pub offset: u32,
    pub count: u32,
}

impl SliceSpan {
    pub const EMPTY: Self = Self {
        offset: 0,
        count: 0,
    };

    pub const fn new(offset: u32, count: u32) -> Self {
        Self { offset, count }
    }

    pub const fn is_empty(self) -> bool {
        self.count == 0
    }

    pub fn range_checked(self, arena_length: usize) -> Option<Range<usize>> {
        let start = usize::try_from(self.offset).ok()?;
        let count = usize::try_from(self.count).ok()?;
        let end = start.checked_add(count)?;
        (end <= arena_length).then_some(start..end)
    }
}

/// Exact producing or consuming compiler stage for a tracked semantic fact.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum FactOriginStage {
    SourceCheck06,
    /// Explicit marker enforcing Firewall A: Stage 06 must re-verify optimized
    /// Psi from scratch and never carry verdicts into or out of Psi optimization.
    PsiOptimize,
    PsiPublish07,
    NativeAdmit00,
    NativeTargetLower04,
    NativeSelect05,
    NativeOptimize06,
    NativeAllocate07,
    NativeEmit11,
}

impl FactOriginStage {
    pub const ALL: [Self; 9] = [
        Self::SourceCheck06,
        Self::PsiOptimize,
        Self::PsiPublish07,
        Self::NativeAdmit00,
        Self::NativeTargetLower04,
        Self::NativeSelect05,
        Self::NativeOptimize06,
        Self::NativeAllocate07,
        Self::NativeEmit11,
    ];

    pub const CASE_NAMES: [&'static str; 9] = [
        "source_check_06",
        "psi_optimize",
        "psi_publish_07",
        "native_admit_00",
        "native_target_lower_04",
        "native_select_05",
        "native_optimize_06",
        "native_allocate_07",
        "native_emit_11",
    ];

    pub const fn canonical_tag(self) -> u8 {
        match self {
            Self::SourceCheck06 => 0,
            Self::PsiOptimize => 1,
            Self::PsiPublish07 => 2,
            Self::NativeAdmit00 => 3,
            Self::NativeTargetLower04 => 4,
            Self::NativeSelect05 => 5,
            Self::NativeOptimize06 => 6,
            Self::NativeAllocate07 => 7,
            Self::NativeEmit11 => 8,
        }
    }

    pub const fn stage_order(self) -> u8 {
        self.canonical_tag()
    }

    pub const fn canonical_name(self) -> &'static str {
        Self::CASE_NAMES[self.canonical_tag() as usize]
    }

    pub fn from_canonical_name(name: &str) -> Option<Self> {
        match name {
            "source_check_06" => Some(Self::SourceCheck06),
            "psi_optimize" => Some(Self::PsiOptimize),
            "psi_publish_07" => Some(Self::PsiPublish07),
            "native_admit_00" => Some(Self::NativeAdmit00),
            "native_target_lower_04" => Some(Self::NativeTargetLower04),
            "native_select_05" => Some(Self::NativeSelect05),
            "native_optimize_06" => Some(Self::NativeOptimize06),
            "native_allocate_07" => Some(Self::NativeAllocate07),
            "native_emit_11" => Some(Self::NativeEmit11),
            _ => None,
        }
    }

    /// Target-independent stages must never produce or receive target-specific
    /// derivations (Firewall C).
    pub const fn is_target_independent(self) -> bool {
        matches!(
            self,
            Self::SourceCheck06 | Self::PsiOptimize | Self::PsiPublish07 | Self::NativeAdmit00
        )
    }
}

/// Directed compiler stage boundary crossed by a ledger of semantic facts.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct StageBoundary {
    pub from_stage: FactOriginStage,
    pub to_stage: FactOriginStage,
}

impl StageBoundary {
    pub const fn new(from_stage: FactOriginStage, to_stage: FactOriginStage) -> Self {
        Self {
            from_stage,
            to_stage,
        }
    }

    /// Firewall A (`product.md#optimization-ordering`,
    /// `optimizations.md#phase-and-product-boundaries`): Stage 06 must re-verify
    /// optimized Psi from scratch; no verdict or fact carry is permitted across
    /// any boundary touching `PsiOptimize`.
    pub const fn violates_firewall_a(self) -> bool {
        matches!(self.from_stage, FactOriginStage::PsiOptimize)
            || matches!(self.to_stage, FactOriginStage::PsiOptimize)
    }

    pub const fn is_backward_transition(self) -> bool {
        self.to_stage.stage_order() < self.from_stage.stage_order()
    }
}

/// Which compiler implementation emitted the accounting record.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum CompilerImplementation {
    Rust,
    Omega,
}

impl CompilerImplementation {
    pub const fn canonical_name(self) -> &'static str {
        match self {
            Self::Rust => "rust",
            Self::Omega => "omega",
        }
    }

    pub fn from_canonical_name(name: &str) -> Option<Self> {
        match name {
            "rust" => Some(Self::Rust),
            "omega" => Some(Self::Omega),
            _ => None,
        }
    }
}

/// Exhaustive semantic fact family taxonomy shared across all compiler stages
/// and the compiler-wide inventory.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum FactFamily {
    ArithmeticRange,
    RelationalOrderEquality,
    OwnershipCleanup,
    BorrowLoanDisjointness,
    FieldPathStorageVersion,
    DataDomainInvariantWindow,
    ControlFlowReachabilityRanking,
    SynchronizationEffect,
    OperationSafetyObligation,
}

impl FactFamily {
    pub const ALL: [Self; 9] = [
        Self::ArithmeticRange,
        Self::RelationalOrderEquality,
        Self::OwnershipCleanup,
        Self::BorrowLoanDisjointness,
        Self::FieldPathStorageVersion,
        Self::DataDomainInvariantWindow,
        Self::ControlFlowReachabilityRanking,
        Self::SynchronizationEffect,
        Self::OperationSafetyObligation,
    ];

    pub const CASE_NAMES: [&'static str; 9] = [
        "arithmetic_range",
        "relational_order_equality",
        "ownership_cleanup",
        "borrow_loan_disjointness",
        "field_path_storage_version",
        "data_domain_invariant_window",
        "control_flow_reachability_ranking",
        "synchronization_effect",
        "operation_safety_obligation",
    ];

    /// Bitmask covering all 9 exhaustive fact families (`0x01FF`).
    pub const ALL_MASK: u16 = (1u16 << 9) - 1;

    pub const fn bit_index(self) -> u8 {
        match self {
            Self::ArithmeticRange => 0,
            Self::RelationalOrderEquality => 1,
            Self::OwnershipCleanup => 2,
            Self::BorrowLoanDisjointness => 3,
            Self::FieldPathStorageVersion => 4,
            Self::DataDomainInvariantWindow => 5,
            Self::ControlFlowReachabilityRanking => 6,
            Self::SynchronizationEffect => 7,
            Self::OperationSafetyObligation => 8,
        }
    }

    pub const fn bit_mask(self) -> u16 {
        1u16 << self.bit_index()
    }

    pub const fn canonical_name(self) -> &'static str {
        Self::CASE_NAMES[self.bit_index() as usize]
    }

    pub fn from_canonical_name(name: &str) -> Option<Self> {
        match name {
            "arithmetic_range" => Some(Self::ArithmeticRange),
            "relational_order_equality" => Some(Self::RelationalOrderEquality),
            "ownership_cleanup" => Some(Self::OwnershipCleanup),
            "borrow_loan_disjointness" => Some(Self::BorrowLoanDisjointness),
            "field_path_storage_version" => Some(Self::FieldPathStorageVersion),
            "data_domain_invariant_window" => Some(Self::DataDomainInvariantWindow),
            "control_flow_reachability_ranking" => Some(Self::ControlFlowReachabilityRanking),
            "synchronization_effect" => Some(Self::SynchronizationEffect),
            "operation_safety_obligation" => Some(Self::OperationSafetyObligation),
            _ => None,
        }
    }
}

/// Contiguous slice into `FactBoundaryLedger::subject_members` representing
/// independent leaf semantic subjects merged onto one physical carrier
/// (many-to-one realization).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct MultiSubjectSet {
    pub offset: u32,
    pub count: u32,
}

impl MultiSubjectSet {
    pub const fn new(offset: u32, count: u32) -> Self {
        Self { offset, count }
    }

    pub fn range_checked(self, arena_length: usize) -> Option<Range<usize>> {
        SliceSpan::new(self.offset, self.count).range_checked(arena_length)
    }
}

/// Exact subject of a tracked semantic fact.
///
/// Semantic and site coordinates use `u64` so `NonZeroU64`-backed semantic IDs
/// (`MachineId`, `ValueId`, `PlaceId`, `OperationId`, `EdgeId`, `BlockId`)
/// never truncate.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum FactSubjectIdentity {
    /// Immutable SSA value coordinate (`ValueId::get()`).
    SsaValue(u64),
    /// Exact storage target (root + structural field coordinate) at a concrete
    /// storage version.
    ExactStorageVersion {
        storage_target_id: u64,
        storage_version: u64,
    },
    /// Concrete operation coordinate within a basic block or machine.
    OperationSite { block_id: u64, operation_id: u64 },
    /// Control-flow edge coordinate (`EdgeId::get()`).
    EdgeSite(u64),
    /// Block terminator or machine return site coordinate.
    TerminatorSite(u64),
    /// Many-to-one set of independent leaf subjects referencing a flat arena span.
    MultiSubject(MultiSubjectSet),
}

impl FactSubjectIdentity {
    pub const fn is_valid_coordinate(self) -> bool {
        match self {
            Self::SsaValue(value_id) => value_id != UNASSIGNED_SITE_ID,
            Self::ExactStorageVersion {
                storage_target_id,
                storage_version,
            } => storage_target_id != UNASSIGNED_SITE_ID && storage_version != UNASSIGNED_SITE_ID,
            Self::OperationSite {
                block_id,
                operation_id,
            } => block_id != UNASSIGNED_SITE_ID && operation_id != UNASSIGNED_SITE_ID,
            Self::EdgeSite(edge_id) => edge_id != UNASSIGNED_SITE_ID,
            Self::TerminatorSite(terminator_id) => terminator_id != UNASSIGNED_SITE_ID,
            Self::MultiSubject(subject_set) => {
                subject_set.count > 0 && subject_set.offset.checked_add(subject_set.count).is_some()
            }
        }
    }

    pub const fn is_multi_subject(self) -> bool {
        matches!(self, Self::MultiSubject(_))
    }
}

/// Program region where a semantic fact holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum FactValidityScope {
    MachineEntry,
    BlockDominated(u64),
    BranchEdge(u64),
    PostOperation(u64),
    LoopInvariant(u64),
    LoanLifetime(u64),
    InvariantWindow(u64),
}

impl FactValidityScope {
    pub const fn is_valid_coordinate(self) -> bool {
        match self {
            Self::MachineEntry => true,
            Self::BlockDominated(site)
            | Self::BranchEdge(site)
            | Self::PostOperation(site)
            | Self::LoopInvariant(site)
            | Self::LoanLifetime(site)
            | Self::InvariantWindow(site) => site != UNASSIGNED_SITE_ID,
        }
    }

    pub const fn eq_const(self, other: Self) -> bool {
        match (self, other) {
            (Self::MachineEntry, Self::MachineEntry) => true,
            (Self::BlockDominated(left), Self::BlockDominated(right))
            | (Self::BranchEdge(left), Self::BranchEdge(right))
            | (Self::PostOperation(left), Self::PostOperation(right))
            | (Self::LoopInvariant(left), Self::LoopInvariant(right))
            | (Self::LoanLifetime(left), Self::LoanLifetime(right))
            | (Self::InvariantWindow(left), Self::InvariantWindow(right)) => left == right,
            _ => false,
        }
    }

    /// Returns `true` when transitioning from `self` to `target` widens validity
    /// to a strictly broader scope class or performs an unjustified cross-scope
    /// jump without an equivalence proof.
    pub const fn widens_to(self, target: Self) -> bool {
        if self.eq_const(target) {
            return false;
        }
        match (self, target) {
            // MachineEntry dominates the entire machine; any narrower scope is valid.
            (Self::MachineEntry, _) => false,
            // Moving from any non-entry scope up to MachineEntry strictly widens.
            (_, Self::MachineEntry) => true,
            // BlockDominated -> narrower per-block/edge/op/loan/window scope is narrowing.
            // Promoting BlockDominated -> LoopInvariant without an induction/domination proof widens.
            (
                Self::BlockDominated(_),
                Self::BranchEdge(_)
                | Self::PostOperation(_)
                | Self::LoanLifetime(_)
                | Self::InvariantWindow(_),
            ) => false,
            // Distinct BlockDominated IDs or promotion to LoopInvariant cannot silently widen.
            (Self::BlockDominated(_), Self::BlockDominated(_) | Self::LoopInvariant(_)) => true,
            // LoopInvariant -> narrower per-iteration scopes is narrowing.
            (
                Self::LoopInvariant(_),
                Self::BranchEdge(_)
                | Self::PostOperation(_)
                | Self::LoanLifetime(_)
                | Self::InvariantWindow(_),
            ) => false,
            // LoopInvariant escaping to BlockDominated or a different loop widens.
            (Self::LoopInvariant(_), Self::BlockDominated(_) | Self::LoopInvariant(_)) => true,
            // Narrow edge, post-operation, loan, and invariant-window scopes
            // cannot silently widen or hop to any other distinct scope.
            (
                Self::BranchEdge(_)
                | Self::PostOperation(_)
                | Self::LoanLifetime(_)
                | Self::InvariantWindow(_),
                _,
            ) => true,
        }
    }
}

/// Verifiable origin of truth supporting a semantic fact.
///
/// Strictly separates target-independent semantic evidence from genuinely
/// target-specific derivations (Firewall C).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum SupportingEvidenceKind {
    /// 32-byte digest of a verified obligation proof seal or canonical identity.
    SealedObligation([u8; 32]),
    /// 32-byte domain-separated digest of kernel proof evidence the checker
    /// accepted but did not seal into `PSIOEVD\0`. It names the proof the
    /// checker consumed; no downstream stage can verify it against a seal.
    KernelProofDigest([u8; 32]),
    /// Dense identity of a checker obligation whose verdict was accepted by a
    /// structural (non-kernel) judgment, such as a loan or ownership check.
    CheckedObligationVerdict(u64),
    /// Verified machine contract clause ordinal (`requires` / `ensures` / `invariant`).
    CheckedContractClause(u32),
    /// Verified branch-edge guard coordinate established by Stage 06.
    CheckedBranchGuard(u64),
    /// Verified storage-version, lineage, or loan witness coordinate.
    CheckedStorageVersion(u64),
    /// Genuinely target-specific derivation (e.g., ABI alignment, register class).
    /// Never allowed on target-independent origins or destinations.
    TargetSpecificDerivation(u32),
}

impl SupportingEvidenceKind {
    pub const fn is_target_independent(self) -> bool {
        !matches!(self, Self::TargetSpecificDerivation(_))
    }

    pub const fn is_target_specific(self) -> bool {
        matches!(self, Self::TargetSpecificDerivation(_))
    }

    /// Rejects all-zero seal digests and unassigned sentinel handles/sites.
    pub fn has_valid_witness(self) -> bool {
        match self {
            Self::SealedObligation(digest) | Self::KernelProofDigest(digest) => digest != [0u8; 32],
            Self::CheckedObligationVerdict(obligation_id) => obligation_id != UNASSIGNED_SITE_ID,
            Self::CheckedContractClause(clause_id) => clause_id != UNASSIGNED_CARRIER_ID,
            Self::CheckedBranchGuard(guard_site) => guard_site != UNASSIGNED_SITE_ID,
            Self::CheckedStorageVersion(version_site) => version_site != UNASSIGNED_SITE_ID,
            Self::TargetSpecificDerivation(derivation_id) => derivation_id != UNASSIGNED_CARRIER_ID,
        }
    }
}

/// Verifiable basis authorizing a `Translated` disposition across a boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum TranslationBasis {
    /// 1:1 dense identity remap across representations (e.g., `ValueId` -> `VirtualRegister`).
    IdentityRemap,
    /// Parameter-to-argument or block-parameter substitution along a verified edge.
    FormalToActualSubstitution,
    /// Many-to-one physical realization (CSE, copy-fold, e-class merge) preserving leaf subjects.
    ManyToOneCarrierMerge,
    /// Exact-semantics-preserving arithmetic or safety rewrite (distinct from wrapping substitution).
    ExactOperationPreservation,
    /// Projection of `MachineContract::requires` -> `ProvedValueRanges` -> native carrier.
    ContractProvenanceProjection,
    /// Translation of synchronization or effect ordering across representation boundaries.
    EffectOrderProjection,
    /// Target-specific lowering of a target-independent fact with explicit evidence link.
    TargetLoweringLegalization,
}

/// One recorded step in a fact's transformation history stored in the flat
/// `FactBoundaryLedger::transform_steps` arena.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct FactTransformStep {
    pub boundary: StageBoundary,
    pub translation_basis: TranslationBasis,
    /// Dense index into `FactBoundaryLedger::rule_names`.
    pub rule_identifier: u32,
    pub prior_subject: FactSubjectIdentity,
    pub prior_scope: FactValidityScope,
    pub prior_evidence: SupportingEvidenceKind,
}

/// Exhaustive machine-checkable invalidation barriers (no catch-all escape hatch).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum InvalidationReason {
    AliasingWrite,
    RuntimeIndexedStorePrefix,
    MutatingCallBarrier,
    LoopCutWithoutInvariant,
    LoanOrLifetimeEnd,
    InvariantWindowOpened,
    ControlFlowTopologyMutation,
}

/// Exhaustive machine-checkable discharge witnesses (no catch-all escape hatch).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum DischargeReason {
    CheckedConsumerSatisfied,
    IdentityFoldWitnessed,
    ProvenDeadSiteEliminated,
    ConstantEvaluationClosed,
}

/// Disposition of one tracked semantic fact crossing a stage boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum BoundaryDisposition {
    Preserved,
    Translated {
        new_subject: FactSubjectIdentity,
        proof_rule: TranslationBasis,
    },
    LegitimatelyInvalidated {
        reason: InvalidationReason,
        barrier_site: u64,
    },
    Discharged {
        reason: DischargeReason,
        witness_site: u64,
    },
    RetainedAsProvenance {
        physical_carrier: u32,
    },
    UnexplainedLoss,
}

/// One tracked semantic fact crossing a compiler stage boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct TrackedSemanticFact {
    pub fact_id: u32,
    pub origin_stage: FactOriginStage,
    pub fact_family: FactFamily,
    pub subject: FactSubjectIdentity,
    pub validity_scope: FactValidityScope,
    pub evidence_kind: SupportingEvidenceKind,
    pub transform_history: SliceSpan,
    pub disposition: BoundaryDisposition,
}

/// Opt-in record of a downstream consumer observing or relying on a tracked fact.
/// Enables independent mechanical detection of stale reuse across barriers,
/// silent subject or evidence substitution, and invalid scope widening.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct FactConsumerUse {
    pub fact_id: u32,
    pub use_site: u64,
    pub use_scope: FactValidityScope,
    /// `UNASSIGNED_SITE_ID` if no invalidation barrier was crossed; otherwise
    /// the crossed barrier coordinate.
    pub crossed_barrier_site: u64,
    pub observed_subject: FactSubjectIdentity,
    pub observed_evidence: SupportingEvidenceKind,
}

/// Explicit denominators — unsupported, unresolved, and inapplicable cases are
/// always preserved verbatim and never dropped.
#[derive(
    Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record,
)]
pub struct AccountingDenominators {
    pub supported_cases: u64,
    pub unsupported_cases: u64,
    pub unresolved_cases: u64,
    pub inapplicable_cases: u64,
}

impl AccountingDenominators {
    pub const fn total_cases(self) -> u64 {
        self.supported_cases
            .saturating_add(self.unsupported_cases)
            .saturating_add(self.unresolved_cases)
            .saturating_add(self.inapplicable_cases)
    }
}

/// Resource and proof-work telemetry for a stage-boundary accounting pass.
#[derive(
    Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record,
)]
pub struct AccountingTelemetry {
    pub wall_ms: u64,
    pub peak_rss_kib: u64,
    pub artifact_bytes: u64,
    pub proof_searches: u64,
    pub proof_verifications: u64,
}

/// Opt-in, flat dense-ID arena recording every semantic fact crossing one stage
/// boundary. Uses zero map/set containers.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct FactBoundaryLedger {
    pub compiler_implementation: CompilerImplementation,
    pub boundary: StageBoundary,
    pub machine_id: u64,
    /// Bitmask of `FactFamily::bit_mask()` bits inventoried as relevant at this boundary.
    pub inventoried_families_mask: u16,
    /// Dense table indexed directly by `TrackedSemanticFact::fact_id`.
    pub facts: Vec<TrackedSemanticFact>,
    /// Flat arena of leaf subjects backing `FactSubjectIdentity::MultiSubject`.
    pub subject_members: Vec<FactSubjectIdentity>,
    /// Flat arena of transformation steps backing `TrackedSemanticFact::transform_history`.
    pub transform_steps: Vec<FactTransformStep>,
    /// Interned transformation rule names indexed by `FactTransformStep::rule_identifier`.
    pub rule_names: Vec<Arc<str>>,
    /// Downstream consumer receipts verified against barriers, subjects, scopes, and evidence.
    pub consumer_uses: Vec<FactConsumerUse>,
    /// Count of avoidable semantic rediscovery sites observed at this boundary.
    pub avoidable_rediscovery_count: u64,
    pub denominators: AccountingDenominators,
    pub telemetry: AccountingTelemetry,
}

impl FactBoundaryLedger {
    pub fn new(
        compiler_implementation: CompilerImplementation,
        boundary: StageBoundary,
        machine_id: u64,
        inventoried_families_mask: u16,
    ) -> Self {
        Self {
            compiler_implementation,
            boundary,
            machine_id,
            inventoried_families_mask,
            facts: Vec::new(),
            subject_members: Vec::new(),
            transform_steps: Vec::new(),
            rule_names: Vec::new(),
            consumer_uses: Vec::new(),
            avoidable_rediscovery_count: 0,
            denominators: AccountingDenominators::default(),
            telemetry: AccountingTelemetry::default(),
        }
    }

    /// Interns a rule name into `rule_names` via linear scan (zero map allocation).
    pub fn intern_rule_name(&mut self, rule_name: &str) -> u32 {
        if let Some(existing_index) = self
            .rule_names
            .iter()
            .position(|entry| entry.as_ref() == rule_name)
        {
            return existing_index as u32;
        }
        let next_index = u32::try_from(self.rule_names.len())
            .expect("interned fact transport rule table exceeds u32 capacity");
        self.rule_names.push(Arc::from(rule_name));
        next_index
    }

    pub fn push_multi_subject_set(&mut self, members: &[FactSubjectIdentity]) -> MultiSubjectSet {
        let offset = u32::try_from(self.subject_members.len())
            .expect("multi-subject arena exceeds u32 capacity");
        let count = u32::try_from(members.len()).expect("multi-subject slice exceeds u32 capacity");
        assert!(
            offset.checked_add(count).is_some(),
            "multi-subject span exceeds u32 capacity"
        );
        self.subject_members.extend_from_slice(members);
        MultiSubjectSet::new(offset, count)
    }

    pub fn push_transform_steps(&mut self, steps: &[FactTransformStep]) -> SliceSpan {
        let offset = u32::try_from(self.transform_steps.len())
            .expect("transform step arena exceeds u32 capacity");
        let count = u32::try_from(steps.len()).expect("transform step slice exceeds u32 capacity");
        assert!(
            offset.checked_add(count).is_some(),
            "transform step span exceeds u32 capacity"
        );
        self.transform_steps.extend_from_slice(steps);
        SliceSpan::new(offset, count)
    }

    /// Appends a fact with dense `fact_id == self.facts.len() as u32` and
    /// returns the assigned `fact_id`.
    pub fn push_fact(
        &mut self,
        origin_stage: FactOriginStage,
        fact_family: FactFamily,
        subject: FactSubjectIdentity,
        validity_scope: FactValidityScope,
        evidence_kind: SupportingEvidenceKind,
        transform_history: SliceSpan,
        disposition: BoundaryDisposition,
    ) -> u32 {
        let fact_id =
            u32::try_from(self.facts.len()).expect("fact boundary ledger exceeds u32 capacity");
        self.facts.push(TrackedSemanticFact {
            fact_id,
            origin_stage,
            fact_family,
            subject,
            validity_scope,
            evidence_kind,
            transform_history,
            disposition,
        });
        fact_id
    }

    pub fn push_consumer_use(&mut self, consumer_use: FactConsumerUse) {
        self.consumer_uses.push(consumer_use);
    }

    pub fn subject_members_slice(
        &self,
        subject_set: MultiSubjectSet,
    ) -> Option<&[FactSubjectIdentity]> {
        let range = subject_set.range_checked(self.subject_members.len())?;
        Some(&self.subject_members[range])
    }
}

/// Machine-checkable violation reported by [`validate_boundary_ledger`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FactTransportValidationError {
    FirewallAViolation {
        boundary: StageBoundary,
    },
    BackwardStageBoundary {
        boundary: StageBoundary,
    },
    InvalidFamilyMask {
        mask: u16,
    },
    MisalignedFactId {
        expected_fact_id: u32,
        found_fact_id: u32,
    },
    InvalidSubjectCoordinate {
        fact_id: u32,
        subject: FactSubjectIdentity,
    },
    InvalidScopeCoordinate {
        fact_id: u32,
        scope: FactValidityScope,
    },
    InvalidSupportingEvidenceWitness {
        fact_id: u32,
        evidence_kind: SupportingEvidenceKind,
    },
    TargetSpecificEvidenceLeak {
        fact_id: u32,
        origin_stage: FactOriginStage,
        evidence_kind: SupportingEvidenceKind,
    },
    InvalidMultiSubjectSet {
        fact_id: u32,
        offset: u32,
        count: u32,
        arena_length: usize,
    },
    NestedMultiSubjectSet {
        fact_id: u32,
        member_index: u32,
    },
    DuplicateMultiSubjectMember {
        fact_id: u32,
        duplicate_subject: FactSubjectIdentity,
    },
    InvalidTransformHistorySpan {
        fact_id: u32,
        offset: u32,
        count: u32,
        arena_length: usize,
    },
    InvalidRuleIdentifier {
        fact_id: u32,
        step_index: u32,
        rule_identifier: u32,
        rule_table_length: usize,
    },
    EmptyRuleName {
        fact_id: u32,
        step_index: u32,
        rule_identifier: u32,
    },
    UnexplainedFactLoss {
        fact_id: u32,
        fact_family: FactFamily,
    },
    MissingInvalidationBarrier {
        fact_id: u32,
        reason: InvalidationReason,
    },
    MissingDischargeWitness {
        fact_id: u32,
        reason: DischargeReason,
    },
    MissingPhysicalCarrier {
        fact_id: u32,
    },
    MissingTranslationHistory {
        fact_id: u32,
        proof_rule: TranslationBasis,
    },
    TranslationHistoryMismatch {
        fact_id: u32,
        expected_basis: TranslationBasis,
        recorded_basis: TranslationBasis,
    },
    TranslationBoundaryMismatch {
        fact_id: u32,
        expected_boundary: StageBoundary,
        recorded_boundary: StageBoundary,
    },
    InvalidTargetLoweringLegalization {
        fact_id: u32,
        boundary: StageBoundary,
    },
    SilentSubjectSubstitution {
        fact_id: u32,
        expected_subject: FactSubjectIdentity,
        observed_subject: FactSubjectIdentity,
    },
    SilentEvidenceSubstitution {
        fact_id: u32,
        prior_evidence: SupportingEvidenceKind,
        current_evidence: SupportingEvidenceKind,
    },
    InvalidScopeWidening {
        fact_id: u32,
        prior_scope: FactValidityScope,
        widened_scope: FactValidityScope,
    },
    InvalidConsumerFactReference {
        use_index: u32,
        fact_id: u32,
        facts_length: usize,
    },
    InvalidConsumerUseSite {
        use_index: u32,
        fact_id: u32,
        use_site: u64,
    },
    StaleFactReusedAcrossBarrier {
        fact_id: u32,
        barrier_site: u64,
        use_site: u64,
    },
    DeadDischargedFactReused {
        fact_id: u32,
        witness_site: u64,
        use_site: u64,
    },
    DispositionCountMismatch {
        facts_in: u64,
        disposition_sum: u64,
    },
}

impl fmt::Display for FactTransportValidationError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{self:?}")
    }
}

/// Canonical, lossless stage-boundary accounting summary consumable by both
/// Rust validators and Omega-written dashboards.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct FactBoundaryAccountingReport {
    pub compiler_implementation: CompilerImplementation,
    pub boundary: StageBoundary,
    pub machine_id: u64,
    pub inventoried_families_mask: u16,
    pub accounted_families_mask: u16,
    pub inventoried_families_total: u64,
    pub inventoried_families_accounted: u64,
    pub facts_in: u64,
    pub preserved: u64,
    pub translated: u64,
    pub legitimately_invalidated: u64,
    pub discharged: u64,
    pub retained_as_provenance: u64,
    pub unexplained_loss: u64,
    pub avoidable_rediscovery_count: u64,
    pub invalidated_reused_count: u64,
    pub silent_substitution_count: u64,
    pub denominators: AccountingDenominators,
    pub telemetry: AccountingTelemetry,
}

/// Error returned when parsing or merging canonical accounting report lines.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FactReportParseError {
    InvalidPrefix {
        found: Arc<str>,
    },
    UnexpectedTokenCount {
        expected: usize,
        found: usize,
    },
    UnexpectedFieldKey {
        expected: &'static str,
        found: Arc<str>,
    },
    MalformedField {
        token: Arc<str>,
    },
    InvalidEnumValue {
        field: &'static str,
        value: Arc<str>,
    },
    InvalidIntegerValue {
        field: &'static str,
        value: Arc<str>,
    },
    InconsistentFamilyMask {
        inventoried_mask: u16,
        accounted_mask: u16,
        inventoried_total: u64,
        inventoried_accounted: u64,
    },
    BoundaryMismatch {
        expected_compiler: CompilerImplementation,
        found_compiler: CompilerImplementation,
        expected_boundary: StageBoundary,
        found_boundary: StageBoundary,
    },
    InvalidStageBoundary {
        boundary: StageBoundary,
    },
    DispositionConservationMismatch {
        facts_in: u64,
        disposition_sum: u128,
    },
    CounterOverflow {
        field: &'static str,
    },
}

impl fmt::Display for FactReportParseError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{self:?}")
    }
}

mod report_format;
#[cfg(test)]
mod tests;
mod validation;

pub use validation::{summarize_boundary_ledger, validate_boundary_ledger};
