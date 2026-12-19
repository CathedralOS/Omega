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
    pub rule_names: Vec<String>,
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
        if let Some(existing_index) = self.rule_names.iter().position(|entry| entry == rule_name) {
            return existing_index as u32;
        }
        let next_index = u32::try_from(self.rule_names.len())
            .expect("interned fact transport rule table exceeds u32 capacity");
        self.rule_names.push(rule_name.to_owned());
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
        found: String,
    },
    UnexpectedTokenCount {
        expected: usize,
        found: usize,
    },
    UnexpectedFieldKey {
        expected: &'static str,
        found: String,
    },
    MalformedField {
        token: String,
    },
    InvalidEnumValue {
        field: &'static str,
        value: String,
    },
    InvalidIntegerValue {
        field: &'static str,
        value: String,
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

impl FactBoundaryAccountingReport {
    // Sum in `u128` so overflow in `u64` cannot wrap back to `facts_in` and
    // mask a disposition conservation violation.
    const fn exact_disposition_sum(&self) -> u128 {
        (self.preserved as u128)
            + (self.translated as u128)
            + (self.legitimately_invalidated as u128)
            + (self.discharged as u128)
            + (self.retained_as_provenance as u128)
            + (self.unexplained_loss as u128)
    }

    pub const fn checked_disposition_sum(&self) -> Option<u64> {
        let exact_sum = self.exact_disposition_sum();
        if exact_sum <= u64::MAX as u128 {
            Some(exact_sum as u64)
        } else {
            None
        }
    }

    pub const fn disposition_sum(&self) -> u64 {
        match self.checked_disposition_sum() {
            Some(total) => total,
            None => u64::MAX,
        }
    }

    pub const fn is_accounting_clean(&self) -> bool {
        self.unexplained_loss == 0
            && self.invalidated_reused_count == 0
            && self.silent_substitution_count == 0
            && (self.facts_in as u128) == self.exact_disposition_sum()
    }

    /// Merges another report from the same `(compiler_implementation, boundary)`
    /// into `self`, summing counts/denominators/work and taking peak RSS max.
    pub fn merge_same_boundary(&mut self, other: &Self) -> Result<(), FactReportParseError> {
        if self.compiler_implementation != other.compiler_implementation
            || self.boundary != other.boundary
        {
            return Err(FactReportParseError::BoundaryMismatch {
                expected_compiler: self.compiler_implementation,
                found_compiler: other.compiler_implementation,
                expected_boundary: self.boundary,
                found_boundary: other.boundary,
            });
        }
        if self.boundary.violates_firewall_a() || self.boundary.is_backward_transition() {
            return Err(FactReportParseError::InvalidStageBoundary {
                boundary: self.boundary,
            });
        }
        for candidate in [&*self, other] {
            let exact_sum = candidate.exact_disposition_sum();
            if u128::from(candidate.facts_in) != exact_sum {
                return Err(FactReportParseError::DispositionConservationMismatch {
                    facts_in: candidate.facts_in,
                    disposition_sum: exact_sum,
                });
            }
            if !has_consistent_family_accounting(
                candidate.inventoried_families_mask,
                candidate.accounted_families_mask,
                candidate.inventoried_families_total,
                candidate.inventoried_families_accounted,
                candidate.facts_in,
                candidate.unexplained_loss,
            ) {
                return Err(FactReportParseError::InconsistentFamilyMask {
                    inventoried_mask: candidate.inventoried_families_mask,
                    accounted_mask: candidate.accounted_families_mask,
                    inventoried_total: candidate.inventoried_families_total,
                    inventoried_accounted: candidate.inventoried_families_accounted,
                });
            }
        }

        let merged_facts_in = checked_add_counter(self.facts_in, other.facts_in, "facts_in")?;
        let merged_preserved = checked_add_counter(self.preserved, other.preserved, "preserved")?;
        let merged_translated =
            checked_add_counter(self.translated, other.translated, "translated")?;
        let merged_legitimately_invalidated = checked_add_counter(
            self.legitimately_invalidated,
            other.legitimately_invalidated,
            "legitimately_invalidated",
        )?;
        let merged_discharged =
            checked_add_counter(self.discharged, other.discharged, "discharged")?;
        let merged_retained_as_provenance = checked_add_counter(
            self.retained_as_provenance,
            other.retained_as_provenance,
            "retained_as_provenance",
        )?;
        let merged_unexplained_loss = checked_add_counter(
            self.unexplained_loss,
            other.unexplained_loss,
            "unexplained_loss",
        )?;
        let merged_avoidable_rediscovery = checked_add_counter(
            self.avoidable_rediscovery_count,
            other.avoidable_rediscovery_count,
            "avoidable_rediscovery_count",
        )?;
        let merged_invalidated_reused = checked_add_counter(
            self.invalidated_reused_count,
            other.invalidated_reused_count,
            "invalidated_reused_count",
        )?;
        let merged_silent_substitution = checked_add_counter(
            self.silent_substitution_count,
            other.silent_substitution_count,
            "silent_substitution_count",
        )?;
        let merged_supported_cases = checked_add_counter(
            self.denominators.supported_cases,
            other.denominators.supported_cases,
            "supported_cases",
        )?;
        let merged_unsupported_cases = checked_add_counter(
            self.denominators.unsupported_cases,
            other.denominators.unsupported_cases,
            "unsupported_cases",
        )?;
        let merged_unresolved_cases = checked_add_counter(
            self.denominators.unresolved_cases,
            other.denominators.unresolved_cases,
            "unresolved_cases",
        )?;
        let merged_inapplicable_cases = checked_add_counter(
            self.denominators.inapplicable_cases,
            other.denominators.inapplicable_cases,
            "inapplicable_cases",
        )?;

        // Any family inventoried by either report but left unaccounted in that
        // report stays unaccounted in the merged result so a clean machine
        // cannot hide a leaky machine's missing family coverage.
        let unaccounted_self = self.inventoried_families_mask & !self.accounted_families_mask;
        let unaccounted_other = other.inventoried_families_mask & !other.accounted_families_mask;
        let merged_inventoried_mask =
            self.inventoried_families_mask | other.inventoried_families_mask;
        let merged_accounted_mask = (self.accounted_families_mask | other.accounted_families_mask)
            & !(unaccounted_self | unaccounted_other);
        let merged_inventoried_total = u64::from(merged_inventoried_mask.count_ones());
        let merged_inventoried_accounted = u64::from(merged_accounted_mask.count_ones());
        if !has_consistent_family_accounting(
            merged_inventoried_mask,
            merged_accounted_mask,
            merged_inventoried_total,
            merged_inventoried_accounted,
            merged_facts_in,
            merged_unexplained_loss,
        ) {
            return Err(FactReportParseError::InconsistentFamilyMask {
                inventoried_mask: merged_inventoried_mask,
                accounted_mask: merged_accounted_mask,
                inventoried_total: merged_inventoried_total,
                inventoried_accounted: merged_inventoried_accounted,
            });
        }

        self.inventoried_families_mask = merged_inventoried_mask;
        self.accounted_families_mask = merged_accounted_mask;
        self.inventoried_families_total = merged_inventoried_total;
        self.inventoried_families_accounted = merged_inventoried_accounted;
        self.facts_in = merged_facts_in;
        self.preserved = merged_preserved;
        self.translated = merged_translated;
        self.legitimately_invalidated = merged_legitimately_invalidated;
        self.discharged = merged_discharged;
        self.retained_as_provenance = merged_retained_as_provenance;
        self.unexplained_loss = merged_unexplained_loss;
        self.avoidable_rediscovery_count = merged_avoidable_rediscovery;
        self.invalidated_reused_count = merged_invalidated_reused;
        self.silent_substitution_count = merged_silent_substitution;
        self.denominators.supported_cases = merged_supported_cases;
        self.denominators.unsupported_cases = merged_unsupported_cases;
        self.denominators.unresolved_cases = merged_unresolved_cases;
        self.denominators.inapplicable_cases = merged_inapplicable_cases;
        self.telemetry.wall_ms = self
            .telemetry
            .wall_ms
            .saturating_add(other.telemetry.wall_ms);
        self.telemetry.peak_rss_kib = self
            .telemetry
            .peak_rss_kib
            .max(other.telemetry.peak_rss_kib);
        self.telemetry.artifact_bytes = self
            .telemetry
            .artifact_bytes
            .saturating_add(other.telemetry.artifact_bytes);
        self.telemetry.proof_searches = self
            .telemetry
            .proof_searches
            .saturating_add(other.telemetry.proof_searches);
        self.telemetry.proof_verifications = self
            .telemetry
            .proof_verifications
            .saturating_add(other.telemetry.proof_verifications);
        Ok(())
    }

    /// Renders a single-line ASCII `key=value` canonical record (`fact_accounting_v1`)
    /// with deterministic field order and lossless mask/count/denominator preservation.
    pub fn render_canonical_line(&self) -> String {
        format!(
            "{prefix} compiler={compiler} from_stage={from_stage} to_stage={to_stage} \
             machine_id={machine_id} inventoried_families_mask={inventoried_mask} \
             accounted_families_mask={accounted_mask} \
             inventoried_families_total={inventoried_total} \
             inventoried_families_accounted={inventoried_accounted} \
             facts_in={facts_in} preserved={preserved} translated={translated} \
             legitimately_invalidated={legitimately_invalidated} discharged={discharged} \
             retained_as_provenance={retained_as_provenance} unexplained_loss={unexplained_loss} \
             avoidable_rediscovery_count={avoidable_rediscovery} \
             invalidated_reused_count={invalidated_reused} \
             silent_substitution_count={silent_substitution} \
             supported_cases={supported} unsupported_cases={unsupported} \
             unresolved_cases={unresolved} inapplicable_cases={inapplicable} \
             wall_ms={wall_ms} peak_rss_kib={peak_rss_kib} artifact_bytes={artifact_bytes} \
             proof_searches={proof_searches} proof_verifications={proof_verifications}",
            prefix = REPORT_LINE_PREFIX,
            compiler = self.compiler_implementation.canonical_name(),
            from_stage = self.boundary.from_stage.canonical_name(),
            to_stage = self.boundary.to_stage.canonical_name(),
            machine_id = self.machine_id,
            inventoried_mask = self.inventoried_families_mask,
            accounted_mask = self.accounted_families_mask,
            inventoried_total = self.inventoried_families_total,
            inventoried_accounted = self.inventoried_families_accounted,
            facts_in = self.facts_in,
            preserved = self.preserved,
            translated = self.translated,
            legitimately_invalidated = self.legitimately_invalidated,
            discharged = self.discharged,
            retained_as_provenance = self.retained_as_provenance,
            unexplained_loss = self.unexplained_loss,
            avoidable_rediscovery = self.avoidable_rediscovery_count,
            invalidated_reused = self.invalidated_reused_count,
            silent_substitution = self.silent_substitution_count,
            supported = self.denominators.supported_cases,
            unsupported = self.denominators.unsupported_cases,
            unresolved = self.denominators.unresolved_cases,
            inapplicable = self.denominators.inapplicable_cases,
            wall_ms = self.telemetry.wall_ms,
            peak_rss_kib = self.telemetry.peak_rss_kib,
            artifact_bytes = self.telemetry.artifact_bytes,
            proof_searches = self.telemetry.proof_searches,
            proof_verifications = self.telemetry.proof_verifications,
        )
    }

    /// Parses one canonical `fact_accounting_v1` line, validating exact single-line
    /// single-space tokenization, exact key ordering, enum tokens, pure-ASCII
    /// unsigned integer formats, stage boundary validity, mask/count consistency,
    /// and exact disposition conservation.
    pub fn parse_canonical_line(line: &str) -> Result<Self, FactReportParseError> {
        const EXPECTED_TOKENS: usize = 28;
        if line.is_empty() {
            return Err(FactReportParseError::InvalidPrefix {
                found: String::new(),
            });
        }
        if line
            .bytes()
            .any(|byte| byte.is_ascii_whitespace() && byte != b' ')
            || line.starts_with(' ')
            || line.ends_with(' ')
            || line.contains("  ")
        {
            return Err(FactReportParseError::MalformedField {
                token: line.to_owned(),
            });
        }
        let tokens: Vec<&str> = line.split(' ').collect();
        if tokens[0] != REPORT_LINE_PREFIX {
            return Err(FactReportParseError::InvalidPrefix {
                found: tokens[0].to_owned(),
            });
        }
        if tokens.len() != EXPECTED_TOKENS {
            return Err(FactReportParseError::UnexpectedTokenCount {
                expected: EXPECTED_TOKENS,
                found: tokens.len(),
            });
        }

        let compiler_text = parse_key_value(tokens[1], "compiler")?;
        let compiler_implementation = CompilerImplementation::from_canonical_name(compiler_text)
            .ok_or_else(|| FactReportParseError::InvalidEnumValue {
                field: "compiler",
                value: compiler_text.to_owned(),
            })?;
        let from_stage_text = parse_key_value(tokens[2], "from_stage")?;
        let from_stage =
            FactOriginStage::from_canonical_name(from_stage_text).ok_or_else(|| {
                FactReportParseError::InvalidEnumValue {
                    field: "from_stage",
                    value: from_stage_text.to_owned(),
                }
            })?;
        let to_stage_text = parse_key_value(tokens[3], "to_stage")?;
        let to_stage = FactOriginStage::from_canonical_name(to_stage_text).ok_or_else(|| {
            FactReportParseError::InvalidEnumValue {
                field: "to_stage",
                value: to_stage_text.to_owned(),
            }
        })?;
        let boundary = StageBoundary::new(from_stage, to_stage);
        if boundary.violates_firewall_a() || boundary.is_backward_transition() {
            return Err(FactReportParseError::InvalidStageBoundary { boundary });
        }

        let machine_id = parse_u64_field(tokens[4], "machine_id")?;
        let inventoried_families_mask = parse_u16_field(tokens[5], "inventoried_families_mask")?;
        let accounted_families_mask = parse_u16_field(tokens[6], "accounted_families_mask")?;
        let inventoried_families_total = parse_u64_field(tokens[7], "inventoried_families_total")?;
        let inventoried_families_accounted =
            parse_u64_field(tokens[8], "inventoried_families_accounted")?;

        if (inventoried_families_mask & !FactFamily::ALL_MASK) != 0
            || (accounted_families_mask & !FactFamily::ALL_MASK) != 0
            || (accounted_families_mask & !inventoried_families_mask) != 0
            || inventoried_families_total != u64::from(inventoried_families_mask.count_ones())
            || inventoried_families_accounted != u64::from(accounted_families_mask.count_ones())
        {
            return Err(FactReportParseError::InconsistentFamilyMask {
                inventoried_mask: inventoried_families_mask,
                accounted_mask: accounted_families_mask,
                inventoried_total: inventoried_families_total,
                inventoried_accounted: inventoried_families_accounted,
            });
        }

        let facts_in = parse_u64_field(tokens[9], "facts_in")?;
        let preserved = parse_u64_field(tokens[10], "preserved")?;
        let translated = parse_u64_field(tokens[11], "translated")?;
        let legitimately_invalidated = parse_u64_field(tokens[12], "legitimately_invalidated")?;
        let discharged = parse_u64_field(tokens[13], "discharged")?;
        let retained_as_provenance = parse_u64_field(tokens[14], "retained_as_provenance")?;
        let unexplained_loss = parse_u64_field(tokens[15], "unexplained_loss")?;

        let exact_disposition_sum = (preserved as u128)
            + (translated as u128)
            + (legitimately_invalidated as u128)
            + (discharged as u128)
            + (retained_as_provenance as u128)
            + (unexplained_loss as u128);
        if (facts_in as u128) != exact_disposition_sum {
            return Err(FactReportParseError::DispositionConservationMismatch {
                facts_in,
                disposition_sum: exact_disposition_sum,
            });
        }
        if !has_consistent_family_accounting(
            inventoried_families_mask,
            accounted_families_mask,
            inventoried_families_total,
            inventoried_families_accounted,
            facts_in,
            unexplained_loss,
        ) {
            return Err(FactReportParseError::InconsistentFamilyMask {
                inventoried_mask: inventoried_families_mask,
                accounted_mask: accounted_families_mask,
                inventoried_total: inventoried_families_total,
                inventoried_accounted: inventoried_families_accounted,
            });
        }

        let avoidable_rediscovery_count =
            parse_u64_field(tokens[16], "avoidable_rediscovery_count")?;
        let invalidated_reused_count = parse_u64_field(tokens[17], "invalidated_reused_count")?;
        let silent_substitution_count = parse_u64_field(tokens[18], "silent_substitution_count")?;
        let supported_cases = parse_u64_field(tokens[19], "supported_cases")?;
        let unsupported_cases = parse_u64_field(tokens[20], "unsupported_cases")?;
        let unresolved_cases = parse_u64_field(tokens[21], "unresolved_cases")?;
        let inapplicable_cases = parse_u64_field(tokens[22], "inapplicable_cases")?;
        let wall_ms = parse_u64_field(tokens[23], "wall_ms")?;
        let peak_rss_kib = parse_u64_field(tokens[24], "peak_rss_kib")?;
        let artifact_bytes = parse_u64_field(tokens[25], "artifact_bytes")?;
        let proof_searches = parse_u64_field(tokens[26], "proof_searches")?;
        let proof_verifications = parse_u64_field(tokens[27], "proof_verifications")?;

        Ok(Self {
            compiler_implementation,
            boundary,
            machine_id,
            inventoried_families_mask,
            accounted_families_mask,
            inventoried_families_total,
            inventoried_families_accounted,
            facts_in,
            preserved,
            translated,
            legitimately_invalidated,
            discharged,
            retained_as_provenance,
            unexplained_loss,
            avoidable_rediscovery_count,
            invalidated_reused_count,
            silent_substitution_count,
            denominators: AccountingDenominators {
                supported_cases,
                unsupported_cases,
                unresolved_cases,
                inapplicable_cases,
            },
            telemetry: AccountingTelemetry {
                wall_ms,
                peak_rss_kib,
                artifact_bytes,
                proof_searches,
                proof_verifications,
            },
        })
    }
}

fn has_consistent_family_accounting(
    inventoried_families_mask: u16,
    accounted_families_mask: u16,
    inventoried_families_total: u64,
    inventoried_families_accounted: u64,
    facts_in: u64,
    unexplained_loss: u64,
) -> bool {
    (inventoried_families_mask & !FactFamily::ALL_MASK) == 0
        && (accounted_families_mask & !FactFamily::ALL_MASK) == 0
        && (accounted_families_mask & !inventoried_families_mask) == 0
        && inventoried_families_total == u64::from(inventoried_families_mask.count_ones())
        && inventoried_families_accounted == u64::from(accounted_families_mask.count_ones())
        && inventoried_families_accounted <= facts_in.saturating_sub(unexplained_loss)
        && !(unexplained_loss > 0 && accounted_families_mask == FactFamily::ALL_MASK)
}

fn checked_add_counter(
    left: u64,
    right: u64,
    field: &'static str,
) -> Result<u64, FactReportParseError> {
    left.checked_add(right)
        .ok_or(FactReportParseError::CounterOverflow { field })
}

fn parse_key_value<'token>(
    token: &'token str,
    expected_key: &'static str,
) -> Result<&'token str, FactReportParseError> {
    let Some((key, value)) = token.split_once('=') else {
        return Err(FactReportParseError::MalformedField {
            token: token.to_owned(),
        });
    };
    if key != expected_key {
        return Err(FactReportParseError::UnexpectedFieldKey {
            expected: expected_key,
            found: key.to_owned(),
        });
    }
    Ok(value)
}

// Reject leading zeros and `+` prefixes so canonical integer fields have a
// single unique ASCII representation for lossless round-tripping.
fn parse_u16_field(token: &str, expected_key: &'static str) -> Result<u16, FactReportParseError> {
    let raw = parse_key_value(token, expected_key)?;
    if raw.is_empty()
        || (raw.len() > 1 && raw.starts_with('0'))
        || !raw.bytes().all(|byte| byte.is_ascii_digit())
    {
        return Err(FactReportParseError::InvalidIntegerValue {
            field: expected_key,
            value: raw.to_owned(),
        });
    }
    raw.parse::<u16>()
        .map_err(|_| FactReportParseError::InvalidIntegerValue {
            field: expected_key,
            value: raw.to_owned(),
        })
}

fn parse_u64_field(token: &str, expected_key: &'static str) -> Result<u64, FactReportParseError> {
    let raw = parse_key_value(token, expected_key)?;
    if raw.is_empty()
        || (raw.len() > 1 && raw.starts_with('0'))
        || !raw.bytes().all(|byte| byte.is_ascii_digit())
    {
        return Err(FactReportParseError::InvalidIntegerValue {
            field: expected_key,
            value: raw.to_owned(),
        });
    }
    raw.parse::<u64>()
        .map_err(|_| FactReportParseError::InvalidIntegerValue {
            field: expected_key,
            value: raw.to_owned(),
        })
}

/// Computes the deterministic accounting summary for `ledger` (including
/// invalidated-reuse and silent-substitution counts derived from the
/// anti-escape-hatch rules).
pub fn summarize_boundary_ledger(ledger: &FactBoundaryLedger) -> FactBoundaryAccountingReport {
    analyze_boundary_ledger(ledger).0
}

/// Pure, deterministic anti-escape-hatch validator for a stage-boundary fact
/// ledger. Returns `Ok(report)` iff zero violations are found; otherwise returns
/// all detected violations in deterministic order.
pub fn validate_boundary_ledger(
    ledger: &FactBoundaryLedger,
) -> Result<FactBoundaryAccountingReport, Vec<FactTransportValidationError>> {
    let (report, errors) = analyze_boundary_ledger(ledger);
    if errors.is_empty() {
        Ok(report)
    } else {
        Err(errors)
    }
}

fn analyze_boundary_ledger(
    ledger: &FactBoundaryLedger,
) -> (
    FactBoundaryAccountingReport,
    Vec<FactTransportValidationError>,
) {
    let mut errors = Vec::new();

    if ledger.boundary.violates_firewall_a() {
        errors.push(FactTransportValidationError::FirewallAViolation {
            boundary: ledger.boundary,
        });
    }
    if ledger.boundary.is_backward_transition() {
        errors.push(FactTransportValidationError::BackwardStageBoundary {
            boundary: ledger.boundary,
        });
    }
    if (ledger.inventoried_families_mask & !FactFamily::ALL_MASK) != 0 {
        errors.push(FactTransportValidationError::InvalidFamilyMask {
            mask: ledger.inventoried_families_mask,
        });
    }

    let mut preserved: u64 = 0;
    let mut translated: u64 = 0;
    let mut legitimately_invalidated: u64 = 0;
    let mut discharged: u64 = 0;
    let mut retained_as_provenance: u64 = 0;
    let mut unexplained_loss: u64 = 0;
    let mut invalidated_reused_count: u64 = 0;
    let mut silent_substitution_count: u64 = 0;
    let mut accounted_clean_mask: u16 = 0;
    let mut unexplained_family_mask: u16 = 0;

    for (fact_index, fact) in ledger.facts.iter().enumerate() {
        let expected_fact_id = fact_index as u32;
        if fact.fact_id != expected_fact_id {
            errors.push(FactTransportValidationError::MisalignedFactId {
                expected_fact_id,
                found_fact_id: fact.fact_id,
            });
        }

        if fact.origin_stage == FactOriginStage::PsiOptimize {
            errors.push(FactTransportValidationError::FirewallAViolation {
                boundary: StageBoundary::new(fact.origin_stage, ledger.boundary.to_stage),
            });
        } else if fact.origin_stage.stage_order() > ledger.boundary.to_stage.stage_order() {
            errors.push(FactTransportValidationError::BackwardStageBoundary {
                boundary: StageBoundary::new(fact.origin_stage, ledger.boundary.to_stage),
            });
        }

        validate_subject(ledger, fact.fact_id, fact.subject, &mut errors);

        if !fact.validity_scope.is_valid_coordinate() {
            errors.push(FactTransportValidationError::InvalidScopeCoordinate {
                fact_id: fact.fact_id,
                scope: fact.validity_scope,
            });
        }

        if !fact.evidence_kind.has_valid_witness() {
            errors.push(
                FactTransportValidationError::InvalidSupportingEvidenceWitness {
                    fact_id: fact.fact_id,
                    evidence_kind: fact.evidence_kind,
                },
            );
        }

        let is_target_lowering_legalization_translation = matches!(
            fact.disposition,
            BoundaryDisposition::Translated {
                proof_rule: TranslationBasis::TargetLoweringLegalization,
                ..
            }
        );
        if fact.evidence_kind.is_target_specific()
            && (fact.origin_stage.is_target_independent()
                || ledger.boundary.to_stage.is_target_independent())
        {
            errors.push(FactTransportValidationError::TargetSpecificEvidenceLeak {
                fact_id: fact.fact_id,
                origin_stage: fact.origin_stage,
                evidence_kind: fact.evidence_kind,
            });
        } else if fact.evidence_kind.is_target_specific()
            && ledger.boundary.from_stage.is_target_independent()
            && !is_target_lowering_legalization_translation
        {
            errors.push(FactTransportValidationError::TargetSpecificEvidenceLeak {
                fact_id: fact.fact_id,
                origin_stage: ledger.boundary.from_stage,
                evidence_kind: fact.evidence_kind,
            });
        }

        let active_subject = match fact.disposition {
            BoundaryDisposition::Translated { new_subject, .. } => new_subject,
            BoundaryDisposition::Preserved
            | BoundaryDisposition::LegitimatelyInvalidated { .. }
            | BoundaryDisposition::Discharged { .. }
            | BoundaryDisposition::RetainedAsProvenance { .. }
            | BoundaryDisposition::UnexplainedLoss => fact.subject,
        };
        let keeps_subject_alive = matches!(
            fact.disposition,
            BoundaryDisposition::Preserved
                | BoundaryDisposition::Translated { .. }
                | BoundaryDisposition::RetainedAsProvenance { .. }
        );

        let steps = match fact
            .transform_history
            .range_checked(ledger.transform_steps.len())
        {
            Some(range) => Some(&ledger.transform_steps[range]),
            None => {
                errors.push(FactTransportValidationError::InvalidTransformHistorySpan {
                    fact_id: fact.fact_id,
                    offset: fact.transform_history.offset,
                    count: fact.transform_history.count,
                    arena_length: ledger.transform_steps.len(),
                });
                None
            }
        };

        let mut checked_fact_subject_merge = false;

        if let Some(step_slice) = steps {
            for (step_offset, step) in step_slice.iter().enumerate() {
                let step_index = step_offset as u32;
                let is_final_step = step_offset + 1 == step_slice.len();
                if step.boundary.violates_firewall_a() {
                    errors.push(FactTransportValidationError::FirewallAViolation {
                        boundary: step.boundary,
                    });
                }
                if step.boundary.is_backward_transition() {
                    errors.push(FactTransportValidationError::BackwardStageBoundary {
                        boundary: step.boundary,
                    });
                }
                let maximum_step_to_stage =
                    if matches!(fact.disposition, BoundaryDisposition::Translated { .. }) {
                        ledger.boundary.to_stage
                    } else {
                        ledger.boundary.from_stage
                    };
                if step.boundary.to_stage.stage_order() > maximum_step_to_stage.stage_order() {
                    errors.push(FactTransportValidationError::BackwardStageBoundary {
                        boundary: StageBoundary::new(step.boundary.to_stage, maximum_step_to_stage),
                    });
                }
                match ledger.rule_names.get(step.rule_identifier as usize) {
                    None => errors.push(FactTransportValidationError::InvalidRuleIdentifier {
                        fact_id: fact.fact_id,
                        step_index,
                        rule_identifier: step.rule_identifier,
                        rule_table_length: ledger.rule_names.len(),
                    }),
                    Some(rule_name) if rule_name.trim().is_empty() => {
                        errors.push(FactTransportValidationError::EmptyRuleName {
                            fact_id: fact.fact_id,
                            step_index,
                            rule_identifier: step.rule_identifier,
                        });
                    }
                    Some(_) => {}
                }

                validate_subject(ledger, fact.fact_id, step.prior_subject, &mut errors);

                if !step.prior_scope.is_valid_coordinate() {
                    errors.push(FactTransportValidationError::InvalidScopeCoordinate {
                        fact_id: fact.fact_id,
                        scope: step.prior_scope,
                    });
                } else if step.prior_scope.widens_to(fact.validity_scope) {
                    errors.push(FactTransportValidationError::InvalidScopeWidening {
                        fact_id: fact.fact_id,
                        prior_scope: step.prior_scope,
                        widened_scope: fact.validity_scope,
                    });
                }

                if !step.prior_evidence.has_valid_witness() {
                    errors.push(
                        FactTransportValidationError::InvalidSupportingEvidenceWitness {
                            fact_id: fact.fact_id,
                            evidence_kind: step.prior_evidence,
                        },
                    );
                }

                if step.prior_evidence.is_target_specific()
                    && (step.boundary.from_stage.is_target_independent()
                        || step.boundary.to_stage.is_target_independent())
                {
                    errors.push(FactTransportValidationError::TargetSpecificEvidenceLeak {
                        fact_id: fact.fact_id,
                        origin_stage: step.boundary.from_stage,
                        evidence_kind: step.prior_evidence,
                    });
                }

                if step.translation_basis == TranslationBasis::TargetLoweringLegalization
                    && (step.boundary.to_stage.is_target_independent()
                        || ledger.boundary.to_stage.is_target_independent()
                        || matches!(fact.disposition, BoundaryDisposition::Preserved))
                {
                    errors.push(
                        FactTransportValidationError::InvalidTargetLoweringLegalization {
                            fact_id: fact.fact_id,
                            boundary: step.boundary,
                        },
                    );
                }

                if let Some(next_step) = step_slice.get(step_offset + 1) {
                    if step.boundary.to_stage.stage_order()
                        > next_step.boundary.from_stage.stage_order()
                    {
                        errors.push(FactTransportValidationError::BackwardStageBoundary {
                            boundary: StageBoundary::new(
                                step.boundary.to_stage,
                                next_step.boundary.from_stage,
                            ),
                        });
                    }
                    if step.prior_scope.is_valid_coordinate()
                        && next_step.prior_scope.is_valid_coordinate()
                        && step.prior_scope.widens_to(next_step.prior_scope)
                    {
                        errors.push(FactTransportValidationError::InvalidScopeWidening {
                            fact_id: fact.fact_id,
                            prior_scope: step.prior_scope,
                            widened_scope: next_step.prior_scope,
                        });
                    }
                    if step.prior_evidence != next_step.prior_evidence {
                        let allowed_step_legalization = step.translation_basis
                            == TranslationBasis::TargetLoweringLegalization
                            && step.prior_evidence.is_target_independent()
                            && next_step.prior_evidence.is_target_specific()
                            && next_step.prior_evidence.has_valid_witness()
                            && !step.boundary.to_stage.is_target_independent()
                            && !ledger.boundary.to_stage.is_target_independent()
                            && !matches!(fact.disposition, BoundaryDisposition::Preserved);
                        if !allowed_step_legalization {
                            silent_substitution_count = silent_substitution_count.saturating_add(1);
                            errors.push(FactTransportValidationError::SilentEvidenceSubstitution {
                                fact_id: fact.fact_id,
                                prior_evidence: step.prior_evidence,
                                current_evidence: next_step.prior_evidence,
                            });
                        }
                    }
                } else if step.prior_evidence != fact.evidence_kind {
                    let allowed_target_legalization = step.translation_basis
                        == TranslationBasis::TargetLoweringLegalization
                        && step.prior_evidence.is_target_independent()
                        && fact.evidence_kind.is_target_specific()
                        && fact.evidence_kind.has_valid_witness()
                        && !step.boundary.to_stage.is_target_independent()
                        && !ledger.boundary.to_stage.is_target_independent()
                        && matches!(
                            fact.disposition,
                            BoundaryDisposition::Translated {
                                proof_rule: TranslationBasis::TargetLoweringLegalization,
                                ..
                            }
                        );
                    if !allowed_target_legalization {
                        silent_substitution_count = silent_substitution_count.saturating_add(1);
                        errors.push(FactTransportValidationError::SilentEvidenceSubstitution {
                            fact_id: fact.fact_id,
                            prior_evidence: step.prior_evidence,
                            current_evidence: fact.evidence_kind,
                        });
                    }
                }

                if keeps_subject_alive {
                    let step_loses_subjects = if step.translation_basis
                        == TranslationBasis::ManyToOneCarrierMerge
                    {
                        if is_final_step && step.prior_subject == fact.subject {
                            checked_fact_subject_merge = true;
                        }
                        !many_to_one_preserves_leaves(ledger, step.prior_subject, active_subject)
                    } else if let FactSubjectIdentity::MultiSubject(prior_set) = step.prior_subject
                    {
                        !subject_covers_multi_set(ledger, active_subject, prior_set)
                    } else {
                        false
                    };
                    if step_loses_subjects {
                        silent_substitution_count = silent_substitution_count.saturating_add(1);
                        errors.push(FactTransportValidationError::SilentSubjectSubstitution {
                            fact_id: fact.fact_id,
                            expected_subject: step.prior_subject,
                            observed_subject: active_subject,
                        });
                    } else if (matches!(fact.disposition, BoundaryDisposition::Preserved)
                        && step.prior_subject != fact.subject)
                        || (matches!(
                            fact.disposition,
                            BoundaryDisposition::RetainedAsProvenance { .. }
                        ) && !subject_covers_subject(ledger, fact.subject, step.prior_subject))
                    {
                        silent_substitution_count = silent_substitution_count.saturating_add(1);
                        errors.push(FactTransportValidationError::SilentSubjectSubstitution {
                            fact_id: fact.fact_id,
                            expected_subject: step.prior_subject,
                            observed_subject: fact.subject,
                        });
                    }
                }
            }
        }

        match fact.disposition {
            BoundaryDisposition::Preserved => {
                preserved = preserved.saturating_add(1);
                accounted_clean_mask |= fact.fact_family.bit_mask();
            }
            BoundaryDisposition::Translated {
                new_subject,
                proof_rule,
            } => {
                translated = translated.saturating_add(1);
                accounted_clean_mask |= fact.fact_family.bit_mask();
                validate_subject(ledger, fact.fact_id, new_subject, &mut errors);
                if proof_rule == TranslationBasis::TargetLoweringLegalization
                    && ledger.boundary.to_stage.is_target_independent()
                    && steps.is_none_or(<[FactTransformStep]>::is_empty)
                {
                    errors.push(
                        FactTransportValidationError::InvalidTargetLoweringLegalization {
                            fact_id: fact.fact_id,
                            boundary: ledger.boundary,
                        },
                    );
                }
                match steps.and_then(|step_slice| step_slice.last()) {
                    None => {
                        errors.push(FactTransportValidationError::MissingTranslationHistory {
                            fact_id: fact.fact_id,
                            proof_rule,
                        });
                    }
                    Some(final_step) => {
                        if final_step.boundary != ledger.boundary {
                            errors.push(
                                FactTransportValidationError::TranslationBoundaryMismatch {
                                    fact_id: fact.fact_id,
                                    expected_boundary: ledger.boundary,
                                    recorded_boundary: final_step.boundary,
                                },
                            );
                        }
                        if final_step.translation_basis != proof_rule {
                            errors.push(FactTransportValidationError::TranslationHistoryMismatch {
                                fact_id: fact.fact_id,
                                expected_basis: proof_rule,
                                recorded_basis: final_step.translation_basis,
                            });
                        }
                        if final_step.prior_subject != fact.subject {
                            silent_substitution_count = silent_substitution_count.saturating_add(1);
                            errors.push(FactTransportValidationError::SilentSubjectSubstitution {
                                fact_id: fact.fact_id,
                                expected_subject: fact.subject,
                                observed_subject: final_step.prior_subject,
                            });
                        }
                    }
                }
                if proof_rule == TranslationBasis::ManyToOneCarrierMerge
                    && !checked_fact_subject_merge
                    && !many_to_one_preserves_leaves(ledger, fact.subject, new_subject)
                {
                    silent_substitution_count = silent_substitution_count.saturating_add(1);
                    errors.push(FactTransportValidationError::SilentSubjectSubstitution {
                        fact_id: fact.fact_id,
                        expected_subject: fact.subject,
                        observed_subject: new_subject,
                    });
                }
            }
            BoundaryDisposition::LegitimatelyInvalidated {
                reason,
                barrier_site,
            } => {
                legitimately_invalidated = legitimately_invalidated.saturating_add(1);
                accounted_clean_mask |= fact.fact_family.bit_mask();
                if barrier_site == UNASSIGNED_SITE_ID {
                    errors.push(FactTransportValidationError::MissingInvalidationBarrier {
                        fact_id: fact.fact_id,
                        reason,
                    });
                }
            }
            BoundaryDisposition::Discharged {
                reason,
                witness_site,
            } => {
                discharged = discharged.saturating_add(1);
                accounted_clean_mask |= fact.fact_family.bit_mask();
                if witness_site == UNASSIGNED_SITE_ID {
                    errors.push(FactTransportValidationError::MissingDischargeWitness {
                        fact_id: fact.fact_id,
                        reason,
                    });
                }
            }
            BoundaryDisposition::RetainedAsProvenance { physical_carrier } => {
                retained_as_provenance = retained_as_provenance.saturating_add(1);
                accounted_clean_mask |= fact.fact_family.bit_mask();
                if physical_carrier == UNASSIGNED_CARRIER_ID {
                    errors.push(FactTransportValidationError::MissingPhysicalCarrier {
                        fact_id: fact.fact_id,
                    });
                }
            }
            BoundaryDisposition::UnexplainedLoss => {
                unexplained_loss = unexplained_loss.saturating_add(1);
                unexplained_family_mask |= fact.fact_family.bit_mask();
                errors.push(FactTransportValidationError::UnexplainedFactLoss {
                    fact_id: fact.fact_id,
                    fact_family: fact.fact_family,
                });
            }
        }
    }

    for (use_offset, consumer_use) in ledger.consumer_uses.iter().enumerate() {
        let Some(fact) = ledger.facts.get(consumer_use.fact_id as usize) else {
            errors.push(FactTransportValidationError::InvalidConsumerFactReference {
                use_index: use_offset as u32,
                fact_id: consumer_use.fact_id,
                facts_length: ledger.facts.len(),
            });
            continue;
        };

        if consumer_use.use_site == UNASSIGNED_SITE_ID {
            errors.push(FactTransportValidationError::InvalidConsumerUseSite {
                use_index: use_offset as u32,
                fact_id: consumer_use.fact_id,
                use_site: consumer_use.use_site,
            });
        }

        if consumer_use.crossed_barrier_site != UNASSIGNED_SITE_ID {
            invalidated_reused_count = invalidated_reused_count.saturating_add(1);
            errors.push(FactTransportValidationError::StaleFactReusedAcrossBarrier {
                fact_id: consumer_use.fact_id,
                barrier_site: consumer_use.crossed_barrier_site,
                use_site: consumer_use.use_site,
            });
        } else if let BoundaryDisposition::LegitimatelyInvalidated { barrier_site, .. } =
            fact.disposition
            && (barrier_site == UNASSIGNED_SITE_ID
                || consumer_use.use_site == UNASSIGNED_SITE_ID
                || consumer_use.use_site >= barrier_site)
        {
            invalidated_reused_count = invalidated_reused_count.saturating_add(1);
            errors.push(FactTransportValidationError::StaleFactReusedAcrossBarrier {
                fact_id: consumer_use.fact_id,
                barrier_site,
                use_site: consumer_use.use_site,
            });
        }

        if let BoundaryDisposition::Discharged {
            reason: DischargeReason::ProvenDeadSiteEliminated,
            witness_site,
        } = fact.disposition
        {
            invalidated_reused_count = invalidated_reused_count.saturating_add(1);
            errors.push(FactTransportValidationError::DeadDischargedFactReused {
                fact_id: consumer_use.fact_id,
                witness_site,
                use_site: consumer_use.use_site,
            });
        }

        let active_subject = match fact.disposition {
            BoundaryDisposition::Translated { new_subject, .. } => new_subject,
            BoundaryDisposition::Preserved
            | BoundaryDisposition::LegitimatelyInvalidated { .. }
            | BoundaryDisposition::Discharged { .. }
            | BoundaryDisposition::RetainedAsProvenance { .. }
            | BoundaryDisposition::UnexplainedLoss => fact.subject,
        };
        if !consumer_subject_matches(ledger, active_subject, consumer_use.observed_subject) {
            silent_substitution_count = silent_substitution_count.saturating_add(1);
            errors.push(FactTransportValidationError::SilentSubjectSubstitution {
                fact_id: consumer_use.fact_id,
                expected_subject: active_subject,
                observed_subject: consumer_use.observed_subject,
            });
        }

        if consumer_use.observed_evidence != fact.evidence_kind {
            silent_substitution_count = silent_substitution_count.saturating_add(1);
            errors.push(FactTransportValidationError::SilentEvidenceSubstitution {
                fact_id: consumer_use.fact_id,
                prior_evidence: fact.evidence_kind,
                current_evidence: consumer_use.observed_evidence,
            });
        }

        if !consumer_use.use_scope.is_valid_coordinate() {
            errors.push(FactTransportValidationError::InvalidScopeCoordinate {
                fact_id: consumer_use.fact_id,
                scope: consumer_use.use_scope,
            });
        } else if fact.validity_scope.widens_to(consumer_use.use_scope) {
            errors.push(FactTransportValidationError::InvalidScopeWidening {
                fact_id: consumer_use.fact_id,
                prior_scope: fact.validity_scope,
                widened_scope: consumer_use.use_scope,
            });
        }
    }

    let valid_inventoried_mask = ledger.inventoried_families_mask & FactFamily::ALL_MASK;
    let accounted_families_mask =
        (accounted_clean_mask & !unexplained_family_mask) & valid_inventoried_mask;
    let facts_in = ledger.facts.len() as u64;

    let report = FactBoundaryAccountingReport {
        compiler_implementation: ledger.compiler_implementation,
        boundary: ledger.boundary,
        machine_id: ledger.machine_id,
        inventoried_families_mask: valid_inventoried_mask,
        accounted_families_mask,
        inventoried_families_total: u64::from(valid_inventoried_mask.count_ones()),
        inventoried_families_accounted: u64::from(accounted_families_mask.count_ones()),
        facts_in,
        preserved,
        translated,
        legitimately_invalidated,
        discharged,
        retained_as_provenance,
        unexplained_loss,
        avoidable_rediscovery_count: ledger.avoidable_rediscovery_count,
        invalidated_reused_count,
        silent_substitution_count,
        denominators: ledger.denominators,
        telemetry: ledger.telemetry,
    };

    if (report.facts_in as u128) != report.exact_disposition_sum() {
        errors.push(FactTransportValidationError::DispositionCountMismatch {
            facts_in: report.facts_in,
            disposition_sum: report.disposition_sum(),
        });
    }

    (report, errors)
}

// Below 16 members, linear slice scans avoid heap allocation and hashing
// overhead; above 16 members, `members_subset_of` and `validate_subject` switch
// to a power-of-two open-addressed index table to avoid O(n^2) validation.
const MULTI_SUBJECT_INLINE_THRESHOLD: usize = 16;

fn subject_hash(subject: FactSubjectIdentity) -> usize {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(subject) as usize
}

fn members_subset_of(
    required_members: &[FactSubjectIdentity],
    candidate_members: &[FactSubjectIdentity],
) -> bool {
    if required_members.len() <= MULTI_SUBJECT_INLINE_THRESHOLD
        || candidate_members.len() <= MULTI_SUBJECT_INLINE_THRESHOLD
    {
        return required_members
            .iter()
            .all(|required_member| candidate_members.contains(required_member));
    }
    let capacity = candidate_members
        .len()
        .saturating_mul(2)
        .max(MULTI_SUBJECT_INLINE_THRESHOLD * 2)
        .next_power_of_two();
    let mask = capacity - 1;
    let mut candidate_slots = vec![None; capacity];
    for (member_index, &member) in candidate_members.iter().enumerate() {
        let mut slot_position = subject_hash(member) & mask;
        loop {
            match candidate_slots[slot_position] {
                Some(existing_index) if candidate_members[existing_index] == member => break,
                Some(_) => slot_position = (slot_position + 1) & mask,
                None => {
                    candidate_slots[slot_position] = Some(member_index);
                    break;
                }
            }
        }
    }
    required_members.iter().all(|&required_member| {
        let mut slot_position = subject_hash(required_member) & mask;
        while let Some(existing_index) = candidate_slots[slot_position] {
            if candidate_members[existing_index] == required_member {
                return true;
            }
            slot_position = (slot_position + 1) & mask;
        }
        false
    })
}

fn validate_subject(
    ledger: &FactBoundaryLedger,
    fact_id: u32,
    subject: FactSubjectIdentity,
    errors: &mut Vec<FactTransportValidationError>,
) {
    match subject {
        FactSubjectIdentity::MultiSubject(subject_set) => {
            let Some(members) = ledger.subject_members_slice(subject_set) else {
                errors.push(FactTransportValidationError::InvalidMultiSubjectSet {
                    fact_id,
                    offset: subject_set.offset,
                    count: subject_set.count,
                    arena_length: ledger.subject_members.len(),
                });
                return;
            };
            if members.is_empty() {
                errors.push(FactTransportValidationError::InvalidMultiSubjectSet {
                    fact_id,
                    offset: subject_set.offset,
                    count: subject_set.count,
                    arena_length: ledger.subject_members.len(),
                });
                return;
            }
            let mut seen_slots = if members.len() > MULTI_SUBJECT_INLINE_THRESHOLD {
                let capacity = members
                    .len()
                    .saturating_mul(2)
                    .max(MULTI_SUBJECT_INLINE_THRESHOLD * 2)
                    .next_power_of_two();
                vec![None; capacity]
            } else {
                Vec::new()
            };
            for (member_offset, &member) in members.iter().enumerate() {
                if member.is_multi_subject() {
                    errors.push(FactTransportValidationError::NestedMultiSubjectSet {
                        fact_id,
                        member_index: member_offset as u32,
                    });
                    continue;
                }
                if !member.is_valid_coordinate() {
                    errors.push(FactTransportValidationError::InvalidSubjectCoordinate {
                        fact_id,
                        subject: member,
                    });
                }
                let is_duplicate = if seen_slots.is_empty() {
                    members[..member_offset].contains(&member)
                } else {
                    let mask = seen_slots.len() - 1;
                    let mut slot_position = subject_hash(member) & mask;
                    loop {
                        match seen_slots[slot_position] {
                            Some(existing_index) if members[existing_index] == member => {
                                break true;
                            }
                            Some(_) => slot_position = (slot_position + 1) & mask,
                            None => {
                                seen_slots[slot_position] = Some(member_offset);
                                break false;
                            }
                        }
                    }
                };
                if is_duplicate {
                    errors.push(FactTransportValidationError::DuplicateMultiSubjectMember {
                        fact_id,
                        duplicate_subject: member,
                    });
                }
            }
        }
        other @ (FactSubjectIdentity::SsaValue(_)
        | FactSubjectIdentity::ExactStorageVersion { .. }
        | FactSubjectIdentity::OperationSite { .. }
        | FactSubjectIdentity::EdgeSite(_)
        | FactSubjectIdentity::TerminatorSite(_)) => {
            if !other.is_valid_coordinate() {
                errors.push(FactTransportValidationError::InvalidSubjectCoordinate {
                    fact_id,
                    subject: other,
                });
            }
        }
    }
}

fn subject_covers_multi_set(
    ledger: &FactBoundaryLedger,
    candidate_subject: FactSubjectIdentity,
    required_set: MultiSubjectSet,
) -> bool {
    let Some(required_members) = ledger.subject_members_slice(required_set) else {
        return false;
    };
    let FactSubjectIdentity::MultiSubject(candidate_set) = candidate_subject else {
        return false;
    };
    let Some(candidate_members) = ledger.subject_members_slice(candidate_set) else {
        return false;
    };
    members_subset_of(required_members, candidate_members)
}

fn many_to_one_preserves_leaves(
    ledger: &FactBoundaryLedger,
    prior_subject: FactSubjectIdentity,
    merged_subject: FactSubjectIdentity,
) -> bool {
    let FactSubjectIdentity::MultiSubject(merged_set) = merged_subject else {
        return false;
    };
    let Some(merged_members) = ledger.subject_members_slice(merged_set) else {
        return false;
    };
    match prior_subject {
        FactSubjectIdentity::MultiSubject(prior_set) => {
            let Some(prior_members) = ledger.subject_members_slice(prior_set) else {
                return false;
            };
            members_subset_of(prior_members, merged_members)
        }
        single_leaf @ (FactSubjectIdentity::SsaValue(_)
        | FactSubjectIdentity::ExactStorageVersion { .. }
        | FactSubjectIdentity::OperationSite { .. }
        | FactSubjectIdentity::EdgeSite(_)
        | FactSubjectIdentity::TerminatorSite(_)) => merged_members.contains(&single_leaf),
    }
}

fn subject_covers_subject(
    ledger: &FactBoundaryLedger,
    container_subject: FactSubjectIdentity,
    required_subject: FactSubjectIdentity,
) -> bool {
    if container_subject == required_subject {
        return true;
    }
    match required_subject {
        FactSubjectIdentity::MultiSubject(required_set) => {
            subject_covers_multi_set(ledger, container_subject, required_set)
        }
        single_leaf @ (FactSubjectIdentity::SsaValue(_)
        | FactSubjectIdentity::ExactStorageVersion { .. }
        | FactSubjectIdentity::OperationSite { .. }
        | FactSubjectIdentity::EdgeSite(_)
        | FactSubjectIdentity::TerminatorSite(_)) => {
            if let FactSubjectIdentity::MultiSubject(container_set) = container_subject
                && let Some(members) = ledger.subject_members_slice(container_set)
            {
                members.contains(&single_leaf)
            } else {
                false
            }
        }
    }
}

fn consumer_subject_matches(
    ledger: &FactBoundaryLedger,
    active_subject: FactSubjectIdentity,
    observed_subject: FactSubjectIdentity,
) -> bool {
    if active_subject == observed_subject {
        return true;
    }
    if let FactSubjectIdentity::MultiSubject(active_set) = active_subject
        && let Some(members) = ledger.subject_members_slice(active_set)
    {
        return members.contains(&observed_subject);
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_digest(seed: u8) -> [u8; 32] {
        let mut digest = [0u8; 32];
        for (byte_index, slot) in digest.iter_mut().enumerate() {
            *slot = seed.wrapping_add(byte_index as u8).max(1);
        }
        digest
    }

    fn clean_multi_disposition_ledger() -> FactBoundaryLedger {
        let boundary = StageBoundary::new(
            FactOriginStage::NativeTargetLower04,
            FactOriginStage::NativeSelect05,
        );
        let mut ledger = FactBoundaryLedger::new(
            CompilerImplementation::Rust,
            boundary,
            42,
            FactFamily::ALL_MASK,
        );

        let remap_rule = ledger.intern_rule_name("value_id_to_vreg");
        let merge_rule = ledger.intern_rule_name("cse_many_to_one_merge");

        // 0: Preserved
        let preserved_evidence = SupportingEvidenceKind::CheckedContractClause(0);
        let preserved_fact_id = ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::ArithmeticRange,
            FactSubjectIdentity::SsaValue(101),
            FactValidityScope::MachineEntry,
            preserved_evidence,
            SliceSpan::EMPTY,
            BoundaryDisposition::Preserved,
        );
        ledger.push_consumer_use(FactConsumerUse {
            fact_id: preserved_fact_id,
            use_site: 500,
            use_scope: FactValidityScope::BlockDominated(7),
            crossed_barrier_site: UNASSIGNED_SITE_ID,
            observed_subject: FactSubjectIdentity::SsaValue(101),
            observed_evidence: preserved_evidence,
        });

        // 1: Translated (1:1 remap)
        let remap_evidence = SupportingEvidenceKind::SealedObligation(sample_digest(3));
        let remap_steps = ledger.push_transform_steps(&[FactTransformStep {
            boundary,
            translation_basis: TranslationBasis::IdentityRemap,
            rule_identifier: remap_rule,
            prior_subject: FactSubjectIdentity::OperationSite {
                block_id: 2,
                operation_id: 11,
            },
            prior_scope: FactValidityScope::BlockDominated(2),
            prior_evidence: remap_evidence,
        }]);
        let translated_fact_id = ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::RelationalOrderEquality,
            FactSubjectIdentity::OperationSite {
                block_id: 2,
                operation_id: 11,
            },
            FactValidityScope::PostOperation(11),
            remap_evidence,
            remap_steps,
            BoundaryDisposition::Translated {
                new_subject: FactSubjectIdentity::OperationSite {
                    block_id: 2,
                    operation_id: 911,
                },
                proof_rule: TranslationBasis::IdentityRemap,
            },
        );
        ledger.push_consumer_use(FactConsumerUse {
            fact_id: translated_fact_id,
            use_site: 911,
            use_scope: FactValidityScope::PostOperation(11),
            crossed_barrier_site: UNASSIGNED_SITE_ID,
            observed_subject: FactSubjectIdentity::OperationSite {
                block_id: 2,
                operation_id: 911,
            },
            observed_evidence: remap_evidence,
        });

        // 2: Translated (many-to-one carrier merge preserving leaf subject)
        let merged_set = ledger.push_multi_subject_set(&[
            FactSubjectIdentity::SsaValue(201),
            FactSubjectIdentity::SsaValue(202),
        ]);
        let merge_evidence = SupportingEvidenceKind::SealedObligation(sample_digest(9));
        let merge_steps = ledger.push_transform_steps(&[FactTransformStep {
            boundary,
            translation_basis: TranslationBasis::ManyToOneCarrierMerge,
            rule_identifier: merge_rule,
            prior_subject: FactSubjectIdentity::SsaValue(201),
            prior_scope: FactValidityScope::BlockDominated(3),
            prior_evidence: merge_evidence,
        }]);
        let merged_fact_id = ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::OperationSafetyObligation,
            FactSubjectIdentity::SsaValue(201),
            FactValidityScope::BlockDominated(3),
            merge_evidence,
            merge_steps,
            BoundaryDisposition::Translated {
                new_subject: FactSubjectIdentity::MultiSubject(merged_set),
                proof_rule: TranslationBasis::ManyToOneCarrierMerge,
            },
        );
        ledger.push_consumer_use(FactConsumerUse {
            fact_id: merged_fact_id,
            use_site: 610,
            use_scope: FactValidityScope::PostOperation(610),
            crossed_barrier_site: UNASSIGNED_SITE_ID,
            observed_subject: FactSubjectIdentity::SsaValue(201),
            observed_evidence: merge_evidence,
        });

        // 3: LegitimatelyInvalidated (with valid barrier; used strictly before barrier)
        let storage_evidence = SupportingEvidenceKind::CheckedStorageVersion(77);
        let invalidated_fact_id = ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::FieldPathStorageVersion,
            FactSubjectIdentity::ExactStorageVersion {
                storage_target_id: 300,
                storage_version: 4,
            },
            FactValidityScope::BlockDominated(5),
            storage_evidence,
            SliceSpan::EMPTY,
            BoundaryDisposition::LegitimatelyInvalidated {
                reason: InvalidationReason::AliasingWrite,
                barrier_site: 800,
            },
        );
        ledger.push_consumer_use(FactConsumerUse {
            fact_id: invalidated_fact_id,
            use_site: 799,
            use_scope: FactValidityScope::PostOperation(799),
            crossed_barrier_site: UNASSIGNED_SITE_ID,
            observed_subject: FactSubjectIdentity::ExactStorageVersion {
                storage_target_id: 300,
                storage_version: 4,
            },
            observed_evidence: storage_evidence,
        });

        // 4: Discharged (with valid witness)
        let branch_evidence = SupportingEvidenceKind::CheckedBranchGuard(12);
        ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::ControlFlowReachabilityRanking,
            FactSubjectIdentity::EdgeSite(12),
            FactValidityScope::BranchEdge(12),
            branch_evidence,
            SliceSpan::EMPTY,
            BoundaryDisposition::Discharged {
                reason: DischargeReason::CheckedConsumerSatisfied,
                witness_site: 1200,
            },
        );

        // 5: RetainedAsProvenance (with valid physical carrier)
        let carrier_evidence = SupportingEvidenceKind::SealedObligation(sample_digest(17));
        ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::OwnershipCleanup,
            FactSubjectIdentity::TerminatorSite(99),
            FactValidityScope::LoanLifetime(99),
            carrier_evidence,
            SliceSpan::EMPTY,
            BoundaryDisposition::RetainedAsProvenance {
                physical_carrier: 19,
            },
        );

        ledger.denominators = AccountingDenominators {
            supported_cases: 6,
            unsupported_cases: 1,
            unresolved_cases: 2,
            inapplicable_cases: 3,
        };
        ledger.telemetry = AccountingTelemetry {
            wall_ms: 14,
            peak_rss_kib: 65536,
            artifact_bytes: 8192,
            proof_searches: 11,
            proof_verifications: 6,
        };
        ledger
    }

    #[test]
    fn clean_boundary_ledger_passes_and_preserves_conservation() {
        let ledger = clean_multi_disposition_ledger();
        let report = validate_boundary_ledger(&ledger).expect("clean ledger should pass");
        assert!(report.is_accounting_clean());
        assert_eq!(report.facts_in, 6);
        assert_eq!(report.preserved, 1);
        assert_eq!(report.translated, 2);
        assert_eq!(report.legitimately_invalidated, 1);
        assert_eq!(report.discharged, 1);
        assert_eq!(report.retained_as_provenance, 1);
        assert_eq!(report.unexplained_loss, 0);
        assert_eq!(report.invalidated_reused_count, 0);
        assert_eq!(report.silent_substitution_count, 0);
        assert_eq!(report.facts_in, report.disposition_sum());
        assert_eq!(report.inventoried_families_total, 9);
        assert_eq!(report.inventoried_families_accounted, 6);
        assert_eq!(report.denominators.total_cases(), 12);
    }

    #[test]
    fn unexplained_loss_fails_closed() {
        let mut ledger = clean_multi_disposition_ledger();
        ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::SynchronizationEffect,
            FactSubjectIdentity::OperationSite {
                block_id: 9,
                operation_id: 44,
            },
            FactValidityScope::PostOperation(44),
            SupportingEvidenceKind::SealedObligation(sample_digest(21)),
            SliceSpan::EMPTY,
            BoundaryDisposition::UnexplainedLoss,
        );
        let errors = validate_boundary_ledger(&ledger).expect_err("unexplained loss must fail");
        assert!(
            errors.contains(&FactTransportValidationError::UnexplainedFactLoss {
                fact_id: 6,
                fact_family: FactFamily::SynchronizationEffect,
            })
        );
        let report = summarize_boundary_ledger(&ledger);
        assert_eq!(report.unexplained_loss, 1);
        assert!(!report.is_accounting_clean());
    }

    #[test]
    fn escape_hatch_sentinels_are_rejected() {
        let boundary = StageBoundary::new(
            FactOriginStage::NativeTargetLower04,
            FactOriginStage::NativeSelect05,
        );
        let mut ledger = FactBoundaryLedger::new(
            CompilerImplementation::Rust,
            boundary,
            7,
            FactFamily::ALL_MASK,
        );
        ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::ArithmeticRange,
            FactSubjectIdentity::SsaValue(1),
            FactValidityScope::MachineEntry,
            SupportingEvidenceKind::SealedObligation([0u8; 32]),
            SliceSpan::EMPTY,
            BoundaryDisposition::LegitimatelyInvalidated {
                reason: InvalidationReason::AliasingWrite,
                barrier_site: UNASSIGNED_SITE_ID,
            },
        );
        ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::ArithmeticRange,
            FactSubjectIdentity::SsaValue(2),
            FactValidityScope::MachineEntry,
            SupportingEvidenceKind::CheckedContractClause(UNASSIGNED_CARRIER_ID),
            SliceSpan::EMPTY,
            BoundaryDisposition::Discharged {
                reason: DischargeReason::IdentityFoldWitnessed,
                witness_site: UNASSIGNED_SITE_ID,
            },
        );
        ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::ArithmeticRange,
            FactSubjectIdentity::SsaValue(3),
            FactValidityScope::MachineEntry,
            SupportingEvidenceKind::CheckedBranchGuard(UNASSIGNED_SITE_ID),
            SliceSpan::EMPTY,
            BoundaryDisposition::RetainedAsProvenance {
                physical_carrier: UNASSIGNED_CARRIER_ID,
            },
        );

        let errors = validate_boundary_ledger(&ledger).expect_err("sentinels must fail");
        assert!(errors.contains(
            &FactTransportValidationError::InvalidSupportingEvidenceWitness {
                fact_id: 0,
                evidence_kind: SupportingEvidenceKind::SealedObligation([0u8; 32]),
            }
        ));
        assert!(
            errors.contains(&FactTransportValidationError::MissingInvalidationBarrier {
                fact_id: 0,
                reason: InvalidationReason::AliasingWrite,
            })
        );
        assert!(
            errors.contains(&FactTransportValidationError::MissingDischargeWitness {
                fact_id: 1,
                reason: DischargeReason::IdentityFoldWitnessed,
            })
        );
        assert!(
            errors.contains(&FactTransportValidationError::MissingPhysicalCarrier { fact_id: 2 })
        );
    }

    #[test]
    fn kernel_proof_digest_and_obligation_verdict_reject_sentinels() {
        assert!(SupportingEvidenceKind::KernelProofDigest(sample_digest(3)).has_valid_witness());
        assert!(!SupportingEvidenceKind::KernelProofDigest([0u8; 32]).has_valid_witness());
        assert!(SupportingEvidenceKind::CheckedObligationVerdict(4).has_valid_witness());
        assert!(
            !SupportingEvidenceKind::CheckedObligationVerdict(UNASSIGNED_SITE_ID)
                .has_valid_witness()
        );
        assert_ne!(
            SupportingEvidenceKind::KernelProofDigest(sample_digest(3)),
            SupportingEvidenceKind::SealedObligation(sample_digest(3)),
            "an unsealed kernel proof must never be labelled as a PSIOEVD seal"
        );
    }

    #[test]
    fn stale_fact_reuse_across_barrier_and_dead_site_reuse_are_rejected() {
        let mut ledger = clean_multi_disposition_ledger();
        // Fact 3 is invalidated at barrier_site = 800. Reusing at 800 must fail.
        ledger.push_consumer_use(FactConsumerUse {
            fact_id: 3,
            use_site: 800,
            use_scope: FactValidityScope::PostOperation(800),
            crossed_barrier_site: UNASSIGNED_SITE_ID,
            observed_subject: FactSubjectIdentity::ExactStorageVersion {
                storage_target_id: 300,
                storage_version: 4,
            },
            observed_evidence: SupportingEvidenceKind::CheckedStorageVersion(77),
        });
        // Explicit crossed barrier on a preserved fact must also fail.
        ledger.push_consumer_use(FactConsumerUse {
            fact_id: 0,
            use_site: 510,
            use_scope: FactValidityScope::BlockDominated(7),
            crossed_barrier_site: 505,
            observed_subject: FactSubjectIdentity::SsaValue(101),
            observed_evidence: SupportingEvidenceKind::CheckedContractClause(0),
        });
        // Dead-site discharge reused must fail.
        let dead_fact_id = ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::DataDomainInvariantWindow,
            FactSubjectIdentity::OperationSite {
                block_id: 4,
                operation_id: 88,
            },
            FactValidityScope::InvariantWindow(88),
            SupportingEvidenceKind::SealedObligation(sample_digest(31)),
            SliceSpan::EMPTY,
            BoundaryDisposition::Discharged {
                reason: DischargeReason::ProvenDeadSiteEliminated,
                witness_site: 88,
            },
        );
        ledger.push_consumer_use(FactConsumerUse {
            fact_id: dead_fact_id,
            use_site: 89,
            use_scope: FactValidityScope::InvariantWindow(88),
            crossed_barrier_site: UNASSIGNED_SITE_ID,
            observed_subject: FactSubjectIdentity::OperationSite {
                block_id: 4,
                operation_id: 88,
            },
            observed_evidence: SupportingEvidenceKind::SealedObligation(sample_digest(31)),
        });

        let errors = validate_boundary_ledger(&ledger).expect_err("stale/dead reuse must fail");
        assert!(errors.contains(
            &FactTransportValidationError::StaleFactReusedAcrossBarrier {
                fact_id: 3,
                barrier_site: 800,
                use_site: 800,
            }
        ));
        assert!(errors.contains(
            &FactTransportValidationError::StaleFactReusedAcrossBarrier {
                fact_id: 0,
                barrier_site: 505,
                use_site: 510,
            }
        ));
        assert!(
            errors.contains(&FactTransportValidationError::DeadDischargedFactReused {
                fact_id: dead_fact_id,
                witness_site: 88,
                use_site: 89,
            })
        );
        let summary = summarize_boundary_ledger(&ledger);
        assert_eq!(summary.invalidated_reused_count, 3);
        assert!(!summary.is_accounting_clean());
    }

    #[test]
    fn silent_subject_evidence_and_scope_widening_are_rejected() {
        let boundary = StageBoundary::new(
            FactOriginStage::NativeTargetLower04,
            FactOriginStage::NativeSelect05,
        );
        let mut ledger = FactBoundaryLedger::new(
            CompilerImplementation::Rust,
            boundary,
            9,
            FactFamily::ALL_MASK,
        );
        let rule_id = ledger.intern_rule_name("bad_rewrite");

        // 0: Preserved with changed subject in transform history + swapped evidence + scope widening.
        let steps_0 = ledger.push_transform_steps(&[FactTransformStep {
            boundary,
            translation_basis: TranslationBasis::ExactOperationPreservation,
            rule_identifier: rule_id,
            prior_subject: FactSubjectIdentity::SsaValue(10),
            prior_scope: FactValidityScope::BranchEdge(5),
            prior_evidence: SupportingEvidenceKind::SealedObligation(sample_digest(1)),
        }]);
        ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::OperationSafetyObligation,
            FactSubjectIdentity::SsaValue(11),
            FactValidityScope::MachineEntry,
            SupportingEvidenceKind::SealedObligation(sample_digest(2)),
            steps_0,
            BoundaryDisposition::Preserved,
        );

        // 1: Translated without history.
        ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::ArithmeticRange,
            FactSubjectIdentity::SsaValue(20),
            FactValidityScope::MachineEntry,
            SupportingEvidenceKind::CheckedContractClause(1),
            SliceSpan::EMPTY,
            BoundaryDisposition::Translated {
                new_subject: FactSubjectIdentity::SsaValue(21),
                proof_rule: TranslationBasis::IdentityRemap,
            },
        );

        // 2: ManyToOneCarrierMerge that drops leaf SsaValue(30).
        let dropped_set = ledger.push_multi_subject_set(&[FactSubjectIdentity::SsaValue(31)]);
        let steps_2 = ledger.push_transform_steps(&[FactTransformStep {
            boundary,
            translation_basis: TranslationBasis::ManyToOneCarrierMerge,
            rule_identifier: rule_id,
            prior_subject: FactSubjectIdentity::SsaValue(30),
            prior_scope: FactValidityScope::BlockDominated(1),
            prior_evidence: SupportingEvidenceKind::SealedObligation(sample_digest(4)),
        }]);
        ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::OperationSafetyObligation,
            FactSubjectIdentity::SsaValue(30),
            FactValidityScope::BlockDominated(1),
            SupportingEvidenceKind::SealedObligation(sample_digest(4)),
            steps_2,
            BoundaryDisposition::Translated {
                new_subject: FactSubjectIdentity::MultiSubject(dropped_set),
                proof_rule: TranslationBasis::ManyToOneCarrierMerge,
            },
        );

        let errors = validate_boundary_ledger(&ledger).expect_err("substitutions must fail");
        assert!(
            errors.contains(&FactTransportValidationError::InvalidScopeWidening {
                fact_id: 0,
                prior_scope: FactValidityScope::BranchEdge(5),
                widened_scope: FactValidityScope::MachineEntry,
            })
        );
        assert!(
            errors.contains(&FactTransportValidationError::SilentEvidenceSubstitution {
                fact_id: 0,
                prior_evidence: SupportingEvidenceKind::SealedObligation(sample_digest(1)),
                current_evidence: SupportingEvidenceKind::SealedObligation(sample_digest(2)),
            })
        );
        assert!(
            errors.contains(&FactTransportValidationError::SilentSubjectSubstitution {
                fact_id: 0,
                expected_subject: FactSubjectIdentity::SsaValue(10),
                observed_subject: FactSubjectIdentity::SsaValue(11),
            })
        );
        assert!(
            errors.contains(&FactTransportValidationError::MissingTranslationHistory {
                fact_id: 1,
                proof_rule: TranslationBasis::IdentityRemap,
            })
        );
        assert!(
            errors.contains(&FactTransportValidationError::SilentSubjectSubstitution {
                fact_id: 2,
                expected_subject: FactSubjectIdentity::SsaValue(30),
                observed_subject: FactSubjectIdentity::MultiSubject(dropped_set),
            })
        );
        let summary = summarize_boundary_ledger(&ledger);
        assert_eq!(summary.silent_substitution_count, 3);
    }

    #[test]
    fn firewall_a_and_firewall_c_are_enforced() {
        let forward_firewall_a = FactBoundaryLedger::new(
            CompilerImplementation::Rust,
            StageBoundary::new(FactOriginStage::SourceCheck06, FactOriginStage::PsiOptimize),
            1,
            FactFamily::ALL_MASK,
        );
        let forward_errors = validate_boundary_ledger(&forward_firewall_a)
            .expect_err("SourceCheck06 -> PsiOptimize violates Firewall A");
        assert!(
            forward_errors.contains(&FactTransportValidationError::FirewallAViolation {
                boundary: StageBoundary::new(
                    FactOriginStage::SourceCheck06,
                    FactOriginStage::PsiOptimize,
                ),
            })
        );

        let reverse_firewall_a = FactBoundaryLedger::new(
            CompilerImplementation::Rust,
            StageBoundary::new(FactOriginStage::PsiOptimize, FactOriginStage::SourceCheck06),
            1,
            FactFamily::ALL_MASK,
        );
        let reverse_errors = validate_boundary_ledger(&reverse_firewall_a)
            .expect_err("PsiOptimize -> SourceCheck06 violates Firewall A");
        assert!(
            reverse_errors.contains(&FactTransportValidationError::FirewallAViolation {
                boundary: StageBoundary::new(
                    FactOriginStage::PsiOptimize,
                    FactOriginStage::SourceCheck06,
                ),
            })
        );

        let mut firewall_c_ledger = FactBoundaryLedger::new(
            CompilerImplementation::Rust,
            StageBoundary::new(
                FactOriginStage::PsiPublish07,
                FactOriginStage::NativeAdmit00,
            ),
            1,
            FactFamily::ALL_MASK,
        );
        firewall_c_ledger.push_fact(
            FactOriginStage::PsiPublish07,
            FactFamily::ArithmeticRange,
            FactSubjectIdentity::SsaValue(5),
            FactValidityScope::MachineEntry,
            SupportingEvidenceKind::TargetSpecificDerivation(3),
            SliceSpan::EMPTY,
            BoundaryDisposition::Preserved,
        );
        let firewall_c_errors = validate_boundary_ledger(&firewall_c_ledger).expect_err(
            "target-specific derivation in target-independent stage violates Firewall C",
        );
        assert!(firewall_c_errors.contains(
            &FactTransportValidationError::TargetSpecificEvidenceLeak {
                fact_id: 0,
                origin_stage: FactOriginStage::PsiPublish07,
                evidence_kind: SupportingEvidenceKind::TargetSpecificDerivation(3),
            }
        ));
    }

    #[test]
    fn multi_subject_bounds_nesting_and_duplicates_are_rejected() {
        let boundary = StageBoundary::new(
            FactOriginStage::NativeTargetLower04,
            FactOriginStage::NativeSelect05,
        );
        let mut ledger = FactBoundaryLedger::new(
            CompilerImplementation::Rust,
            boundary,
            5,
            FactFamily::ALL_MASK,
        );
        // Out-of-bounds overflow set
        ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::ArithmeticRange,
            FactSubjectIdentity::MultiSubject(MultiSubjectSet::new(u32::MAX, 2)),
            FactValidityScope::MachineEntry,
            SupportingEvidenceKind::CheckedContractClause(0),
            SliceSpan::EMPTY,
            BoundaryDisposition::Preserved,
        );
        // Empty set
        ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::ArithmeticRange,
            FactSubjectIdentity::MultiSubject(MultiSubjectSet::new(0, 0)),
            FactValidityScope::MachineEntry,
            SupportingEvidenceKind::CheckedContractClause(1),
            SliceSpan::EMPTY,
            BoundaryDisposition::Preserved,
        );
        // Nested MultiSubject + duplicate leaves
        let inner = ledger.push_multi_subject_set(&[FactSubjectIdentity::SsaValue(1)]);
        let bad_set = ledger.push_multi_subject_set(&[
            FactSubjectIdentity::MultiSubject(inner),
            FactSubjectIdentity::SsaValue(2),
            FactSubjectIdentity::SsaValue(2),
        ]);
        ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::ArithmeticRange,
            FactSubjectIdentity::MultiSubject(bad_set),
            FactValidityScope::MachineEntry,
            SupportingEvidenceKind::CheckedContractClause(2),
            SliceSpan::EMPTY,
            BoundaryDisposition::Preserved,
        );

        let errors = validate_boundary_ledger(&ledger).expect_err("invalid sets must fail");
        assert!(
            errors.contains(&FactTransportValidationError::InvalidMultiSubjectSet {
                fact_id: 0,
                offset: u32::MAX,
                count: 2,
                arena_length: 4,
            })
        );
        assert!(
            errors.contains(&FactTransportValidationError::InvalidMultiSubjectSet {
                fact_id: 1,
                offset: 0,
                count: 0,
                arena_length: 4,
            })
        );
        assert!(
            errors.contains(&FactTransportValidationError::NestedMultiSubjectSet {
                fact_id: 2,
                member_index: 0,
            })
        );
        assert!(
            errors.contains(&FactTransportValidationError::DuplicateMultiSubjectMember {
                fact_id: 2,
                duplicate_subject: FactSubjectIdentity::SsaValue(2),
            })
        );
    }

    #[test]
    fn target_lowering_legalization_permits_explicit_evidence_transition() {
        let boundary = StageBoundary::new(
            FactOriginStage::NativeAdmit00,
            FactOriginStage::NativeTargetLower04,
        );
        let mut ledger = FactBoundaryLedger::new(
            CompilerImplementation::Rust,
            boundary,
            12,
            FactFamily::ArithmeticRange.bit_mask(),
        );
        let rule_id = ledger.intern_rule_name("abi_width_legalize");
        let steps = ledger.push_transform_steps(&[FactTransformStep {
            boundary,
            translation_basis: TranslationBasis::TargetLoweringLegalization,
            rule_identifier: rule_id,
            prior_subject: FactSubjectIdentity::SsaValue(4),
            prior_scope: FactValidityScope::MachineEntry,
            prior_evidence: SupportingEvidenceKind::CheckedContractClause(0),
        }]);
        ledger.push_fact(
            FactOriginStage::NativeTargetLower04,
            FactFamily::ArithmeticRange,
            FactSubjectIdentity::SsaValue(4),
            FactValidityScope::MachineEntry,
            SupportingEvidenceKind::TargetSpecificDerivation(7),
            steps,
            BoundaryDisposition::Translated {
                new_subject: FactSubjectIdentity::SsaValue(40),
                proof_rule: TranslationBasis::TargetLoweringLegalization,
            },
        );
        let report = validate_boundary_ledger(&ledger)
            .expect("explicit target lowering legalization into native stage should pass");
        assert!(report.is_accounting_clean());
    }

    #[test]
    fn canonical_report_line_round_trips_losslessly_and_validates_masks() {
        let ledger = clean_multi_disposition_ledger();
        let report = validate_boundary_ledger(&ledger).expect("clean ledger");
        let rendered = report.render_canonical_line();
        let parsed = FactBoundaryAccountingReport::parse_canonical_line(&rendered)
            .expect("canonical report line should round-trip losslessly");
        assert_eq!(parsed, report);
        assert_eq!(parsed.denominators.unsupported_cases, 1);
        assert_eq!(parsed.denominators.unresolved_cases, 2);
        assert_eq!(parsed.denominators.inapplicable_cases, 3);

        // Tampering with mask/count consistency must fail parsing.
        let tampered = rendered.replace(
            "inventoried_families_total=9",
            "inventoried_families_total=8",
        );
        assert!(matches!(
            FactBoundaryAccountingReport::parse_canonical_line(&tampered),
            Err(FactReportParseError::InconsistentFamilyMask { .. })
        ));
    }

    #[test]
    fn record_storage_round_trips_fact_boundary_ledger() {
        let ledger = clean_multi_disposition_ledger();
        let limits = record_storage::RecordLimits::default();
        let encoded =
            record_storage::encode(&ledger, limits).expect("record storage encode should succeed");
        let decoded: FactBoundaryLedger =
            record_storage::decode(&encoded, limits).expect("record storage decode should succeed");
        assert_eq!(decoded, ledger);
    }

    #[test]
    fn backward_boundary_invalid_mask_misaligned_id_and_mismatches_are_rejected() {
        let backward_boundary = StageBoundary::new(
            FactOriginStage::NativeSelect05,
            FactOriginStage::NativeTargetLower04,
        );
        let mut ledger = FactBoundaryLedger::new(
            CompilerImplementation::Rust,
            backward_boundary,
            3,
            FactFamily::ALL_MASK | (1u16 << 12),
        );
        let rule_id = ledger.intern_rule_name("wrong_basis_rule");
        let steps = ledger.push_transform_steps(&[FactTransformStep {
            boundary: StageBoundary::new(
                FactOriginStage::NativeTargetLower04,
                FactOriginStage::NativeSelect05,
            ),
            translation_basis: TranslationBasis::IdentityRemap,
            rule_identifier: rule_id,
            prior_subject: FactSubjectIdentity::SsaValue(1),
            prior_scope: FactValidityScope::MachineEntry,
            prior_evidence: SupportingEvidenceKind::CheckedContractClause(0),
        }]);
        ledger.facts.push(TrackedSemanticFact {
            fact_id: 99,
            origin_stage: FactOriginStage::SourceCheck06,
            fact_family: FactFamily::ArithmeticRange,
            subject: FactSubjectIdentity::SsaValue(1),
            validity_scope: FactValidityScope::MachineEntry,
            evidence_kind: SupportingEvidenceKind::CheckedContractClause(0),
            transform_history: steps,
            disposition: BoundaryDisposition::Translated {
                new_subject: FactSubjectIdentity::SsaValue(2),
                proof_rule: TranslationBasis::ContractProvenanceProjection,
            },
        });
        ledger.push_consumer_use(FactConsumerUse {
            fact_id: 42,
            use_site: 10,
            use_scope: FactValidityScope::MachineEntry,
            crossed_barrier_site: UNASSIGNED_SITE_ID,
            observed_subject: FactSubjectIdentity::SsaValue(2),
            observed_evidence: SupportingEvidenceKind::CheckedContractClause(0),
        });

        let errors = validate_boundary_ledger(&ledger).expect_err("malformed ledger must fail");
        assert!(
            errors.contains(&FactTransportValidationError::BackwardStageBoundary {
                boundary: backward_boundary,
            })
        );
        assert!(
            errors.contains(&FactTransportValidationError::InvalidFamilyMask {
                mask: FactFamily::ALL_MASK | (1u16 << 12),
            })
        );
        assert!(
            errors.contains(&FactTransportValidationError::MisalignedFactId {
                expected_fact_id: 0,
                found_fact_id: 99,
            })
        );
        assert!(
            errors.contains(&FactTransportValidationError::TranslationHistoryMismatch {
                fact_id: 99,
                expected_basis: TranslationBasis::ContractProvenanceProjection,
                recorded_basis: TranslationBasis::IdentityRemap,
            })
        );
        assert!(errors.contains(
            &FactTransportValidationError::InvalidConsumerFactReference {
                use_index: 0,
                fact_id: 42,
                facts_length: 1,
            }
        ));
    }

    #[test]
    fn merge_same_boundary_accumulates_counts_and_rejects_mismatched_boundaries() {
        let first_report =
            validate_boundary_ledger(&clean_multi_disposition_ledger()).expect("first report");
        let mut merged = first_report;
        let mut second_report = first_report;
        second_report.telemetry.peak_rss_kib = 131_072;
        merged
            .merge_same_boundary(&second_report)
            .expect("same boundary should merge");
        assert_eq!(merged.facts_in, 12);
        assert_eq!(merged.preserved, 2);
        assert_eq!(merged.translated, 4);
        assert_eq!(merged.telemetry.wall_ms, 28);
        assert_eq!(merged.telemetry.peak_rss_kib, 131_072);
        assert_eq!(merged.denominators.total_cases(), 24);
        assert!(merged.is_accounting_clean());

        let mut other_boundary = first_report;
        other_boundary.boundary = StageBoundary::new(
            FactOriginStage::NativeAdmit00,
            FactOriginStage::NativeTargetLower04,
        );
        assert!(matches!(
            merged.merge_same_boundary(&other_boundary),
            Err(FactReportParseError::BoundaryMismatch { .. })
        ));
    }

    #[test]
    fn firewall_a_rejects_all_psi_optimize_boundaries_origins_and_future_origins() {
        for forbidden_boundary in [
            StageBoundary::new(FactOriginStage::PsiOptimize, FactOriginStage::PsiPublish07),
            StageBoundary::new(FactOriginStage::PsiOptimize, FactOriginStage::NativeAdmit00),
            StageBoundary::new(FactOriginStage::PsiOptimize, FactOriginStage::PsiOptimize),
        ] {
            assert!(forbidden_boundary.violates_firewall_a());
            let ledger = FactBoundaryLedger::new(
                CompilerImplementation::Rust,
                forbidden_boundary,
                1,
                FactFamily::ALL_MASK,
            );
            let errors = validate_boundary_ledger(&ledger)
                .expect_err("any boundary touching PsiOptimize must fail Firewall A");
            assert!(
                errors.contains(&FactTransportValidationError::FirewallAViolation {
                    boundary: forbidden_boundary,
                })
            );
        }

        let boundary = StageBoundary::new(
            FactOriginStage::PsiPublish07,
            FactOriginStage::NativeAdmit00,
        );
        let mut origin_ledger = FactBoundaryLedger::new(
            CompilerImplementation::Rust,
            boundary,
            2,
            FactFamily::ArithmeticRange.bit_mask(),
        );
        origin_ledger.push_fact(
            FactOriginStage::PsiOptimize,
            FactFamily::ArithmeticRange,
            FactSubjectIdentity::SsaValue(1),
            FactValidityScope::MachineEntry,
            SupportingEvidenceKind::CheckedContractClause(0),
            SliceSpan::EMPTY,
            BoundaryDisposition::Preserved,
        );
        origin_ledger.push_fact(
            FactOriginStage::NativeEmit11,
            FactFamily::ArithmeticRange,
            FactSubjectIdentity::SsaValue(2),
            FactValidityScope::MachineEntry,
            SupportingEvidenceKind::CheckedContractClause(1),
            SliceSpan::EMPTY,
            BoundaryDisposition::Preserved,
        );
        let errors =
            validate_boundary_ledger(&origin_ledger).expect_err("invalid origin stages must fail");
        assert!(
            errors.contains(&FactTransportValidationError::FirewallAViolation {
                boundary: StageBoundary::new(
                    FactOriginStage::PsiOptimize,
                    FactOriginStage::NativeAdmit00,
                ),
            })
        );
        assert!(
            errors.contains(&FactTransportValidationError::BackwardStageBoundary {
                boundary: StageBoundary::new(
                    FactOriginStage::NativeEmit11,
                    FactOriginStage::NativeAdmit00,
                ),
            })
        );
    }

    #[test]
    fn target_lowering_legalization_blocks_evidence_swaps_preserved_and_target_independent() {
        let native_boundary = StageBoundary::new(
            FactOriginStage::NativeAdmit00,
            FactOriginStage::NativeTargetLower04,
        );
        let mut ledger = FactBoundaryLedger::new(
            CompilerImplementation::Rust,
            native_boundary,
            10,
            FactFamily::ArithmeticRange.bit_mask(),
        );
        let rule_id = ledger.intern_rule_name("legalize_rule");

        // Fact 0: TargetLoweringLegalization swapping target-independent SealedObligation A -> B.
        let swap_steps = ledger.push_transform_steps(&[FactTransformStep {
            boundary: native_boundary,
            translation_basis: TranslationBasis::TargetLoweringLegalization,
            rule_identifier: rule_id,
            prior_subject: FactSubjectIdentity::SsaValue(1),
            prior_scope: FactValidityScope::MachineEntry,
            prior_evidence: SupportingEvidenceKind::SealedObligation(sample_digest(1)),
        }]);
        ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::ArithmeticRange,
            FactSubjectIdentity::SsaValue(1),
            FactValidityScope::MachineEntry,
            SupportingEvidenceKind::SealedObligation(sample_digest(2)),
            swap_steps,
            BoundaryDisposition::Translated {
                new_subject: FactSubjectIdentity::SsaValue(11),
                proof_rule: TranslationBasis::TargetLoweringLegalization,
            },
        );

        // Fact 1: Preserved + TargetLoweringLegalization swapping evidence.
        let preserved_swap_steps = ledger.push_transform_steps(&[FactTransformStep {
            boundary: native_boundary,
            translation_basis: TranslationBasis::TargetLoweringLegalization,
            rule_identifier: rule_id,
            prior_subject: FactSubjectIdentity::SsaValue(2),
            prior_scope: FactValidityScope::MachineEntry,
            prior_evidence: SupportingEvidenceKind::CheckedContractClause(0),
        }]);
        ledger.push_fact(
            FactOriginStage::NativeTargetLower04,
            FactFamily::ArithmeticRange,
            FactSubjectIdentity::SsaValue(2),
            FactValidityScope::MachineEntry,
            SupportingEvidenceKind::TargetSpecificDerivation(7),
            preserved_swap_steps,
            BoundaryDisposition::Preserved,
        );

        // Fact 2: Preserved TargetSpecificDerivation across target-independent from_stage.
        ledger.push_fact(
            FactOriginStage::NativeTargetLower04,
            FactFamily::ArithmeticRange,
            FactSubjectIdentity::SsaValue(3),
            FactValidityScope::MachineEntry,
            SupportingEvidenceKind::TargetSpecificDerivation(9),
            SliceSpan::EMPTY,
            BoundaryDisposition::Preserved,
        );

        let errors = validate_boundary_ledger(&ledger).expect_err("legalization bypass must fail");
        assert!(
            errors.contains(&FactTransportValidationError::SilentEvidenceSubstitution {
                fact_id: 0,
                prior_evidence: SupportingEvidenceKind::SealedObligation(sample_digest(1)),
                current_evidence: SupportingEvidenceKind::SealedObligation(sample_digest(2)),
            })
        );
        assert!(
            errors.contains(&FactTransportValidationError::SilentEvidenceSubstitution {
                fact_id: 1,
                prior_evidence: SupportingEvidenceKind::CheckedContractClause(0),
                current_evidence: SupportingEvidenceKind::TargetSpecificDerivation(7),
            })
        );
        assert!(errors.contains(
            &FactTransportValidationError::InvalidTargetLoweringLegalization {
                fact_id: 1,
                boundary: native_boundary,
            }
        ));
        assert!(
            errors.contains(&FactTransportValidationError::TargetSpecificEvidenceLeak {
                fact_id: 2,
                origin_stage: FactOriginStage::NativeAdmit00,
                evidence_kind: SupportingEvidenceKind::TargetSpecificDerivation(9),
            })
        );

        // TargetLoweringLegalization on target-independent boundary must fail even with same evidence.
        let portable_boundary = StageBoundary::new(
            FactOriginStage::SourceCheck06,
            FactOriginStage::PsiPublish07,
        );
        let mut portable_ledger = FactBoundaryLedger::new(
            CompilerImplementation::Rust,
            portable_boundary,
            11,
            FactFamily::ArithmeticRange.bit_mask(),
        );
        let portable_rule = portable_ledger.intern_rule_name("bad_portable_legalize");
        let portable_steps = portable_ledger.push_transform_steps(&[FactTransformStep {
            boundary: portable_boundary,
            translation_basis: TranslationBasis::TargetLoweringLegalization,
            rule_identifier: portable_rule,
            prior_subject: FactSubjectIdentity::SsaValue(4),
            prior_scope: FactValidityScope::MachineEntry,
            prior_evidence: SupportingEvidenceKind::CheckedContractClause(0),
        }]);
        portable_ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::ArithmeticRange,
            FactSubjectIdentity::SsaValue(4),
            FactValidityScope::MachineEntry,
            SupportingEvidenceKind::CheckedContractClause(0),
            portable_steps,
            BoundaryDisposition::Translated {
                new_subject: FactSubjectIdentity::SsaValue(14),
                proof_rule: TranslationBasis::TargetLoweringLegalization,
            },
        );
        let portable_errors = validate_boundary_ledger(&portable_ledger)
            .expect_err("TargetLoweringLegalization on target-independent stage must fail");
        assert!(portable_errors.contains(
            &FactTransportValidationError::InvalidTargetLoweringLegalization {
                fact_id: 0,
                boundary: portable_boundary,
            }
        ));
    }

    #[test]
    fn multi_step_history_continuity_dedup_and_retained_provenance_are_enforced() {
        let boundary = StageBoundary::new(
            FactOriginStage::NativeTargetLower04,
            FactOriginStage::NativeSelect05,
        );
        let mut ledger = FactBoundaryLedger::new(
            CompilerImplementation::Rust,
            boundary,
            20,
            FactFamily::OperationSafetyObligation.bit_mask(),
        );
        let rule_id = ledger.intern_rule_name("multi_step_rule");
        let evidence_a = SupportingEvidenceKind::SealedObligation(sample_digest(11));
        let evidence_b = SupportingEvidenceKind::SealedObligation(sample_digest(12));

        // Fact 0: 2-step chain dropping SsaValue(10), masked BranchEdge->MachineEntry->BranchEdge,
        // out-of-order step boundaries, mismatched final boundary, and intermediate evidence swap.
        let merged_only_twenty = ledger.push_multi_subject_set(&[
            FactSubjectIdentity::SsaValue(20),
            FactSubjectIdentity::SsaValue(30),
        ]);
        let bad_chain = ledger.push_transform_steps(&[
            FactTransformStep {
                boundary: StageBoundary::new(
                    FactOriginStage::NativeAllocate07,
                    FactOriginStage::NativeEmit11,
                ),
                translation_basis: TranslationBasis::ManyToOneCarrierMerge,
                rule_identifier: rule_id,
                prior_subject: FactSubjectIdentity::SsaValue(10),
                prior_scope: FactValidityScope::BranchEdge(5),
                prior_evidence: evidence_a,
            },
            FactTransformStep {
                boundary: StageBoundary::new(
                    FactOriginStage::SourceCheck06,
                    FactOriginStage::PsiPublish07,
                ),
                translation_basis: TranslationBasis::ManyToOneCarrierMerge,
                rule_identifier: rule_id,
                prior_subject: FactSubjectIdentity::SsaValue(20),
                prior_scope: FactValidityScope::MachineEntry,
                prior_evidence: evidence_b,
            },
        ]);
        ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::OperationSafetyObligation,
            FactSubjectIdentity::SsaValue(20),
            FactValidityScope::BranchEdge(5),
            evidence_b,
            bad_chain,
            BoundaryDisposition::Translated {
                new_subject: FactSubjectIdentity::MultiSubject(merged_only_twenty),
                proof_rule: TranslationBasis::ManyToOneCarrierMerge,
            },
        );

        // Fact 1: RetainedAsProvenance with mismatched prior_subject.
        let retained_steps = ledger.push_transform_steps(&[FactTransformStep {
            boundary,
            translation_basis: TranslationBasis::IdentityRemap,
            rule_identifier: rule_id,
            prior_subject: FactSubjectIdentity::SsaValue(10),
            prior_scope: FactValidityScope::MachineEntry,
            prior_evidence: evidence_a,
        }]);
        ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::OperationSafetyObligation,
            FactSubjectIdentity::SsaValue(999),
            FactValidityScope::MachineEntry,
            evidence_a,
            retained_steps,
            BoundaryDisposition::RetainedAsProvenance {
                physical_carrier: 5,
            },
        );

        let errors = validate_boundary_ledger(&ledger).expect_err("multi-step violations fail");
        assert!(
            errors.contains(&FactTransportValidationError::InvalidScopeWidening {
                fact_id: 0,
                prior_scope: FactValidityScope::BranchEdge(5),
                widened_scope: FactValidityScope::MachineEntry,
            })
        );
        assert!(
            errors.contains(&FactTransportValidationError::SilentEvidenceSubstitution {
                fact_id: 0,
                prior_evidence: evidence_a,
                current_evidence: evidence_b,
            })
        );
        assert!(
            errors.contains(&FactTransportValidationError::TranslationBoundaryMismatch {
                fact_id: 0,
                expected_boundary: boundary,
                recorded_boundary: StageBoundary::new(
                    FactOriginStage::SourceCheck06,
                    FactOriginStage::PsiPublish07,
                ),
            })
        );
        assert!(
            errors.contains(&FactTransportValidationError::SilentSubjectSubstitution {
                fact_id: 0,
                expected_subject: FactSubjectIdentity::SsaValue(10),
                observed_subject: FactSubjectIdentity::MultiSubject(merged_only_twenty),
            })
        );
        assert!(
            errors.contains(&FactTransportValidationError::SilentSubjectSubstitution {
                fact_id: 1,
                expected_subject: FactSubjectIdentity::SsaValue(10),
                observed_subject: FactSubjectIdentity::SsaValue(999),
            })
        );

        // Dropping a leaf from a prior MultiSubject under ManyToOneCarrierMerge must count once.
        let mut dedup_ledger = FactBoundaryLedger::new(
            CompilerImplementation::Rust,
            boundary,
            21,
            FactFamily::OperationSafetyObligation.bit_mask(),
        );
        let dedup_rule = dedup_ledger.intern_rule_name("merge_drop_once");
        let prior_pair = dedup_ledger.push_multi_subject_set(&[
            FactSubjectIdentity::SsaValue(30),
            FactSubjectIdentity::SsaValue(31),
        ]);
        let shrunken_single =
            dedup_ledger.push_multi_subject_set(&[FactSubjectIdentity::SsaValue(31)]);
        let dedup_steps = dedup_ledger.push_transform_steps(&[FactTransformStep {
            boundary,
            translation_basis: TranslationBasis::ManyToOneCarrierMerge,
            rule_identifier: dedup_rule,
            prior_subject: FactSubjectIdentity::MultiSubject(prior_pair),
            prior_scope: FactValidityScope::MachineEntry,
            prior_evidence: evidence_a,
        }]);
        dedup_ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::OperationSafetyObligation,
            FactSubjectIdentity::MultiSubject(prior_pair),
            FactValidityScope::MachineEntry,
            evidence_a,
            dedup_steps,
            BoundaryDisposition::Translated {
                new_subject: FactSubjectIdentity::MultiSubject(shrunken_single),
                proof_rule: TranslationBasis::ManyToOneCarrierMerge,
            },
        );
        let dedup_errors =
            validate_boundary_ledger(&dedup_ledger).expect_err("shrunken multi-subject must fail");
        let subject_error_count = dedup_errors
            .iter()
            .filter(|error| {
                matches!(
                    error,
                    FactTransportValidationError::SilentSubjectSubstitution { .. }
                )
            })
            .count();
        assert_eq!(subject_error_count, 1);
        assert_eq!(
            summarize_boundary_ledger(&dedup_ledger).silent_substitution_count,
            1
        );
    }

    #[test]
    fn block_dominated_to_loop_invariant_and_unassigned_use_site_and_missing_barrier_reuse_fail() {
        assert!(
            FactValidityScope::BlockDominated(7).widens_to(FactValidityScope::LoopInvariant(7))
        );
        assert!(
            !FactSubjectIdentity::MultiSubject(MultiSubjectSet::new(u32::MAX, 1))
                .is_valid_coordinate()
        );

        let boundary = StageBoundary::new(
            FactOriginStage::NativeTargetLower04,
            FactOriginStage::NativeSelect05,
        );
        let mut ledger = FactBoundaryLedger::new(
            CompilerImplementation::Rust,
            boundary,
            30,
            FactFamily::ArithmeticRange.bit_mask(),
        );
        let evidence = SupportingEvidenceKind::CheckedContractClause(0);
        let preserved_fact_id = ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::ArithmeticRange,
            FactSubjectIdentity::SsaValue(1),
            FactValidityScope::BlockDominated(7),
            evidence,
            SliceSpan::EMPTY,
            BoundaryDisposition::Preserved,
        );
        ledger.push_consumer_use(FactConsumerUse {
            fact_id: preserved_fact_id,
            use_site: UNASSIGNED_SITE_ID,
            use_scope: FactValidityScope::LoopInvariant(7),
            crossed_barrier_site: UNASSIGNED_SITE_ID,
            observed_subject: FactSubjectIdentity::SsaValue(1),
            observed_evidence: evidence,
        });

        let missing_barrier_fact_id = ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::ArithmeticRange,
            FactSubjectIdentity::SsaValue(2),
            FactValidityScope::MachineEntry,
            evidence,
            SliceSpan::EMPTY,
            BoundaryDisposition::LegitimatelyInvalidated {
                reason: InvalidationReason::AliasingWrite,
                barrier_site: UNASSIGNED_SITE_ID,
            },
        );
        ledger.push_consumer_use(FactConsumerUse {
            fact_id: missing_barrier_fact_id,
            use_site: 10,
            use_scope: FactValidityScope::MachineEntry,
            crossed_barrier_site: UNASSIGNED_SITE_ID,
            observed_subject: FactSubjectIdentity::SsaValue(2),
            observed_evidence: evidence,
        });

        let errors = validate_boundary_ledger(&ledger).expect_err("scope/sentinel/barrier fail");
        assert!(
            errors.contains(&FactTransportValidationError::InvalidConsumerUseSite {
                use_index: 0,
                fact_id: preserved_fact_id,
                use_site: UNASSIGNED_SITE_ID,
            })
        );
        assert!(
            errors.contains(&FactTransportValidationError::InvalidScopeWidening {
                fact_id: preserved_fact_id,
                prior_scope: FactValidityScope::BlockDominated(7),
                widened_scope: FactValidityScope::LoopInvariant(7),
            })
        );
        assert!(errors.contains(
            &FactTransportValidationError::StaleFactReusedAcrossBarrier {
                fact_id: missing_barrier_fact_id,
                barrier_site: UNASSIGNED_SITE_ID,
                use_site: 10,
            }
        ));
        let summary = summarize_boundary_ledger(&ledger);
        assert_eq!(summary.invalidated_reused_count, 1);
        assert!(!summary.is_accounting_clean());
    }

    #[test]
    fn overflow_conservation_laundering_and_merge_mask_safety_are_enforced() {
        let base_report =
            validate_boundary_ledger(&clean_multi_disposition_ledger()).expect("base report");

        let mut overflowing_report = base_report;
        overflowing_report.facts_in = u64::MAX;
        overflowing_report.preserved = u64::MAX;
        overflowing_report.translated = 500;
        overflowing_report.legitimately_invalidated = 0;
        overflowing_report.discharged = 0;
        overflowing_report.retained_as_provenance = 0;
        overflowing_report.unexplained_loss = 0;
        assert_eq!(overflowing_report.checked_disposition_sum(), None);
        assert!(!overflowing_report.is_accounting_clean());

        let mut max_clean = base_report;
        max_clean.facts_in = u64::MAX;
        max_clean.preserved = u64::MAX;
        max_clean.translated = 0;
        max_clean.legitimately_invalidated = 0;
        max_clean.discharged = 0;
        max_clean.retained_as_provenance = 0;
        max_clean.unexplained_loss = 0;
        let mut unclean_small = base_report;
        unclean_small.facts_in = 100;
        unclean_small.preserved = 0;
        unclean_small.translated = 0;
        unclean_small.legitimately_invalidated = 0;
        unclean_small.discharged = 0;
        unclean_small.retained_as_provenance = 0;
        unclean_small.unexplained_loss = 0;
        assert!(matches!(
            max_clean.merge_same_boundary(&unclean_small),
            Err(FactReportParseError::DispositionConservationMismatch {
                facts_in: 100,
                disposition_sum: 0,
            })
        ));
        let mut clean_small = unclean_small;
        clean_small.preserved = 100;
        assert!(matches!(
            max_clean.merge_same_boundary(&clean_small),
            Err(FactReportParseError::CounterOverflow { field: "facts_in" })
        ));

        let mut invalid_mask_other = base_report;
        invalid_mask_other.inventoried_families_mask = 0x8001;
        invalid_mask_other.inventoried_families_total = 2;
        let mut clean_target = base_report;
        assert!(matches!(
            clean_target.merge_same_boundary(&invalid_mask_other),
            Err(FactReportParseError::InconsistentFamilyMask { .. })
        ));

        // Machine 1 clean in ArithmeticRange; Machine 2 inventoried ArithmeticRange but left it unaccounted.
        let mut clean_machine = base_report;
        clean_machine.inventoried_families_mask = FactFamily::ArithmeticRange.bit_mask();
        clean_machine.accounted_families_mask = FactFamily::ArithmeticRange.bit_mask();
        clean_machine.inventoried_families_total = 1;
        clean_machine.inventoried_families_accounted = 1;

        let mut leaky_machine = base_report;
        leaky_machine.inventoried_families_mask =
            FactFamily::ArithmeticRange.bit_mask() | FactFamily::RelationalOrderEquality.bit_mask();
        leaky_machine.accounted_families_mask = FactFamily::RelationalOrderEquality.bit_mask();
        leaky_machine.inventoried_families_total = 2;
        leaky_machine.inventoried_families_accounted = 1;

        clean_machine
            .merge_same_boundary(&leaky_machine)
            .expect("valid masks should merge");
        assert_eq!(
            clean_machine.inventoried_families_mask,
            FactFamily::ArithmeticRange.bit_mask() | FactFamily::RelationalOrderEquality.bit_mask()
        );
        assert_eq!(
            clean_machine.accounted_families_mask,
            FactFamily::RelationalOrderEquality.bit_mask()
        );
        assert_eq!(clean_machine.inventoried_families_total, 2);
        assert_eq!(clean_machine.inventoried_families_accounted, 1);
    }

    #[test]
    fn canonical_line_parser_rejects_conservation_whitespace_signed_and_invalid_boundaries() {
        let report = validate_boundary_ledger(&clean_multi_disposition_ledger()).expect("report");
        let rendered = report.render_canonical_line();

        // Conservation mismatch
        let bad_conservation = rendered.replace("facts_in=6", "facts_in=999");
        assert!(matches!(
            FactBoundaryAccountingReport::parse_canonical_line(&bad_conservation),
            Err(FactReportParseError::DispositionConservationMismatch {
                facts_in: 999,
                disposition_sum: 6,
            })
        ));

        // Embedded newline, tab, double space, leading/trailing space
        let with_newline = rendered.replacen(' ', "\n", 1);
        let with_tab = rendered.replacen(' ', "\t", 1);
        let with_double_space = rendered.replacen(' ', "  ", 1);
        let with_leading_space = format!(" {rendered}");
        let with_trailing_space = format!("{rendered} ");
        for bad_whitespace in [
            with_newline,
            with_tab,
            with_double_space,
            with_leading_space,
            with_trailing_space,
        ] {
            assert!(matches!(
                FactBoundaryAccountingReport::parse_canonical_line(&bad_whitespace),
                Err(FactReportParseError::MalformedField { .. })
            ));
        }

        // Signed '+' integer prefix
        let signed_u64 = rendered.replace("machine_id=42", "machine_id=+42");
        assert!(matches!(
            FactBoundaryAccountingReport::parse_canonical_line(&signed_u64),
            Err(FactReportParseError::InvalidIntegerValue {
                field: "machine_id",
                ..
            })
        ));
        let signed_u16 = rendered.replace(
            "inventoried_families_mask=511",
            "inventoried_families_mask=+511",
        );
        assert!(matches!(
            FactBoundaryAccountingReport::parse_canonical_line(&signed_u16),
            Err(FactReportParseError::InvalidIntegerValue {
                field: "inventoried_families_mask",
                ..
            })
        ));

        // Firewall A and backward boundaries
        let firewall_a_line = rendered.replace(
            "from_stage=native_target_lower_04 to_stage=native_select_05",
            "from_stage=psi_optimize to_stage=psi_publish_07",
        );
        assert!(matches!(
            FactBoundaryAccountingReport::parse_canonical_line(&firewall_a_line),
            Err(FactReportParseError::InvalidStageBoundary { .. })
        ));
        let backward_line = rendered.replace(
            "from_stage=native_target_lower_04 to_stage=native_select_05",
            "from_stage=native_emit_11 to_stage=source_check_06",
        );
        assert!(matches!(
            FactBoundaryAccountingReport::parse_canonical_line(&backward_line),
            Err(FactReportParseError::InvalidStageBoundary { .. })
        ));
    }

    #[test]
    fn firewall_c_rejects_non_legalization_dispositions_and_two_step_smuggling() {
        let boundary = StageBoundary::new(
            FactOriginStage::NativeAdmit00,
            FactOriginStage::NativeTargetLower04,
        );

        // S1a-S1c: empty-history TargetSpecificDerivation under RetainedAsProvenance,
        // LegitimatelyInvalidated, and Discharged across target-independent from_stage.
        for disposition in [
            BoundaryDisposition::RetainedAsProvenance {
                physical_carrier: 5,
            },
            BoundaryDisposition::LegitimatelyInvalidated {
                reason: InvalidationReason::AliasingWrite,
                barrier_site: 100,
            },
            BoundaryDisposition::Discharged {
                reason: DischargeReason::CheckedConsumerSatisfied,
                witness_site: 200,
            },
        ] {
            let mut ledger = FactBoundaryLedger::new(
                CompilerImplementation::Rust,
                boundary,
                51,
                FactFamily::ArithmeticRange.bit_mask(),
            );
            ledger.push_fact(
                FactOriginStage::NativeTargetLower04,
                FactFamily::ArithmeticRange,
                FactSubjectIdentity::SsaValue(1),
                FactValidityScope::MachineEntry,
                SupportingEvidenceKind::TargetSpecificDerivation(9),
                SliceSpan::EMPTY,
                disposition,
            );
            let errors = validate_boundary_ledger(&ledger).expect_err(
                "non-TargetLoweringLegalization target-specific evidence across target-independent from_stage must fail",
            );
            assert!(
                errors.contains(&FactTransportValidationError::TargetSpecificEvidenceLeak {
                    fact_id: 0,
                    origin_stage: FactOriginStage::NativeAdmit00,
                    evidence_kind: SupportingEvidenceKind::TargetSpecificDerivation(9),
                })
            );
        }

        // S1d: 2-step TargetLoweringLegalization smuggling under RetainedAsProvenance.
        let mut smuggle_ledger = FactBoundaryLedger::new(
            CompilerImplementation::Rust,
            boundary,
            52,
            FactFamily::ArithmeticRange.bit_mask(),
        );
        let legalize_rule = smuggle_ledger.intern_rule_name("legalize_step");
        let remap_rule = smuggle_ledger.intern_rule_name("remap_step");
        let smuggled_steps = smuggle_ledger.push_transform_steps(&[
            FactTransformStep {
                boundary,
                translation_basis: TranslationBasis::TargetLoweringLegalization,
                rule_identifier: legalize_rule,
                prior_subject: FactSubjectIdentity::SsaValue(1),
                prior_scope: FactValidityScope::MachineEntry,
                prior_evidence: SupportingEvidenceKind::CheckedContractClause(0),
            },
            FactTransformStep {
                boundary: StageBoundary::new(
                    FactOriginStage::NativeTargetLower04,
                    FactOriginStage::NativeTargetLower04,
                ),
                translation_basis: TranslationBasis::IdentityRemap,
                rule_identifier: remap_rule,
                prior_subject: FactSubjectIdentity::SsaValue(1),
                prior_scope: FactValidityScope::MachineEntry,
                prior_evidence: SupportingEvidenceKind::TargetSpecificDerivation(7),
            },
        ]);
        smuggle_ledger.push_fact(
            FactOriginStage::NativeTargetLower04,
            FactFamily::ArithmeticRange,
            FactSubjectIdentity::SsaValue(1),
            FactValidityScope::MachineEntry,
            SupportingEvidenceKind::TargetSpecificDerivation(7),
            smuggled_steps,
            BoundaryDisposition::RetainedAsProvenance {
                physical_carrier: 5,
            },
        );
        let smuggle_errors = validate_boundary_ledger(&smuggle_ledger)
            .expect_err("2-step RetainedAsProvenance legalization smuggling must fail");
        assert!(smuggle_errors.contains(
            &FactTransportValidationError::TargetSpecificEvidenceLeak {
                fact_id: 0,
                origin_stage: FactOriginStage::NativeAdmit00,
                evidence_kind: SupportingEvidenceKind::TargetSpecificDerivation(7),
            }
        ));
        assert!(
            smuggle_errors.contains(&FactTransportValidationError::BackwardStageBoundary {
                boundary: StageBoundary::new(
                    FactOriginStage::NativeTargetLower04,
                    FactOriginStage::NativeAdmit00,
                ),
            })
        );
    }

    #[test]
    fn merge_same_boundary_blocks_conservation_laundering_overflow_and_invalid_boundaries() {
        let base_report =
            validate_boundary_ledger(&clean_multi_disposition_ledger()).expect("base report");

        // S2a: +50 / -50 conservation laundering across two unbalanced reports.
        let mut over_counted = base_report;
        over_counted.facts_in = 100;
        over_counted.preserved = 150;
        over_counted.translated = 0;
        over_counted.legitimately_invalidated = 0;
        over_counted.discharged = 0;
        over_counted.retained_as_provenance = 0;
        over_counted.unexplained_loss = 0;
        let mut under_counted = over_counted;
        under_counted.preserved = 50;
        let over_snapshot = over_counted;
        assert!(matches!(
            over_counted.merge_same_boundary(&under_counted),
            Err(FactReportParseError::DispositionConservationMismatch {
                facts_in: 100,
                disposition_sum: 150,
            })
        ));
        assert_eq!(over_counted, over_snapshot);

        // S2b: 0/MAX + MAX/0 laundering.
        let mut zero_facts_max_preserved = over_counted;
        zero_facts_max_preserved.facts_in = 0;
        zero_facts_max_preserved.preserved = u64::MAX;
        let mut max_facts_zero_preserved = over_counted;
        max_facts_zero_preserved.facts_in = u64::MAX;
        max_facts_zero_preserved.preserved = 0;
        assert!(matches!(
            zero_facts_max_preserved.merge_same_boundary(&max_facts_zero_preserved),
            Err(FactReportParseError::DispositionConservationMismatch { .. })
        ));

        // S2c: clean MAX + unbalanced (0 facts_in, 500 translated) exact-sum > u64::MAX overflow.
        let mut clean_max = base_report;
        clean_max.facts_in = u64::MAX;
        clean_max.preserved = u64::MAX;
        clean_max.translated = 0;
        clean_max.legitimately_invalidated = 0;
        clean_max.discharged = 0;
        clean_max.retained_as_provenance = 0;
        clean_max.unexplained_loss = 0;
        let mut unbalanced_translated = base_report;
        unbalanced_translated.facts_in = 0;
        unbalanced_translated.preserved = 0;
        unbalanced_translated.translated = 500;
        unbalanced_translated.legitimately_invalidated = 0;
        unbalanced_translated.discharged = 0;
        unbalanced_translated.retained_as_provenance = 0;
        unbalanced_translated.unexplained_loss = 0;
        let clean_max_snapshot = clean_max;
        assert!(matches!(
            clean_max.merge_same_boundary(&unbalanced_translated),
            Err(FactReportParseError::DispositionConservationMismatch {
                facts_in: 0,
                disposition_sum: 500,
            })
        ));
        assert_eq!(clean_max, clean_max_snapshot);

        // S2d: merging Firewall A or backward stage boundaries must fail.
        for invalid_boundary in [
            StageBoundary::new(FactOriginStage::PsiOptimize, FactOriginStage::PsiPublish07),
            StageBoundary::new(
                FactOriginStage::NativeEmit11,
                FactOriginStage::SourceCheck06,
            ),
        ] {
            let mut left_invalid = base_report;
            left_invalid.boundary = invalid_boundary;
            let right_invalid = left_invalid;
            assert!(matches!(
                left_invalid.merge_same_boundary(&right_invalid),
                Err(FactReportParseError::InvalidStageBoundary { boundary })
                    if boundary == invalid_boundary
            ));
        }
    }

    #[test]
    fn parser_and_validator_reject_impossible_family_counts_leading_zeros_and_blank_rules() {
        let base_report =
            validate_boundary_ledger(&clean_multi_disposition_ledger()).expect("base report");

        // S4c: facts_in=0 with 9/9 families accounted.
        let mut zero_facts_all_accounted = base_report;
        zero_facts_all_accounted.inventoried_families_mask = FactFamily::ALL_MASK;
        zero_facts_all_accounted.accounted_families_mask = FactFamily::ALL_MASK;
        zero_facts_all_accounted.inventoried_families_total = 9;
        zero_facts_all_accounted.inventoried_families_accounted = 9;
        zero_facts_all_accounted.facts_in = 0;
        zero_facts_all_accounted.preserved = 0;
        zero_facts_all_accounted.translated = 0;
        zero_facts_all_accounted.legitimately_invalidated = 0;
        zero_facts_all_accounted.discharged = 0;
        zero_facts_all_accounted.retained_as_provenance = 0;
        zero_facts_all_accounted.unexplained_loss = 0;
        let zero_facts_line = zero_facts_all_accounted.render_canonical_line();
        assert!(matches!(
            FactBoundaryAccountingReport::parse_canonical_line(&zero_facts_line),
            Err(FactReportParseError::InconsistentFamilyMask { .. })
        ));
        let mut merge_target = base_report;
        assert!(matches!(
            merge_target.merge_same_boundary(&zero_facts_all_accounted),
            Err(FactReportParseError::InconsistentFamilyMask { .. })
        ));

        // S4d: unexplained_loss > 0 with ALL_MASK accounted.
        let mut loss_with_all_accounted = zero_facts_all_accounted;
        loss_with_all_accounted.facts_in = 10;
        loss_with_all_accounted.preserved = 9;
        loss_with_all_accounted.unexplained_loss = 1;
        let loss_all_line = loss_with_all_accounted.render_canonical_line();
        assert!(matches!(
            FactBoundaryAccountingReport::parse_canonical_line(&loss_all_line),
            Err(FactReportParseError::InconsistentFamilyMask { .. })
        ));
        assert!(matches!(
            merge_target.merge_same_boundary(&loss_with_all_accounted),
            Err(FactReportParseError::InconsistentFamilyMask { .. })
        ));

        // Minor #3: leading zeros in canonical integer fields must fail.
        let rendered = base_report.render_canonical_line();
        let leading_zero_u64 = rendered.replace("machine_id=42", "machine_id=0042");
        assert!(matches!(
            FactBoundaryAccountingReport::parse_canonical_line(&leading_zero_u64),
            Err(FactReportParseError::InvalidIntegerValue {
                field: "machine_id",
                ..
            })
        ));
        let leading_zero_u16 = rendered.replace(
            "inventoried_families_mask=511",
            "inventoried_families_mask=0511",
        );
        assert!(matches!(
            FactBoundaryAccountingReport::parse_canonical_line(&leading_zero_u16),
            Err(FactReportParseError::InvalidIntegerValue {
                field: "inventoried_families_mask",
                ..
            })
        ));

        // Minor #3: whitespace-only rule name ("   ") must fail with EmptyRuleName.
        let boundary = StageBoundary::new(
            FactOriginStage::NativeTargetLower04,
            FactOriginStage::NativeSelect05,
        );
        let mut whitespace_rule_ledger = FactBoundaryLedger::new(
            CompilerImplementation::Rust,
            boundary,
            53,
            FactFamily::ArithmeticRange.bit_mask(),
        );
        let blank_rule_id = whitespace_rule_ledger.intern_rule_name("   ");
        let blank_steps = whitespace_rule_ledger.push_transform_steps(&[FactTransformStep {
            boundary,
            translation_basis: TranslationBasis::IdentityRemap,
            rule_identifier: blank_rule_id,
            prior_subject: FactSubjectIdentity::SsaValue(1),
            prior_scope: FactValidityScope::MachineEntry,
            prior_evidence: SupportingEvidenceKind::CheckedContractClause(0),
        }]);
        whitespace_rule_ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::ArithmeticRange,
            FactSubjectIdentity::SsaValue(1),
            FactValidityScope::MachineEntry,
            SupportingEvidenceKind::CheckedContractClause(0),
            blank_steps,
            BoundaryDisposition::Translated {
                new_subject: FactSubjectIdentity::SsaValue(2),
                proof_rule: TranslationBasis::IdentityRemap,
            },
        );
        let rule_errors = validate_boundary_ledger(&whitespace_rule_ledger)
            .expect_err("whitespace-only rule name must fail");
        assert!(
            rule_errors.contains(&FactTransportValidationError::EmptyRuleName {
                fact_id: 0,
                step_index: 0,
                rule_identifier: blank_rule_id,
            })
        );
    }

    #[test]
    fn large_multi_subject_sets_use_open_addressed_dedup_and_subset_checks() {
        let boundary = StageBoundary::new(
            FactOriginStage::NativeTargetLower04,
            FactOriginStage::NativeSelect05,
        );
        let mut ledger = FactBoundaryLedger::new(
            CompilerImplementation::Rust,
            boundary,
            99,
            FactFamily::ArithmeticRange.bit_mask(),
        );
        let merge_rule = ledger.intern_rule_name("large_many_to_one_merge");
        let prior_members: Vec<FactSubjectIdentity> =
            (1..=24).map(FactSubjectIdentity::SsaValue).collect();
        let merged_members: Vec<FactSubjectIdentity> =
            (1..=32).map(FactSubjectIdentity::SsaValue).collect();
        let prior_set = ledger.push_multi_subject_set(&prior_members);
        let merged_set = ledger.push_multi_subject_set(&merged_members);
        let evidence = SupportingEvidenceKind::CheckedContractClause(3);
        let steps = ledger.push_transform_steps(&[FactTransformStep {
            boundary,
            translation_basis: TranslationBasis::ManyToOneCarrierMerge,
            rule_identifier: merge_rule,
            prior_subject: FactSubjectIdentity::MultiSubject(prior_set),
            prior_scope: FactValidityScope::MachineEntry,
            prior_evidence: evidence,
        }]);
        ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::ArithmeticRange,
            FactSubjectIdentity::MultiSubject(prior_set),
            FactValidityScope::MachineEntry,
            evidence,
            steps,
            BoundaryDisposition::Translated {
                new_subject: FactSubjectIdentity::MultiSubject(merged_set),
                proof_rule: TranslationBasis::ManyToOneCarrierMerge,
            },
        );
        let report = validate_boundary_ledger(&ledger)
            .expect("large superset many-to-one merge should validate cleanly");
        assert_eq!(report.translated, 1);

        let mut dup_members = merged_members.clone();
        dup_members.push(FactSubjectIdentity::SsaValue(17));
        let dup_set = ledger.push_multi_subject_set(&dup_members);
        ledger.push_fact(
            FactOriginStage::SourceCheck06,
            FactFamily::ArithmeticRange,
            FactSubjectIdentity::MultiSubject(dup_set),
            FactValidityScope::MachineEntry,
            evidence,
            SliceSpan::EMPTY,
            BoundaryDisposition::Preserved,
        );
        let errors = validate_boundary_ledger(&ledger)
            .expect_err("large multi-subject duplicate member must fail");
        assert!(
            errors.contains(&FactTransportValidationError::DuplicateMultiSubjectMember {
                fact_id: 1,
                duplicate_subject: FactSubjectIdentity::SsaValue(17),
            })
        );
    }
}
