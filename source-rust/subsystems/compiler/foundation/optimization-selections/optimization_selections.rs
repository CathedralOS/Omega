// Authoritative optimization vocabulary, canonical selection sets, and phase projections.
//
// Build expresses optimization selections as exact rule names (`Optimization`,
// `#[repr(u8)]` tags `1..=76` in declaration order). `OptimizationSelections`
// stores a canonical set as both a `u128` bitmask (`1 << tag`) for O(1)
// membership, equality, subtraction, and phase filtering, and a compact sorted
// inline prefix array (`selected[..len]`) for zero-allocation iteration in
// declaration order. `identity()` hashes the canonical `build_case_name`s under
// `SELECTION_IDENTITY_DOMAIN` (caching the empty-set digest in a `OnceLock`).
//
// Phase projections (`project_phase`, `project_psi`, `project_post_terminal`)
// narrow the active subset for a stage while retaining `complete_selection`,
// the digest of the full authored policy:
// - `Psi` executes before sealed Terminal Psi publication and projects 1-to-1
//   into `optimization::PsiOptimization` via `psi_projection_value!`, with
//   `From<optimization::PsiOptimization>` checked exhaustively in reverse.
// - `PostTerminalOptimizationSelections` admits only `is_post_terminal()` phases
//   (`TargetOperations` through `FunctionRelativeLayout`), making pre-Terminal
//   selections unrepresentable in post-Terminal native lowering.

// This crate owns only the selection vocabulary, phase routing, and policy
// digest. Optimization pass implementations and target applicability predicates
// live in their owning stages and attach via `OptimizationCatalogDescriptor<Payload>`.

// Post-Terminal selection wrappers live in `post_terminal.rs` and unit tests in
// `tests.rs`.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

mod post_terminal;

use std::fmt;

pub use post_terminal::{
    PostTerminalOptimizationSelectionProjection, PostTerminalOptimizationSelections,
};

const SELECTION_IDENTITY_DOMAIN: &[u8] = b"omega.optimization-selections\0";

// @Volatile: wire-tagged discriminants (note `1` is retired/skipped; `PHASE_MASKS` indexes by discriminant up to 7).
::wire::tagged_vocabulary! {
    7;
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub enum OptimizationExecutionPhase {
        Psi = 0,
        TargetOperations = 2,
        SelectedLowering = 3,
        PreAllocation = 4,
        AllocationRecovery = 5,
        PostAllocationMachine = 6,
        FunctionRelativeLayout = 7,
    }
}

impl OptimizationExecutionPhase {
    pub const fn is_post_terminal(self) -> bool {
        !matches!(self, Self::Psi)
    }
}

macro_rules! psi_projection_value {
    ($variant:ident, Psi) => {
        Some(optimization::PsiOptimization::$variant)
    };
    ($variant:ident, $phase:ident) => {
        None
    };
}

macro_rules! optimization_vocabulary {
    (
        $count:literal;
        $(
            $variant:ident = $tag:literal => $phase:ident
        ),+ $(,)?
    ) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        #[repr(u8)]
        pub enum Optimization {
            $($variant = $tag),+
        }

        impl Optimization {
            pub const ALL: [Self; $count] = [$(Self::$variant),+];

            /// Proven-sound, target-independent, composable optimization passes
            /// enabled by default in `BuildPlan.optimizations` (owner ruling,
            /// 2026-12-18). Users opt out per pass via `Optimizations::disable`
            /// or turn every pass off via `Optimizations::disable_all`.
            ///
            /// Explicitly excluded from defaults:
            /// - `InterproceduralRegisterAllocation`: disabled by default due to
            ///   a known frame-1 miscompile on `omega-prism` H.264
            ///   (`omega_stage3_a2a`).
            /// - x86-64-only rules (`X86*`): rejected on AArch64/Wasm targets.
            /// - Exclusive legacy recovery rules (`SharedEntryFixedViewCopy*`,
            ///   `ActiveResidentImmediateU64*`): incompatible with runtime
            ///   recovery (`ColdCallLiveRangeSplitting`, `PostColoringCoalescing`).
            /// - `PreAllocation` and frontier/budget search rules: remain opt-in.
            pub const DEFAULT_ENABLED: &'static [Self] = &[
                // Psi phase (target-independent, re-checked by Stage 06 checker).
                Self::ControlFlowCleanup,
                Self::SparseConditionalConstantPropagation,
                Self::CopyPropagation,
                Self::GlobalValueNumbering,
                Self::DeadPureScalarElimination,
                Self::ProofCheckElision,
                Self::StateSpecialization,
                Self::RepresentationSpecialization,
                Self::LoopInvariantScalarMotion,
                // TargetOperations phase (target-independent).
                Self::UnsignedPowerOfTwoRemainderMask,
                Self::LoopFusion,
                Self::AutoVectorize,
                Self::LoopLengthHoisting,
                Self::InvariantBlockParameterElimination,
                Self::TargetTailCallOptimization,
                Self::TargetInstructionFusion,
                Self::TargetScalarCleanup,
                Self::WasmPostLoweringOptimizations,
                // SelectedLowering phase (x86-64/AArch64; Wasm skips Stage 06).
                Self::SelectedAcyclicCallInlining,
                Self::SelectedPackedVectorPromotion,
                Self::SelectedBoundedExactExtraction,
                Self::SelectedPlacementRevisiting,
                Self::SelectedScalarCleanup,
                // AllocationRecovery phase (IPRA intentionally omitted; see above).
                Self::ColdCallLiveRangeSplitting,
                Self::PostColoringCoalescing,
                // FunctionRelativeLayout phase (target-independent).
                Self::PgoBlockLayout,
                Self::PostAllocPeephole,
                Self::TailCallTrampolineBypass,
            ];

            const DEFAULT_ENABLED_MASK: u128 = {
                let mut mask = 0u128;
                let mut index = 0;
                while index < Self::DEFAULT_ENABLED.len() {
                    mask |= Self::DEFAULT_ENABLED[index].bit();
                    index += 1;
                }
                mask
            };

            #[inline]
            pub const fn is_default_enabled(self) -> bool {
                (Self::DEFAULT_ENABLED_MASK & self.bit()) != 0
            }

            const PHASE_MASKS: [u128; 8] = {
                assert!($count <= 127, "Optimization bitmask fits in u128");
                let mut masks = [0u128; 8];
                let mut optimization_index = 0;
                while optimization_index < Self::ALL.len() {
                    let optimization = Self::ALL[optimization_index];
                    masks[optimization.execution_phase() as usize] |= optimization.bit();
                    optimization_index += 1;
                }
                masks
            };

            const POST_TERMINAL_MASK: u128 = {
                let mut mask = 0u128;
                let mut optimization_index = 0;
                while optimization_index < Self::ALL.len() {
                    let optimization = Self::ALL[optimization_index];
                    if optimization.execution_phase().is_post_terminal() {
                        mask |= optimization.bit();
                    }
                    optimization_index += 1;
                }
                mask
            };

            #[inline]
            pub(crate) const fn bit(self) -> u128 {
                1u128 << (self as u8)
            }

            #[inline]
            pub(crate) const fn from_tag(tag: u8) -> Option<Self> {
                match tag {
                    $($tag => Some(Self::$variant),)+
                    _ => None,
                }
            }

            #[inline]
            pub(crate) const fn phase_mask(phase: OptimizationExecutionPhase) -> u128 {
                Self::PHASE_MASKS[phase as usize]
            }

            pub const fn build_case_name(self) -> &'static str {
                match self { $(Self::$variant => stringify!($variant)),+ }
            }

            pub fn from_build_case_name(name: &str) -> Option<Self> {
                match name {
                    $(stringify!($variant) => Some(Self::$variant),)+
                    _ => None,
                }
            }

            pub const fn execution_phase(self) -> OptimizationExecutionPhase {
                match self {
                    $(Self::$variant => OptimizationExecutionPhase::$phase),+
                }
            }

            pub const fn optimization(self) -> Option<optimization::PsiOptimization> {
                match self {
                    $( Self::$variant => psi_projection_value!($variant, $phase) ),+
                }
            }
        }
    };
}

optimization_vocabulary! {
    77;
    ControlFlowCleanup = 1 => Psi,
    SparseConditionalConstantPropagation = 2 => Psi,
    CopyPropagation = 3 => Psi,
    GlobalValueNumbering = 4 => Psi,
    DeadPureScalarElimination = 5 => Psi,
    ProofCheckElision = 6 => Psi,
    SelectedIncomingU12ExactAddImmediate = 7 => SelectedLowering,
    X86RelaxConditionalBranchesToRel8 = 8 => FunctionRelativeLayout,
    SelectedIncomingU12ExactSubtractImmediate = 9 => SelectedLowering,
    SharedEntryFixedViewCopyAfterCompareBeforeBranch = 10 => AllocationRecovery,
    ActiveResidentImmediateU64MultiUseRematerialization = 11 => AllocationRecovery,
    X86SelectXorZeroI64Materialization = 12 => PostAllocationMachine,
    SelectedIncomingU12CompareImmediate = 13 => SelectedLowering,
    SelectedIncomingLiteralExtensionElimination = 14 => SelectedLowering,
    SelectedIncomingU12Load8IndexedOffset = 15 => SelectedLowering,
    SelectedIncomingLiteralCopyMaterialization = 16 => SelectedLowering,
    SelectedIncomingU12ByteViewAddressOffset = 17 => SelectedLowering,
    SelectedIncomingExactDivideIdentityCopy = 18 => SelectedLowering,
    SelectedIncomingWrappingRemainderOneZeroMaterialization = 19 => SelectedLowering,
    SelectedIncomingBitwiseAndZeroMaterialization = 20 => SelectedLowering,
    SelectedIncomingBitwiseXorZeroIdentityCopy = 21 => SelectedLowering,
    SelectedIncomingWrappingAddZeroIdentityCopy = 22 => SelectedLowering,
    SelectedIncomingBitwiseAndOnesIdentityCopy = 23 => SelectedLowering,
    SelectedIncomingWrappingRemainderZeroDividendZeroMaterialization = 24 => SelectedLowering,
    SelectedIncomingExactDivideZeroDividendZeroMaterialization = 25 => SelectedLowering,
    SelectedIncomingSaturatingAddZeroIdentityCopy = 26 => SelectedLowering,
    SelectedIncomingSaturatingSubtractZeroIdentityCopy = 27 => SelectedLowering,
    SelectedIncomingSaturatingDivideOneIdentityCopy = 28 => SelectedLowering,
    SelectedIncomingSaturatingDivideZeroDividendZeroMaterialization = 29 => SelectedLowering,
    SelectedIncomingSaturatingSubtractZeroMinuendZeroMaterialization = 30 => SelectedLowering,
    SelectedIncomingSaturatingAddUpperBoundMaterialization = 31 => SelectedLowering,
    SelectedIncomingWrappingRemainderMinusOneZeroMaterialization = 32 => SelectedLowering,
    SelectedIncomingSaturatingSubtractUpperBoundSubtrahendZeroMaterialization = 33 => SelectedLowering,
    StateSpecialization = 34 => Psi,
    RepresentationSpecialization = 35 => Psi,
    SelectedSameBlockCopyI64Removal = 36 => PreAllocation,
    SelectedRedundantExtensionRemoval = 37 => PreAllocation,
    SelectedAddressOffsetFold = 38 => PreAllocation,
    SelectedConstantBooleanFold = 39 => PreAllocation,
    SelectedConstantBranchFold = 40 => PreAllocation,
    SelectedDeadCompareRemoval = 41 => PreAllocation,
    SelectedRedundantCompareRemoval = 42 => PreAllocation,
    SelectedEquivalentCompareRemoval = 43 => PreAllocation,
    LoopInvariantScalarMotion = 44 => Psi,
    SelectedCopiedCallOperandFold = 45 => PreAllocation,
    SelectedStoredLoadForwarding = 46 => PreAllocation,
    UnsignedPowerOfTwoRemainderMask = 47 => TargetOperations,
    X86ScaledIndexedLoad = 48 => TargetOperations,
    SelectedAcyclicCallInlining = 49 => SelectedLowering,
    SelectedPackedVectorPromotion = 50 => SelectedLowering,
    X86ThreadDirectBranches = 51 => FunctionRelativeLayout,
    X86ElideFallthroughJumps = 52 => FunctionRelativeLayout,
    SelectedReductionReassociation = 53 => SelectedLowering,
    SelectedPressureAwareScheduling = 54 => SelectedLowering,
    AdvancedSpillRecovery = 55 => AllocationRecovery,
    RematerializationAlternatives = 56 => AllocationRecovery,
    SimultaneousObstructionCoverage = 57 => AllocationRecovery,
    SelectedBoundedExactExtraction = 58 => SelectedLowering,
    SelectedPlacementRevisiting = 59 => SelectedLowering,
    SelectedExtendedSearchBudget = 60 => SelectedLowering,
    SelectedRegionLookback = 61 => SelectedLowering,
    LoopFusion = 62 => TargetOperations,
    AutoVectorize = 63 => TargetOperations,
    PgoBlockLayout = 64 => FunctionRelativeLayout,
    PostAllocPeephole = 65 => FunctionRelativeLayout,
    SelectedScalarCleanup = 66 => SelectedLowering,
    LoopLengthHoisting = 67 => TargetOperations,
    InvariantBlockParameterElimination = 68 => TargetOperations,
    TargetTailCallOptimization = 69 => TargetOperations,
    TargetInstructionFusion = 70 => TargetOperations,
    TargetScalarCleanup = 71 => TargetOperations,
    WasmPostLoweringOptimizations = 72 => TargetOperations,
    InterproceduralRegisterAllocation = 73 => AllocationRecovery,
    ColdCallLiveRangeSplitting = 74 => AllocationRecovery,
    PostColoringCoalescing = 75 => AllocationRecovery,
    TailCallTrampolineBypass = 76 => FunctionRelativeLayout,
    SelectedLoopOptimization = 77 => SelectedLowering,
}

impl From<optimization::PsiOptimization> for Optimization {
    fn from(optimization: optimization::PsiOptimization) -> Self {
        use optimization::PsiOptimization;

        match optimization {
            PsiOptimization::ControlFlowCleanup => Self::ControlFlowCleanup,
            PsiOptimization::SparseConditionalConstantPropagation => {
                Self::SparseConditionalConstantPropagation
            }
            PsiOptimization::CopyPropagation => Self::CopyPropagation,
            PsiOptimization::GlobalValueNumbering => Self::GlobalValueNumbering,
            PsiOptimization::DeadPureScalarElimination => Self::DeadPureScalarElimination,
            PsiOptimization::ProofCheckElision => Self::ProofCheckElision,
            PsiOptimization::StateSpecialization => Self::StateSpecialization,
            PsiOptimization::RepresentationSpecialization => Self::RepresentationSpecialization,
            PsiOptimization::LoopInvariantScalarMotion => Self::LoopInvariantScalarMotion,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OptimizationCatalogDescriptor<Payload> {
    optimization: Optimization, // Authoritative source-visible optimization family.
    payload: Payload, // Stage-owned descriptor payload (target predicates, constructors, validators).
}

impl<Payload> OptimizationCatalogDescriptor<Payload> {
    pub const fn new(optimization: Optimization, payload: Payload) -> Self {
        Self {
            optimization,
            payload,
        }
    }

    pub const fn optimization(&self) -> Optimization {
        self.optimization
    }

    pub const fn payload(&self) -> &Payload {
        &self.payload
    }
}

#[derive(Clone, Eq)]
pub struct OptimizationSelections {
    pub(crate) mask: u128, // Bit `1 << (opt as u8)` for each selected optimization.
    len: u8,               // Active prefix length in `selected` (`0..=Optimization::ALL.len()`).
    selected: [Optimization; Optimization::ALL.len()], // Sorted in declaration order and duplicate-free.
}

impl Default for OptimizationSelections {
    #[inline]
    fn default() -> Self {
        Self {
            mask: 0,
            len: 0,
            selected: [Optimization::ControlFlowCleanup; Optimization::ALL.len()],
        }
    }
}

impl fmt::Debug for OptimizationSelections {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("OptimizationSelections")
            .field("mask", &self.mask)
            .field("selected", &self.as_slice())
            .finish()
    }
}

impl PartialEq for OptimizationSelections {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.mask == other.mask
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OptimizationPhaseSelections {
    phase: OptimizationExecutionPhase, // Execution phase this projection targets.
    complete_selection: OptimizationSelectionIdentity, // Digest of the full authored selection set.
    selected: OptimizationSelections,  // Subset of optimizations routed to `phase`.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OptimizationPhaseMismatch {
    pub expected: OptimizationExecutionPhase,
    pub actual: OptimizationExecutionPhase,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PsiOptimizationSelectionProjection {
    complete_selection: OptimizationSelectionIdentity, // Digest of the full authored selection set.
    selected: optimization::PsiOptimizationSelections, // Target-neutral Psi-phase subset.
}

impl PsiOptimizationSelectionProjection {
    pub const fn complete_selection(&self) -> OptimizationSelectionIdentity {
        self.complete_selection
    }

    pub const fn selections(&self) -> &optimization::PsiOptimizationSelections {
        &self.selected
    }
}

impl OptimizationPhaseSelections {
    pub const fn phase(&self) -> OptimizationExecutionPhase {
        self.phase
    }

    pub const fn complete_selection(&self) -> OptimizationSelectionIdentity {
        self.complete_selection
    }

    pub const fn selections(&self) -> &OptimizationSelections {
        &self.selected
    }

    pub fn require_phase(
        &self,
        expected: OptimizationExecutionPhase,
    ) -> Result<&OptimizationSelections, OptimizationPhaseMismatch> {
        if self.phase != expected {
            return Err(OptimizationPhaseMismatch {
                expected,
                actual: self.phase,
            });
        }
        Ok(&self.selected)
    }

    pub fn is_empty(&self) -> bool {
        self.selected.is_empty()
    }
}

impl OptimizationSelections {
    /// Returns the canonical set of proven-sound optimization passes enabled by
    /// default in `BuildPlan.optimizations` (see `Optimization::DEFAULT_ENABLED`).
    pub fn default_enabled() -> Self {
        Self::from_mask(Optimization::DEFAULT_ENABLED_MASK)
    }

    pub(crate) fn from_mask(mask: u128) -> Self {
        let mut result = Self {
            mask,
            ..Self::default()
        };
        let mut bits = mask;
        let mut count = 0usize;
        while bits != 0 {
            let tag = bits.trailing_zeros() as u8;
            result.selected[count] = Optimization::from_tag(tag)
                .expect("set bits in OptimizationSelections mask are valid tags");
            count += 1;
            bits &= bits - 1;
        }
        result.len = count as u8;
        result
    }

    pub fn new(
        selected: impl IntoIterator<Item = Optimization>,
    ) -> Result<Self, DuplicateOptimization> {
        let mut mask = 0u128;
        let mut duplicates = 0u128;
        for optimization in selected {
            let bit = optimization.bit();
            if (mask & bit) != 0 {
                duplicates |= bit;
            }
            mask |= bit;
        }
        if duplicates != 0 {
            let tag = duplicates.trailing_zeros() as u8;
            return Err(DuplicateOptimization(
                Optimization::from_tag(tag)
                    .expect("duplicate bits in OptimizationSelections are valid tags"),
            ));
        }
        Ok(Self::from_mask(mask))
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.mask == 0
    }

    #[inline]
    pub fn as_slice(&self) -> &[Optimization] {
        &self.selected[..usize::from(self.len)]
    }

    #[inline]
    pub fn contains(&self, optimization: Optimization) -> bool {
        (self.mask & optimization.bit()) != 0
    }

    pub fn partition_subtract(&self, removed: &Self) -> (Self, Self) {
        let removed_mask = self.mask & removed.mask;
        (
            Self::from_mask(removed_mask),
            Self::from_mask(self.mask ^ removed_mask),
        )
    }

    pub fn for_phase(&self, phase: OptimizationExecutionPhase) -> Self {
        Self::from_mask(self.mask & Optimization::phase_mask(phase))
    }

    pub fn project_phase(&self, phase: OptimizationExecutionPhase) -> OptimizationPhaseSelections {
        OptimizationPhaseSelections {
            phase,
            complete_selection: self.identity(),
            selected: self.for_phase(phase),
        }
    }

    pub fn project_psi(&self) -> PsiOptimizationSelectionProjection {
        let mut psi_bits = self.mask & Optimization::phase_mask(OptimizationExecutionPhase::Psi);
        let selected = if psi_bits == 0 {
            optimization::PsiOptimizationSelections::default()
        } else {
            let mut psi_optimizations = [optimization::PsiOptimization::ControlFlowCleanup;
                optimization::PsiOptimization::ALL.len()];
            let mut count = 0usize;
            while psi_bits != 0 {
                let tag = psi_bits.trailing_zeros() as u8;
                let optimization = Optimization::from_tag(tag)
                    .and_then(Optimization::optimization)
                    .expect("Psi phase mask bits map to valid PsiOptimization variants");
                psi_optimizations[count] = optimization;
                count += 1;
                psi_bits &= psi_bits - 1;
            }
            optimization::PsiOptimizationSelections::new(psi_optimizations[..count].iter().copied())
                .expect("the unified-to-Psi optimization map is injective")
        };
        PsiOptimizationSelectionProjection {
            complete_selection: self.identity(),
            selected,
        }
    }

    pub fn project_post_terminal(&self) -> PostTerminalOptimizationSelectionProjection {
        PostTerminalOptimizationSelectionProjection {
            complete_selection: self.identity(),
            complete_selections: self.clone(),
            selected: PostTerminalOptimizationSelections {
                selected: Self::from_mask(self.mask & Optimization::POST_TERMINAL_MASK),
            },
        }
    }

    pub fn identity(&self) -> OptimizationSelectionIdentity {
        if self.mask == 0 {
            static EMPTY_SELECTION_IDENTITY: std::sync::OnceLock<OptimizationSelectionIdentity> =
                std::sync::OnceLock::new();
            return *EMPTY_SELECTION_IDENTITY.get_or_init(|| {
                let digest =
                    ::wire::digest_encoder::DomainDigestEncoder::new(SELECTION_IDENTITY_DOMAIN);
                OptimizationSelectionIdentity(digest.finish())
            });
        }
        let mut digest =
            ::wire::digest_encoder::DomainDigestEncoder::new(SELECTION_IDENTITY_DOMAIN);
        for optimization in self.as_slice() {
            digest.string(optimization.build_case_name());
        }
        OptimizationSelectionIdentity(digest.finish())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct OptimizationSelectionIdentity([u8; 32]);

impl OptimizationSelectionIdentity {
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    pub const fn bytes(self) -> [u8; 32] {
        self.0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DuplicateOptimization(pub Optimization);

impl fmt::Display for DuplicateOptimization {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "optimization `{}` is selected more than once",
            self.0.build_case_name()
        )
    }
}

impl std::error::Error for DuplicateOptimization {}

#[cfg(test)]
mod tests;
