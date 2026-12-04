//! Build expresses optimization selections as a set of exact rule names.
//! Each row supplies its execution phase and the discriminant used by native
//! machine-effect catalog identities. Declaration order is the canonical order.

/*
Phase projection (`project_phase`, `project_psi`, `project_post_terminal`)
routes a stage's local subset of optimizations while retaining the full
`OptimizationSelectionIdentity` of the complete authored policy:
- `Psi` executes before sealed Terminal Psi publication; its rows project
  1-to-1 into `optimization::PsiOptimization` via `psi_projection_value!`,
  while `From<optimization::PsiOptimization>` is checked exhaustively by the
  compiler in the reverse direction.
- `PostTerminalOptimizationSelections` (`post_terminal.rs`) admits only phases
  where `is_post_terminal()` holds (`TargetOperations` through
  `FunctionRelativeLayout`), making pre-Terminal selections unrepresentable in
  post-Terminal native lowering.
*/

#![forbid(unsafe_code)]

mod post_terminal;

use std::fmt;

pub use post_terminal::{
    PostTerminalOptimizationSelectionProjection, PostTerminalOptimizationSelections,
};

const SELECTION_IDENTITY_DOMAIN: &[u8] = b"omega.optimization-selections\0";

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

            pub const fn build_case_name(self) -> &'static str {
                match self { $(Self::$variant => stringify!($variant)),+ }
            }

            pub fn from_build_case_name(name: &str) -> Option<Self> {
                Self::ALL
                    .into_iter()
                    .find(|optimization| optimization.build_case_name() == name)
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
    60;
    ControlFlowCleanup = 1 => Psi,
    SparseConditionalConstantPropagation = 2 => Psi,
    CopyPropagation = 3 => Psi,
    GlobalValueNumbering = 4 => Psi,
    DeadPureScalarElimination = 5 => Psi,
    ProofCheckElision = 6 => Psi,
    SelectedIncomingU12ExactAddImmediate = 7 => SelectedLowering,
    X86RelaxConditionalBranchesToRel8 = 8 => FunctionRelativeLayout,
    SelectedIncomingU12ExactSubtractImmediate = 9 => SelectedLowering,
    Aarch64FuseCompareI64ZeroBranchNonZeroToCbnz = 10 => PostAllocationMachine,
    SharedEntryFixedViewCopyAfterCompareBeforeBranch = 11 => AllocationRecovery,
    ActiveResidentImmediateU64MultiUseRematerialization = 12 => AllocationRecovery,
    Aarch64SelectShortestMovnSeededI64Materialization = 13 => PostAllocationMachine,
    X86SelectXorZeroI64Materialization = 14 => PostAllocationMachine,
    X86SelectMovR32Imm32ZeroExtendedI64Materialization = 15 => PostAllocationMachine,
    X86SelectMovR64Imm32SignExtendedI64Materialization = 16 => PostAllocationMachine,
    Aarch64ElideSameViewCopyI64BeforeReturn = 17 => PostAllocationMachine,
    Aarch64ElideSameViewCopyI64BeforeCompareZero = 18 => PostAllocationMachine,
    Aarch64ElideSameViewCopyI64BeforeCompareI64LeftOperand = 19 => PostAllocationMachine,
    Aarch64ElideSameViewCopyI64BeforeCompareI64RightOperand = 20 => PostAllocationMachine,
    SelectedIncomingU12CompareImmediate = 21 => SelectedLowering,
    SelectedIncomingLiteralExtensionElimination = 22 => SelectedLowering,
    SelectedIncomingU12Load8IndexedOffset = 23 => SelectedLowering,
    SelectedIncomingLiteralCopyMaterialization = 24 => SelectedLowering,
    SelectedIncomingU12ByteViewAddressOffset = 25 => SelectedLowering,
    SelectedIncomingExactDivideIdentityCopy = 26 => SelectedLowering,
    SelectedIncomingWrappingRemainderOneZeroMaterialization = 27 => SelectedLowering,
    SelectedIncomingBitwiseAndZeroMaterialization = 28 => SelectedLowering,
    SelectedIncomingBitwiseXorZeroIdentityCopy = 29 => SelectedLowering,
    SelectedIncomingWrappingAddZeroIdentityCopy = 30 => SelectedLowering,
    SelectedIncomingBitwiseAndOnesIdentityCopy = 31 => SelectedLowering,
    SelectedIncomingWrappingRemainderZeroDividendZeroMaterialization = 32 => SelectedLowering,
    SelectedIncomingExactDivideZeroDividendZeroMaterialization = 33 => SelectedLowering,
    SelectedIncomingSaturatingAddZeroIdentityCopy = 34 => SelectedLowering,
    SelectedIncomingSaturatingSubtractZeroIdentityCopy = 35 => SelectedLowering,
    SelectedIncomingSaturatingDivideOneIdentityCopy = 36 => SelectedLowering,
    SelectedIncomingSaturatingDivideZeroDividendZeroMaterialization = 37 => SelectedLowering,
    SelectedIncomingSaturatingSubtractZeroMinuendZeroMaterialization = 38 => SelectedLowering,
    SelectedIncomingSaturatingAddUpperBoundMaterialization = 39 => SelectedLowering,
    SelectedIncomingWrappingRemainderMinusOneZeroMaterialization = 40 => SelectedLowering,
    SelectedIncomingSaturatingSubtractUpperBoundSubtrahendZeroMaterialization = 41 => SelectedLowering,
    StateSpecialization = 42 => Psi,
    RepresentationSpecialization = 43 => Psi,
    SelectedSameBlockCopyI64Removal = 44 => PreAllocation,
    SelectedRedundantExtensionRemoval = 45 => PreAllocation,
    SelectedAddressOffsetFold = 46 => PreAllocation,
    SelectedConstantBooleanFold = 47 => PreAllocation,
    SelectedConstantBranchFold = 48 => PreAllocation,
    SelectedDeadCompareRemoval = 49 => PreAllocation,
    SelectedRedundantCompareRemoval = 50 => PreAllocation,
    SelectedEquivalentCompareRemoval = 51 => PreAllocation,
    LoopInvariantScalarMotion = 52 => Psi,
    SelectedCopiedCallOperandFold = 53 => PreAllocation,
    SelectedStoredLoadForwarding = 54 => PreAllocation,
    UnsignedPowerOfTwoRemainderMask = 55 => TargetOperations,
    X86ScaledIndexedLoad = 56 => TargetOperations,
    SelectedAcyclicCallInlining = 57 => SelectedLowering,
    SelectedPackedVectorPromotion = 58 => SelectedLowering,
    X86ThreadDirectBranches = 59 => FunctionRelativeLayout,
    X86ElideFallthroughJumps = 60 => FunctionRelativeLayout,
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

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct OptimizationSelections {
    selected: Vec<Optimization>, // Sorted in declaration order and duplicate-free.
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
    pub fn new(
        selected: impl IntoIterator<Item = Optimization>,
    ) -> Result<Self, DuplicateOptimization> {
        let mut selected = selected.into_iter().collect::<Vec<_>>();
        selected.sort_unstable();
        for pair in selected.windows(2) {
            if pair[0] == pair[1] {
                return Err(DuplicateOptimization(pair[0]));
            }
        }
        Ok(Self { selected })
    }

    pub fn is_empty(&self) -> bool {
        self.selected.is_empty()
    }

    pub fn as_slice(&self) -> &[Optimization] {
        &self.selected
    }

    pub fn contains(&self, optimization: Optimization) -> bool {
        self.selected.binary_search(&optimization).is_ok()
    }

    pub fn for_phase(&self, phase: OptimizationExecutionPhase) -> Self {
        Self {
            selected: self
                .selected
                .iter()
                .copied()
                .filter(|optimization| optimization.execution_phase() == phase)
                .collect(),
        }
    }

    pub fn project_phase(&self, phase: OptimizationExecutionPhase) -> OptimizationPhaseSelections {
        OptimizationPhaseSelections {
            phase,
            complete_selection: self.identity(),
            selected: self.for_phase(phase),
        }
    }

    pub fn project_psi(&self) -> PsiOptimizationSelectionProjection {
        let selected = optimization::PsiOptimizationSelections::new(
            self.selected
                .iter()
                .filter_map(|optimization| optimization.optimization()),
        )
        .expect("the unified-to-Psi optimization map is injective");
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
                selected: Self {
                    selected: self
                        .selected
                        .iter()
                        .copied()
                        .filter(|optimization| optimization.execution_phase().is_post_terminal())
                        .collect(),
                },
            },
        }
    }

    pub fn identity(&self) -> OptimizationSelectionIdentity {
        let mut digest =
            ::wire::digest_encoder::DomainDigestEncoder::new(SELECTION_IDENTITY_DOMAIN);
        for optimization in &self.selected {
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
