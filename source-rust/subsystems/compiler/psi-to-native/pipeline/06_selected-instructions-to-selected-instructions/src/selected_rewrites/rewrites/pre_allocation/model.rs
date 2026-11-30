use std::sync::Arc;

use crate::selected_rewrites::{
    AddressFoldError, AllocationLegalityError, ConstantBooleanError, ConstantBranchError,
    CopiedCallOperandError, CopyRemovalError, DeadCompareError, EquivalentCompareError,
    LiveRangeError, LivenessError, MachineEffectStageError, RedundantCompareError,
    RedundantExtensionError, StagedOptimizedAllocationLegality,
    StagedOptimizedAllocationLegalityCustodyReceipt, StoredLoadForwardingError,
    ValidatedAddressFold, ValidatedAllocationLegality, ValidatedConstantBoolean,
    ValidatedConstantBranch, ValidatedCopiedCallOperand, ValidatedCopyRemoval,
    ValidatedDeadCompare, ValidatedEquivalentCompare, ValidatedLiveRanges, ValidatedLiveness,
    ValidatedRedundantCompare, ValidatedRedundantExtension, ValidatedStoredLoadForwarding,
};
use optimization_core::{
    Optimization, OptimizationSelectionIdentity, OptimizationSelections, OptimizationWorkBudget,
    OptimizationWorkUsage,
};
use selected_instructions::{SelectedInstructionId, SelectedInstructionPlan};

pub use selected_instruction_analyses::rewriting::PreAllocationPolicy;

macro_rules! transformation_accessors {
    ($( $name:ident : $( $call:ident ).+ -> $ret:ty ; )+) => {
        $(
            pub fn $name(&self) -> $ret {
                match self {
                    Self::CopyRemoval(payload) => payload.$($call()).+,
                    Self::RedundantExtension(payload) => payload.$($call()).+,
                    Self::AddressFold(payload) => payload.$($call()).+,
                    Self::ConstantBoolean(payload) => payload.$($call()).+,
                    Self::ConstantBranch(payload) => payload.$($call()).+,
                    Self::DeadCompare(payload) => payload.$($call()).+,
                    Self::RedundantCompare(payload) => payload.$($call()).+,
                    Self::EquivalentCompare(payload) => payload.$($call()).+,
                    Self::CopiedCallOperand(payload) => payload.$($call()).+,
                    Self::StoredLoadForwarding(payload) => payload.$($call()).+,
                }
            }
        )+
    };
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ValidatedPreAllocationTransformation {
    CopyRemoval(ValidatedCopyRemoval),
    RedundantExtension(ValidatedRedundantExtension),
    AddressFold(ValidatedAddressFold),
    ConstantBoolean(ValidatedConstantBoolean),
    ConstantBranch(ValidatedConstantBranch),
    DeadCompare(ValidatedDeadCompare),
    RedundantCompare(ValidatedRedundantCompare),
    EquivalentCompare(ValidatedEquivalentCompare),
    CopiedCallOperand(ValidatedCopiedCallOperand),
    StoredLoadForwarding(ValidatedStoredLoadForwarding),
}

impl ValidatedPreAllocationTransformation {
    transformation_accessors! {
        transformed : transformed -> &SelectedInstructionPlan;
        shared_transformed : shared_transformed -> Arc<SelectedInstructionPlan>;
        optimization_unit : receipt . optimization_unit -> optimization_core::OptimizationUnitIdentity;
        work_schedule : receipt . work_schedule -> semantic_vocabulary::WorkScheduleIdentity;
        function_index : receipt . function_index -> usize;
    }

    pub fn instruction(&self) -> SelectedInstructionId {
        match self {
            Self::CopyRemoval(removal) => removal.receipt().copy(),
            Self::RedundantExtension(removal) => removal.receipt().extension(),
            Self::AddressFold(fold) => fold.receipt().access(),
            Self::ConstantBoolean(fold) => fold.receipt().materialization(),
            Self::ConstantBranch(fold) => fold.receipt().branch(),
            Self::DeadCompare(removal) => removal.receipt().compare(),
            Self::RedundantCompare(removal) => removal.receipt().compare(),
            Self::EquivalentCompare(removal) => removal.receipt().compare(),
            Self::CopiedCallOperand(reroute) => reroute.receipt().call(),
            Self::StoredLoadForwarding(forwarding) => forwarding.receipt().load(),
        }
    }

    /// Which rule this rewrite applied. The step keeps the rewrite and
    /// the programs it read and wrote; the kind is what the program's
    /// transformation ledger records.
    pub fn kind(&self) -> PreAllocationTransformationKind {
        macro_rules! project {
            ($($variant:ident),* $(,)?) => {
                match self {
                    $(Self::$variant(_) => PreAllocationTransformationKind::$variant,)*
                }
            };
        }
        project!(
            CopyRemoval,
            RedundantExtension,
            AddressFold,
            ConstantBoolean,
            ConstantBranch,
            DeadCompare,
            RedundantCompare,
            EquivalentCompare,
            CopiedCallOperand,
            StoredLoadForwarding,
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PreAllocationTransformationKind {
    CopyRemoval,
    RedundantExtension,
    AddressFold,
    ConstantBoolean,
    ConstantBranch,
    DeadCompare,
    RedundantCompare,
    EquivalentCompare,
    CopiedCallOperand,
    StoredLoadForwarding,
}

impl From<PreAllocationTransformationKind>
    for register_homes::PostAllocationSelectedTransformation
{
    fn from(kind: PreAllocationTransformationKind) -> Self {
        macro_rules! forward {
            ($($variant:ident),* $(,)?) => {
                match kind {
                    $(PreAllocationTransformationKind::$variant => Self::$variant,)*
                }
            };
        }
        forward!(
            CopyRemoval,
            RedundantExtension,
            AddressFold,
            ConstantBoolean,
            ConstantBranch,
            DeadCompare,
            RedundantCompare,
            EquivalentCompare,
            CopiedCallOperand,
            StoredLoadForwarding,
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StagedOptimizedPreAllocationStep {
    pub(crate) transformation: ValidatedPreAllocationTransformation,
    pub(crate) liveness: ValidatedLiveness,
    pub(crate) ranges: ValidatedLiveRanges,
    pub(crate) legality: ValidatedAllocationLegality,
    pub(crate) declined: usize,
    pub(crate) evaluated: usize,
}

impl StagedOptimizedPreAllocationStep {
    pub const fn transformation(&self) -> &ValidatedPreAllocationTransformation {
        &self.transformation
    }
    validated_analysis_accessors!();
    receipt_accessor_rows!(ref StagedOptimizedPreAllocationStep {
        declined: usize,
        evaluated: usize,
    });
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StagedOptimizedPreAllocationAttempt {
    pub(crate) candidates: usize,
    pub(crate) declined: usize,
}

impl StagedOptimizedPreAllocationAttempt {
    receipt_accessor_rows!(ref StagedOptimizedPreAllocationAttempt {
            candidates: usize,
            declined: usize,
    });
}

#[derive(Debug)]
pub struct StagedPreAllocationOptimizationRun {
    pub(crate) source: StagedOptimizedAllocationLegality,
    pub(crate) selections: OptimizationSelections,
    pub(crate) pre_allocation_selections: OptimizationSelections,
    pub(crate) policy: PreAllocationPolicy,
    pub(crate) steps: Vec<StagedOptimizedPreAllocationStep>,
    pub(crate) attempt: StagedOptimizedPreAllocationAttempt,
    pub(crate) custody: StagedPreAllocationOptimizationCustodyReceipt,
}

impl StagedPreAllocationOptimizationRun {
    pub const fn source_legality_stage(&self) -> &StagedOptimizedAllocationLegality {
        &self.source
    }
    pub const fn selections(&self) -> &OptimizationSelections {
        &self.selections
    }
    pub const fn pre_allocation_selections(&self) -> &OptimizationSelections {
        &self.pre_allocation_selections
    }
    receipt_accessor_rows!(ref StagedPreAllocationOptimizationRun {
        policy: PreAllocationPolicy,
    });
    pub fn steps(&self) -> &[StagedOptimizedPreAllocationStep] {
        &self.steps
    }
    pub const fn attempt(&self) -> &StagedOptimizedPreAllocationAttempt {
        &self.attempt
    }
    pub const fn custody(&self) -> &StagedPreAllocationOptimizationCustodyReceipt {
        &self.custody
    }
    pub fn current(&self) -> crate::selected_rewrites::SelectedProgramRef<'_> {
        match self.steps.last() {
            Some(step) => crate::selected_rewrites::SelectedProgramRef::new(&step.transformation),
            None => crate::selected_rewrites::SelectedProgramRef::new(self.source.selected()),
        }
    }
    pub fn liveness(&self) -> &ValidatedLiveness {
        match self.steps.last() {
            Some(step) => step.liveness(),
            None => self.source.liveness(),
        }
    }
    pub fn ranges(&self) -> &ValidatedLiveRanges {
        match self.steps.last() {
            Some(step) => step.ranges(),
            None => self.source.ranges(),
        }
    }
    pub fn legality(&self) -> &ValidatedAllocationLegality {
        match self.steps.last() {
            Some(step) => step.legality(),
            None => self.source.legality(),
        }
    }
}

impl StagedPreAllocationOptimizationRun {
    /// What this run did, as evidence the allocated program carries.
    pub(crate) fn record(&self) -> selected_instruction_analyses::SelectedOptimizationRecord {
        let applied = self
            .custody
            .iterations
            .iter()
            .map(|iteration| iteration.transformation().into())
            .collect::<Vec<_>>();
        let source = self.source.record();
        selected_instruction_analyses::SelectedOptimizationRecord {
            selected_lowering_output: source.selected_lowering_output.clone(),
            pre_allocation_output: Some(
                crate::selected_rewrites::SelectedProgramView::shared_selected_plan(
                    &self.current(),
                ),
            ),
            transformations: source.followed_by(&applied),
        }
    }

    /// The program the run ended with and the analyses it validated for it.
    pub(crate) fn rewritten(
        &self,
    ) -> crate::selected_rewrites::selected_optimization::RewrittenProgram<'_> {
        crate::selected_rewrites::selected_optimization::RewrittenProgram {
            selected: self.current(),
            liveness: self.liveness(),
            ranges: self.ranges(),
            legality: self.legality(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StagedPreAllocationOptimizationCustodyReceipt {
    pub(crate) source: StagedOptimizedAllocationLegalityCustodyReceipt,
    pub(crate) selections: OptimizationSelectionIdentity,
    pub(crate) pre_allocation_selections: OptimizationSelectionIdentity,
    pub(crate) policy: PreAllocationPolicy,
    pub(crate) budget: OptimizationWorkBudget,
    pub(crate) usage: OptimizationWorkUsage,
    pub(crate) iteration_bound: usize,
    pub(crate) removal_count: usize,
    pub(crate) initial_virtual_register_count: usize,
    pub(crate) iterations: Vec<StagedOptimizedPreAllocationIterationReceipt>,
    pub(crate) attempt: StagedOptimizedPreAllocationAttemptReceipt,
    pub(crate) final_virtual_register_count: usize,
}

impl StagedPreAllocationOptimizationCustodyReceipt {
    receipt_accessor_rows!(ref StagedPreAllocationOptimizationCustodyReceipt {
            source: StagedOptimizedAllocationLegalityCustodyReceipt,
            selections: OptimizationSelectionIdentity,
            pre_allocation_selections: OptimizationSelectionIdentity,
            policy: PreAllocationPolicy,
            budget: OptimizationWorkBudget,
            usage: OptimizationWorkUsage,
            iteration_bound: usize,
            removal_count: usize,
            initial_virtual_register_count: usize,
            attempt: StagedOptimizedPreAllocationAttemptReceipt,
            final_virtual_register_count: usize,
    });
    pub fn iterations(&self) -> &[StagedOptimizedPreAllocationIterationReceipt] {
        &self.iterations
    }
}

copy_receipt! {
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct StagedOptimizedPreAllocationIterationReceipt {
        pub(crate) transformation: PreAllocationTransformationKind,
        pub(crate) function_index: usize,
        pub(crate) instruction: SelectedInstructionId,
        pub(crate) declined: usize,
        pub(crate) evaluated: usize,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StagedOptimizedPreAllocationAttemptReceipt {
    pub(crate) candidates: usize,
    pub(crate) declined: usize,
}

impl StagedOptimizedPreAllocationAttemptReceipt {
    receipt_accessor_rows!(StagedOptimizedPreAllocationAttemptReceipt {
        candidates: usize,
        declined: usize,
    });
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OptimizedPreAllocationCustodyError {
    CandidateFrontierMismatch,
    CopyRemoval(CopyRemovalError),
    RedundantExtension(RedundantExtensionError),
    AddressFold(AddressFoldError),
    ConstantBoolean(ConstantBooleanError),
    ConstantBranch(ConstantBranchError),
    DeadCompare(DeadCompareError),
    RedundantCompare(RedundantCompareError),
    EquivalentCompare(EquivalentCompareError),
    CopiedCallOperand(CopiedCallOperandError),
    StoredLoadForwarding(StoredLoadForwardingError),
    MachineEffects(MachineEffectStageError),
    Liveness(LivenessError),
    LiveRanges(LiveRangeError),
    AllocationLegality(AllocationLegalityError),
    RemainingTransitions {
        count: usize,
    },
    StepMismatch {
        step: usize,
    },
    TerminalAttemptMismatch,
    ReceiptMismatch,
    MissingPreAllocationOptimization,
    UnsupportedPreAllocationOptimization(Optimization),
    PreAllocationMeasureMismatch {
        previous: usize,
        current: usize,
    },
    PreAllocationIterationBoundExceeded {
        bound: usize,
    },
    SelectionProjectionMismatch,
    WorkOverflow,
    PreAllocationBudgetExceeded {
        required: OptimizationWorkUsage,
        budget: OptimizationWorkBudget,
    },
}

failed_display!(
    OptimizedPreAllocationCustodyError,
    "optimized pre-allocation staging failed"
);
