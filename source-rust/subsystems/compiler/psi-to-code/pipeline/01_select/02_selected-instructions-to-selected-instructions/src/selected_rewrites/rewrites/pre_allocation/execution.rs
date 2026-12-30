// Runs the pre-allocation fixed-point driver over `CandidateFrontier`, dispatching
// per-rule candidate attempts, enforcing `ProgressMeasure` descent, and reanalyzing changed functions.

use crate::selected_rewrites::{
    ForwardingScratch, StoredLoadForwardingError, forward_selected_stored_load,
};
use selected_instruction_analyses::SelectedProgramView;

use crate::selected_rewrites::analyses::prepared_machine_effect_catalog;
use crate::selected_rewrites::analyses::{RecoveryReanalysisError, reanalyze_rewritten_functions};
use crate::selected_rewrites::rewrites::{
    SelectedFunction, address_fold_measured_steps, copied_call_operand_measured_steps,
    copy_removal_measured_steps, dead_compare_measured_steps, fold_selected_address,
    fold_selected_constant_boolean, fold_selected_constant_branch,
    fold_selected_copied_call_operand, redundant_extension_measured_steps, remove_dead_compare,
    remove_equivalent_compare, remove_redundant_compare, remove_selected_copy,
    remove_selected_redundant_extension,
};
use crate::selected_rewrites::{
    AddressFoldError, ConstantBooleanError, ConstantBranchError, CopiedCallOperandError,
    CopyRemovalError, DeadCompareError, EquivalentCompareError, OptimizedPreAllocationCustodyError,
    PreAllocationPolicy, RedundantCompareError, RedundantExtensionError, SelectedProgramRef,
    StagedOptimizedAllocationLegality, StagedOptimizedAllocationLegalityCustodyReceipt,
    StagedOptimizedPreAllocationAttempt, StagedOptimizedPreAllocationAttemptReceipt,
    StagedOptimizedPreAllocationIterationReceipt, StagedOptimizedPreAllocationStep,
    StagedPreAllocationOptimizationCustodyReceipt, StagedPreAllocationOptimizationRun,
    ValidatedPreAllocationTransformation,
};
use crate::selected_rewrites::{
    ValidatedAllocationLegality, ValidatedLiveRanges, ValidatedLiveness,
};
use optimization_core::{OptimizationSelections, OptimizationWorkBudget, OptimizationWorkUsage};
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::RegisterOperandAccess;
use selected_instructions::{
    SelectedInstruction, SelectedInstructionKind, SelectedInstructionPlan, terminator_instruction,
};

use super::PRE_ALLOCATION_RULE_CATALOG;
#[path = "progress_measure.rs"]
mod progress_measure;
use progress_measure::ProgressMeasure;

pub(crate) enum CandidateAttempt {
    Clean {
        declined: usize,
        evaluated: usize,
        validation_steps: u64,
    },
    Applied {
        transformation: ValidatedPreAllocationTransformation,
        declined: usize,
        evaluated: usize,
        validation_steps: u64,
    },
}

impl CandidateAttempt {
    pub(crate) fn clean(declined: usize, evaluated: usize, validation_steps: u64) -> Self {
        Self::Clean {
            declined,
            evaluated,
            validation_steps,
        }
    }

    pub(crate) fn applied(
        transformation: ValidatedPreAllocationTransformation,
        declined: usize,
        evaluated: usize,
        validation_steps: u64,
    ) -> Self {
        Self::Applied {
            transformation,
            declined,
            evaluated,
            validation_steps,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum CandidatePosition {
    Body(usize),
    Terminator,
}

#[derive(Clone, Copy)]
pub(crate) struct CandidateSite {
    function_index: usize,
    block_index: usize,
    position: CandidatePosition,
}

impl CandidateSite {
    fn instruction(
        self,
        plan: &SelectedInstructionPlan,
    ) -> Result<&SelectedInstruction, OptimizedPreAllocationCustodyError> {
        let block = plan
            .functions
            .get(self.function_index)
            .and_then(|function| function.blocks.get(self.block_index))
            .ok_or(OptimizedPreAllocationCustodyError::CandidateFrontierMismatch)?;
        match self.position {
            CandidatePosition::Body(position) => block
                .instructions
                .get(position)
                .ok_or(OptimizedPreAllocationCustodyError::CandidateFrontierMismatch),
            CandidatePosition::Terminator => Ok(terminator_instruction(&block.terminator)),
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub(crate) enum PreAllocationCandidateSurface {
    Body(fn(SelectedInstructionKind) -> bool),
    Terminator(fn(SelectedInstructionKind) -> bool),
}

impl PreAllocationCandidateSurface {
    pub(crate) const fn body(predicate: fn(SelectedInstructionKind) -> bool) -> Self {
        Self::Body(predicate)
    }

    pub(crate) const fn terminator(predicate: fn(SelectedInstructionKind) -> bool) -> Self {
        Self::Terminator(predicate)
    }

    fn admits(self, position: CandidatePosition, instruction: &SelectedInstruction) -> bool {
        match (self, position) {
            (Self::Body(predicate), CandidatePosition::Body(_)) => predicate(instruction.kind),
            (Self::Terminator(predicate), CandidatePosition::Terminator) => {
                predicate(instruction.kind)
            }
            _ => false,
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct PreAllocationRuleAdmission {
    surface: PreAllocationCandidateSurface,
    attempt: PreAllocationSiteAttempt,
}

pub(crate) type PreAllocationSiteAttempt =
    fn(
        SelectedProgramRef<'_>,
        CandidateSite,
        &mut PreAllocationAdmissionContext<'_>,
    ) -> Result<CandidateAttempt, OptimizedPreAllocationCustodyError>;

impl PreAllocationRuleAdmission {
    pub(crate) const fn new(
        surface: PreAllocationCandidateSurface,
        attempt: PreAllocationSiteAttempt,
    ) -> Self {
        Self { surface, attempt }
    }

    pub(crate) fn admits(
        &self,
        position: CandidatePosition,
        instruction: &SelectedInstruction,
    ) -> bool {
        self.surface.admits(position, instruction)
    }

    pub(crate) fn attempt(&self) -> PreAllocationSiteAttempt {
        self.attempt
    }
}

pub(crate) struct PreAllocationAdmissionContext<'environment> {
    pub(crate) environment: &'environment ValidatedTargetRegisterEnvironment,
    pub(crate) budget: OptimizationWorkBudget,
    forwarding: Option<Box<ForwardingScratch>>,
    effect_catalog: Option<std::sync::Arc<selected_instructions::PreparedMachineEffectCatalog>>,
}

impl<'environment> PreAllocationAdmissionContext<'environment> {
    pub(crate) const fn new(
        environment: &'environment ValidatedTargetRegisterEnvironment,
        budget: OptimizationWorkBudget,
    ) -> Self {
        Self {
            environment,
            budget,
            forwarding: None,
            effect_catalog: None,
        }
    }

    fn effect_catalog(
        &mut self,
    ) -> Result<
        &selected_instructions::PreparedMachineEffectCatalog,
        OptimizedPreAllocationCustodyError,
    > {
        if self.effect_catalog.is_none() {
            let catalog = prepared_machine_effect_catalog(
                self.environment.target(),
                self.environment.constraints(),
            )
            .map_err(OptimizedPreAllocationCustodyError::MachineEffects)?;
            self.effect_catalog = Some(catalog);
        }
        Ok(self
            .effect_catalog
            .as_deref()
            .expect("effect catalog initialized"))
    }
}

enum CandidateDisposition {
    Ready,
    Declined {
        revision: usize,
        candidates: usize,
        declined: usize,
    },
    Retired,
}

struct PendingCandidate {
    family_index: usize,
    site: CandidateSite,
    disposition: CandidateDisposition,
}

impl PendingCandidate {
    fn order(&self) -> (usize, usize, usize, CandidatePosition) {
        (
            self.family_index,
            self.site.function_index,
            self.site.block_index,
            self.site.position,
        )
    }
}

struct CandidateFrontier {
    pending: Vec<PendingCandidate>, // Kept sorted by `PendingCandidate::order` for deterministic dispatch and binary-search reinsertion.
    function_revisions: Vec<usize>, // Monotonic per-function revision; a declined candidate reopens whenever its function's revision advances.
    policy: PreAllocationPolicy,
}

impl CandidateFrontier {
    fn new(policy: PreAllocationPolicy, plan: &SelectedInstructionPlan) -> Self {
        let mut frontier = Self {
            pending: Vec::new(),
            function_revisions: vec![1; plan.functions.len()],
            policy,
        };
        for (family_index, row) in PRE_ALLOCATION_RULE_CATALOG.iter().enumerate() {
            if !policy.contains(row.payload().policy()) {
                continue;
            }
            let admission = row.payload().admission();
            for (function_index, function) in plan.functions.iter().enumerate() {
                if plan
                    .contracts
                    .function_abi(function.machine)
                    .is_some_and(|abi| {
                        abi.assembly_verbatim || abi.assembly_hardware_entry.is_some()
                    })
                {
                    continue;
                }
                for (block_index, block) in function.blocks.iter().enumerate() {
                    for (position, instruction) in block.instructions.iter().enumerate() {
                        let site = CandidateSite {
                            function_index,
                            block_index,
                            position: CandidatePosition::Body(position),
                        };
                        if admission.admits(site.position, instruction) {
                            frontier.pending.push(PendingCandidate {
                                family_index,
                                site,
                                disposition: CandidateDisposition::Ready,
                            });
                        }
                    }
                    let site = CandidateSite {
                        function_index,
                        block_index,
                        position: CandidatePosition::Terminator,
                    };
                    if admission.admits(site.position, terminator_instruction(&block.terminator)) {
                        frontier.pending.push(PendingCandidate {
                            family_index,
                            site,
                            disposition: CandidateDisposition::Ready,
                        });
                    }
                }
            }
        }
        frontier
    }

    fn is_ready(&self, position: usize) -> bool {
        let candidate = &self.pending[position];
        match candidate.disposition {
            CandidateDisposition::Ready => true,
            CandidateDisposition::Declined { revision, .. } => {
                revision != self.function_revisions[candidate.site.function_index]
            }
            CandidateDisposition::Retired => false,
        }
    }

    fn committed(
        &mut self,
        site: CandidateSite,
        previous_body_count: usize,
        plan: &SelectedInstructionPlan,
    ) -> Result<(), OptimizedPreAllocationCustodyError> {
        let function = plan
            .functions
            .get(site.function_index)
            .ok_or(OptimizedPreAllocationCustodyError::CandidateFrontierMismatch)?;
        let block = function
            .blocks
            .get(site.block_index)
            .ok_or(OptimizedPreAllocationCustodyError::CandidateFrontierMismatch)?;
        let removed = previous_body_count.saturating_sub(block.instructions.len());
        let inserted = block.instructions.len().saturating_sub(previous_body_count);
        if removed > 1 || inserted > crate::selected_rewrites::rewrites::load_forwarding::MAX_PREFIX
        {
            return Err(OptimizedPreAllocationCustodyError::CandidateFrontierMismatch);
        }
        let revision = &mut self.function_revisions[site.function_index];
        *revision = revision
            .checked_add(1)
            .ok_or(OptimizedPreAllocationCustodyError::WorkOverflow)?;
        for candidate in &mut self.pending {
            if candidate.site.function_index != site.function_index {
                continue;
            }
            if (removed != 0 || inserted != 0) && candidate.site.block_index == site.block_index {
                let CandidatePosition::Body(edited) = site.position else {
                    return Err(OptimizedPreAllocationCustodyError::CandidateFrontierMismatch);
                };
                if let CandidatePosition::Body(position) = &mut candidate.site.position {
                    if *position == edited {
                        candidate.disposition = CandidateDisposition::Retired;
                        continue;
                    }
                    if *position > edited {
                        *position = *position - removed + inserted;
                    }
                }
            }
            let admitted = PRE_ALLOCATION_RULE_CATALOG[candidate.family_index]
                .payload()
                .admission()
                .admits(candidate.site.position, candidate.site.instruction(plan)?);
            if !admitted {
                candidate.disposition = CandidateDisposition::Retired;
            }
        }
        self.pending
            .retain(|candidate| !matches!(candidate.disposition, CandidateDisposition::Retired));
        // Classify every instruction in the replacement, including any
        // newly introduced extension that can itself be simplified.
        if removed != 0 {
            return Ok(());
        }
        for offset in 0..=inserted {
            let mut site = site;
            if let CandidatePosition::Body(position) = &mut site.position {
                *position += offset;
            }
            let instruction = site.instruction(plan)?;
            for (family_index, row) in PRE_ALLOCATION_RULE_CATALOG.iter().enumerate() {
                if !self.policy.contains(row.payload().policy())
                    || !row.payload().admission().admits(site.position, instruction)
                {
                    continue;
                }
                let candidate = PendingCandidate {
                    family_index,
                    site,
                    disposition: CandidateDisposition::Ready,
                };
                if let Err(position) = self
                    .pending
                    .binary_search_by_key(&candidate.order(), PendingCandidate::order)
                {
                    self.pending.insert(position, candidate);
                }
            }
        }
        Ok(())
    }
}

// Ordinary legality refusals decline a single candidate site, whereas budget, identity,
// and replay mismatches indicate a run-level failure that must abort the pass.
macro_rules! retryable_candidate_error {
    ($error:ident, $binding:ident) => {
        $binding @ ($error::WorkBudgetExceeded
            | $error::IdentityOverflow
            | $error::ReplayMismatch)
    };
}

macro_rules! pre_allocation_candidate {
    (
        $(#[$meta:meta])*
        $name:ident,
        $current:ident, $function_index:ident, $function:ident, $instruction:ident,
        $context:ident,
        $(setup: $setup:stmt;)*
        audit: $audit:expr,
        reach: $reach:expr,
        transformation: $transformation:ident,
        refusal: $refusal:ident,
        custody: $custody:ident $(,)?
    ) => {
        $(#[$meta])*
        pub(crate) fn $name(
            current: SelectedProgramRef<'_>,
            site: CandidateSite,
            context: &mut PreAllocationAdmissionContext<'_>,
        ) -> Result<CandidateAttempt, OptimizedPreAllocationCustodyError> {
            let ($function_index, $function, $instruction) = candidate_context(&current, site)?;
            let $current = &current;
            let $context = context;
            $( $setup )*
            let audit_cost = $audit;
            let charged = charge(0, audit_cost)?;
            match $reach {
                Ok(removal) => Ok(CandidateAttempt::applied(
                    ValidatedPreAllocationTransformation::$transformation(removal),
                    0,
                    1,
                    charge(charged, audit_cost)?,
                )),
                Err(retryable_candidate_error!($refusal, error)) => {
                    Err(OptimizedPreAllocationCustodyError::$custody(error))
                }
                Err(_) => Ok(CandidateAttempt::clean(1, 1, charged)),
            }
        }
    };
}

pub(crate) fn is_copy_i64(kind: SelectedInstructionKind) -> bool {
    kind == SelectedInstructionKind::CopyI64
}

fn is_narrow_load(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        selected_instructions::load_width_triple_pattern!(..)
            | SelectedInstructionKind::Load8Indexed
            | SelectedInstructionKind::Load16Indexed
            | SelectedInstructionKind::Load32Indexed
    )
}

pub(crate) fn is_load_candidate(kind: SelectedInstructionKind) -> bool {
    is_narrow_load(kind)
        || matches!(
            kind,
            SelectedInstructionKind::Load64 { .. }
                | SelectedInstructionKind::Load64Indexed
                | SelectedInstructionKind::Load8Frame { .. }
                | SelectedInstructionKind::Load16Frame { .. }
                | SelectedInstructionKind::Load32Frame { .. }
                | SelectedInstructionKind::Load64Frame { .. }
                | SelectedInstructionKind::PackedLoad128Frame { .. }
                | SelectedInstructionKind::PackedLoad128 { .. }
                | SelectedInstructionKind::PackedLoad256 { .. }
                | SelectedInstructionKind::PackedLoad512 { .. }
        )
}

pub(crate) fn is_extension_candidate(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::ZeroExtendU8
            | SelectedInstructionKind::ZeroExtendU16
            | SelectedInstructionKind::ZeroExtendU32
            | SelectedInstructionKind::SignExtendI8
            | SelectedInstructionKind::SignExtendI16
            | SelectedInstructionKind::SignExtendI32
    )
}

pub(crate) fn is_fold_consumer(kind: SelectedInstructionKind) -> bool {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Targeted address-fold candidate surface predicate; unmatched kinds return false.
    match kind {
        selected_instructions::load_width_triple_pattern!(..)
        | SelectedInstructionKind::Load64 { .. }
        | SelectedInstructionKind::PackedLoad32ZeroExtend { .. }
        | SelectedInstructionKind::PackedLoad64ZeroExtend { .. }
        | SelectedInstructionKind::PackedLoad128 { .. }
        | SelectedInstructionKind::PackedStore32 { .. }
        | SelectedInstructionKind::PackedStore64 { .. }
        | SelectedInstructionKind::PackedStore128 { .. }
        | SelectedInstructionKind::AddressOffset { .. } => true,
        SelectedInstructionKind::Store { byte_size, .. } => {
            matches!(byte_size, 1 | 2 | 4 | 8)
        }
        _ => false,
    }
}

pub(crate) fn is_boolean_reader(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::MaterializeBooleanEqual
            | SelectedInstructionKind::MaterializeBooleanNotEqual
            | SelectedInstructionKind::MaterializeBooleanU64LessThan
            | SelectedInstructionKind::MaterializeBooleanI64LessThan
            | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
            | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
    )
}

pub(crate) fn is_branch_reader(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::ConditionalBranchNonZero
            | SelectedInstructionKind::ConditionalBranchZero
            | SelectedInstructionKind::ConditionalBranchU64LessThan
            | SelectedInstructionKind::ConditionalBranchI64LessThan
            | SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual
            | SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual
            | SelectedInstructionKind::ConditionalBranchU64LessOrEqual
            | SelectedInstructionKind::ConditionalBranchU64GreaterThan
    )
}

pub(crate) fn is_compare_publisher(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::CompareI64
            | SelectedInstructionKind::CompareI64Immediate { .. }
            | SelectedInstructionKind::CompareI64Zero
    )
}

fn published_flag_units(instruction: &SelectedInstruction) -> usize {
    let mut count = 0usize;
    for (def_index, unit) in instruction.implicit_defs.iter().enumerate() {
        if !instruction.implicit_defs[..def_index].contains(unit) {
            count += 1;
        }
    }
    for (clobber_index, unit) in instruction.clobbers.iter().enumerate() {
        if !instruction.implicit_defs.contains(unit)
            && !instruction.clobbers[..clobber_index].contains(unit)
        {
            count += 1;
        }
    }
    count
}

pub(crate) fn is_call_consumer(kind: SelectedInstructionKind) -> bool {
    matches!(kind, selected_instructions::selected_call_pattern!(..))
}

fn candidate_context<'a>(
    current: &'a SelectedProgramRef<'a>,
    site: CandidateSite,
) -> Result<
    (usize, &'a SelectedFunction, &'a SelectedInstruction),
    OptimizedPreAllocationCustodyError,
> {
    let function_index = site.function_index;
    let function = &current.selected_plan().functions[function_index];
    let instruction = site.instruction(current.selected_plan())?;
    Ok((function_index, function, instruction))
}

pre_allocation_candidate!(
    #[doc = "Admit the current copy. Ordinary legality refusals decline the site;"]
    #[doc = "budget, identity and validator failures abort the run. Published"]
    #[doc = "measured-step costs charge the admission audit and, on commit, its"]
    #[doc = "independent validation."]
    copy_removal_candidate,
    current, function_index, function, instruction, context,
    audit: copy_removal_measured_steps(current.selected_plan(), function)
        .map_err(OptimizedPreAllocationCustodyError::CopyRemoval)?,
    reach: remove_selected_copy(
        current,
        function_index,
        instruction.id,
        context.environment,
        context.budget,
    ),
    transformation: CopyRemoval,
    refusal: CopyRemovalError,
    custody: CopyRemoval,
);

pre_allocation_candidate!(
    #[doc = "Admit the current extension under its own measured-step contract."]
    extension_removal_candidate,
    current, function_index, function, instruction, context,
    audit: redundant_extension_measured_steps(current.selected_plan(), function)
        .map_err(OptimizedPreAllocationCustodyError::RedundantExtension)?,
    reach: remove_selected_redundant_extension(
        current,
        function_index,
        instruction.id,
        context.environment,
        context.budget,
    ),
    transformation: RedundantExtension,
    refusal: RedundantExtensionError,
    custody: RedundantExtension,
);

pub(crate) fn address_fold_candidate(
    current: SelectedProgramRef<'_>,
    site: CandidateSite,
    context: &mut PreAllocationAdmissionContext<'_>,
) -> Result<CandidateAttempt, OptimizedPreAllocationCustodyError> {
    use crate::selected_rewrites::address_and_load_rewrites::address_fold::admission::AddressFoldSite;
    let CandidatePosition::Body(consumer_index) = site.position else {
        return Err(OptimizedPreAllocationCustodyError::CandidateFrontierMismatch);
    };
    let (function_index, function, _) = candidate_context(&current, site)?;
    let (fold_site, probe_steps) =
        AddressFoldSite::find(function, site.block_index, consumer_index)
            .map_err(OptimizedPreAllocationCustodyError::AddressFold)?;
    let Some(fold_site) = fold_site else {
        return Ok(CandidateAttempt::clean(1, 1, probe_steps));
    };
    let audit = address_fold_measured_steps(current.selected_plan(), function)
        .map_err(OptimizedPreAllocationCustodyError::AddressFold)?;
    match fold_selected_address(
        &current,
        function_index,
        fold_site,
        context.environment,
        context.budget,
    ) {
        Ok(fold) => Ok(CandidateAttempt::applied(
            ValidatedPreAllocationTransformation::AddressFold(fold),
            0,
            1,
            charge(audit, audit)?,
        )),
        Err(retryable_candidate_error!(AddressFoldError, error)) => {
            Err(OptimizedPreAllocationCustodyError::AddressFold(error))
        }
        Err(_) => Ok(CandidateAttempt::clean(1, 1, audit)),
    }
}

pub(crate) fn constant_boolean_candidate(
    current: SelectedProgramRef<'_>,
    site: CandidateSite,
    context: &mut PreAllocationAdmissionContext<'_>,
) -> Result<CandidateAttempt, OptimizedPreAllocationCustodyError> {
    let (function_index, _, instruction) = candidate_context(&current, site)?;
    let environment = context.environment;
    let budget = context.budget;
    let effect_catalog = context.effect_catalog()?;
    let (result, charged) = fold_selected_constant_boolean(
        &current,
        function_index,
        instruction.id,
        environment,
        effect_catalog,
        budget,
    );
    match result {
        Ok(fold) => Ok(CandidateAttempt::applied(
            ValidatedPreAllocationTransformation::ConstantBoolean(fold),
            0,
            1,
            charged,
        )),
        Err(retryable_candidate_error!(ConstantBooleanError, error)) => {
            Err(OptimizedPreAllocationCustodyError::ConstantBoolean(error))
        }
        Err(_) => Ok(CandidateAttempt::clean(1, 1, charged)),
    }
}

pub(crate) fn constant_branch_candidate(
    current: SelectedProgramRef<'_>,
    site: CandidateSite,
    context: &mut PreAllocationAdmissionContext<'_>,
) -> Result<CandidateAttempt, OptimizedPreAllocationCustodyError> {
    let (function_index, _, instruction) = candidate_context(&current, site)?;
    let environment = context.environment;
    let budget = context.budget;
    let effect_catalog = context.effect_catalog()?;
    let (result, charged) = fold_selected_constant_branch(
        &current,
        function_index,
        instruction.id,
        environment,
        effect_catalog,
        budget,
    );
    match result {
        Ok(fold) => Ok(CandidateAttempt::applied(
            ValidatedPreAllocationTransformation::ConstantBranch(fold),
            0,
            1,
            charged,
        )),
        Err(retryable_candidate_error!(ConstantBranchError, error)) => {
            Err(OptimizedPreAllocationCustodyError::ConstantBranch(error))
        }
        Err(_) => Ok(CandidateAttempt::clean(1, 1, charged)),
    }
}

pre_allocation_candidate!(
    #[doc = "Admit the current dead-compare proposal, charging its published flag units."]
    dead_compare_candidate,
    current, function_index, function, instruction, context,
    audit: dead_compare_measured_steps(
        current.selected_plan(),
        function,
        published_flag_units(instruction),
    )
    .map_err(OptimizedPreAllocationCustodyError::DeadCompare)?,
    reach: remove_dead_compare(
        current,
        function_index,
        instruction.id,
        context.environment,
        context.budget,
    ),
    transformation: DeadCompare,
    refusal: DeadCompareError,
    custody: DeadCompare,
);

pub(crate) fn redundant_compare_candidate(
    current: SelectedProgramRef<'_>,
    site: CandidateSite,
    context: &mut PreAllocationAdmissionContext<'_>,
) -> Result<CandidateAttempt, OptimizedPreAllocationCustodyError> {
    let (function_index, _, instruction) = candidate_context(&current, site)?;
    let (result, charged) = remove_redundant_compare(
        &current,
        function_index,
        instruction.id,
        context.environment,
        context.budget,
    );
    match result {
        Ok(removal) => Ok(CandidateAttempt::applied(
            ValidatedPreAllocationTransformation::RedundantCompare(removal),
            0,
            1,
            charged,
        )),
        Err(retryable_candidate_error!(RedundantCompareError, error)) => {
            Err(OptimizedPreAllocationCustodyError::RedundantCompare(error))
        }
        Err(_) => Ok(CandidateAttempt::clean(1, 1, charged)),
    }
}

pub(crate) fn equivalent_compare_candidate(
    current: SelectedProgramRef<'_>,
    site: CandidateSite,
    context: &mut PreAllocationAdmissionContext<'_>,
) -> Result<CandidateAttempt, OptimizedPreAllocationCustodyError> {
    let (function_index, _, instruction) = candidate_context(&current, site)?;
    let (result, charged) = remove_equivalent_compare(
        &current,
        function_index,
        instruction.id,
        context.environment,
        context.budget,
    );
    match result {
        Ok(removal) => Ok(CandidateAttempt::applied(
            ValidatedPreAllocationTransformation::EquivalentCompare(removal),
            0,
            1,
            charged,
        )),
        Err(retryable_candidate_error!(EquivalentCompareError, error)) => {
            Err(OptimizedPreAllocationCustodyError::EquivalentCompare(error))
        }
        Err(_) => Ok(CandidateAttempt::clean(1, 1, charged)),
    }
}

fn charge(left: u64, right: u64) -> Result<u64, OptimizedPreAllocationCustodyError> {
    left.checked_add(right)
        .ok_or(OptimizedPreAllocationCustodyError::WorkOverflow)
}

fn pass_usage(
    evaluated: usize,
    validation_steps: u64,
    commits: usize,
) -> Result<OptimizationWorkUsage, OptimizedPreAllocationCustodyError> {
    let count = |value: usize| {
        u64::try_from(value).map_err(|_| OptimizedPreAllocationCustodyError::WorkOverflow)
    };
    let counted = count(evaluated)?;
    Ok(OptimizationWorkUsage {
        rule_evaluations: counted,
        candidates: counted,
        validation_steps,
        commits: count(commits)?,
        iterations: 0,
    })
}

pub(crate) fn add_usage(
    left: OptimizationWorkUsage,
    right: OptimizationWorkUsage,
) -> Result<OptimizationWorkUsage, OptimizedPreAllocationCustodyError> {
    crate::selected_rewrites::work_accounting::combine(left, right)
        .map_err(|_| OptimizedPreAllocationCustodyError::WorkOverflow)
}

pub(crate) fn ensure_pre_allocation_budget(
    usage: OptimizationWorkUsage,
    budget: OptimizationWorkBudget,
) -> Result<(), OptimizedPreAllocationCustodyError> {
    crate::selected_rewrites::work_accounting::admit(usage, budget, |required, budget| {
        OptimizedPreAllocationCustodyError::PreAllocationBudgetExceeded { required, budget }
    })
}

/// The program a rewrite started from and its validated analyses.
/// The rewritten program's analyses are these with only the
/// functions the rewrite changed recomputed.
struct RewriteBase<'facts> {
    selected: SelectedProgramRef<'facts>,
    liveness: &'facts ValidatedLiveness,
    ranges: &'facts ValidatedLiveRanges,
    legality: &'facts ValidatedAllocationLegality,
}

impl<'facts> RewriteBase<'facts> {
    fn of(
        source: &'facts StagedOptimizedAllocationLegality,
        steps: &'facts [StagedOptimizedPreAllocationStep],
    ) -> Self {
        match steps.last() {
            Some(step) => Self {
                selected: SelectedProgramRef::new(&step.transformation),
                liveness: &step.liveness,
                ranges: &step.ranges,
                legality: &step.legality,
            },
            None => Self {
                selected: SelectedProgramRef::new(source.selected()),
                liveness: source.liveness(),
                ranges: source.ranges(),
                legality: source.legality(),
            },
        }
    }
}

fn complete_transformation(
    transformation: ValidatedPreAllocationTransformation,
    declined: usize,
    evaluated: usize,
    base: RewriteBase<'_>,
    source: &StagedOptimizedAllocationLegality,
) -> Result<StagedOptimizedPreAllocationStep, OptimizedPreAllocationCustodyError> {
    let (liveness, ranges, legality) = reanalyze_rewritten_functions(
        &base.selected,
        base.liveness,
        base.ranges,
        base.legality,
        &transformation,
        source.allocator_availability(),
        source.register_environment(),
    )
    .map_err(|error| match error {
        RecoveryReanalysisError::Liveness(error) => {
            OptimizedPreAllocationCustodyError::Liveness(error)
        }
        RecoveryReanalysisError::Ranges(error) => {
            OptimizedPreAllocationCustodyError::LiveRanges(error)
        }
        RecoveryReanalysisError::Legality(error) => {
            OptimizedPreAllocationCustodyError::AllocationLegality(error)
        }
    })?;
    let transition_count = legality.receipt().entry_transition_count();
    if transition_count != 0 {
        return Err(OptimizedPreAllocationCustodyError::RemainingTransitions {
            count: transition_count,
        });
    }
    Ok(StagedOptimizedPreAllocationStep {
        transformation,
        liveness,
        ranges,
        legality,
        declined,
        evaluated,
    })
}

use super::super::operand_probes::last_definition_before;

pub(crate) fn stored_load_forwarding_candidate(
    current: SelectedProgramRef<'_>,
    site: CandidateSite,
    context: &mut PreAllocationAdmissionContext<'_>,
) -> Result<CandidateAttempt, OptimizedPreAllocationCustodyError> {
    let function_index = site.function_index;
    site.instruction(current.selected_plan())?;
    let CandidatePosition::Body(position) = site.position else {
        return Err(OptimizedPreAllocationCustodyError::CandidateFrontierMismatch);
    };
    let (result, charged) = forward_selected_stored_load(
        &current,
        function_index,
        site.block_index,
        position,
        context.environment,
        context.budget,
        &mut context.forwarding,
    );
    match result {
        Ok(forwarding) => Ok(CandidateAttempt::applied(
            ValidatedPreAllocationTransformation::StoredLoadForwarding(forwarding),
            0,
            1,
            charged,
        )),
        Err(retryable_candidate_error!(StoredLoadForwardingError, error)) => Err(
            OptimizedPreAllocationCustodyError::StoredLoadForwarding(error),
        ),
        Err(_) => Ok(CandidateAttempt::clean(1, 1, charged)),
    }
}

pub(crate) fn copied_call_operand_candidate(
    current: SelectedProgramRef<'_>,
    site: CandidateSite,
    context: &mut PreAllocationAdmissionContext<'_>,
) -> Result<CandidateAttempt, OptimizedPreAllocationCustodyError> {
    let function_index = site.function_index;
    let function = &current.selected_plan().functions[function_index];
    let block = &function.blocks[site.block_index];
    let instruction = site.instruction(current.selected_plan())?;
    let CandidatePosition::Body(position) = site.position else {
        return Err(OptimizedPreAllocationCustodyError::CandidateFrontierMismatch);
    };
    let environment = context.environment;
    let budget = context.budget;
    let effect_catalog = context.effect_catalog()?;
    let audit_cost = copied_call_operand_measured_steps(current.selected_plan(), function, block)
        .map_err(OptimizedPreAllocationCustodyError::CopiedCallOperand)?;
    let mut evaluated = 0usize;
    let mut declined = 0usize;
    let mut validation_steps = 0u64;
    let mut tried = Vec::new();
    for operand in instruction
        .operands
        .iter()
        .filter(|operand| operand.access == RegisterOperandAccess::Use)
    {
        let Some(producer_index) =
            last_definition_before(&block.instructions, position, operand.virtual_register)
        else {
            continue;
        };
        let producer = &block.instructions[producer_index];
        if producer.kind != SelectedInstructionKind::CopyI64 || tried.contains(&producer.id) {
            continue;
        }
        tried.push(producer.id);
        evaluated += 1;
        validation_steps = charge(validation_steps, audit_cost)?;
        match fold_selected_copied_call_operand(
            &current,
            function_index,
            producer.id,
            instruction.id,
            environment,
            effect_catalog,
            budget,
        ) {
            Ok(reroute) => {
                validation_steps = charge(validation_steps, audit_cost)?;
                return Ok(CandidateAttempt::applied(
                    ValidatedPreAllocationTransformation::CopiedCallOperand(reroute),
                    declined,
                    evaluated,
                    validation_steps,
                ));
            }
            Err(retryable_candidate_error!(CopiedCallOperandError, error)) => {
                return Err(OptimizedPreAllocationCustodyError::CopiedCallOperand(error));
            }
            Err(_) => {
                declined += 1;
            }
        }
    }
    Ok(CandidateAttempt::clean(
        declined,
        evaluated,
        validation_steps,
    ))
}

struct PreAllocationPasses {
    steps: Vec<StagedOptimizedPreAllocationStep>,
    attempt: StagedOptimizedPreAllocationAttempt,
    usage: OptimizationWorkUsage,
    iteration_bound: usize,
}

fn run_passes(
    source: &StagedOptimizedAllocationLegality,
    policy: PreAllocationPolicy,
) -> Result<PreAllocationPasses, OptimizedPreAllocationCustodyError> {
    let mut measure = ProgressMeasure::default();
    let iteration_bound = measure.count(
        source.selected().selected_plan(),
        source.legality().receipt().virtual_register_count(),
    )?;
    let budget = source.budget_per_pass();
    let mut contexts: Vec<_> = source
        .selected()
        .selected_plan()
        .functions
        .iter()
        .map(|function| {
            let extent = function
                .blocks
                .iter()
                .try_fold(0u64, |total, block| {
                    total
                        .checked_add(block.instructions.len() as u64)?
                        .checked_add(1)
                })
                .ok_or(OptimizedPreAllocationCustodyError::WorkOverflow)?;
            Ok::<_, OptimizedPreAllocationCustodyError>(PreAllocationAdmissionContext::new(
                source.register_environment(),
                budget.for_extent(extent),
            ))
        })
        .collect::<Result<_, _>>()?;
    let mut function_usages = vec![OptimizationWorkUsage::default(); contexts.len()];
    let mut usage = OptimizationWorkUsage {
        iterations: 1,
        ..OptimizationWorkUsage::default()
    };
    ensure_pre_allocation_budget(usage, budget)?;
    let mut steps = Vec::new();
    let mut previous_measure = iteration_bound;
    let mut current = SelectedProgramRef::new(source.selected());
    let mut frontier = CandidateFrontier::new(policy, current.selected_plan());
    // Complete each ordered sweep before revisiting earlier declines. Every
    // rewrite still advances the function revision, so we can stop only when
    // every surviving candidate has declined against its current body.
    let mut spare_index = None;
    let mut cursor = 0;
    while let Some(position) = (cursor..frontier.pending.len())
        .chain(0..cursor)
        .find(|&position| frontier.is_ready(position))
    {
        cursor = position + 1;
        let pending = &frontier.pending[position];
        let order = pending.order();
        let site = pending.site;
        let context = &mut contexts[site.function_index];
        let function_budget = context.budget;
        let previous_body_count = current.selected_plan().functions[site.function_index].blocks
            [site.block_index]
            .instructions
            .len();
        let admission = PRE_ALLOCATION_RULE_CATALOG[pending.family_index]
            .payload()
            .admission();
        if context.forwarding.is_none() {
            context.forwarding = spare_index.take();
        }
        let attempt = (admission.attempt())(current, site, context)?;
        if context
            .forwarding
            .as_ref()
            .is_some_and(|index| !index.ready)
        {
            spare_index = context.forwarding.take();
        }
        match attempt {
            CandidateAttempt::Clean {
                declined,
                evaluated,
                validation_steps,
            } => {
                let delta = pass_usage(evaluated, validation_steps, 0)?;
                usage = add_usage(usage, delta)?;
                function_usages[site.function_index] =
                    add_usage(function_usages[site.function_index], delta)?;
                ensure_pre_allocation_budget(
                    function_usages[site.function_index],
                    function_budget,
                )?;
                frontier.pending[position].disposition = CandidateDisposition::Declined {
                    revision: frontier.function_revisions[site.function_index],
                    candidates: evaluated,
                    declined,
                };
            }
            CandidateAttempt::Applied {
                transformation,
                declined,
                evaluated,
                validation_steps,
            } => {
                if steps.len() >= iteration_bound {
                    return Err(
                        OptimizedPreAllocationCustodyError::PreAllocationIterationBoundExceeded {
                            bound: iteration_bound,
                        },
                    );
                }
                let delta = pass_usage(evaluated, validation_steps, 1)?;
                usage = add_usage(usage, delta)?;
                function_usages[site.function_index] =
                    add_usage(function_usages[site.function_index], delta)?;
                ensure_pre_allocation_budget(
                    function_usages[site.function_index],
                    function_budget,
                )?;
                let step = complete_transformation(
                    transformation,
                    declined,
                    evaluated,
                    RewriteBase::of(source, &steps),
                    source,
                )?;
                let current_measure = measure.count(
                    step.transformation.transformed(),
                    step.legality.receipt().virtual_register_count(),
                )?;
                if current_measure >= previous_measure {
                    return Err(
                        OptimizedPreAllocationCustodyError::PreAllocationMeasureMismatch {
                            previous: previous_measure,
                            current: current_measure,
                        },
                    );
                }
                previous_measure = current_measure;
                // Row positions and register definitions belong to the previous revision.
                if let Some(mut index) = context.forwarding.take() {
                    index.ready = false;
                    spare_index = Some(index);
                }
                frontier.committed(site, previous_body_count, step.transformation.transformed())?;
                // Resume at the same key, including any instruction that shifted
                // into the removed slot. Earlier insertions wait for wraparound.
                cursor = frontier
                    .pending
                    .partition_point(|candidate| candidate.order() < order);
                steps.push(step);
                current = SelectedProgramRef::new(
                    &steps
                        .last()
                        .ok_or(OptimizedPreAllocationCustodyError::CandidateFrontierMismatch)?
                        .transformation,
                );
            }
        }
    }
    let mut candidates = 0usize;
    let mut declined = 0usize;
    for pending in &frontier.pending {
        let CandidateDisposition::Declined {
            revision,
            candidates: remaining,
            declined: refusals,
        } = pending.disposition
        else {
            return Err(OptimizedPreAllocationCustodyError::CandidateFrontierMismatch);
        };
        if revision != frontier.function_revisions[pending.site.function_index] {
            return Err(OptimizedPreAllocationCustodyError::CandidateFrontierMismatch);
        }
        candidates = candidates
            .checked_add(remaining)
            .ok_or(OptimizedPreAllocationCustodyError::WorkOverflow)?;
        declined = declined
            .checked_add(refusals)
            .ok_or(OptimizedPreAllocationCustodyError::WorkOverflow)?;
    }
    Ok(PreAllocationPasses {
        steps,
        attempt: StagedOptimizedPreAllocationAttempt {
            candidates,
            declined,
        },
        usage,
        iteration_bound,
    })
}

pub(crate) fn execute_pre_allocation_optimizations(
    source: StagedOptimizedAllocationLegality,
    selections: OptimizationSelections,
    pre_allocation_selections: OptimizationSelections,
    policy: PreAllocationPolicy,
) -> Result<StagedPreAllocationOptimizationRun, OptimizedPreAllocationCustodyError> {
    let upstream = source.custody();
    let budget = source.budget_per_pass();
    let PreAllocationPasses {
        steps,
        attempt,
        usage,
        iteration_bound,
    } = run_passes(&source, policy)?;
    let custody = pre_allocation_custody_receipt(
        upstream,
        &selections,
        &pre_allocation_selections,
        policy,
        &source,
        &steps,
        &attempt,
        budget,
        usage,
        iteration_bound,
    );
    Ok(StagedPreAllocationOptimizationRun {
        source,
        steps,
        custody,
    })
}

fn pre_allocation_custody_receipt(
    source_receipt: StagedOptimizedAllocationLegalityCustodyReceipt,
    selections: &OptimizationSelections,
    pre_allocation_selections: &OptimizationSelections,
    policy: PreAllocationPolicy,
    source: &StagedOptimizedAllocationLegality,
    steps: &[StagedOptimizedPreAllocationStep],
    attempt: &StagedOptimizedPreAllocationAttempt,
    budget: OptimizationWorkBudget,
    usage: OptimizationWorkUsage,
    iteration_bound: usize,
) -> StagedPreAllocationOptimizationCustodyReceipt {
    let final_vregs = match steps.last() {
        Some(step) => step.legality.receipt().virtual_register_count(),
        None => source.legality().receipt().virtual_register_count(),
    };
    StagedPreAllocationOptimizationCustodyReceipt {
        source: source_receipt,
        selections: selections.identity(),
        pre_allocation_selections: pre_allocation_selections.identity(),
        policy,
        budget,
        usage,
        iteration_bound,
        removal_count: steps.len(),
        initial_virtual_register_count: source.legality().receipt().virtual_register_count(),
        iterations: steps.iter().map(iteration_receipt).collect(),
        attempt: attempt_receipt(attempt),
        final_virtual_register_count: final_vregs,
    }
}

fn iteration_receipt(
    step: &StagedOptimizedPreAllocationStep,
) -> StagedOptimizedPreAllocationIterationReceipt {
    StagedOptimizedPreAllocationIterationReceipt {
        transformation: step.transformation.kind(),
        function_index: step.transformation.function_index(),
        instruction: step.transformation.instruction(),
        declined: step.declined,
        evaluated: step.evaluated,
    }
}

fn attempt_receipt(
    attempt: &StagedOptimizedPreAllocationAttempt,
) -> StagedOptimizedPreAllocationAttemptReceipt {
    StagedOptimizedPreAllocationAttemptReceipt {
        candidates: attempt.candidates,
        declined: attempt.declined,
    }
}

#[cfg(test)]
#[path = "address_fold_tests.rs"]
mod address_fold_tests;

#[cfg(test)]
#[path = "stored_load_tests.rs"]
mod stored_load_tests;

#[cfg(test)]
#[path = "frame_forwarding_tests.rs"]
mod frame_forwarding_tests;

#[cfg(test)]
#[path = "frame_address_tests.rs"]
mod frame_address_tests;
