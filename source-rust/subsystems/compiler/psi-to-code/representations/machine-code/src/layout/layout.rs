// Resolved function-relative machine layout, branch displacement evidence,
// layout ordering policy, and post-layout x86 branch relaxation records.
//
// We represent the resolved machine layout (`ResolvedMachineLayout`), the
// staged program bundles (`FramedMachineProgram`, `EncodedMachineProgram`,
// `ResolvedMachineProgram`, `OptimizedMachineLayout`), and the sealed
// publication handoff (`BoundEncodingRequirements` -> `EncodedBodyContracts` ->
// `FramePlacementContracts`) independently of the producing stage history.
// Each function layout (`ResolvedSelectedFunctionLayout`) owns ordered block
// spans (`ResolvedSelectedBlockLayout`) and encoded instruction rows
// (`ResolvedSelectedFormRow`) with exact function-relative byte offsets,
// resolved branch evidence (`ResolvedBranchEvidence`), and unresolved call or
// image-address fixups. Submodules supply layout requirements (`requirements`),
// relaxation policies (`relaxation_policy`), relaxation evidence/digests
// (`evidence`, `relaxation_record`), code-layout attribution (`code_layout`),
// and dense text-section placement (`text_section`).

// Layouts carry no content hash of their own: downstream checks compare the
// retained rows and upstream roots (`ResolvedLayoutRoots`) directly. Optimizer
// heuristics stay out of baseline layouts; post-layout rewrites record their
// work usage and optional replay artifacts alongside the active layout.

pub mod code_layout;
mod relaxation_record;
pub mod requirements;
pub mod text_section;
pub use relaxation_record::{X86BranchRelaxationAudit, X86BranchRelaxationRecord};

use std::sync::Arc;

use post_allocation_machine::PostAllocationMachinePlanHandle;
use selected_instructions::{
    MachineAlternativeKey, MachineEncodedEffects, SelectedBlockId, SelectedInstructionId,
};
use semantic_vocabulary::{EdgeId, MachineId};
use target::NativeTarget;

use crate::{
    SelectedFormEncoding, SelectedFormEncodingHandle, SelectedFormImageAddressFixup,
    SelectedFormInternalMachineFixup, SelectedFormNormalizedForeignCallFixup,
    TargetFrameLayoutPlan, TargetFrameProtocolEncodingPlan,
};

/// The unresolved bridge call in its encoded instruction stream. x86 identifies
/// the displacement field and AArch64 identifies the instruction containing it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AdapterCallField {
    X86Relative32 { field_offset: usize },
    Aarch64Branch26 { instruction_offset: usize },
}

pub use evidence::{
    X86BranchRelaxationAction, X86BranchRelaxationAttempt, X86BranchRelaxationAttemptOutcome,
    X86BranchRelaxationIdentity, X86BranchRelaxationPolicy, X86BranchRelaxationRevisionIdentity,
    relaxation, relaxation_identity,
};
pub use text_section::{
    InternalMachineCallResolutionKind, InternalMachineCallResolutionState,
    NormalizedForeignCallResolutionKind, NormalizedForeignCallResolutionState, PlacedBlockSpan,
    PlacedFunctionFragment, PlacedInstructionSpan, PlacedInternalMachineCallResolution,
    PlacedNormalizedForeignCallResolution, RelocationFreeTextSectionPlacement,
    TextSectionPlacementPolicy, TextSectionRelocationRequirements,
};

/// Retains the exact input joins for a layout without retaining its earlier rows.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedLayoutRoots {
    pub machine: PostAllocationMachinePlanHandle,
    pub pre_layout: SelectedFormEncodingHandle,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelectedFunctionLayoutPolicy {
    EntryThenZeroFallthroughThenNonzeroV1,
    EntryThenNotLessFallthroughThenLessV1,
    SingleEntryBlockV1,
    PerFunctionCanonicalShapeV1, // Entry-first conditional-fallthrough chains; remaining chain roots follow selected block roster
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ResolvedBranchEvidence {
    Conditional(ResolvedConditionalBranchEvidence),
    Jump(ResolvedJumpEvidence),
}

impl ResolvedBranchEvidence {
    pub const fn as_conditional(&self) -> Option<&ResolvedConditionalBranchEvidence> {
        match self {
            Self::Conditional(value) => Some(value),
            Self::Jump(_) => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedJumpEvidence {
    pub source_block: SelectedBlockId,
    /// The original Psi edge, including when layout bypasses a jump-only block.
    pub target_edge: Option<EdgeId>,
    /// The physical block the emitted branch reaches.
    pub target_block: SelectedBlockId,
    pub target_offset: u64,
    pub byte_displacement: i64,
    pub decoded_effects: std::sync::Arc<MachineEncodedEffects>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResolvedConditionalBranchPredicate {
    NonZeroV1,
    ZeroV1,
    BranchIfNonZeroI64V1,
    BranchIfZeroI64V1,
    U64LessThanV1,
    I64LessThanV1,
    U64GreaterOrEqualV1,
    I64GreaterOrEqualV1,
    U64LessOrEqualV1,
    U64GreaterThanV1,
}

impl ResolvedConditionalBranchPredicate {
    pub const fn rank(self) -> u8 {
        match self {
            Self::NonZeroV1 => 0,
            Self::U64LessThanV1 => 1,
            Self::I64LessThanV1 => 2,
            Self::ZeroV1 => 3,
            Self::U64GreaterOrEqualV1 => 4,
            Self::I64GreaterOrEqualV1 => 5,
            Self::BranchIfNonZeroI64V1 => 6,
            Self::BranchIfZeroI64V1 => 7,
            Self::U64LessOrEqualV1 => 8,
            Self::U64GreaterThanV1 => 9,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedConditionalBranchEvidence {
    pub predicate: ResolvedConditionalBranchPredicate,
    pub source_block: SelectedBlockId,
    /// The original Psi edge taken when the predicate holds.
    pub when_taken_edge: Option<EdgeId>,
    /// The physical destination after any jump threading.
    pub when_taken_block: SelectedBlockId,
    pub when_taken_offset: u64,
    pub when_fallthrough_edge: Option<EdgeId>,
    pub when_fallthrough_block: SelectedBlockId,
    pub when_fallthrough_offset: u64,
    pub byte_displacement: i64, // x86-64 measures from instruction end; AArch64 measures from the branch word address
    pub decoded_register_reads: std::sync::Arc<[register_model::RegisterViewId]>,
    pub decoded_effects: std::sync::Arc<MachineEncodedEffects>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedSelectedFormRow {
    pub instruction: SelectedInstructionId,
    pub alternative: MachineAlternativeKey,
    pub offset: u64,
    pub bytes: crate::InstructionBytes,
    pub branch: Option<std::sync::Arc<ResolvedBranchEvidence>>,
    pub internal_machine_fixup: Option<std::sync::Arc<SelectedFormInternalMachineFixup>>, // Owned only by relocation-bearing rows
    pub normalized_foreign_call_fixup:
        Option<std::sync::Arc<SelectedFormNormalizedForeignCallFixup>>, // Bound to declared import symbol during object construction
    pub image_address_fixup: Option<std::sync::Arc<SelectedFormImageAddressFixup>>, // Row-relative byte-literal address bound during object construction
}

impl ResolvedSelectedFormRow {
    pub fn internal_machine_fixup(&self) -> Option<SelectedFormInternalMachineFixup> {
        self.internal_machine_fixup.as_deref().copied()
    }

    pub fn normalized_foreign_call_fixup(&self) -> Option<&SelectedFormNormalizedForeignCallFixup> {
        self.normalized_foreign_call_fixup.as_deref()
    }

    pub fn image_address_fixup(&self) -> Option<SelectedFormImageAddressFixup> {
        self.image_address_fixup.as_deref().copied()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedSelectedBlockLayout {
    pub block: SelectedBlockId,
    pub offset: u64,
    pub byte_count: u64,
    pub instructions: Vec<ResolvedSelectedFormRow>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedSelectedFunctionLayout {
    pub machine: MachineId,
    pub byte_count: u64,
    pub blocks: Vec<ResolvedSelectedBlockLayout>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedMachineLayout {
    pub machine: PostAllocationMachinePlanHandle,
    pub selected: selected_instructions::SelectedInstructionPlanHandle,
    pub pre_layout: SelectedFormEncodingHandle,
    pub target: NativeTarget,
    pub policy: SelectedFunctionLayoutPolicy,
    pub functions: Vec<ResolvedSelectedFunctionLayout>,
}

impl ResolvedMachineLayout {
    pub fn roots(&self) -> ResolvedLayoutRoots {
        ResolvedLayoutRoots {
            machine: self.machine.clone(),
            pre_layout: self.pre_layout.clone(),
        }
    }

    pub fn matches_roots(&self, roots: &ResolvedLayoutRoots) -> bool {
        self.machine == roots.machine && self.pre_layout == roots.pre_layout
    }

    pub fn machine(&self) -> &PostAllocationMachinePlanHandle {
        &self.machine
    }

    pub fn pre_layout(&self) -> &SelectedFormEncodingHandle {
        &self.pre_layout
    }

    pub fn target(&self) -> NativeTarget {
        self.target
    }

    pub fn policy(&self) -> SelectedFunctionLayoutPolicy {
        self.policy
    }

    pub fn functions(&self) -> &[ResolvedSelectedFunctionLayout] {
        &self.functions
    }

    pub fn function(&self, machine: MachineId) -> Option<&ResolvedSelectedFunctionLayout> {
        // :DenseMachineLookup
        // MachineId values are 1-based and normally stored in dense roster order,
        // so probe `machine - 1` in O(1) and fall back to a linear scan for sparse
        // or reordered fixtures.
        if let Ok(index) = usize::try_from(machine.get().saturating_sub(1))
            && let Some(function) = self.functions.get(index)
            && function.machine == machine
        {
            return Some(function);
        }
        self.functions
            .iter()
            .find(|function| function.machine == machine)
    }

    pub fn blocks(&self) -> impl Iterator<Item = &ResolvedSelectedBlockLayout> + '_ {
        self.functions()
            .iter()
            .flat_map(|function| &function.blocks)
    }

    pub fn instructions(&self) -> impl Iterator<Item = &ResolvedSelectedFormRow> + '_ {
        self.blocks().flat_map(|block| &block.instructions)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FramedMachineProgram {
    pub bindings: crate::import_code::EncodedBodyBindings,
    pub frame_demands: Arc<crate::frame_demands::MachineFrameDemands>,
    pub instructions: post_allocation_machine::PostAllocationMachineProgram,
    pub storage: Arc<crate::NonAuthoritativeCalleeSaveStoragePlan>,
    pub frame: Arc<TargetFrameLayoutPlan>,
    pub protocol: Arc<TargetFrameProtocolEncodingPlan>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedMachineProgram {
    pub bindings: crate::import_code::EncodedBodyBindings,
    /// Shared frozen post-allocation program backing zero-copy layout, exit, and origin views.
    pub source: Arc<post_allocation_machine::PostAllocationMachineProgram>,
    pub frame_demands: Arc<crate::frame_demands::MachineFrameDemands>,
    pub context: Arc<crate::program_context::EncodedProgramContext>,
    pub storage: Arc<crate::NonAuthoritativeCalleeSaveStoragePlan>,
    pub frame: Arc<TargetFrameLayoutPlan>,
    pub protocol: Arc<TargetFrameProtocolEncodingPlan>,
    pub encoding: Arc<SelectedFormEncoding>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedMachineProgram {
    /// The encoder’s branch alternatives in the same function order as the resolved layout.
    pub control_alternatives: Arc<[crate::EncodedControlIndex]>,
    pub bindings: crate::import_code::EncodedBodyBindings,
    /// Shared frozen post-allocation program backing zero-copy layout, exit, and origin views.
    pub source: Arc<post_allocation_machine::PostAllocationMachineProgram>,
    pub frame_demands: Arc<crate::frame_demands::MachineFrameDemands>,
    pub context: Arc<crate::program_context::EncodedProgramContext>,
    pub storage: Arc<crate::NonAuthoritativeCalleeSaveStoragePlan>,
    pub frame: Arc<TargetFrameLayoutPlan>,
    pub protocol: Arc<TargetFrameProtocolEncodingPlan>,
    pub encoding: Arc<SelectedFormEncoding>,
    pub layout: Arc<ResolvedMachineLayout>,
}

/// The resolved-layout stage's output: the program with its active
/// layout, the baseline layout it came from, the layout-phase selections and
/// budget that governed the run, and the layout issued by any x86 branch relaxation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OptimizedMachineLayout {
    pub baseline: ResolvedLayoutRoots,
    pub program: ResolvedMachineProgram,
    pub selections: optimization_core::OptimizationPhaseSelections,
    pub budget: optimization_core::OptimizationWorkBudget,
    pub threading: Option<optimization_core::OptimizationWorkUsage>,
    pub relaxation: Option<X86BranchRelaxationRun>,
    pub elision: Option<optimization_core::OptimizationWorkUsage>,
    /// Replay needs these intermediate rows only when another rule follows threading.
    pub threaded_for_replay: Option<Arc<ResolvedMachineLayout>>,
}

/// Elision can consume the relaxed rows in place when replay is off. When
/// relaxation is last, placement shares its output and checks that exact layout.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum X86BranchRelaxationRun {
    Retained(Arc<X86BranchRelaxationRecord>),
    ConsumedByElision(optimization_core::OptimizationWorkUsage),
}

impl OptimizedMachineLayout {
    pub fn executed_rules(&self) -> relaxation_policy::SelectedLayoutRules {
        relaxation_policy::SelectedLayoutRules {
            thread_direct_branches: self.threading.is_some(),
            relax_conditional_branches: self.relaxation.is_some(),
            elide_fallthrough_jumps: self.elision.is_some(),
            pgo_block_layout: self
                .selections
                .selections()
                .contains(optimization_core::Optimization::PgoBlockLayout),
            post_alloc_peephole: self
                .selections
                .selections()
                .contains(optimization_core::Optimization::PostAllocPeephole),
            tail_call_trampoline_bypass: self
                .selections
                .selections()
                .contains(optimization_core::Optimization::TailCallTrampolineBypass),
        }
    }

    /// Check the receipts used by placement without repeating layout or replaying rows.
    pub fn validate_receipts(
        &self,
    ) -> Result<(), relaxation_policy::ResolvedLayoutOptimizationError> {
        use relaxation_policy::{ResolvedLayoutOptimizationError as Error, selected_layout_rules};

        let facts = &self.program.context.publication;
        let phase = facts
            .selections()
            .project_phase(optimization_core::OptimizationExecutionPhase::FunctionRelativeLayout);
        let selected = selected_layout_rules(&phase, self.program.context.target.architecture)
            .map_err(Error::Catalog)?;
        if phase != self.selections || selected != self.executed_rules() {
            return Err(Error::SelectionMismatch);
        }
        if self.budget != facts.budget()
            || self.baseline.machine != self.program.context.plan
            || !self.baseline.pre_layout.names(&self.program.encoding)
            || !self.layout().matches_roots(&self.baseline)
            || self.layout().target() != self.program.context.target
            || [self.elision, self.threading]
                .into_iter()
                .flatten()
                .any(|usage| !usage.within(self.budget))
        {
            return Err(Error::CurrentProgramMismatch);
        }
        match &self.relaxation {
            Some(X86BranchRelaxationRun::Retained(record))
                if *record.machine() != self.baseline.machine
                    || *record.pre_layout() != self.baseline.pre_layout
                    || record.target() != self.program.context.target
                    || !record.layout().matches_roots(&self.baseline)
                    || record.budget() != self.budget
                    || !record.usage().within(self.budget)
                    || (self.elision.is_none()
                        && !Arc::ptr_eq(&record.layout, &self.program.layout)) =>
            {
                return Err(Error::CurrentProgramMismatch);
            }
            Some(X86BranchRelaxationRun::ConsumedByElision(usage))
                if self.elision.is_none() || !usage.within(self.budget) =>
            {
                return Err(Error::CurrentProgramMismatch);
            }
            Some(
                X86BranchRelaxationRun::Retained(..)
                | X86BranchRelaxationRun::ConsumedByElision(..),
            )
            | None => {}
        }
        Ok(())
    }

    /// The active function layout after all selected rewrites.
    pub fn layout(&self) -> &ResolvedMachineLayout {
        &self.program.layout
    }
}

pub mod evidence;

/// Selection policy and rejection reasons shared by layout and independent replay.
pub mod relaxation_policy;

/// Encoding uses the bound program identity and the two requested readbacks.
pub struct BoundEncodingRequirements<Publication> {
    subject: crate::program_context::BoundEncodingSubject,
    publication: Publication,
    retain_original: bool,
    check_installed_branches: bool,
}

impl<Publication> BoundEncodingRequirements<Publication> {
    pub fn new(
        subject: crate::program_context::BoundEncodingSubject,
        publication: Publication,
        retain_original: bool,
        check_installed_branches: bool,
    ) -> Self {
        Self {
            subject,
            publication,
            retain_original,
            check_installed_branches,
        }
    }

    pub fn capture_original(
        &self,
        instructions: &post_allocation_machine::PostAllocationMachineProgram,
    ) -> Option<std::sync::Arc<post_allocation_machine::PostAllocationMachineProgram>> {
        self.retain_original
            .then(|| std::sync::Arc::new(instructions.clone()))
    }

    pub fn finish(
        self,
        program: &EncodedMachineProgram,
        original: Option<std::sync::Arc<post_allocation_machine::PostAllocationMachineProgram>>,
    ) -> Result<EncodedBodyContracts<EncodedBodyPublication<Publication>>, &'static str> {
        let placement = self.finish_for_placement(
            &program.context,
            &program.frame,
            &program.encoding,
            original,
        )?;
        Ok(EncodedBodyContracts::new(program, placement))
    }

    /// Validate bound encoding roots directly into [`FramePlacementContracts`]
    /// without constructing synthetic whole-program `EncodedMachineProgram` or
    /// `ResolvedMachineProgram` wrappers on the streamed publication path.
    pub fn finish_for_placement(
        self,
        context: &crate::program_context::EncodedProgramContext,
        frame: &Arc<TargetFrameLayoutPlan>,
        encoding: &Arc<crate::SelectedFormEncoding>,
        original: Option<std::sync::Arc<post_allocation_machine::PostAllocationMachineProgram>>,
    ) -> Result<FramePlacementContracts<EncodedBodyPublication<Publication>>, &'static str> {
        let encoded =
            crate::program_context::BoundEncodingSubject::from_encoded(context, Arc::clone(frame))?;
        if self.subject.contracts != encoded.contracts
            || self.subject.target != encoded.target
            || self.subject.physical != encoded.physical
            || (!Arc::ptr_eq(&self.subject.frame, &encoded.frame)
                && self.subject.frame != encoded.frame)
        {
            return Err("bound body contracts differ from the encoded program or its frame");
        }
        if self.retain_original != original.is_some() {
            return Err("instruction readback differs from the bound body's audit request");
        }
        let publication =
            EncodedBodyPublication::from_parts(self.publication, context, encoding, original)?;
        Ok(FramePlacementContracts {
            encoded,
            retain_original: self.retain_original,
            publication: std::sync::Arc::new(publication),
            check_installed_branches: self.check_installed_branches,
        })
    }
}

/// Layout can move the contracts with the code. Only the matching encoded
/// context and frame release them for object construction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedBodyContracts<Contracts> {
    context: std::sync::Arc<crate::program_context::EncodedProgramContext>,
    frame: Arc<TargetFrameLayoutPlan>,
    placement: FramePlacementContracts<Contracts>,
}

impl<Contracts> EncodedBodyContracts<Contracts> {
    fn new(program: &EncodedMachineProgram, placement: FramePlacementContracts<Contracts>) -> Self {
        Self {
            context: std::sync::Arc::clone(&program.context),
            frame: Arc::clone(&program.frame),
            placement,
        }
    }
    pub fn audit_requested(&self) -> bool {
        self.placement.retain_original
    }

    pub fn into_placement(
        self,
        program: &ResolvedMachineProgram,
    ) -> Option<FramePlacementContracts<Contracts>> {
        ((Arc::ptr_eq(&self.frame, &program.frame) || self.frame == program.frame)
            && (Arc::ptr_eq(&self.context, &program.context) || self.context == program.context))
            .then_some(self.placement)
    }
}

/// Frame placement reads its branch obligation while carrying the sealed publication facts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FramePlacementContracts<Contracts> {
    pub encoded: crate::program_context::BoundEncodingSubject,
    pub retain_original: bool,
    pub publication: std::sync::Arc<Contracts>,
    pub check_installed_branches: bool,
}

/// The physical instructions and encoding used by object readback on explicit request.
///
/// ```compile_fail,E0609
/// fn recover_allocator(input: &machine_code::layout::PhysicalEncodingReadback) {
///     let _ = &input.allocation;
/// }
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalEncodingReadback {
    pub physical: std::sync::Arc<post_allocation_machine::PostAllocationMachineProgram>,
    pub encoding: std::sync::Arc<crate::SelectedFormEncoding>,
}

/// The encoder pairs the publication facts and optional readback with the same
/// instruction stream. Layout carries this value as its opaque publication.
#[derive(Debug, PartialEq, Eq)]
pub struct EncodedBodyPublication<Contracts> {
    pub body: Contracts,
    original: Option<PhysicalEncodingReadback>,
}

impl<Contracts> EncodedBodyPublication<Contracts> {
    fn from_parts(
        body: Contracts,
        context: &crate::program_context::EncodedProgramContext,
        encoding: &Arc<crate::SelectedFormEncoding>,
        physical: Option<std::sync::Arc<post_allocation_machine::PostAllocationMachineProgram>>,
    ) -> Result<Self, &'static str> {
        if physical.as_ref().is_some_and(|original| {
            original.identity != context.identity || !context.plan.names(&original.machine)
        }) {
            return Err("original physical instructions differ from the encoded program");
        }
        Ok(Self {
            body,
            original: physical.map(|physical| PhysicalEncodingReadback {
                physical,
                encoding: Arc::clone(encoding),
            }),
        })
    }
    pub fn original_encoding(&self) -> Option<&PhysicalEncodingReadback> {
        self.original.as_ref()
    }
}
