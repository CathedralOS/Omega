// Crate root for stage 12 (`selected-form-encoding-to-resolved-layout`): takes
// sealed stage-11 encoded entries (`publish`) and function bodies
// (`publish_function_body`), derives baseline function-relative offsets, settles
// branch relaxation policy, projects instructions into framed coordinates with
// optional PGO block layout and post-allocation peepholes, concatenates framed
// fragments into one closed `.text` section, and publishes linkable native
// objects and relocation tables.
//
// Scope boundary: this crate owns encoding, function-relative layout, frame
// application, text placement, and object-plan assembly; it does not serialize
// ELF/Mach-O/PE container bytes or link external libraries (those belong to
// downstream image emission).
//
// Provenance: independent replay validators enter via
// `validate_optimized_fixed_frame_text_section`,
// `verify_reconstructed_frame_requirements`, and
// `validate_optimized_relocation_free_object_container`; crate tests live under
// `src/tests/`.

//! Resolve the function-relative offsets of encoded instructions and entry
//! fixups, apply encoded frame fragments, place function text, and publish
//! linkable native objects.
//!
//! [`publish`] accepts any sealed entry record under [`encoded_body::entries`]
//! issued by stage 11 and returns the corresponding published entry object
//! under [`published_object`]. [`publish_function_body`] accepts a sealed
//! [`encoded_body::EncodedFunctionBody`] from stage 11, resolves and settles
//! its function-relative layout, applies frame fragments, places text into one
//! relocation-free section, and publishes a [`published_object::PublishedFunctionObject`].
//! Independent replay verification enters through
//! [`validate_optimized_fixed_frame_text_section`],
//! [`verify_reconstructed_frame_requirements`], and
//! [`validate_optimized_relocation_free_object_container`].
//!
//! Module layout:
//! - [`ordinary`]: baseline function-relative offset derivation and block ordering.
//! - [`settled`] and [`x86_branch_relaxation`]: branch relaxation policy settlement.
//! - [`entry_layout`], [`bridge_object`], and [`program_entry_layout`]: adapter, callable, hosted, and physical entry fixup layout and object publication.
//! - `exit_contract` and `function_realization`: whole-function exit contract and frame-geometry verification.
//! - `fragment_emission`: project resolved instructions and fixups into framed function coordinates.
//! - `frame_application` and `relative_branches`: emit frame bytes, widen displaced branches, and check branch spans.
//! - `text_placement` and `code_layout`: concatenate framed fragments into one text section and resolve internal calls.
//! - `text_section`, `body_object`, and `fragment_container`: build relocation-free objects and linkable sections.
//!
//! Only an encoded entry record issued by stage 11 can enter entry publication:
//! ```compile_fail,E0277
//! fn skip_encoding(raw: machine_code::EncodedMachineProgram) {
//!     let _ = selected_form_encoding_to_resolved_layout::publish(raw);
//! }
//! ```
//! Only an encoded function body issued by stage 11 can enter body publication:
//! ```compile_fail,E0308
//! fn skip_layout(raw: machine_code::EncodedMachineProgram, count: &std::sync::atomic::AtomicU64) {
//!     let _ = selected_form_encoding_to_resolved_layout::publish_function_body(raw, count);
//! }
//! ```
//! Internal entry layout, placement, and object-assembly modules are not part of stage 12's public surface:
//! ```compile_fail,E0603
//! use selected_form_encoding_to_resolved_layout::entry_layout::resolve_native_entry_bridge;
//! ```
//! ```compile_fail,E0603
//! use selected_form_encoding_to_resolved_layout::code_layout::requested_native_code_layouts;
//! ```
//! ```compile_fail,E0603
//! use selected_form_encoding_to_resolved_layout::frame_application::capture_placed_body_evidence;
//! ```
//! ```compile_fail,E0603
//! use selected_form_encoding_to_resolved_layout::text_placement::place_fixed_frame;
//! ```
//! ```compile_fail,E0603
//! use selected_form_encoding_to_resolved_layout::body_object::assemble;
//! ```
//! ```compile_fail,E0603
//! use selected_form_encoding_to_resolved_layout::text_section::construct_relocation_free_object_from_text;
//! ```

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

use encoding_admission::layout::OptimizedResolvedSelectedFormLayoutError;
use encoding_admission::layout::geometry::{InstructionRows, declared_size_matches};
use machine_code::fragment_origins::ResolvedFragmentEmissionError;
use machine_code::{
    ResolvedBranchEvidence, ResolvedConditionalBranchEvidence, ResolvedJumpEvidence,
    ResolvedMachineLayout, ResolvedSelectedBlockLayout, ResolvedSelectedFormRow,
    ResolvedSelectedFunctionLayout, SelectedFormEncoding, SelectedFunctionLayoutPolicy,
};
use published_object::placed_body::{PlacedFunctionText, RetainedFrameApplication};
use published_object::{
    BodyPublication, PublishedFunctionObject, RelocationFreeObjectContainerError,
};
use std::sync::Arc;

#[path = "encoding/encode.rs"]
pub mod encoding;
pub mod streaming;

#[path = "objects/body_object/body_object.rs"]
mod body_object;
#[path = "objects/bridge_object.rs"]
mod bridge_object;
#[path = "layout/code_layout/code_layout.rs"]
mod code_layout;
#[path = "layout/entry_layout.rs"]
mod entry_layout;
#[path = "functions/exit_contract/exit_contract.rs"]
mod exit_contract;
mod fixups;
#[path = "objects/fragment_container.rs"]
mod fragment_container;
#[path = "objects/fragment_emission/fragment_emission.rs"]
mod fragment_emission;
#[path = "functions/frame_application/frame_application.rs"]
mod frame_application;
#[path = "functions/function_realization.rs"]
mod function_realization;
#[path = "branches/jump_threading.rs"]
mod jump_threading;
#[cfg(test)]
#[path = "tests/order_suite.rs"]
mod order_suite;
#[path = "functions/ordinary.rs"]
mod ordinary;
#[path = "pcc_witness.rs"]
mod pcc_witness;
#[path = "layout/pgo_layout/pgo_layout.rs"]
mod pgo_layout;
#[path = "post_alloc_opt/post_alloc_opt.rs"]
mod post_alloc_opt;
#[path = "layout/program_entry_layout.rs"]
mod program_entry_layout;
#[path = "branches/relative_branches.rs"]
mod relative_branches;
#[path = "functions/settled.rs"]
mod settled;
#[cfg(test)]
#[path = "tests/test_plans.rs"]
mod test_plans;
#[path = "layout/text_placement/text_placement.rs"]
mod text_placement;
#[path = "layout/text_section.rs"]
mod text_section;
#[cfg(test)]
#[path = "tests/validation_tests.rs"]
mod validation_tests;
#[path = "branches/x86_branch_relaxation/x86_branch_relaxation.rs"]
mod x86_branch_relaxation;
#[path = "branches/x86_fallthrough.rs"]
mod x86_fallthrough;

#[cfg(feature = "test-support")]
pub mod test_support {
    //! Test-only readback helpers for verifying body-object import relocations.
    pub use crate::body_object::{Error as BodyObjectError, imports::readback as readback_imports};
}

pub use entry_layout::BridgePlacementError;
pub use fragment_container::validate_optimized_relocation_free_object_container;
pub use frame_application::{
    FunctionFragmentFrameApplicationError, verify_reconstructed_frame_requirements,
};
pub use function_realization::FunctionRelativeOptimizationRealizationError;
pub use settled::ResolvedLayoutOptimizationError;
pub use text_placement::{
    RelocationFreeTextSectionPlacementError, validate_optimized_fixed_frame_text_section,
};

pub(crate) use native_object::{
    FunctionSymbolPlan, FunctionUnwindPlan, ImportRelocationError, ObjectLocalSymbolId, ObjectPlan,
    ObjectSymbolHandle, PlacedImportCall, RelocationFreeFunctionSymbol, RelocationFreeObjectError,
    RelocationFreeObjectNormalizedImport, RelocationFreeObjectPlan,
    RelocationFreeObjectRelocationRequirements, RelocationFreeObjectSymbolLinkage,
    RelocationFreeObjectSymbolPolicy, RelocationFreeObjectSymbolRole,
    RelocationFreeObjectTextSection, RelocationFreeObjectUnresolvedForeignCall, RelocationKind,
    RelocationOrigin, RelocationPlan, RelocationRecord, SectionKind, SectionPlan, SymbolKind,
    SymbolPlan, SymbolSection, canonical_normalized_foreign_import_symbol_name,
    canonical_private_machine_symbol_name, entry_symbol_name, object_target_policy,
    private_function_symbol_name, validate_relocation_free_object,
};
#[cfg(feature = "test-support")]
pub(crate) use native_object::{
    invocation_relocation_origin, object_function_reference, object_symbol_handle_by_import_locator,
};
pub(crate) use published_object::{
    ObjectByteLiteralAddress, ObjectByteLiteralPool, ObjectForeignCall, ObjectPublication,
    derive_normalized_foreign_call_custody,
};
pub(crate) use text_section::{
    RelocationFreeObjectFromTextError, construct_relocation_free_object_from_text,
    validate_relocation_free_object_from_text,
};

mod sealed {
    pub trait EncodedFormSealed {
        type Published;
        type Error;
        fn publish_encoded(self) -> Result<Self::Published, Self::Error>;
    }
}

/// An encoded entry record issued by stage 11 that stage 12 resolves and
/// publishes into a [`published_object`] record.
pub trait EncodedForm: sealed::EncodedFormSealed {}

/// Resolve and publish one encoded entry record as a linkable object.
pub fn publish<T: EncodedForm>(input: T) -> Result<T::Published, T::Error> {
    input.publish_encoded()
}

#[derive(Debug)]
pub enum LayoutError {
    Baseline(OptimizedResolvedSelectedFormLayoutError),
    Relaxation(ResolvedLayoutOptimizationError),
}

impl LayoutError {
    /// The selected optimization that this target has no implementation of, when that is
    /// why layout failed.
    pub fn unimplemented_optimization(&self) -> Option<optimization_core::Optimization> {
        use machine_code::layout::relaxation_policy::FunctionRelativeLayoutCatalogError;
        match self {
            Self::Relaxation(ResolvedLayoutOptimizationError::Catalog(
                FunctionRelativeLayoutCatalogError::UnsupportedTarget { optimization, .. },
            )) => Some(*optimization),
            Self::Baseline(_) | Self::Relaxation(_) => None,
        }
    }
}

/// The issued function object and the optional baseline layout captured for
/// independent replay.
pub struct PublishedBodyResolution {
    pub published: PublishedFunctionObject, // Final relocation-free object, sections, and optional replay container.
    pub encoding_for_audit: Option<Arc<machine_code::EncodedMachineProgram>>, // Captured only when `contracts.audit_requested()` is true.
    pub baseline_for_audit: Option<machine_code::ResolvedMachineProgram>, // Captured only when `contracts.audit_requested()` is true.
    pub pcc_witness: Arc<[u8]>, // Flat POD `PSINWIT\0` lowering witness sealed over `published.sections().text_bytes`.
}

/// Resolve an encoded function body's function-relative layout, settle branch
/// relaxation, apply frame fragments, place functions into one closed text
/// section, and publish the resulting relocation-free object.
pub fn publish_function_body(
    issued: encoded_body::EncodedFunctionBody<BodyPublication>,
    fragments_entered: &std::sync::atomic::AtomicU64,
) -> Result<PublishedBodyResolution, FunctionTextLayoutError> {
    use FunctionTextLayoutError::*;
    let (encoding, contracts, fixed_activations) = issued.into_parts();
    let audit = contracts.audit_requested();
    let encoding_for_audit = audit.then(|| Arc::new(encoding.clone()));
    let program = baseline(encoding).map_err(|error| Layout(LayoutError::Baseline(error)))?;
    let baseline_for_audit = if audit {
        encoding_admission::layout::validate_baseline_resolved_layout(&program)
            .map_err(|error| Layout(LayoutError::Baseline(error)))?;
        Some(program.clone())
    } else {
        None
    };
    let layout =
        settled::settle(program, audit).map_err(|error| Layout(LayoutError::Relaxation(error)))?;
    let contracts = contracts.into_placement(&layout.program).ok_or(Placement(
        RelocationFreeTextSectionPlacementError::ArtifactMismatch,
    ))?;
    let exits = function_realization::checked_exits(&layout, contracts.retain_original)
        .map_err(Realization)?;
    let program = &layout.program;
    fragments_entered.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let selections = program.context.publication.selections().identity();
    let tail_call_trampoline_bypass = program
        .context
        .publication
        .selections()
        .contains(optimization_core::Optimization::TailCallTrampolineBypass);
    let finish_body = frame_application::prepare_placed_body_evidence(program);
    let (program, retained) = match (contracts.retain_original, exits) {
        (true, Some(exits)) => (program.clone(), Some((layout, exits))),
        (false, None) => (layout.program, None),
        (true, None) | (false, Some(_)) => {
            return Err(Placement(
                RelocationFreeTextSectionPlacementError::ArtifactMismatch,
            ));
        }
    };
    let fragment_emission::FramedFunctions {
        application,
        unframed,
        branches,
        pcc_witnesses,
    } = fragment_emission::emit_functions(
        program,
        contracts.retain_original,
        contracts.check_installed_branches,
    )?;
    let application = Arc::new(application);
    let body = Arc::new(finish_body(
        &application,
        &branches,
        contracts.check_installed_branches,
    ));
    let frame_application = match (retained, unframed) {
        (Some((layout, exits)), Some(unframed)) => Some(RetainedFrameApplication::from_placement(
            published_object::placed_body::issuer::PLACER,
            layout,
            exits,
            unframed,
            Arc::clone(&body),
        )),
        (None, None) => None,
        (None, Some(_)) | (Some(_), None) => {
            return Err(Placement(
                RelocationFreeTextSectionPlacementError::ArtifactMismatch,
            ));
        }
    };
    let section =
        text_placement::place_fixed_frame(&application.fragments, tail_call_trampoline_bypass);
    let section = section.map_err(Placement)?;
    let native_layouts =
        code_layout::requested_native_code_layouts(&section, &application.functions);
    let text = PlacedFunctionText::from_placement(
        published_object::placed_body::issuer::PLACER,
        contracts.publication,
        contracts.encoded,
        body,
        Arc::new(section),
        native_layouts,
        fixed_activations,
        selections,
    );
    let published =
        fragment_container::publish_function_object(text, frame_application).map_err(Object)?;
    let placed_text = published.publication().text();
    let function_code_len = placed_text.bytes.len();
    let pcc_witness = pcc_witness::finalize_witness(
        placed_text.psi,
        placed_text.target,
        &published.sections().text_bytes[..function_code_len],
        &placed_text.functions,
        &pcc_witnesses,
    )
    .map_err(FunctionTextLayoutError::PccWitness)?;
    Ok(PublishedBodyResolution {
        published,
        encoding_for_audit,
        baseline_for_audit,
        pcc_witness,
    })
}

#[derive(Debug)]
pub enum FunctionTextLayoutError {
    Layout(LayoutError),
    Realization(FunctionRelativeOptimizationRealizationError),
    Fragment(ResolvedFragmentEmissionError),
    Frame(FunctionFragmentFrameApplicationError),
    Placement(RelocationFreeTextSectionPlacementError),
    Object(RelocationFreeObjectContainerError),
    DisabledAvxEncoding {
        machine: semantic_vocabulary::MachineId,
        offset: u64,
    },
    InvalidX86Instruction {
        machine: semantic_vocabulary::MachineId,
        offset: u64,
    },
    InvalidAarch64TimingState {
        machine: semantic_vocabulary::MachineId,
        offset: u64,
        detail: &'static str,
    },
    PccWitness(native_pcc_witness::WitnessCodecError),
}

impl std::fmt::Display for FunctionTextLayoutError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Layout(error) => write!(formatter, "resolved layout failed: {error:?}"),
            Self::Realization(error) => {
                write!(formatter, "function-relative realization failed: {error:?}")
            }
            Self::Fragment(error) => write!(
                formatter,
                "native artifact function-fragment emission failed: {error}"
            ),
            Self::Frame(error) => write!(
                formatter,
                "native artifact function-fragment frame application failed: {error}"
            ),
            Self::Placement(error) => {
                write!(
                    formatter,
                    "native artifact framed text placement failed: {error}"
                )
            }
            Self::Object(error) => {
                write!(
                    formatter,
                    "native artifact fragment object placement failed: {error}"
                )
            }
            Self::DisabledAvxEncoding { machine, offset } => write!(
                formatter,
                "machine {} at byte {offset} uses VEX or EVEX with AVX disabled",
                machine.get()
            ),
            Self::InvalidX86Instruction { machine, offset } => write!(
                formatter,
                "cannot publish machine {} at byte {offset}: invalid x86-64 instruction",
                machine.get()
            ),
            Self::InvalidAarch64TimingState {
                machine,
                offset,
                detail,
            } => write!(
                formatter,
                "cannot publish machine {} at byte {offset}: {detail}",
                machine.get()
            ),
            Self::PccWitness(error) => {
                write!(
                    formatter,
                    "native PCC witness serialization failed: {error}"
                )
            }
        }
    }
}

impl std::error::Error for FunctionTextLayoutError {}

fn baseline(
    encoding: machine_code::EncodedMachineProgram,
) -> Result<machine_code::ResolvedMachineProgram, OptimizedResolvedSelectedFormLayoutError> {
    let layout = compute_from_source(
        &encoding.source,
        encoding.context.physical(),
        &encoding.encoding,
    )?;
    let control_alternatives =
        machine_code::EncodedControlIndex::for_layout(&encoding.encoding, &layout)
            .map_err(|_| OptimizedResolvedSelectedFormLayoutError::RootMismatch)?;
    Ok(machine_code::ResolvedMachineProgram {
        control_alternatives: control_alternatives.into(),
        bindings: encoding.bindings,
        source: encoding.source,
        frame_demands: encoding.frame_demands,
        storage: encoding.storage,
        context: encoding.context,
        encoding: encoding.encoding,
        layout: Arc::new(layout),
        frame: encoding.frame,
        protocol: encoding.protocol,
    })
}

fn select_policy_from_selected(
    functions: &selected_instructions::SelectedFunctions,
) -> Result<SelectedFunctionLayoutPolicy, OptimizedResolvedSelectedFormLayoutError> {
    use selected_instructions::SelectedTerminator as Term;
    let is_single_return = |function: &selected_instructions::SelectedFunction| {
        function.blocks.len() == 1
            && function.blocks[0].id == function.entry_block
            && matches!(function.blocks[0].terminator, Term::Return { .. })
    };
    let single_entry_count = functions
        .iter()
        .filter(|function| is_single_return(function))
        .count();
    if single_entry_count == functions.len() {
        Ok(SelectedFunctionLayoutPolicy::SingleEntryBlockV1)
    } else if single_entry_count == 0
        && functions.iter().all(|function| {
            matches!(
                function.blocks.first().map(|block| &block.terminator),
                Some(Term::ConditionalBranch { .. })
            )
        })
    {
        Ok(SelectedFunctionLayoutPolicy::EntryThenZeroFallthroughThenNonzeroV1)
    } else if single_entry_count == 0
        && functions.iter().all(|function| {
            matches!(
                function.blocks.first().map(|block| &block.terminator),
                Some(
                    Term::ConditionalBranchU64LessThan { .. }
                        | Term::ConditionalBranchI64LessThan { .. }
                )
            )
        })
    {
        Ok(SelectedFunctionLayoutPolicy::EntryThenNotLessFallthroughThenLessV1)
    } else if let Some(function) = functions.iter().find(|function| {
        function.blocks.is_empty()
            || !function
                .blocks
                .iter()
                .any(|block| block.id == function.entry_block)
    }) {
        Err(OptimizedResolvedSelectedFormLayoutError::UnsupportedFunctionShape(function.machine))
    } else {
        Ok(SelectedFunctionLayoutPolicy::PerFunctionCanonicalShapeV1)
    }
}

fn compute_from_source(
    source: &post_allocation_machine::PostAllocationMachineProgram,
    physical: &register_model::ValidatedPhysicalRegisterModel,
    pre_layout: &Arc<SelectedFormEncoding>,
) -> Result<ResolvedMachineLayout, OptimizedResolvedSelectedFormLayoutError> {
    let machine_plan = &source.machine;
    if *pre_layout.machine()
        != post_allocation_machine::PostAllocationMachinePlanHandle::of(machine_plan)
        || source.target.architecture != physical.model().architecture
        || source.functions.len() != machine_plan.functions().len()
    {
        return Err(OptimizedResolvedSelectedFormLayoutError::RootMismatch);
    }

    let policy = select_policy_from_selected(&source.functions)?;
    let mut remaining = pre_layout.rows();
    let mut order_scratch = ordinary::OrdinaryOrderScratch::default();
    let mut branch_effects = Vec::new();
    let mut branch_reads = Vec::new();
    let mut pre_rows_buf = Vec::new();
    let mut alt_rows_buf = Vec::new();
    let mut fn_blocks_buf = Vec::new();
    let mut functions = Vec::with_capacity(source.functions.len());
    for (index, selected_fn) in source.functions.iter().enumerate() {
        let count: usize = selected_fn
            .blocks
            .iter()
            .map(|block| block.instructions.len() + 1)
            .sum();
        let (rows, rest) = remaining.split_at(count.min(remaining.len()));
        remaining = rest;
        // Project only this single function's control blocks into one recycled
        // L1d-resident buffer (zero program-wide EncodedLayoutRequirements copy!).
        fn_blocks_buf.clear();
        fn_blocks_buf.extend(selected_fn.blocks.iter().map(|block| {
            encoding_admission::layout_requirements::prepare_block_control(
                &selected_fn.payloads,
                block,
            )
        }));
        let function = machine_code::layout_requirements::EncodedLayoutFunction {
            machine: selected_fn.machine,
            entry_block: selected_fn.entry_block,
            blocks: std::mem::take(&mut fn_blocks_buf),
        };
        let mut pre_collected = std::mem::take(&mut pre_rows_buf);
        pre_collected.clear();
        let mut rows_iter = rows.iter();
        for block in &function.blocks {
            for instruction in ordinary::instructions(block) {
                let row = rows_iter
                    .next()
                    .filter(|row| row.instruction == instruction.id)
                    .ok_or(
                        OptimizedResolvedSelectedFormLayoutError::MissingInstruction(
                            instruction.id,
                        ),
                    )?;
                pre_collected.push((instruction.id, row));
            }
        }
        let function_pre_rows = InstructionRows::new(pre_collected)
            .map_err(OptimizedResolvedSelectedFormLayoutError::DuplicateInstruction)?;
        let mut alternative_rows = std::mem::take(&mut alt_rows_buf);
        alternative_rows.clear();
        for block in &machine_plan.functions().at(index).blocks {
            for instruction in &block.instructions {
                // Zero Arc::clone! Borrow &MachineAlternative directly from PostAllocationMachinePlan!
                alternative_rows.push((instruction.instruction, instruction.alternative.as_ref()));
            }
        }
        let machine_rows = InstructionRows::new(alternative_rows)
            .map_err(OptimizedResolvedSelectedFormLayoutError::DuplicateInstruction)?;
        let resolved = order_scratch.layout(
            &ordinary::OrdinaryLayoutInputs {
                architecture: source.target.architecture,
                function: &function,
                pre_rows: &function_pre_rows,
                machine_rows: &machine_rows,
                policy,
                encoded: pre_layout.encoded(),
            },
            &mut branch_effects,
            &mut branch_reads,
        )?;
        fn_blocks_buf = function.blocks;
        pre_rows_buf = function_pre_rows.into_inner();
        alt_rows_buf = machine_rows.into_inner();
        functions.push(resolved);
    }
    if !remaining.is_empty()
        || functions
            .windows(2)
            .any(|pair| pair[0].machine >= pair[1].machine)
    {
        return Err(OptimizedResolvedSelectedFormLayoutError::RootMismatch);
    }

    let machine_root = post_allocation_machine::PostAllocationMachinePlanHandle::of(machine_plan);
    let selected_root =
        selected_instructions::SelectedInstructionPlanHandle::of(&machine_plan.selected);
    let pre_layout_root = machine_code::SelectedFormEncodingHandle::of(pre_layout);
    let target = source.target;
    Ok(ResolvedMachineLayout {
        machine: machine_root,
        selected: selected_root,
        pre_layout: pre_layout_root,
        target,
        policy,
        functions,
    })
}

#[cfg(test)]
fn compute(
    input: &machine_code::layout_requirements::EncodedLayoutRequirements,
    physical: &register_model::ValidatedPhysicalRegisterModel,
    pre_layout: &Arc<SelectedFormEncoding>,
) -> Result<ResolvedMachineLayout, OptimizedResolvedSelectedFormLayoutError> {
    if *pre_layout.machine() != input.machine
        || input.target.architecture != physical.model().architecture
        || input.functions.len() != input.alternatives.len()
    {
        return Err(OptimizedResolvedSelectedFormLayoutError::RootMismatch);
    }
    let policy = encoding_admission::layout::geometry::select(&input.functions)?;
    let mut remaining = pre_layout.rows();
    let mut order_scratch = ordinary::OrdinaryOrderScratch::default();
    let mut branch_effects = Vec::new();
    let mut branch_reads = Vec::new();
    let mut functions = Vec::with_capacity(input.functions.len());
    for (index, function) in input.functions.iter().enumerate() {
        let count: usize = function
            .blocks
            .iter()
            .map(|block| block.instructions.len() + 1)
            .sum();
        let (rows, rest) = remaining.split_at(count.min(remaining.len()));
        remaining = rest;
        let function_pre_rows =
            encoding_admission::layout::geometry::function_pre_rows(function, &mut rows.iter())?;
        let machine_rows = InstructionRows::new(
            input.alternatives[index]
                .instructions()
                .map(|instruction| (instruction.instruction, &*instruction.alternative)),
        )
        .map_err(OptimizedResolvedSelectedFormLayoutError::DuplicateInstruction)?;
        functions.push(order_scratch.layout(
            &ordinary::OrdinaryLayoutInputs {
                architecture: input.target.architecture,
                function,
                pre_rows: &function_pre_rows,
                machine_rows: &machine_rows,
                policy,
                encoded: pre_layout.encoded(),
            },
            &mut branch_effects,
            &mut branch_reads,
        )?);
    }
    if !remaining.is_empty()
        || functions
            .windows(2)
            .any(|pair| pair[0].machine >= pair[1].machine)
    {
        return Err(OptimizedResolvedSelectedFormLayoutError::RootMismatch);
    }
    Ok(ResolvedMachineLayout {
        machine: input.machine.clone(),
        selected: input.selected.clone(),
        pre_layout: machine_code::SelectedFormEncodingHandle::of(pre_layout),
        target: input.target,
        policy,
        functions,
    })
}
