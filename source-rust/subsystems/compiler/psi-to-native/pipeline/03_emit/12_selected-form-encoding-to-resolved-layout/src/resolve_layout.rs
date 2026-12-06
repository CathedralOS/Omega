//! Resolve the function-relative offsets of encoded instructions and entry
//! fixups, apply encoded frame fragments, and place function text before object
//! construction.
//!
//! [`resolve`] accepts any sealed entry record under [`encoded_body::entries`]
//! issued by stage 11 and returns the corresponding resolved entry record under
//! [`resolved_layout::entries`]. [`place_function_text`] accepts a sealed
//! [`encoded_body::EncodedFunctionBody`] from stage 11, resolves and settles
//! its function-relative layout, applies frame fragments, and returns a
//! [`placed_body::FunctionPlacement`] issued by [`placed_body`]. Independent
//! replay verification enters through
//! [`validate_optimized_fixed_frame_text_section`] and
//! [`verify_frame_requirements`].
//!
//! Module layout:
//! - [`ordinary`]: baseline function-relative offset derivation and block ordering.
//! - [`settled`] and [`x86_branch_relaxation`]: branch relaxation policy settlement.
//! - [`entry_layout`] and [`program_entry_layout`]: adapter, callable, hosted, and physical entry fixup layout.
//! - `exit_contract` and `function_realization`: whole-function exit contract and frame-geometry verification.
//! - `fragment_emission`: project resolved instructions and fixups into framed function coordinates.
//! - `frame_application` and `relative_branches`: emit frame bytes, widen displaced branches, and check branch spans.
//! - `text_placement` and `code_layout`: concatenate framed fragments into one text section and resolve internal calls.
//!
//! Only an encoded entry record issued by stage 11 can enter entry layout resolution:
//! ```compile_fail,E0277
//! fn skip_encoding(raw: machine_code::EncodedMachineProgram) {
//!     let _ = selected_form_encoding_to_resolved_layout::resolve(raw);
//! }
//! ```
//! Only an encoded function body issued by stage 11 can enter function placement:
//! ```compile_fail,E0308
//! fn skip_layout(raw: machine_code::EncodedMachineProgram, count: &std::sync::atomic::AtomicU64) {
//!     let _ = selected_form_encoding_to_resolved_layout::place_function_text(raw, count);
//! }
//! ```
//! Only stage 11 imports the encoding issuer:
//! ```compile_fail,E0432
//! use encoded_body_issuer::ENCODER;
//! ```
//! Internal entry layout and placement modules are not part of stage 12's public surface:
//! ```compile_fail,E0603
//! use selected_form_encoding_to_resolved_layout::entry_layout::resolve_private_entry;
//! ```
//! ```compile_fail,E0603
//! use selected_form_encoding_to_resolved_layout::program_entry_layout::resolve_hosted_program;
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

#![forbid(unsafe_code)]

use encoding_admission::layout::OptimizedResolvedSelectedFormLayoutError;
use encoding_admission::layout::geometry::{InstructionRows, declared_size_matches};
use machine_code::fragment_origins::ResolvedFragmentEmissionError;
use machine_code::{
    ResolvedBranchEvidence, ResolvedConditionalBranchEvidence, ResolvedJumpEvidence,
    ResolvedMachineLayout, ResolvedSelectedBlockLayout, ResolvedSelectedFormRow,
    ResolvedSelectedFunctionLayout, SelectedFormEncoding, SelectedFunctionLayoutPolicy,
};
use placed_body::{FunctionPlacement, PlacedFunctionText, RetainedFrameApplication};
use std::sync::Arc;

mod code_layout;
mod entry_layout;
#[path = "exit_contract/exit_contract.rs"]
mod exit_contract;
#[path = "fragment_emission/fragment_emission.rs"]
mod fragment_emission;
#[path = "frame_application/frame_application.rs"]
mod frame_application;
mod function_realization;
mod jump_threading;
#[cfg(test)]
mod order_suite;
mod ordinary;
mod program_entry_layout;
mod relative_branches;
mod settled;
#[cfg(test)]
mod test_plans;
#[path = "text_placement/text_placement.rs"]
mod text_placement;
#[cfg(test)]
mod validation_tests;
mod x86_branch_relaxation;
mod x86_fallthrough;

pub use entry_layout::BridgePlacementError;
pub use frame_application::{FunctionFragmentFrameApplicationError, verify_frame_requirements};
pub use function_realization::FunctionRelativeOptimizationRealizationError;
pub use settled::ResolvedLayoutOptimizationError;
pub use text_placement::{
    RelocationFreeTextSectionPlacementError, validate_optimized_fixed_frame_text_section,
};

mod sealed {
    pub trait EncodedFormSealed {
        type Resolved;
        type Error;
        fn resolve_encoded(self) -> Result<Self::Resolved, Self::Error>;
    }
}

/// An encoded entry record issued by stage 11 that stage 12 resolves into a
/// [`resolved_layout::entries`] representation.
pub trait EncodedForm: sealed::EncodedFormSealed {}

/// Resolve one encoded entry record to its final function-relative offsets and
/// fixup fields.
pub fn resolve<T: EncodedForm>(input: T) -> Result<T::Resolved, T::Error> {
    input.resolve_encoded()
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
            _ => None,
        }
    }
}

/// The issued placed function text and the optional baseline layout captured
/// for independent replay.
pub struct PlacedBodyResolution<Contracts> {
    pub placed: FunctionPlacement<Contracts>,
    pub baseline_for_audit: Option<machine_code::ResolvedMachineProgram>,
}

/// Resolve an encoded function body's function-relative layout, settle branch
/// relaxation, apply frame fragments, and place functions into one closed text
/// section including internal calls and external relocations.
pub fn place_function_text<Contracts>(
    issued: encoded_body::EncodedFunctionBody<Contracts>,
    fragments_entered: &std::sync::atomic::AtomicU64,
) -> Result<PlacedBodyResolution<Contracts>, FunctionTextLayoutError> {
    use FunctionTextLayoutError::*;
    let (encoding, contracts, fixed_activations) = issued.into_parts();
    let program = baseline(encoding).map_err(|error| Layout(LayoutError::Baseline(error)))?;
    let audit = contracts.audit_requested();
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
    let exits = function_realization::checked_exits(&layout).map_err(Realization)?;
    let program = &layout.program;
    fragments_entered.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let selections = program.context.publication.selections().identity();
    let fragment_emission::FramedFunctions {
        application,
        unframed,
        branches,
    } = fragment_emission::emit_functions(
        program,
        contracts.retain_original,
        contracts.check_installed_branches,
    )?;
    let application = Arc::new(application);
    let body = Arc::new(frame_application::capture_placed_body_evidence(
        program,
        &application,
        &branches,
        contracts.check_installed_branches,
    ));
    let section = text_placement::place_fixed_frame(&application.fragments).map_err(Placement)?;
    let native_layouts =
        code_layout::requested_native_code_layouts(&section, &application.functions);
    let text = PlacedFunctionText::from_placement(
        placed_body_issuer::PLACER,
        contracts.publication,
        contracts.encoded,
        Arc::clone(&body),
        Arc::new(section),
        native_layouts,
        fixed_activations,
        selections,
    );
    let frame_application = unframed.map(|unframed| {
        RetainedFrameApplication::from_placement(
            placed_body_issuer::PLACER,
            layout,
            exits,
            unframed,
            body,
        )
    });
    let placed =
        FunctionPlacement::from_placement(placed_body_issuer::PLACER, text, frame_application);
    Ok(PlacedBodyResolution {
        placed,
        baseline_for_audit,
    })
}

#[derive(Debug)]
pub enum FunctionTextLayoutError {
    Layout(LayoutError),
    Realization(FunctionRelativeOptimizationRealizationError),
    Fragment(ResolvedFragmentEmissionError),
    Frame(FunctionFragmentFrameApplicationError),
    Placement(RelocationFreeTextSectionPlacementError),
}

impl std::fmt::Display for FunctionTextLayoutError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Layout(error) => write!(f, "resolved layout failed: {error:?}"),
            Self::Realization(error) => {
                write!(f, "function-relative realization failed: {error:?}")
            }
            Self::Fragment(error) => write!(
                f,
                "native artifact function-fragment emission failed: {error}"
            ),
            Self::Frame(error) => write!(
                f,
                "native artifact function-fragment frame application failed: {error}"
            ),
            Self::Placement(error) => {
                write!(f, "native artifact framed text placement failed: {error}")
            }
        }
    }
}

impl std::error::Error for FunctionTextLayoutError {}

fn baseline(
    encoding: machine_code::EncodedMachineProgram,
) -> Result<machine_code::ResolvedMachineProgram, OptimizedResolvedSelectedFormLayoutError> {
    let layout = compute(
        &encoding.layout_requirements,
        encoding.context.physical(),
        &encoding.encoding,
    )?;
    let control_alternatives =
        machine_code::EncodedControlIndex::for_layout(&encoding.encoding, &layout)
            .map_err(|_| OptimizedResolvedSelectedFormLayoutError::RootMismatch)?;
    Ok(machine_code::ResolvedMachineProgram {
        control_alternatives: control_alternatives.into(),
        bindings: encoding.bindings,
        exit_requirements: encoding.exit_requirements,
        fragment_origins: encoding.fragment_origins,
        layout_requirements: encoding.layout_requirements,
        frame_demands: encoding.frame_demands,
        storage: encoding.storage,
        context: encoding.context,
        encoding: encoding.encoding,
        layout: Arc::new(layout),
        frame: encoding.frame,
        protocol: encoding.protocol,
    })
}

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

    let policy = ordinary::select(&input.functions)?;
    let mut pre_rows = pre_layout.rows().iter();
    let mut functions = Vec::with_capacity(input.functions.len());
    for (function, machine_function) in input.functions.iter().zip(&input.alternatives) {
        let function_pre_rows = ordinary::function_pre_rows(function, &mut pre_rows)?;
        let machine_rows = InstructionRows::new(
            machine_function
                .instructions()
                .map(|instruction| (instruction.instruction, instruction)),
        )
        .map_err(OptimizedResolvedSelectedFormLayoutError::DuplicateInstruction)?;
        functions.push(ordinary::layout(
            input.target.architecture,
            function,
            &function_pre_rows,
            &machine_rows,
            physical,
            policy,
            pre_layout.encoded(),
        )?);
    }
    if pre_rows.next().is_some() {
        return Err(OptimizedResolvedSelectedFormLayoutError::RootMismatch);
    }

    let machine_root = input.machine.clone();
    let pre_layout_root = machine_code::SelectedFormEncodingHandle::of(pre_layout);
    let target = input.target;
    Ok(ResolvedMachineLayout {
        machine: machine_root,
        selected: input.selected.clone(),
        pre_layout: pre_layout_root,
        target,
        policy,
        functions,
    })
}
