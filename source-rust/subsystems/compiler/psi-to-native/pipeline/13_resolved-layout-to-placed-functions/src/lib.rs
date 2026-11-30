//! Apply encoded frame fragments, place functions and resolve internal calls before object construction.
#![forbid(unsafe_code)]

use std::sync::Arc;

pub mod code_layout;
mod exit_contract;
mod fragment_emission;
mod frame_application;
mod function_realization;
mod relative_branches;
#[cfg(test)]
mod test_plans;
mod text_placement;

pub use exit_contract::{
    WholeFunctionEntryAssumption, WholeFunctionExitContract, WholeFunctionExitEvidence,
    WholeFunctionExitLayoutCustody, WholeFunctionExitPolicy, WholeFunctionFrameDisposition,
    WholeFunctionHardeningPolicy, WholeFunctionReturnEvidence, WholeFunctionReturnMechanism,
    WholeFunctionReturnValueEvidence,
};
pub use frame_application::{
    FunctionAppliedFrameEpilogue, FunctionAppliedFrameProtocol, FunctionFragmentFrameApplication,
    FunctionFragmentFrameApplicationError, verify_frame_requirements,
};
pub use function_realization::FunctionRelativeOptimizationRealizationError;
pub use machine_code::fragment_origins::ResolvedFragmentEmissionError as FunctionFragmentEmissionError;
pub use placed_body::{
    CheckedFunctionBranches, FunctionPlacement, PlacedBodyEvidence, PlacedFunctionText,
    RelativeBranchError, RetainedFrameApplication,
};
pub use text_placement::{
    RelocationFreeTextSectionPlacementError, validate_optimized_fixed_frame_text_section,
};

/// Place the function-relative alternatives and their carried frame bytes into
/// one closed text section, including internal calls and external relocations.
///
/// ```compile_fail,E0308
/// fn skip_layout(raw: machine_code::OptimizedMachineLayout, count: &std::sync::atomic::AtomicU64) {
///     let _ = function_layout::place_function_text(raw, count);
/// }
/// ```
/// Only stage 12 imports the layout issuer.
/// ```compile_fail,E0432
/// use resolved_layout_issuer::RESOLVER;
/// ```
pub fn place_function_text<Contracts>(
    layout: resolved_layout::ResolvedFunctionLayout<Contracts>,
    fragments_entered: &std::sync::atomic::AtomicU64,
) -> Result<FunctionPlacement<Contracts>, FunctionTextLayoutError> {
    use FunctionTextLayoutError::*;
    let (layout, contracts, fixed_activations) = layout.into_placement().ok_or(Placement(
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
    Ok(FunctionPlacement::from_placement(
        placed_body_issuer::PLACER,
        text,
        frame_application,
    ))
}

#[derive(Debug)]
pub enum FunctionTextLayoutError {
    Realization(FunctionRelativeOptimizationRealizationError),
    Fragment(FunctionFragmentEmissionError),
    Frame(FunctionFragmentFrameApplicationError),
    Placement(RelocationFreeTextSectionPlacementError),
}
impl std::fmt::Display for FunctionTextLayoutError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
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
