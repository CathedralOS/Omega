//! Resolve the function-relative offsets of encoded instructions, including selected branch rewrites.
#![forbid(unsafe_code)]
pub use encoding_admission::layout::OptimizedResolvedSelectedFormLayoutError;
use encoding_admission::layout::geometry::{InstructionRows, declared_size_matches};
use machine_code::{
    ResolvedBranchEvidence, ResolvedConditionalBranchEvidence, ResolvedJumpEvidence,
    ResolvedSelectedBlockLayout, ResolvedSelectedFormRow, ResolvedSelectedFunctionLayout,
    SelectedFunctionLayoutPolicy,
};
use machine_code::{ResolvedMachineLayout, SelectedFormEncoding};
use std::sync::Arc;
#[cfg(test)]
mod order_suite;
mod ordinary;
#[cfg(test)]
#[path = "validation_tests.rs"]
mod validation;

mod settled;
mod x86_branch_relaxation;

pub use settled::{ResolvedFunctionLayout, ResolvedLayoutOptimizationError};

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

/// The issued function layout and the optional input to independent replay.
pub struct LayoutResolution<Contracts> {
    pub layout: ResolvedFunctionLayout<Contracts>,
    pub baseline_for_audit: Option<machine_code::ResolvedMachineProgram>,
}

/// Resolve encoded rows to their final offsets under the selected branch policy.
/// Independent replay also receives the original near-branch layout when requested.
///
/// ```compile_fail,E0308
/// fn skip_encoding(raw: machine_code::EncodedMachineProgram) {
///     let _ = selected_form_encoding_to_resolved_layout::resolve_program(raw);
/// }
/// ```
/// Only stage 11 imports the encoding issuer.
/// ```compile_fail,E0432
/// use encoded_body_issuer::ENCODER;
/// ```
pub fn resolve_program<Contracts>(
    issued: encoded_body::EncodedFunctionBody<Contracts>,
) -> Result<LayoutResolution<Contracts>, LayoutError> {
    let (encoding, contracts) = issued.into_parts();
    let program = baseline(encoding).map_err(LayoutError::Baseline)?;
    let baseline_for_audit = if contracts.audit_requested() {
        encoding_admission::layout::validate_baseline_resolved_layout(&program)
            .map_err(LayoutError::Baseline)?;
        Some(program.clone())
    } else {
        None
    };
    let layout = settled::settle(program, contracts).map_err(LayoutError::Relaxation)?;
    Ok(LayoutResolution {
        layout,
        baseline_for_audit,
    })
}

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

    let machine_root = Arc::clone(&input.machine);
    let pre_layout_root = machine_code::SelectedFormEncodingHandle::of(pre_layout);
    let target = input.target;
    Ok(ResolvedMachineLayout {
        machine: machine_root,
        pre_layout: pre_layout_root,
        target,
        policy,
        functions,
    })
}

pub mod entry_layout;
pub mod program_entry_layout;

/// The immutable local activation routine issued by selected-form encoding.
pub type IssuedFixedActivationCall = encoded_body::entries::IssuedFixedActivationCall;
