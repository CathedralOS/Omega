//! Resolve the function-relative offsets of encoded instructions and entry
//! fixups, including selected branch rewrites.
//!
//! [`resolve`] is the single entry point for stage 12. It accepts any sealed
//! [`EncodedForm`] issued by stage 11 — either an
//! [`encoded_body::EncodedFunctionBody`] or one of the encoded entry records
//! under [`encoded_body::entries`] — and returns the corresponding resolved
//! layout issued by [`resolved_layout`].
//!
//! Module layout:
//! - [`ordinary`]: baseline function-relative offset derivation and block ordering.
//! - [`settled`] and [`x86_branch_relaxation`]: branch relaxation policy settlement.
//! - [`entry_layout`] and [`program_entry_layout`]: adapter, callable, hosted, and physical entry fixup layout.
//!
//! Only an encoded body issued by stage 11 can enter layout resolution:
//! ```compile_fail,E0277
//! fn skip_encoding(raw: machine_code::EncodedMachineProgram) {
//!     let _ = selected_form_encoding_to_resolved_layout::resolve(raw);
//! }
//! ```
//! Only stage 11 imports the encoding issuer:
//! ```compile_fail,E0432
//! use encoded_body_issuer::ENCODER;
//! ```
//! Internal entry layout modules are not part of stage 12's public surface:
//! ```compile_fail,E0603
//! use selected_form_encoding_to_resolved_layout::entry_layout::resolve_private_entry;
//! ```
//! ```compile_fail,E0603
//! use selected_form_encoding_to_resolved_layout::program_entry_layout::resolve_hosted_program;
//! ```

#![forbid(unsafe_code)]

use encoding_admission::layout::OptimizedResolvedSelectedFormLayoutError;
use encoding_admission::layout::geometry::{InstructionRows, declared_size_matches};
use machine_code::{
    ResolvedBranchEvidence, ResolvedConditionalBranchEvidence, ResolvedJumpEvidence,
    ResolvedMachineLayout, ResolvedSelectedBlockLayout, ResolvedSelectedFormRow,
    ResolvedSelectedFunctionLayout, SelectedFormEncoding, SelectedFunctionLayoutPolicy,
};
use resolved_layout::ResolvedFunctionLayout;
use std::sync::Arc;

mod entry_layout;
mod jump_threading;
#[cfg(test)]
mod order_suite;
mod ordinary;
mod program_entry_layout;
mod settled;
#[cfg(test)]
mod validation_tests;
mod x86_branch_relaxation;
mod x86_fallthrough;

pub use entry_layout::BridgePlacementError;
pub use settled::ResolvedLayoutOptimizationError;

mod sealed {
    pub trait EncodedFormSealed {
        type Resolved;
        type Error;
        fn resolve_encoded(self) -> Result<Self::Resolved, Self::Error>;
    }
}

/// An encoded function body or entry record issued by stage 11 that stage 12
/// resolves into a [`resolved_layout`] representation.
pub trait EncodedForm: sealed::EncodedFormSealed {}

/// Resolve one encoded function body or encoded entry record to its final
/// function-relative offsets and fixup fields.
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

/// The issued function layout and the optional input to independent replay.
pub struct LayoutResolution<Contracts> {
    pub layout: ResolvedFunctionLayout<Contracts>,
    pub baseline_for_audit: Option<machine_code::ResolvedMachineProgram>,
}

impl<Contracts> sealed::EncodedFormSealed for encoded_body::EncodedFunctionBody<Contracts> {
    type Resolved = LayoutResolution<Contracts>;
    type Error = LayoutError;

    fn resolve_encoded(self) -> Result<Self::Resolved, Self::Error> {
        resolve_program(self)
    }
}

impl<Contracts> EncodedForm for encoded_body::EncodedFunctionBody<Contracts> {}

fn resolve_program<Contracts>(
    issued: encoded_body::EncodedFunctionBody<Contracts>,
) -> Result<LayoutResolution<Contracts>, LayoutError> {
    let (encoding, contracts, fixed_activations) = issued.into_parts();
    let program = baseline(encoding).map_err(LayoutError::Baseline)?;
    let baseline_for_audit = if contracts.audit_requested() {
        encoding_admission::layout::validate_baseline_resolved_layout(&program)
            .map_err(LayoutError::Baseline)?;
        Some(program.clone())
    } else {
        None
    };
    let layout =
        settled::settle(program, contracts, fixed_activations).map_err(LayoutError::Relaxation)?;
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
