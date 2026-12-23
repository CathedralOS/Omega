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
    /// Framed machine code before trailing function alignment.
    #[cfg(feature = "recovery-trace")]
    pub occupied_bytes: u64,
    pub published: PublishedFunctionObject, // Final relocation-free object, sections, and optional replay container.
    pub baseline_for_audit: Option<machine_code::ResolvedMachineProgram>, // Captured only when `contracts.audit_requested()` is true.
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
    let tail_call_trampoline_bypass = program
        .context
        .publication
        .selections()
        .contains(optimization_core::Optimization::TailCallTrampolineBypass);
    // Both read the framed fragments and neither reads the other's result.
    let (body, section) = worker_budget::join(
        || {
            Arc::new(frame_application::capture_placed_body_evidence(
                program,
                &application,
                &branches,
                contracts.check_installed_branches,
            ))
        },
        || text_placement::place_fixed_frame(&application.fragments, tail_call_trampoline_bypass),
    );
    let section = section.map_err(Placement)?;
    let native_layouts =
        code_layout::requested_native_code_layouts(&section, &application.functions);
    let text = PlacedFunctionText::from_placement(
        published_object::placed_body::issuer::PLACER,
        contracts.publication,
        contracts.encoded,
        Arc::clone(&body),
        Arc::new(section),
        native_layouts,
        fixed_activations,
        selections,
    );
    let frame_application = if let Some(unframed) = unframed {
        Some(RetainedFrameApplication::from_placement(
            published_object::placed_body::issuer::PLACER,
            layout,
            exits,
            unframed,
            body,
        ))
    } else {
        drop(body);
        parallel_drop_layout_and_exits(layout, exits);
        None
    };
    let published =
        fragment_container::publish_function_object(text, frame_application).map_err(Object)?;
    Ok(PublishedBodyResolution {
        #[cfg(feature = "recovery-trace")]
        occupied_bytes: application
            .fragments
            .functions
            .iter()
            .map(|function| function.byte_count)
            .sum(),
        published,
        baseline_for_audit,
    })
}

fn parallel_drop_layout_and_exits(
    layout: machine_code::OptimizedMachineLayout,
    exits: crate::exit_contract::WholeFunctionExitContract,
) {
    if worker_budget::current_workers() <= 1 || layout.program.encoding.rows.len() < 2 {
        drop(exits);
        drop(layout);
        return;
    }
    use worker_budget::prelude::*;
    let machine_code::OptimizedMachineLayout {
        baseline: _,
        program,
        selections: _,
        budget: _,
        threading: _,
        relaxation,
        elision: _,
        threaded_for_replay,
    } = layout;
    let machine_code::ResolvedMachineProgram {
        control_alternatives,
        bindings,
        exit_requirements,
        fragment_origins,
        layout_requirements,
        frame_demands,
        context,
        storage,
        frame,
        protocol,
        encoding,
        layout: resolved_layout,
    } = program;
    let crate::exit_contract::WholeFunctionExitContract {
        post_allocation_machine: _,
        register_environment: _,
        physical_register_model: _,
        pre_layout: _,
        resolved_layout: exit_resolved_layout,
        layout_custody: _,
        target: _,
        policy: _,
        frame: _,
        hardening: _,
        entry_assumption: _,
        stack_pointer: _,
        stack_alignment: _,
        red_zone_bytes: _,
        result_view: _,
        callee_saved_units,
        functions: exit_functions,
    } = exits;
    drop(exit_resolved_layout);
    worker_budget::join(
        || {
            worker_budget::join(
                || {
                    if let Some(requirements) = Arc::into_inner(layout_requirements) {
                        let machine_code::layout_requirements::EncodedLayoutRequirements {
                            machine: _,
                            selected: _,
                            target: _,
                            functions,
                            alternatives,
                        } = requirements;
                        worker_budget::join(
                            || functions.into_par_iter().with_min_len(128).for_each(drop),
                            || {
                                alternatives
                                    .into_par_iter()
                                    .with_min_len(128)
                                    .for_each(drop)
                            },
                        );
                    }
                },
                || {
                    if let Some(selected_encoding) = Arc::into_inner(encoding) {
                        let machine_code::SelectedFormEncoding {
                            machine: _,
                            rows,
                            encoded,
                            frame: _,
                            counts: _,
                        } = selected_encoding;
                        worker_budget::join(
                            || rows.into_par_iter().with_min_len(16_384).for_each(drop),
                            || drop(encoded),
                        );
                    }
                },
            );
        },
        || {
            worker_budget::join(
                || {
                    worker_budget::join(
                        || {
                            (*exit_functions)
                                .into_par_iter()
                                .with_min_len(128)
                                .for_each(drop)
                        },
                        || {
                            if let Some(requirements) = Arc::into_inner(exit_requirements) {
                                let machine_code::exit_requirements::EncodedExitRequirements {
                                    encoding: exit_encoding,
                                    abi: _,
                                    functions,
                                } = requirements;
                                worker_budget::join(
                                    || functions.into_par_iter().with_min_len(128).for_each(drop),
                                    || drop(exit_encoding),
                                );
                            }
                        },
                    );
                },
                || {
                    worker_budget::join(
                        || {
                            worker_budget::join(
                                || {
                                    drop(relaxation);
                                    if let Some(resolved) = Arc::into_inner(resolved_layout) {
                                        resolved
                                            .functions
                                            .into_par_iter()
                                            .with_min_len(128)
                                            .for_each(drop);
                                    }
                                },
                                || {
                                    if let Some(origins) = Arc::into_inner(fragment_origins) {
                                        origins
                                            .functions
                                            .into_par_iter()
                                            .with_min_len(128)
                                            .for_each(drop);
                                    }
                                },
                            );
                        },
                        || {
                            worker_budget::join(
                                || {
                                    control_alternatives
                                        .into_par_iter()
                                        .with_min_len(128)
                                        .for_each(drop);
                                },
                                || {
                                    drop(bindings);
                                    drop(frame_demands);
                                    drop(context);
                                    drop(storage);
                                    drop(frame);
                                    drop(protocol);
                                    drop(threaded_for_replay);
                                    drop(callee_saved_units);
                                },
                            );
                        },
                    );
                },
            );
        },
    );
}

#[derive(Debug)]
pub enum FunctionTextLayoutError {
    Layout(LayoutError),
    Realization(FunctionRelativeOptimizationRealizationError),
    Fragment(ResolvedFragmentEmissionError),
    Frame(FunctionFragmentFrameApplicationError),
    Placement(RelocationFreeTextSectionPlacementError),
    Object(RelocationFreeObjectContainerError),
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
            Self::Object(error) => {
                write!(
                    f,
                    "native artifact fragment object placement failed: {error}"
                )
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
    // The encoding is one flat stream in function order. Partition by the
    // declared block lengths, leaving short slices for function_pre_rows to
    // diagnose at the original instruction. Indexed collection preserves the
    // first error in roster order, even when workers finish out of order.
    let mut remaining = pre_layout.rows();
    let mut take_rows = |function: &machine_code::layout_requirements::EncodedLayoutFunction| {
        let count = function
            .blocks
            .iter()
            .map(|block| block.instructions.len() + 1)
            .sum::<usize>();
        let (rows, rest) = remaining.split_at(count.min(remaining.len()));
        remaining = rest;
        rows
    };
    let resolve = |(index, rows): (usize, &[machine_code::SelectedFormEncodingRow])| {
        let function = &input.functions[index];
        let function_pre_rows = ordinary::function_pre_rows(function, &mut rows.iter())?;
        let mut alternative_rows = Vec::with_capacity(rows.len());
        alternative_rows.extend(
            input.alternatives[index]
                .instructions()
                .map(|instruction| (instruction.instruction, instruction)),
        );
        let machine_rows = InstructionRows::new(alternative_rows)
            .map_err(OptimizedResolvedSelectedFormLayoutError::DuplicateInstruction)?;
        ordinary::layout(
            input.target.architecture,
            function,
            &function_pre_rows,
            &machine_rows,
            physical,
            policy,
            pre_layout.encoded(),
        )
    };
    let functions = if worker_budget::current_workers() > 1 && input.functions.len() >= 2 {
        use worker_budget::prelude::*;
        let slices: Vec<_> = input.functions.iter().map(&mut take_rows).collect();
        let total_weight: usize = input
            .functions
            .iter()
            .enumerate()
            .map(|(index, function)| {
                function
                    .blocks
                    .len()
                    .saturating_mul(16)
                    .saturating_add(slices[index].len())
            })
            .sum();
        let target_weight = total_weight
            .div_ceil(worker_budget::current_workers() * 4)
            .max(1);
        let mut jobs = Vec::new();
        let mut first = 0usize;
        let mut pending = 0usize;
        for (index, function) in input.functions.iter().enumerate() {
            let weight = function
                .blocks
                .len()
                .saturating_mul(16)
                .saturating_add(slices[index].len());
            if index > first && pending + weight > target_weight {
                jobs.push((first..index, pending));
                first = index;
                pending = 0;
            }
            pending = pending.saturating_add(weight);
        }
        jobs.push((first..slices.len(), pending));
        jobs.sort_unstable_by_key(|(range, weight)| (std::cmp::Reverse(*weight), range.start));
        let mut batches = jobs
            .into_par_iter()
            .with_max_len(1)
            .map(|(range, _)| {
                let start = range.start;
                let mut local = Vec::with_capacity(range.len());
                for index in range {
                    local.push(resolve((index, slices[index]))?);
                }
                Ok::<_, OptimizedResolvedSelectedFormLayoutError>((start, local))
            })
            .collect::<Result<Vec<_>, _>>()?;
        batches.sort_unstable_by_key(|(start, _)| *start);
        let mut ordered = Vec::with_capacity(slices.len());
        for (_, batch) in batches {
            ordered.extend(batch);
        }
        ordered
    } else {
        input
            .functions
            .iter()
            .map(&mut take_rows)
            .enumerate()
            .map(resolve)
            .collect::<Result<Vec<_>, _>>()?
    };
    if !remaining.is_empty() {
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
