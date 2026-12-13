//! Recheck the emitted object against original stage inputs on an explicit
//! audit request. Only a compile that requested an audit retains those
//! inputs; without them each audit refuses rather than passing.

#![forbid(unsafe_code)]

mod allocation;
mod backing_geometry;
pub mod fact_transport;

use image_emission::{FragmentReplay, ObjectArtifact};
use selected_instruction_analyses::SelectedProgramView;
use target_lowering::RetainedTargetOperations;

use register_allocation::{RetainedAllocation, RetainedPostAllocationMachine};

/// The original stage outputs retained for an explicit validator.
#[derive(Debug)]
pub struct RetainedPhysicalInputs {
    pub target_operations: RetainedTargetOperations,
    pub allocation: RetainedAllocation,
    pub machine: RetainedPostAllocationMachine,
    pub encoding: machine_code::EncodedMachineProgram,
    pub baseline_layout: machine_code::ResolvedMachineProgram,
}

impl RetainedPhysicalInputs {
    /// Check that the retained encodings and physical roots describe this layout.
    pub fn belongs_to(&self, layout: &machine_code::OptimizedMachineLayout) -> bool {
        let program = &layout.program;
        self.machine.current_identity() == program.context.identity
            && self.allocation.publication() == &program.context.publication
            && program
                .context
                .plan
                .names(&self.machine.machine().shared_plan())
            && program.bindings == self.encoding.bindings
            && program.bindings == self.baseline_layout.bindings
            && program.protocol == self.encoding.protocol
            && program.frame == self.encoding.frame
            && program.context == self.encoding.context
            && program.layout_requirements == self.encoding.layout_requirements
            && program.exit_requirements == self.encoding.exit_requirements
            && program.fragment_origins == self.encoding.fragment_origins
            && program.frame_demands == self.encoding.frame_demands
            && program.encoding.as_ref() == self.encoding.encoding.as_ref()
            && program.control_alternatives == self.baseline_layout.control_alternatives
            && layout.baseline == self.baseline_layout.layout.roots()
    }

    fn check_object<'body>(
        &self,
        artifact: &'body ObjectArtifact,
    ) -> Result<&'body image_emission::PhysicalEncodingReadback, diagnostics::Diagnostic> {
        let original = artifact
            .fragment_replay()
            .and_then(FragmentReplay::original_encoding)
            .ok_or_else(missing_originals)?;
        if original.physical.identity != self.machine.current_identity()
            || !std::sync::Arc::ptr_eq(&self.encoding.encoding, &original.encoding)
        {
            return Err(diagnostics::Diagnostic::error(
                "physical audit originals belong to another object",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid));
        }
        Ok(original)
    }
}

fn missing_originals() -> diagnostics::Diagnostic {
    diagnostics::Diagnostic::error("physical audit requires retained originals (ReplayUnavailable)")
        .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid)
}

/// The compilation report owns the inputs requested for independent verification.
#[derive(Debug, Default)]
pub struct RetainedStageInputs {
    root: Option<Box<RetainedPhysicalInputs>>,
    private: Vec<(
        function_identity::MachineFunctionIdentity,
        Box<RetainedPhysicalInputs>,
    )>,
    components: Vec<([u8; 32], Box<RetainedPhysicalInputs>)>,
}

impl RetainedStageInputs {
    pub fn from_bodies(
        root: Option<Box<RetainedPhysicalInputs>>,
        mut private: Vec<(
            function_identity::MachineFunctionIdentity,
            Box<RetainedPhysicalInputs>,
        )>,
    ) -> Result<Self, diagnostics::Diagnostic> {
        if !private.is_sorted_by_key(|(key, _)| key.to_bytes()) {
            private.sort_unstable_by_key(|(key, _)| key.to_bytes());
        }
        if private.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(diagnostics::Diagnostic::error(
                "duplicate private body in retained stage inputs",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid));
        }
        Ok(Self {
            root,
            private,
            components: Vec::new(),
        })
    }

    pub fn root(&self) -> Option<&RetainedPhysicalInputs> {
        self.root.as_deref()
    }

    pub fn with_components(
        mut self,
        mut components: Vec<([u8; 32], Box<RetainedPhysicalInputs>)>,
    ) -> Result<Self, diagnostics::Diagnostic> {
        if !components.is_sorted_by_key(|(slot, _)| *slot) {
            components.sort_unstable_by_key(|(slot, _)| *slot);
        }
        for (index, (slot, original)) in components.iter().enumerate() {
            if components[..index]
                .iter()
                .rev()
                .take_while(|(other, _)| other == slot)
                .any(|(_, other)| {
                    std::sync::Arc::ptr_eq(&original.encoding.encoding, &other.encoding.encoding)
                })
            {
                return Err(diagnostics::Diagnostic::error(
                    "duplicate component object in retained stage inputs",
                )
                .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid));
            }
        }
        self.components = components;
        Ok(self)
    }

    /// The same physical export can be reached through two receivers. An audit
    /// follows the retained encoding from this particular object construction.
    pub fn component(
        &self,
        slot: &[u8; 32],
        object: &ObjectArtifact,
    ) -> Option<&RetainedPhysicalInputs> {
        let start = self.components.partition_point(|(key, _)| key < slot);
        self.components[start..]
            .iter()
            .take_while(|(key, _)| key == slot)
            .find(|(_, inputs)| inputs.check_object(object).is_ok())
            .map(|(_, inputs)| inputs.as_ref())
    }

    fn check_bodies(
        &self,
        artifact: &ObjectArtifact,
        originals: &RetainedPhysicalInputs,
        check: fn(&ObjectArtifact, &RetainedPhysicalInputs) -> Result<(), diagnostics::Diagnostic>,
    ) -> Result<(), diagnostics::Diagnostic> {
        check(artifact, originals)?;
        for body in artifact.private_functions() {
            let index = self
                .private
                .binary_search_by_key(&body.identity.to_bytes(), |(key, _)| key.to_bytes())
                .map_err(|_| missing_originals())?;
            self.check_bodies(&body.body, &self.private[index].1, check)?;
        }
        Ok(())
    }
}

/// Compare the current fixed-frame output with retained original allocation,
/// encoding and layout inputs, and its allocation-recovery selection with the
/// one physical planning used. Missing originals refuse this explicit audit.
pub fn verify_retained_fixed_frame(
    artifact: &ObjectArtifact,
    archive: &RetainedStageInputs,
) -> Result<(), diagnostics::Diagnostic> {
    archive.check_bodies(
        artifact,
        archive.root().ok_or_else(missing_originals)?,
        verify_body_fixed_frame,
    )
}

pub fn verify_body_fixed_frame(
    artifact: &ObjectArtifact,
    originals: &RetainedPhysicalInputs,
) -> Result<(), diagnostics::Diagnostic> {
    let encoded = originals.check_object(artifact)?;
    let replay = artifact.fragment_replay().ok_or_else(|| {
        diagnostics::Diagnostic::error(
            "fixed-frame audit requires retained originals (ReplayUnavailable)",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid)
    })?;
    verify_physical_origins(artifact, replay)?;
    let current = replay.fragment_source().frame_application_for_audit();
    placement::validate_optimized_fixed_frame_text_section(
        replay.fragment_source().source(),
        current,
    )
    .map_err(|error| {
        diagnostics::Diagnostic::error(error.to_string())
            .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid)
    })?;
    placement::validate_optimized_relocation_free_object_container(replay.fragment_source())
        .map_err(|error| {
            diagnostics::Diagnostic::error(error.to_string())
                .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid)
        })?;
    let layout = current.relaxed_layout();
    let requirements =
        physical::verify_originals(originals, &encoded.physical, layout).map_err(|error| {
            diagnostics::Diagnostic::error(format!(
                "fixed-frame input verification failed: {error:?}"
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid)
        })?;
    placement::verify_reconstructed_frame_requirements(current, &requirements).map_err(
        |error| {
            diagnostics::Diagnostic::error(error.to_string())
                .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid)
        },
    )?;
    let original = retained_target(replay, &originals.target_operations, "fixed-frame")?;
    let expected = original
        .target_for_correspondence()
        .optimized()
        .selections()
        .for_phase(optimization_core::OptimizationExecutionPhase::AllocationRecovery)
        .identity();
    if current
        .program()
        .context
        .publication
        .selections()
        .for_phase(optimization_core::OptimizationExecutionPhase::AllocationRecovery)
        .identity()
        != expected
    {
        return Err(diagnostics::Diagnostic::error(
            "fixed-frame allocation recovery differs from the selection physical planning used",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid));
    }
    Ok(())
}

/// Reconstruct the physical instruction projections while the explicit audit owns its originals.
fn verify_physical_origins(
    artifact: &ObjectArtifact,
    replay: &FragmentReplay,
) -> Result<(), diagnostics::Diagnostic> {
    let source = replay.fragment_source();
    let current = source.frame_application_for_audit();
    let program = &replay
        .original_encoding()
        .ok_or_else(|| {
            diagnostics::Diagnostic::error(
                "original physical instructions were not retained (ReplayUnavailable)",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid)
        })?
        .physical;
    let facts = source.emission_facts();
    let physical = &facts.physical;
    let mismatch = |message: &str| {
        diagnostics::Diagnostic::error(message)
            .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid)
    };
    register_allocation::PhysicalEmissionFactsAudit {
        program,
        layout: &current.program().frame,
        semantic: &facts.semantic.program,
        physical,
        artifact_calls: artifact.call_origins().as_ref(),
        artifact_foreign: artifact.foreign_call_plans().as_ref(),
    }
    .verify()
    .map_err(mismatch)?;
    if installation_admission::selected::cpu_origins::capture(program) != physical.cpu {
        return Err(mismatch(
            "CPU origins differ from retained physical instructions",
        ));
    }
    if installation_admission::selected::fault_origins::capture(program) != physical.faults {
        return Err(mismatch(
            "fault origins differ from retained physical instructions",
        ));
    }
    Ok(())
}

pub fn verify_retained_target_operations(
    artifact: &ObjectArtifact,
    archive: &RetainedStageInputs,
) -> Result<(), diagnostics::Diagnostic> {
    let root = archive.root().ok_or_else(|| {
        diagnostics::Diagnostic::error(
            "target-operation audit requires retained target operations (ReplayUnavailable)",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid)
    })?;
    archive.check_bodies(artifact, root, verify_body_target_operations)
}

pub fn verify_body_target_operations(
    artifact: &ObjectArtifact,
    originals: &RetainedPhysicalInputs,
) -> Result<(), diagnostics::Diagnostic> {
    originals.check_object(artifact)?;
    let replay = artifact.fragment_replay().ok_or_else(|| {
        diagnostics::Diagnostic::error("target-operation audit requires retained target operations")
            .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid)
    })?;
    let original = retained_target(replay, &originals.target_operations, "target-operation")?;
    let current = original.target_for_correspondence();
    let optimized = current.optimized();
    target_lowering::replay::require_lowering_context(
        optimized,
        current.lowering_facts(),
        current.target(),
    )
    .map_err(|error| {
        diagnostics::Diagnostic::error(format!("target-operation source audit failed: {error:?}"))
            .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid)
    })?;
    // Every access reference native program planning established must land on backing
    // the selected program actually allocates. Ordinary emission builds
    // from the current program, so this check runs only on this audit.
    verify_access_geometry(replay, original)?;
    verify_function_abis(artifact, current.working_program_for_validation())?;
    // The validator judges the plan published for this object,
    // not a plan prepared again here.
    target_lowering::replay::verify_execution_plan(
        current.execution_plan(),
        current.working_program_for_validation(),
        optimized,
        current.lowering_facts(),
        current.installation(),
    )
    .map_err(|error| {
        diagnostics::Diagnostic::error(error.to_string())
            .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid)
    })?;
    let expected = current
        .lowering_facts()
        .replay_borrowed_storage_layouts(current.target())
        .map_err(|error| {
            diagnostics::Diagnostic::error(format!(
                "borrowed storage geometry audit failed: {error}"
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid)
        })?;
    if expected != current.execution_plan().plan().borrowed_storage_layouts {
        return Err(diagnostics::Diagnostic::error(
            "published borrowed storage geometry differs from admitted declarations",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid));
    }
    Ok(())
}

/// Independently audit Stage 00 -> Stage 02 -> Stage 04 -> Stage 06 semantic fact transport
/// across the root body and all retained private bodies. Fails closed with `ReplayUnavailable`
/// if originals were not retained.
pub fn verify_retained_fact_transport(
    artifact: &ObjectArtifact,
    archive: &RetainedStageInputs,
    strict: bool,
) -> Result<fact_transport::FactTransportAuditReport, diagnostics::Diagnostic> {
    let root = archive.root().ok_or_else(|| {
        diagnostics::Diagnostic::error(
            "fact-transport audit requires retained originals (ReplayUnavailable)",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid)
    })?;
    let mut combined = fact_transport::FactTransportAuditReport::default();
    verify_body_fact_transport_tree(archive, artifact, root, strict, &mut combined)?;
    Ok(combined)
}

fn verify_body_fact_transport_tree(
    archive: &RetainedStageInputs,
    artifact: &ObjectArtifact,
    originals: &RetainedPhysicalInputs,
    strict: bool,
    combined: &mut fact_transport::FactTransportAuditReport,
) -> Result<(), diagnostics::Diagnostic> {
    let body_report = verify_body_fact_transport(artifact, originals, strict)?;
    combined.merge(&body_report);
    for body in artifact.private_functions() {
        let index = archive
            .private
            .binary_search_by_key(&body.identity.to_bytes(), |(key, _)| key.to_bytes())
            .map_err(|_| missing_originals())?;
        verify_body_fact_transport_tree(
            archive,
            &body.body,
            &archive.private[index].1,
            strict,
            combined,
        )?;
    }
    Ok(())
}

/// Independently audit fact transport for one emitted body against its retained originals.
pub fn verify_body_fact_transport(
    artifact: &ObjectArtifact,
    originals: &RetainedPhysicalInputs,
    strict: bool,
) -> Result<fact_transport::FactTransportAuditReport, diagnostics::Diagnostic> {
    originals.check_object(artifact)?;
    let replay = artifact.fragment_replay().ok_or_else(|| {
        diagnostics::Diagnostic::error(
            "fact-transport audit requires retained originals (ReplayUnavailable)",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid)
    })?;
    let original = retained_target(replay, &originals.target_operations, "fact-transport")?;
    let current = original.target_for_correspondence();
    let allocation_originals = allocation::AllocationOriginals::retain(&originals.allocation);
    let stage00_evidence_seals = current
        .lowering_facts()
        .authorization()
        .artifact()
        .published_evidence()
        .map(|evidence| evidence.seals.as_slice());
    let report = fact_transport::audit_fact_transport_snapshot_with_evidence(
        current.lowering_facts().module(),
        current.optimized().plan(),
        current.execution_plan().plan(),
        allocation_originals.selected.selected_plan(),
        stage00_evidence_seals,
        strict,
    );
    if !report.is_clean(strict) {
        let first_detail = report.violations.first().map_or_else(
            || {
                format!(
                    "{} exact token(s) and {} provenance obligation(s) absent in strict mode",
                    report.exact_tokens_absent, report.provenance_obligations_absent
                )
            },
            |violation| format!("{violation:?}"),
        );
        return Err(diagnostics::Diagnostic::error(format!(
            "fact-transport audit failed ({} violation(s)): {first_detail}",
            report.violations.len()
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid));
    }
    Ok(report)
}

/// Prove each access reference stage 04 formed against the backing the retained
/// selected program allocates for its source.
fn verify_access_geometry(
    replay: &FragmentReplay,
    original: &RetainedTargetOperations,
) -> Result<(), diagnostics::Diagnostic> {
    use target_operations::TargetUnitOperation;
    let current = original.target_for_correspondence();
    let selected = &replay
        .original_encoding()
        .ok_or_else(|| {
            diagnostics::Diagnostic::error(
                "original physical instructions were not retained (ReplayUnavailable)",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid)
        })?
        .physical;
    let abstracted = current.optimized().plan();
    let targeted = current.working_program_for_validation();
    let forms_references = targeted.functions.iter().any(|function| {
        function.graph.operations().any(|operation| {
            matches!(
                operation,
                TargetUnitOperation::EstablishAccessReference { .. }
            )
        })
    });
    if !forms_references {
        return Ok(());
    }
    let graph = backing_geometry::completed_graph(abstracted, targeted).ok_or_else(|| {
        diagnostics::Diagnostic::error("placed formation has no complete reference-origin graph")
            .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid)
    })?;
    let mut geometry =
        backing_geometry::BackingGeometry::new(abstracted, selected, targeted, &graph);
    for function in &targeted.functions {
        for operation in function.graph.operations() {
            if let TargetUnitOperation::EstablishAccessReference {
                psi_operation,
                result_home,
                source,
                correspondence,
                ..
            } = operation
            {
                geometry
                    .proves(
                        function.machine,
                        result_home.place(),
                        source,
                        correspondence,
                    )
                    .map_err(|reason| {
                        diagnostics::Diagnostic::error(format!(
                            "placed backing geometry at {:?}/{psi_operation:?}: {reason}",
                            function.machine
                        ))
                        .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid)
                    })?;
            }
        }
    }
    Ok(())
}

/// Each emitted function keeps the scalar, mixed and parameter calling contract
/// stage 04 lowered for it.
fn verify_function_abis(
    artifact: &ObjectArtifact,
    targeted: &target_operations::TargetOperationPlan,
) -> Result<(), diagnostics::Diagnostic> {
    let targeted_sorted = targeted.functions.is_sorted_by_key(|row| row.machine);
    let targeted_strictly_increasing = targeted_sorted
        && targeted
            .functions
            .windows(2)
            .all(|pair| pair[0].machine < pair[1].machine);
    for (index, function) in artifact.functions().iter().enumerate() {
        let lowered = if targeted_strictly_increasing {
            let candidate = targeted
                .functions
                .get(index)
                .filter(|row| row.machine == function.machine)
                .or_else(|| {
                    targeted
                        .functions
                        .binary_search_by_key(&function.machine, |row| row.machine)
                        .ok()
                        .map(|found| &targeted.functions[found])
                });
            candidate.ok_or_else(|| {
                diagnostics::Diagnostic::error("shared function has no unique current source")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid)
            })?
        } else if targeted_sorted {
            let start = targeted
                .functions
                .partition_point(|row| row.machine < function.machine);
            let unique = targeted
                .functions
                .get(start)
                .filter(|row| row.machine == function.machine)
                .filter(|_| {
                    targeted
                        .functions
                        .get(start + 1)
                        .is_none_or(|next| next.machine != function.machine)
                });
            unique.ok_or_else(|| {
                diagnostics::Diagnostic::error("shared function has no unique current source")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid)
            })?
        } else {
            let mut lowered = targeted
                .functions
                .iter()
                .filter(|row| row.machine == function.machine);
            let (Some(lowered), None) = (lowered.next(), lowered.next()) else {
                return Err(diagnostics::Diagnostic::error(
                    "shared function has no unique current source",
                )
                .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid));
            };
            lowered
        };
        let graph = &lowered.graph;
        let publishes_parameters = target_operations::function_abi::publishes_parameter_abi(
            &graph.call_plan,
            &graph.scalar_parameters,
            &graph.parameters,
            lowered.scalar_abi.is_some() || lowered.mixed_structural_scalar_abi.is_some(),
        );
        let parameter_matches = match (&function.parameter_abi, publishes_parameters) {
            (None, false) => true,
            (Some(actual), true) => {
                actual.call_plan == graph.call_plan && actual.parameters == graph.scalar_parameters
            }
            _ => false,
        };
        if function.scalar_abi != lowered.scalar_abi
            || function.mixed_structural_scalar_abi != lowered.mixed_structural_scalar_abi
            || !parameter_matches
        {
            return Err(diagnostics::Diagnostic::error(
                "shared object function differs from retained original",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid));
        }
    }
    Ok(())
}

/// The native planning output retained beside this object, joined to it: the current
/// allocation must name the unit, selections and budget that output was lowered under.
fn retained_target<'replay>(
    replay: &FragmentReplay,
    original: &'replay RetainedTargetOperations,
    audit: &str,
) -> Result<&'replay RetainedTargetOperations, diagnostics::Diagnostic> {
    let current = replay.fragment_source().frame_application_for_audit();
    let optimized = original.target_for_correspondence().optimized();
    let allocation = current.program().context.publication.record();
    if !original.belongs_to(&replay.fragment_source().emission_facts().semantic)
        || allocation.optimization_unit != optimized.unit().identity
        || allocation.selection != optimized.selections().identity()
        || allocation.budget_per_pass != optimized.budget_per_pass()
    {
        return Err(diagnostics::Diagnostic::error(format!(
            "{audit} audit: retained target operations name another unit, selection or budget"
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid));
    }
    Ok(original)
}

/// Compare the retained stage outputs only when an independent audit asks for them.
pub mod physical {
    use super::RetainedPhysicalInputs;
    use crate::allocation::{AllocationOriginals, validate_allocated_callee_saved_requirements};
    use encoding_admission::layout::relaxation::validate_resolved_layout_optimization;
    use encoding_admission::layout::{
        ResolvedLayoutValidation, validate_optimized_resolved_selected_form_layout,
    };
    use encoding_admission::{
        SelectedFormEncodingValidation,
        validate_optimized_layout_independent_selected_form_encoding,
    };
    use optimization_core::OptimizationExecutionPhase;
    use selected_instruction_analyses::SelectedProgramView;
    fn refused(stage: &'static str, error: impl std::fmt::Debug) -> VerificationError {
        VerificationError::Stage {
            stage,
            detail: format!("{error:?}"),
        }
    }

    pub fn verify_originals(
        originals: &RetainedPhysicalInputs,
        instructions: &post_allocation_machine::PostAllocationMachineProgram,
        layout: &machine_code::OptimizedMachineLayout,
    ) -> Result<register_homes::AllocatedCalleeSavedRequirements, VerificationError> {
        originals
            .allocation
            .validate_publication()
            .map_err(|error| refused("allocation publication", error))?;
        let program = &layout.program;
        let current = &AllocationOriginals::retain(&originals.allocation);
        current
            .validate_roots()
            .map_err(|error| refused("allocation roots", error))?;
        let selected = &current.selected;
        let environment = &current.environment;
        let physical = environment.physical();
        let replay = post_allocation_machine::program_validation::PhysicalProgramReplay {
            selected: selected.current_program(),
            machine: originals.machine.machine().plan(),
            environment,
            preservation: &current.preservation,
            publication: &current.publication,
            phase: post_allocation_machine::PostAllocationMachinePhaseReceipt::from_parts(
                originals.machine.optimization().complete_selection(),
                originals.machine.optimization().phase_selections(),
            ),
        };
        post_allocation_machine::program_validation::validate_current_program(instructions, replay)
            .map_err(VerificationError::CurrentProgram)?;
        if !originals.belongs_to(layout) {
            return Err(VerificationError::RootMismatch);
        }
        validate_optimized_layout_independent_selected_form_encoding(
            SelectedFormEncodingValidation {
                physical: instructions,
                replay,
                frame: Some(&program.frame),
                artifact: &originals.encoding,
            },
        )
        .map_err(|error| refused("selected-form encoding", error))?;
        validate_optimized_resolved_selected_form_layout(ResolvedLayoutValidation {
            physical: instructions,
            replay,
            pre_layout: originals.encoding.encoding.as_ref(),
            artifact: &originals.baseline_layout,
        })
        .map_err(|error| refused("resolved layout", error))?;
        validate_resolved_layout_optimization(
            physical,
            &originals.baseline_layout.layout,
            &current
                .publication
                .selections()
                .project_phase(OptimizationExecutionPhase::FunctionRelativeLayout),
            layout,
        )
        .map_err(|error| refused("layout optimization", error))?;
        // The original form checker expects the encoded successors. For rewritten edges,
        // the transitions above check every destination and final byte from those originals.
        if layout.threading.is_none() && layout.elision.is_none() {
            encoding_admission::layout::validate_current_resolved_layout(program)
                .map_err(|error| refused("resolved layout bytes", error))?;
        }
        let requirements = validate_allocated_callee_saved_requirements(
            current,
            register_homes::AllocatedCalleeSavedRequirementPlan::clone(
                &program.context.preservation,
            ),
        )
        .map_err(|error| refused("callee-saved requirements", error))?;
        if encoding_admission::fragment_origins::prepare_fragment_origins(instructions)
            != *program.fragment_origins
        {
            return Err(VerificationError::RootMismatch);
        }
        let exits = encoding_admission::exit_requirements::prepare_exit_requirements(
            instructions,
            &program.encoding,
        )
        .map_err(|error| refused("whole-function exits", error))?;
        let demands = frame_admission::frame_layout::prepare_frame_demands(
            &instructions.machine,
            &instructions.environment,
        )
        .map_err(|error| refused("frame demands", error))?;
        if exits != *program.exit_requirements || demands != *program.frame_demands {
            return Err(VerificationError::RootMismatch);
        }
        Ok(requirements)
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub enum VerificationError {
        /// The current program differs from the original allocation and machine plan.
        CurrentProgram(post_allocation_machine::program_validation::PhysicalProgramValidationError),
        /// The current form names different original roots.
        RootMismatch,
        /// A validator refused this stage output or its retained original.
        Stage { stage: &'static str, detail: String },
    }
}
