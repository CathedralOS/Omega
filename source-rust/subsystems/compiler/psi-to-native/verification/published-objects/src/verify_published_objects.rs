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

/// Independently verify cross-stage `ProvedValueRanges` and semantic fact-transport
/// accounting across the root emitted object and every retained private function body.
/// Fails closed with `ReplayUnavailable` if the root or any private body lacks retained originals.
pub fn verify_archive_fact_transport_accounting(
    artifact: &ObjectArtifact,
    archive: &RetainedStageInputs,
) -> Result<(), diagnostics::Diagnostic> {
    let root = archive.root().ok_or_else(missing_originals)?;
    archive.check_bodies(artifact, root, verify_object_fact_transport_accounting)
}

/// Independently verify cross-stage `ProvedValueRanges` and semantic fact-transport
/// accounting for one component object and any private function bodies it carries.
pub fn verify_component_fact_transport_accounting(
    artifact: &ObjectArtifact,
    originals: &RetainedPhysicalInputs,
    archive: &RetainedStageInputs,
) -> Result<(), diagnostics::Diagnostic> {
    archive.check_bodies(artifact, originals, verify_object_fact_transport_accounting)
}

/// Independently verify cross-stage `ProvedValueRanges` and semantic fact-transport
/// accounting for one emitted object against its bound retained stage originals:
/// - Native 00/02 (`AbstractOperationPlan`) -> Native 04 working (`TargetOperationPlan`)
/// - Native 04 working (`TargetOperationPlan`) -> Native 04/05 (`LegalizedOperationPlan`)
/// - Native 04/05 (`LegalizedOperationPlan`) -> distinct live intermediate selected plans
///   (if present) -> Native 05/06/07 allocated selected plan (`SelectedInstructionPlan`)
/// - Native 07 allocated selected plan -> distinct current or register-homed selected plans
pub fn verify_object_fact_transport_accounting(
    artifact: &ObjectArtifact,
    originals: &RetainedPhysicalInputs,
) -> Result<(), diagnostics::Diagnostic> {
    originals.check_object(artifact)?;
    let replay = artifact.fragment_replay().ok_or_else(missing_originals)?;
    let original_target = retained_target(replay, &originals.target_operations, "fact-transport")?;
    let current_frame = replay.fragment_source().frame_application_for_audit();
    if originals.allocation.publication() != &current_frame.program().context.publication {
        return Err(diagnostics::Diagnostic::error(
            "fact-transport audit: retained allocation belongs to another object",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid));
    }

    let current_target = original_target.target_for_correspondence();
    let abstract_operations = &current_target.optimized().plan().proved_value_ranges;
    let target_working = &current_target
        .working_program_for_validation()
        .proved_value_ranges;
    let execution_plan = &current_target.execution_plan().plan().proved_value_ranges;

    let current_allocation = originals.allocation.current();
    let allocated_selected_plan = &originals.allocation.program().selected;
    let homed_selected_plan = &originals.allocation.program().homes.selected;

    let history = current_allocation.history();
    let lowering_output = history
        .selected_lowering_output
        .as_ref()
        .and_then(|handle| handle.upgrade())
        .filter(|plan| !std::sync::Arc::ptr_eq(plan, allocated_selected_plan));
    let pre_allocation_output = history
        .pre_allocation_output
        .as_ref()
        .and_then(|handle| handle.upgrade())
        .filter(|plan| {
            !std::sync::Arc::ptr_eq(plan, allocated_selected_plan)
                && lowering_output
                    .as_ref()
                    .is_none_or(|lowered| !std::sync::Arc::ptr_eq(plan, lowered))
        });

    let current_selected_plan = current_allocation.selected_plan();
    let current_selected = (!std::ptr::eq(current_selected_plan, allocated_selected_plan.as_ref()))
        .then(|| current_selected_plan.contracts.proved_value_ranges());
    let homed_selected = (!std::sync::Arc::ptr_eq(allocated_selected_plan, homed_selected_plan))
        .then(|| homed_selected_plan.contracts.proved_value_ranges());

    verify_cross_stage_proved_value_ranges(CrossStageProvedValueRanges {
        abstract_operations,
        target_working,
        execution_plan,
        selected_lowering: lowering_output
            .as_ref()
            .map(|plan| plan.contracts.proved_value_ranges()),
        pre_allocation: pre_allocation_output
            .as_ref()
            .map(|plan| plan.contracts.proved_value_ranges()),
        allocated_selected: allocated_selected_plan.contracts.proved_value_ranges(),
        current_selected,
        homed_selected,
    })
}

struct CrossStageProvedValueRanges<'plans> {
    abstract_operations: &'plans operation_evidence::value_ranges::ProvedValueRanges,
    target_working: &'plans operation_evidence::value_ranges::ProvedValueRanges,
    execution_plan: &'plans operation_evidence::value_ranges::ProvedValueRanges,
    selected_lowering: Option<&'plans operation_evidence::value_ranges::ProvedValueRanges>,
    pre_allocation: Option<&'plans operation_evidence::value_ranges::ProvedValueRanges>,
    allocated_selected: &'plans operation_evidence::value_ranges::ProvedValueRanges,
    current_selected: Option<&'plans operation_evidence::value_ranges::ProvedValueRanges>,
    homed_selected: Option<&'plans operation_evidence::value_ranges::ProvedValueRanges>,
}

fn verify_cross_stage_proved_value_ranges(
    ranges: CrossStageProvedValueRanges<'_>,
) -> Result<(), diagnostics::Diagnostic> {
    use semantic_vocabulary::fact_transport::{FactOriginStage, StageBoundary};

    verify_range_transport_boundary(
        ranges.abstract_operations,
        ranges.target_working,
        StageBoundary::new(
            FactOriginStage::NativeAdmit00,
            FactOriginStage::NativeTargetLower04,
        ),
    )?;
    verify_range_transport_boundary(
        ranges.target_working,
        ranges.execution_plan,
        StageBoundary::new(
            FactOriginStage::NativeTargetLower04,
            FactOriginStage::NativeSelect05,
        ),
    )?;

    match (ranges.selected_lowering, ranges.pre_allocation) {
        (Some(lowering_ranges), Some(pre_allocation_ranges)) => {
            verify_range_transport_boundary(
                ranges.execution_plan,
                lowering_ranges,
                StageBoundary::new(
                    FactOriginStage::NativeSelect05,
                    FactOriginStage::NativeSelect05,
                ),
            )?;
            verify_range_transport_boundary(
                lowering_ranges,
                pre_allocation_ranges,
                StageBoundary::new(
                    FactOriginStage::NativeSelect05,
                    FactOriginStage::NativeOptimize06,
                ),
            )?;
            verify_range_transport_boundary(
                pre_allocation_ranges,
                ranges.allocated_selected,
                StageBoundary::new(
                    FactOriginStage::NativeOptimize06,
                    FactOriginStage::NativeAllocate07,
                ),
            )?;
        }
        (Some(lowering_ranges), None) => {
            verify_range_transport_boundary(
                ranges.execution_plan,
                lowering_ranges,
                StageBoundary::new(
                    FactOriginStage::NativeSelect05,
                    FactOriginStage::NativeSelect05,
                ),
            )?;
            verify_range_transport_boundary(
                lowering_ranges,
                ranges.allocated_selected,
                StageBoundary::new(
                    FactOriginStage::NativeSelect05,
                    FactOriginStage::NativeAllocate07,
                ),
            )?;
        }
        (None, Some(pre_allocation_ranges)) => {
            verify_range_transport_boundary(
                ranges.execution_plan,
                pre_allocation_ranges,
                StageBoundary::new(
                    FactOriginStage::NativeSelect05,
                    FactOriginStage::NativeOptimize06,
                ),
            )?;
            verify_range_transport_boundary(
                pre_allocation_ranges,
                ranges.allocated_selected,
                StageBoundary::new(
                    FactOriginStage::NativeOptimize06,
                    FactOriginStage::NativeAllocate07,
                ),
            )?;
        }
        (None, None) => {
            verify_range_transport_boundary(
                ranges.execution_plan,
                ranges.allocated_selected,
                StageBoundary::new(
                    FactOriginStage::NativeSelect05,
                    FactOriginStage::NativeAllocate07,
                ),
            )?;
        }
    }

    if let Some(current_selected_ranges) = ranges.current_selected {
        verify_range_transport_boundary(
            ranges.allocated_selected,
            current_selected_ranges,
            StageBoundary::new(
                FactOriginStage::NativeAllocate07,
                FactOriginStage::NativeAllocate07,
            ),
        )?;
    }

    if let Some(homed_selected_ranges) = ranges.homed_selected {
        verify_range_transport_boundary(
            ranges.allocated_selected,
            homed_selected_ranges,
            StageBoundary::new(
                FactOriginStage::NativeAllocate07,
                FactOriginStage::NativeEmit11,
            ),
        )?;
    }

    Ok(())
}

fn verify_range_transport_boundary(
    upstream: &operation_evidence::value_ranges::ProvedValueRanges,
    downstream: &operation_evidence::value_ranges::ProvedValueRanges,
    boundary: semantic_vocabulary::fact_transport::StageBoundary,
) -> Result<(), diagnostics::Diagnostic> {
    upstream
        .verify_transport_boundary(downstream, boundary)
        .map(|_| ())
        .map_err(|errors| {
            let rendered_errors = errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("; ");
            diagnostics::Diagnostic::error(format!(
                "semantic fact transport accounting failed across {} -> {}: {rendered_errors}",
                boundary.from_stage.canonical_name(),
                boundary.to_stage.canonical_name(),
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::StageValidationFailed)
        })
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

#[cfg(test)]
mod fact_transport_accounting_tests {
    use super::*;
    use operation_evidence::value_ranges::{MachineValueRanges, ProvedValueRanges, ValueRange};
    use semantic_vocabulary::{MachineId, ValueId};

    fn sample_proved_ranges(max_parameter: i128) -> ProvedValueRanges {
        let machine = MachineId::new(1).expect("machine id");
        let value = ValueId::new(7).expect("value id");
        ProvedValueRanges::from_entries(vec![(
            machine,
            MachineValueRanges {
                parameters: vec![(
                    value,
                    ValueRange::new(0, max_parameter).expect("valid parameter range"),
                )],
                return_range: Some(ValueRange::new(0, 64).expect("valid return range")),
            },
        )])
    }

    #[test]
    fn cross_stage_accounting_passes_when_ranges_are_preserved_across_all_boundaries() {
        let preserved = sample_proved_ranges(32);
        verify_cross_stage_proved_value_ranges(CrossStageProvedValueRanges {
            abstract_operations: &preserved,
            target_working: &preserved,
            execution_plan: &preserved,
            selected_lowering: Some(&preserved),
            pre_allocation: Some(&preserved),
            allocated_selected: &preserved,
            current_selected: Some(&preserved),
            homed_selected: Some(&preserved),
        })
        .expect("preserved cross-stage ranges must pass");

        verify_cross_stage_proved_value_ranges(CrossStageProvedValueRanges {
            abstract_operations: &preserved,
            target_working: &preserved,
            execution_plan: &preserved,
            selected_lowering: None,
            pre_allocation: None,
            allocated_selected: &preserved,
            current_selected: None,
            homed_selected: None,
        })
        .expect("preserved cross-stage ranges without intermediate history handles must pass");
    }

    #[test]
    fn cross_stage_accounting_rejects_drop_between_native_02_04_and_native_05_07() {
        let upstream = sample_proved_ranges(32);
        let empty = ProvedValueRanges::empty();

        // Dropping ranges between Native 00/02 (abstract) and Native 04 working fails closed.
        let drop_at_target_working =
            verify_cross_stage_proved_value_ranges(CrossStageProvedValueRanges {
                abstract_operations: &upstream,
                target_working: &empty,
                execution_plan: &empty,
                selected_lowering: None,
                pre_allocation: None,
                allocated_selected: &empty,
                current_selected: None,
                homed_selected: None,
            })
            .expect_err("drop from Native 00/02 to Native 04 working must fail closed");
        assert!(
            drop_at_target_working
                .to_string()
                .contains("native_admit_00 -> native_target_lower_04"),
            "unexpected diagnostic: {drop_at_target_working}"
        );
        assert!(
            drop_at_target_working
                .to_string()
                .contains("UnexplainedFactLoss"),
            "unexpected diagnostic: {drop_at_target_working}"
        );

        // Dropping ranges between Native 04 working and Native 04/05 execution plan fails closed.
        let drop_at_execution_plan =
            verify_cross_stage_proved_value_ranges(CrossStageProvedValueRanges {
                abstract_operations: &upstream,
                target_working: &upstream,
                execution_plan: &empty,
                selected_lowering: None,
                pre_allocation: None,
                allocated_selected: &empty,
                current_selected: None,
                homed_selected: None,
            })
            .expect_err(
                "drop from Native 04 working to Native 04/05 execution plan must fail closed",
            );
        assert!(
            drop_at_execution_plan
                .to_string()
                .contains("native_target_lower_04 -> native_select_05"),
            "unexpected diagnostic: {drop_at_execution_plan}"
        );
        assert!(
            drop_at_execution_plan
                .to_string()
                .contains("UnexplainedFactLoss"),
            "unexpected diagnostic: {drop_at_execution_plan}"
        );

        // Dropping ranges between Native 04/05 execution plan and Native 05/06/07 allocated plan
        // fails closed even when allocated/current/homed plans are identical (closes D1).
        let drop_at_allocated_selected =
            verify_cross_stage_proved_value_ranges(CrossStageProvedValueRanges {
                abstract_operations: &upstream,
                target_working: &upstream,
                execution_plan: &upstream,
                selected_lowering: None,
                pre_allocation: None,
                allocated_selected: &empty,
                current_selected: Some(&empty),
                homed_selected: Some(&empty),
            })
            .expect_err("drop from Native 04/05 to Native 05/06/07 must fail closed");
        assert!(
            drop_at_allocated_selected
                .to_string()
                .contains("native_select_05 -> native_allocate_07"),
            "unexpected diagnostic: {drop_at_allocated_selected}"
        );
        assert!(
            drop_at_allocated_selected
                .to_string()
                .contains("UnexplainedFactLoss"),
            "unexpected diagnostic: {drop_at_allocated_selected}"
        );

        // Dropping ranges across distinct intermediate selected/pre-allocation/homed stages fails closed.
        let drop_at_pre_allocation =
            verify_cross_stage_proved_value_ranges(CrossStageProvedValueRanges {
                abstract_operations: &upstream,
                target_working: &upstream,
                execution_plan: &upstream,
                selected_lowering: Some(&upstream),
                pre_allocation: Some(&empty),
                allocated_selected: &empty,
                current_selected: None,
                homed_selected: None,
            })
            .expect_err("drop into pre-allocation selected plan must fail closed");
        assert!(
            drop_at_pre_allocation
                .to_string()
                .contains("native_select_05 -> native_optimize_06"),
            "unexpected diagnostic: {drop_at_pre_allocation}"
        );

        let drop_at_homed = verify_cross_stage_proved_value_ranges(CrossStageProvedValueRanges {
            abstract_operations: &upstream,
            target_working: &upstream,
            execution_plan: &upstream,
            selected_lowering: None,
            pre_allocation: None,
            allocated_selected: &upstream,
            current_selected: None,
            homed_selected: Some(&empty),
        })
        .expect_err("drop into register-homed selected plan must fail closed");
        assert!(
            drop_at_homed
                .to_string()
                .contains("native_allocate_07 -> native_emit_11"),
            "unexpected diagnostic: {drop_at_homed}"
        );
    }

    #[test]
    fn cross_stage_accounting_rejects_range_mutation_across_boundaries() {
        let upstream = sample_proved_ranges(32);
        let widened = sample_proved_ranges(128);

        let mutation_error = verify_cross_stage_proved_value_ranges(CrossStageProvedValueRanges {
            abstract_operations: &upstream,
            target_working: &upstream,
            execution_plan: &upstream,
            selected_lowering: None,
            pre_allocation: None,
            allocated_selected: &widened,
            current_selected: None,
            homed_selected: None,
        })
        .expect_err("mutated downstream ProvedValueRanges must fail closed");
        assert!(
            mutation_error
                .to_string()
                .contains("SilentEvidenceSubstitution"),
            "unexpected diagnostic: {mutation_error}"
        );
        assert_eq!(
            mutation_error.refusal_kind,
            Some(diagnostics::RefusalKind::from(
                diagnostics::NativeRefusalKind::StageValidationFailed
            ))
        );
    }

    #[test]
    fn missing_originals_helper_reports_replay_unavailable() {
        let diagnostic = missing_originals();
        assert!(
            diagnostic.to_string().contains("ReplayUnavailable"),
            "expected ReplayUnavailable diagnostic, got: {diagnostic}"
        );
        assert_eq!(
            diagnostic.refusal_kind,
            Some(diagnostics::RefusalKind::from(
                diagnostics::NativeRefusalKind::PublishedObjectInvalid
            ))
        );
    }
}
