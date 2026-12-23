// We recheck emitted native `ObjectArtifact`s (root body, private bodies, and
// independently compiled components) against the original stage outputs
// retained for an explicit post-compilation audit. Each audit binds the
// artifact's `FragmentReplay` readback to `RetainedPhysicalInputs` by physical
// identity and `Arc::ptr_eq` on the encoded machine program, then runs one of
// three independent checks:
// - target-operation correspondence (`verify_retained_target_operations`):
//   re-validates lowering context, execution plan, borrowed storage layouts,
//   access-reference backing geometry, and published function ABIs;
// - fixed-frame correspondence (`verify_retained_fixed_frame`): replays
//   physical instruction origins, fixed-frame text/container invariants,
//   encoding/layout relaxation, callee-saved preservation, and recovery
//   selection identity;
// - semantic fact-transport accounting (`verify_retained_fact_transport` and
//   `verify_archive_fact_transport_accounting`): walks every distinct retained
//   plan from Stage 00/02 through Native Emit 11 so no intermediate rewrite
//   can silently drop, widen, or substitute a proved fact or obligation.

// Default compilation does not retain stage originals; this crate only runs on
// an explicit audit request. When retained originals are absent or belong to a
// different object, every audit fails closed with `ReplayUnavailable` or a
// root-mismatch diagnostic rather than passing.

// Callee-saved preservation replay lives in `allocation.rs`, access-reference
// backing proofs live in `backing_geometry.rs`, and snapshot/token/range
// transport checks live in `fact_transport.rs`. Cross-stage accounting unit
// tests live at the bottom of this file.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

mod allocation;
mod backing_geometry;
pub mod fact_transport;

use image_emission::{FragmentReplay, ObjectArtifact};
use target_lowering::RetainedTargetOperations;

use register_allocation::{RetainedAllocation, RetainedPostAllocationMachine};

/// The original stage outputs retained for an explicit validator.
#[derive(Debug)]
pub struct RetainedPhysicalInputs {
    pub target_operations: RetainedTargetOperations, // Stage 02/04 lowered plans and lowering facts.
    pub selection: Box<selected_instructions::RetainedSelection>, // All five Stage 05/06 selected snapshots.
    pub allocation: RetainedAllocation, // Allocator-issued homes, preservation, and publication manifest.
    pub machine: RetainedPostAllocationMachine, // Post-allocation physical machine program and phase receipts.
    pub encoding: machine_code::EncodedMachineProgram, // Pre-layout encoded machine bytes and origins.
    pub baseline_layout: machine_code::ResolvedMachineProgram, // Pre-relaxation resolved layout baseline.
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
    scalar_target: Option<RetainedTargetOperations>, // Scalar-only backends (e.g. RISC-V) without an ObjectArtifact.
    root: Option<Box<RetainedPhysicalInputs>>, // Root emitted object originals; absent fails closed.
    private: Vec<(
        function_identity::MachineFunctionIdentity,
        Box<RetainedPhysicalInputs>,
    )>, // Sorted unique by identity bytes for O(log N) lookup.
    components: Vec<([u8; 32], Box<RetainedPhysicalInputs>)>, // Sorted by export slot; multiple receivers may share a slot.
}

impl RetainedStageInputs {
    /// A scalar backend can consume the prepared plan without constructing
    /// a relocatable object. Retain that exact plan for target correspondence.
    pub fn from_scalar_target(scalar_target: Option<RetainedTargetOperations>) -> Self {
        Self {
            scalar_target,
            ..Self::default()
        }
    }
    pub fn scalar_target(&self) -> Option<&RetainedTargetOperations> {
        self.scalar_target.as_ref()
    }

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
            scalar_target: None,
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
        // Two receivers can share one export slot; reject only when the exact
        // same encoded object (`Arc::ptr_eq`) is registered twice under that slot.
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
    verify_prepared_target_operations(original)?;
    // Object-backed targets additionally attest backing geometry and the
    // function ABI rows that accompanied the emitted machine code.
    verify_access_geometry(replay, original)?;
    verify_function_abis(
        artifact,
        original
            .target_for_correspondence()
            .working_program_for_validation(),
    )
}

pub fn verify_prepared_target_operations(
    original: &RetainedTargetOperations,
) -> Result<(), diagnostics::Diagnostic> {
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
    let final_plan = verify_retained_contracts(artifact, originals)?;
    let current = originals.target_operations.target_for_correspondence();
    let stage00_evidence_seals = current
        .lowering_facts()
        .authorization()
        .artifact()
        .published_evidence()
        .map(|evidence| evidence.seals.as_slice());
    let audit = |stage: &str, plan: &selected_instructions::SelectedInstructionPlan| {
        let report = fact_transport::audit_snapshot(
            current.lowering_facts().module(),
            current.optimized().plan(),
            current.execution_plan().plan(),
            plan,
            stage00_evidence_seals,
            strict,
            plan.contracts.proved_value_ranges().fact_transport(),
        );
        if !report.is_clean(strict) {
            let first_detail = report.violations.first().map_or_else(
                || report.format_report_line("rust", stage, "retained_body"),
                |violation| format!("{violation:?}"),
            );
            return Err(diagnostics::Diagnostic::error(format!(
                "fact-transport audit failed at {stage} ({} violation(s)): {first_detail}",
                report.violations.len()
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid));
        }
        Ok(report)
    };

    // A later rewrite cannot repair a transient proof substitution. Inspect
    // each distinct plan, counting the final inventory once per emitted body.
    let allocated = originals.allocation.current();
    let program = originals.allocation.program();
    let mut previous: Option<&selected_instructions::SelectedInstructionPlan> = None;
    for (stage, plan) in selected_outputs(&originals.selection).into_iter().chain([
        ("allocation", allocated.selected_plan()),
        ("allocated program", program.selected.as_ref()),
        ("register homes", program.homes.selected.as_ref()),
    ]) {
        if !std::ptr::eq(plan, final_plan)
            && previous.is_none_or(|prior| !std::ptr::eq(prior, plan))
        {
            audit(stage, plan)?;
        }
        previous = Some(plan);
    }
    audit("physical encoding", final_plan)
}

fn selected_outputs(
    selection: &selected_instructions::RetainedSelection,
) -> [(
    &'static str,
    &selected_instructions::SelectedInstructionPlan,
); 5] {
    [
        ("instruction selection", &selection.selected),
        ("SIMD normalization", &selection.after_simd),
        ("address normalization", &selection.after_addressing),
        ("structural rewrites", &selection.after_structural),
        ("selected optimization", &selection.optimized),
    ]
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
/// - Native 00/02 (`AbstractOperationPlan`) -> Native 03 working (`TargetOperationPlan`)
/// - Native 03 working (`TargetOperationPlan`) -> Native 03/04 (`LegalizedOperationPlan`)
/// - Native 03/04 -> selected, normalized and structurally rewritten plans
/// - Native 05 optimized output -> Native 06 allocated selected plan
/// - Native 06 allocated selected plan -> distinct current or register-homed selected plans
/// - Native 06 allocated selected plan -> Native 07 physical encoding readback
pub fn verify_object_fact_transport_accounting(
    artifact: &ObjectArtifact,
    originals: &RetainedPhysicalInputs,
) -> Result<(), diagnostics::Diagnostic> {
    verify_body_fact_transport(artifact, originals, true).map(|_| ())
}

fn verify_retained_contracts<'body>(
    artifact: &'body ObjectArtifact,
    originals: &RetainedPhysicalInputs,
) -> Result<&'body selected_instructions::SelectedInstructionPlan, diagnostics::Diagnostic> {
    let encoded = originals.check_object(artifact)?;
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
    verify_accepted_site_facts(current_target, abstract_operations)?;
    verify_obligation_origins(current_target, abstract_operations)?;
    let target_working = &current_target
        .working_program_for_validation()
        .proved_value_ranges;
    let execution_plan = &current_target.execution_plan().plan().proved_value_ranges;

    let current_allocation = originals.allocation.current();
    let allocated_selected_plan = &originals.allocation.program().selected;
    let homed_selected_plan = &originals.allocation.program().homes.selected;

    let selected_stages = selected_outputs(&originals.selection).map(|(_, plan)| plan);
    if selected_stages.iter().any(|plan| {
        plan.psi != allocated_selected_plan.psi
            || plan.target != allocated_selected_plan.target
            || plan.entry != allocated_selected_plan.entry
            || plan.work_schedule != allocated_selected_plan.work_schedule
            || plan.contracts.publication() != allocated_selected_plan.contracts.publication()
    }) {
        return Err(diagnostics::Diagnostic::error(
            "fact-transport audit: retained selection belongs to another publication",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::PublishedObjectInvalid));
    }
    let selected_stages = selected_stages.map(|plan| plan.contracts.proved_value_ranges());

    let current_selected_plan = current_allocation.selected_plan();
    let current_selected = (!std::ptr::eq(current_selected_plan, allocated_selected_plan.as_ref()))
        .then(|| current_selected_plan.contracts.proved_value_ranges());
    let homed_selected = (!std::sync::Arc::ptr_eq(allocated_selected_plan, homed_selected_plan))
        .then(|| homed_selected_plan.contracts.proved_value_ranges());

    verify_cross_stage_proved_value_ranges(CrossStageProvedValueRanges {
        abstract_operations,
        target_working,
        execution_plan,
        selected_stages,
        allocated_selected: allocated_selected_plan.contracts.proved_value_ranges(),
        current_selected,
        homed_selected,
    })?;

    // The post-allocation plan and the physical program consumed by the
    // encoder each carry contracts. Check the actual object-bound readback.
    use semantic_vocabulary::fact_transport::{FactOriginStage, StageBoundary};
    let final_selection = encoded
        .physical
        .machine
        .selected
        .contracts
        .proved_value_ranges();
    verify_range_transport_boundary(
        allocated_selected_plan.contracts.proved_value_ranges(),
        final_selection,
        StageBoundary::new(
            FactOriginStage::NativeAllocate07,
            FactOriginStage::NativeEmit11,
        ),
    )?;
    verify_range_transport_boundary(
        final_selection,
        encoded.physical.contracts.proved_value_ranges(),
        StageBoundary::new(FactOriginStage::NativeEmit11, FactOriginStage::NativeEmit11),
    )?;
    Ok(&encoded.physical.machine.selected)
}

/// Check every non-sealed origin against the admitted unit and the exact
/// clause at its source call site. Matching obligation numbers alone would
/// let two sites with the same requirement exchange provenance.
fn verify_obligation_origins(
    target: &target_lowering::replay::TargetOperationsForReplay,
    ranges: &operation_evidence::value_ranges::ProvedValueRanges,
) -> Result<(), diagnostics::Diagnostic> {
    use operation_evidence::fact_transport::{ObligationOrigin, RetainedObligation};
    let rows = obligation_origins(ranges);
    let mut count = 0;
    let mut require = |row: RetainedObligation| {
        if rows.binary_search(&row).is_err() {
            return Err(diagnostics::Diagnostic::error(format!(
                "fact-transport audit lost obligation origin {row:?}",
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::StageValidationFailed));
        }
        count += 1;
        Ok(())
    };
    let unit = target.optimized().unit();
    for fact in &unit.accepted_obligation_facts {
        if fact.proof_bundle_fingerprint == [0; 32] {
            require(RetainedObligation {
                machine: fact.machine,
                obligation: fact.obligation,
                origin: ObligationOrigin::Reconstructed {
                    owner: fact.owner.sealed_site_owner(),
                    accepted_fact: fact.identity.bytes(),
                },
            })?;
        }
    }
    for function in unit.functions.iter() {
        let machine = target
            .lowering_facts()
            .module()
            .machine(function.machine)
            .ok_or_else(missing_originals)?;
        for (clause, guarantee) in machine.contract.ensures.iter().enumerate() {
            require(RetainedObligation {
                machine: machine.id,
                obligation: guarantee.obligation,
                origin: ObligationOrigin::Guarantee {
                    contract: machine.contract.id,
                    clause,
                },
            })?;
        }
        let calls = machine
            .module_invocations()
            .map(|call| (call.site, call.inputs.requirement_obligations))
            .chain(
                machine
                    .boundary_invocations()
                    .map(|call| (call.site, call.requirement_obligations)),
            )
            .chain(
                machine
                    .callable_invocations()
                    .map(|call| (call.site, call.inputs.requirement_obligations)),
            );
        for (site, obligations) in calls {
            for (clause, &obligation) in obligations.iter().enumerate() {
                require(RetainedObligation {
                    machine: machine.id,
                    obligation,
                    origin: ObligationOrigin::CallRequirement { site, clause },
                })?;
            }
        }
    }
    if count != rows.len() {
        return Err(diagnostics::Diagnostic::error(
            "unadmitted obligation origins in retained program",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::StageValidationFailed));
    }
    Ok(())
}

fn obligation_origins(
    ranges: &operation_evidence::value_ranges::ProvedValueRanges,
) -> &[operation_evidence::fact_transport::RetainedObligation] {
    ranges
        .fact_transport()
        .map_or(&[], |table| table.obligation_origins())
}

/// Block order is execution order. A later pass can insert a release with
/// a fresh ID before an earlier operation. Try the dense offset first, then
/// check the same block for an exact ID, including across those insertions.
fn block_contains_operation(
    operations: &[terminal_psi::Operation],
    operation_id: semantic_vocabulary::OperationId,
) -> bool {
    let Some(first) = operations.first() else {
        return false;
    };
    let offset = operation_id.get().checked_sub(first.id.get());
    offset
        .and_then(|index| usize::try_from(index).ok())
        .and_then(|index| operations.get(index))
        .is_some_and(|operation| operation.id == operation_id)
        || operations
            .iter()
            .any(|operation| operation.id == operation_id)
}

/// The optimization unit is an independent inventory of admitted checks. A
/// comparison of downstream tables alone cannot see a missing first table.
fn verify_accepted_site_facts(
    target: &target_lowering::replay::TargetOperationsForReplay,
    ranges: &operation_evidence::value_ranges::ProvedValueRanges,
) -> Result<(), diagnostics::Diagnostic> {
    use operation_evidence::fact_transport::SealedSiteOwner;
    use semantic_vocabulary::fact_transport::{FactFamily, FactSubjectIdentity, FactValidityScope};

    let mut sites = ranges
        .fact_transport()
        .map_or(&[][..], |table| table.all_sealed_site_facts())
        .iter();
    // Both inputs are canonical in (machine, owner, obligation) order.
    for fact in &target.optimized().unit().accepted_obligation_facts {
        if fact.proof_bundle_fingerprint == [0; 32] {
            continue;
        }
        let error = || {
            diagnostics::Diagnostic::error(format!(
                "fact-transport audit lost or replaced sealed check {:?} on {:?} in {:?}",
                fact.obligation, fact.owner, fact.machine,
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::StageValidationFailed)
        };
        let site = sites.next().ok_or_else(error)?;
        if site.machine != fact.machine
            || site.owner != fact.owner.sealed_site_owner()
            || site.obligation != fact.obligation
            || site.accepted_fact != fact.identity.bytes()
            || site.fact_family != FactFamily::OperationSafetyObligation
        {
            return Err(error());
        }
        let valid = match (site.owner, site.subject, site.validity_scope) {
            (
                SealedSiteOwner::Operation(op),
                FactSubjectIdentity::OperationSite {
                    block_id,
                    operation_id,
                },
                FactValidityScope::PostOperation(scope),
            ) => {
                op.get() == operation_id
                    && scope == operation_id
                    && semantic_vocabulary::BlockId::new(block_id)
                        .and_then(|id| {
                            target
                                .lowering_facts()
                                .module()
                                .machine(site.machine)?
                                .block(&id)
                        })
                        .is_some_and(|block| block_contains_operation(&block.operations, op))
            }
            (
                SealedSiteOwner::Terminator(block),
                FactSubjectIdentity::TerminatorSite(id),
                FactValidityScope::BlockDominated(scope),
            ) => block.get() == id && id == scope,
            (
                SealedSiteOwner::Edge(edge),
                FactSubjectIdentity::EdgeSite(id),
                FactValidityScope::BranchEdge(scope),
            ) => edge.get() == id && id == scope,
            _ => false,
        };
        if !valid {
            return Err(error());
        }
    }
    if let Some(extra) = sites.next() {
        return Err(diagnostics::Diagnostic::error(format!(
            "fact-transport audit found an unadmitted sealed check {:?} on {:?} in {:?}",
            extra.obligation, extra.owner, extra.machine,
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::StageValidationFailed));
    }
    Ok(())
}

struct CrossStageProvedValueRanges<'plans> {
    abstract_operations: &'plans operation_evidence::value_ranges::ProvedValueRanges, // Stage 00/02 admitted ranges.
    target_working: &'plans operation_evidence::value_ranges::ProvedValueRanges, // Stage 04 working target plan.
    execution_plan: &'plans operation_evidence::value_ranges::ProvedValueRanges, // Stage 04/05 legalized plan.
    selected_stages: [&'plans operation_evidence::value_ranges::ProvedValueRanges; 5], // Selected -> SIMD -> addr -> structural -> optimized.
    allocated_selected: &'plans operation_evidence::value_ranges::ProvedValueRanges, // Stage 07 post-allocation selected plan.
    current_selected: Option<&'plans operation_evidence::value_ranges::ProvedValueRanges>, // Distinct current selected plan if pointer differs.
    homed_selected: Option<&'plans operation_evidence::value_ranges::ProvedValueRanges>, // Distinct register-homed plan if Arc differs.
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

    // History handles are weak and can expire before publication. Compare each
    // original, including the selector output before the first normalization.
    let [selected, simd, addressing, structural, optimized] = ranges.selected_stages;
    let mut previous = (FactOriginStage::NativeSelect05, ranges.execution_plan);
    for (stage, output) in [
        (FactOriginStage::NativeSelect05, selected),
        (FactOriginStage::NativeOptimize06, simd),
        (FactOriginStage::NativeOptimize06, addressing),
        (FactOriginStage::NativeOptimize06, structural),
        (FactOriginStage::NativeOptimize06, optimized),
        (FactOriginStage::NativeAllocate07, ranges.allocated_selected),
    ] {
        if !std::ptr::eq(previous.1, output) {
            verify_range_transport_boundary(
                previous.1,
                output,
                StageBoundary::new(previous.0, stage),
            )?;
        }
        previous = (stage, output);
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
    if obligation_origins(upstream) != obligation_origins(downstream) {
        return Err(diagnostics::Diagnostic::error(format!(
            "obligation provenance changed across {} -> {}",
            boundary.from_stage.canonical_name(),
            boundary.to_stage.canonical_name(),
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::StageValidationFailed));
    }
    // This ledger is indexed by the upstream inventory. A second, forged site
    // beside a genuine one must also fail, even when every original survives.
    let sites = |ranges: &operation_evidence::value_ranges::ProvedValueRanges| {
        ranges
            .fact_transport()
            .map_or(0, |table| table.all_sealed_site_facts().len())
    };
    if sites(downstream) > sites(upstream) {
        return Err(diagnostics::Diagnostic::error(format!(
            "unadmitted sealed fact across {} -> {}",
            boundary.from_stage.canonical_name(),
            boundary.to_stage.canonical_name(),
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::StageValidationFailed));
    }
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

    #[test]
    fn sealed_site_lookup_respects_execution_order_and_block_membership() {
        use semantic_vocabulary::OperationId;
        use terminal_psi::{Operation, OperationKind, OperationResult};

        let operation = |id| {
            Operation::unsuspended(
                OperationId::new(id).unwrap(),
                OperationResult::Unit,
                OperationKind::BooleanConstant { value: true },
            )
        };
        // The middle instruction was inserted after its neighbours were numbered.
        let block = [operation(1), operation(5), operation(2), operation(3)];
        for row in &block {
            assert!(block_contains_operation(&block, row.id));
        }
        let other_block = [operation(4)];
        assert!(!block_contains_operation(&block, other_block[0].id));
        assert!(!block_contains_operation(&other_block, block[2].id));
        assert!(!block_contains_operation(&[], block[0].id));
    }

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
            selected_stages: [&preserved; 5],
            allocated_selected: &preserved,
            current_selected: Some(&preserved),
            homed_selected: Some(&preserved),
        })
        .expect("preserved cross-stage ranges must pass");
    }

    #[test]
    fn cross_stage_accounting_rejects_transient_losses_even_when_allocation_restores_the_fact() {
        let upstream = sample_proved_ranges(32);
        let empty = ProvedValueRanges::empty();
        let changed = sample_proved_ranges(64);
        for index in 0..5 {
            for (replacement, reason) in [
                (&empty, "UnexplainedFactLoss"),
                (&changed, "SilentEvidenceSubstitution"),
            ] {
                let mut selected_stages = [&upstream; 5];
                selected_stages[index] = replacement;
                let error = verify_cross_stage_proved_value_ranges(CrossStageProvedValueRanges {
                    abstract_operations: &upstream,
                    target_working: &upstream,
                    execution_plan: &upstream,
                    selected_stages,
                    allocated_selected: &upstream,
                    current_selected: None,
                    homed_selected: None,
                })
                .expect_err("a later stage must not conceal a transient change");
                assert!(
                    error.to_string().contains(reason),
                    "snapshot {index}: {error}"
                );
            }
        }
    }

    #[test]
    fn cross_stage_accounting_rejects_drop_between_native_02_04_and_native_05_07() {
        let upstream = sample_proved_ranges(32);
        let empty = ProvedValueRanges::empty();

        // Dropping ranges between Native 00/02 (abstract) and Native 03 working fails closed.
        let drop_at_target_working =
            verify_cross_stage_proved_value_ranges(CrossStageProvedValueRanges {
                abstract_operations: &upstream,
                target_working: &empty,
                execution_plan: &empty,
                selected_stages: [&upstream; 5],
                allocated_selected: &empty,
                current_selected: None,
                homed_selected: None,
            })
            .expect_err("drop from Native 00/02 to Native 03 working must fail closed");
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

        // Dropping ranges between Native 03 working and Native 03/04 execution plan fails closed.
        let drop_at_execution_plan =
            verify_cross_stage_proved_value_ranges(CrossStageProvedValueRanges {
                abstract_operations: &upstream,
                target_working: &upstream,
                execution_plan: &empty,
                selected_stages: [&upstream; 5],
                allocated_selected: &empty,
                current_selected: None,
                homed_selected: None,
            })
            .expect_err(
                "drop from Native 03 working to Native 03/04 execution plan must fail closed",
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

        // Dropping ranges between Native 03/04 execution plan and Native 04/05/06 allocated plan
        // fails closed even when allocated/current/homed plans are identical (closes D1).
        let drop_at_allocated_selected =
            verify_cross_stage_proved_value_ranges(CrossStageProvedValueRanges {
                abstract_operations: &upstream,
                target_working: &upstream,
                execution_plan: &upstream,
                selected_stages: [&upstream; 5],
                allocated_selected: &empty,
                current_selected: Some(&empty),
                homed_selected: Some(&empty),
            })
            .expect_err("drop from Native 03/04 to Native 04/05/06 must fail closed");
        assert!(
            drop_at_allocated_selected
                .to_string()
                .contains("native_optimize_06 -> native_allocate_07"),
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
                selected_stages: [&upstream, &empty, &empty, &empty, &empty],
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
            selected_stages: [&upstream; 5],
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
    fn obligations_cannot_move_between_contract_clauses() {
        use operation_evidence::fact_transport::{
            NativeFactTransportTable, ObligationOrigin, RetainedObligation,
        };
        use semantic_vocabulary::fact_transport::{FactOriginStage, StageBoundary};
        use semantic_vocabulary::{ContractId, ObligationId};

        let for_clause = |clause| {
            let table = NativeFactTransportTable::default().with_obligation_origins(vec![
                RetainedObligation {
                    machine: MachineId::new(1).unwrap(),
                    obligation: ObligationId::new(9).unwrap(),
                    origin: ObligationOrigin::Guarantee {
                        contract: ContractId::new(3).unwrap(),
                        clause,
                    },
                },
            ]);
            ProvedValueRanges::empty().with_fact_transport(Some(std::sync::Arc::new(table)))
        };
        let boundary = StageBoundary::new(
            FactOriginStage::NativeOptimize06,
            FactOriginStage::NativeAllocate07,
        );
        let original = for_clause(0);
        verify_range_transport_boundary(&original, &for_clause(0), boundary)
            .expect("original clause");
        verify_range_transport_boundary(&original, &for_clause(1), boundary)
            .expect_err("same id on another clause");
        verify_range_transport_boundary(&original, &ProvedValueRanges::empty(), boundary)
            .expect_err("missing clause");
    }

    #[test]
    fn sealed_obligations_keep_distinct_owners_and_reject_injected_copies() {
        use operation_evidence::fact_transport::{
            NativeFactTransportTable, SealedSiteFact, SealedSiteOwner,
        };
        use semantic_vocabulary::fact_transport::{
            FactFamily, FactOriginStage, FactSubjectIdentity, FactValidityScope, StageBoundary,
        };
        use semantic_vocabulary::{EdgeId, ObligationId};

        let machine = MachineId::new(1).unwrap();
        let edge_site = |id: u64| SealedSiteFact {
            machine,
            owner: SealedSiteOwner::Edge(EdgeId::new(id).unwrap()),
            obligation: ObligationId::new(17).unwrap(),
            accepted_fact: [u8::try_from(id).unwrap(); 32],
            fact_family: FactFamily::OperationSafetyObligation,
            subject: FactSubjectIdentity::EdgeSite(id),
            validity_scope: FactValidityScope::BranchEdge(id),
        };
        let boundary = StageBoundary::new(
            FactOriginStage::NativeTargetLower04,
            FactOriginStage::NativeSelect05,
        );
        let single = NativeFactTransportTable::default().with_sealed_site_facts(vec![edge_site(2)]);
        let both = single
            .clone()
            .with_sealed_site_facts(vec![edge_site(1), edge_site(2)]);
        assert_eq!(
            both.sealed_site_facts(machine),
            &[edge_site(1), edge_site(2)]
        );
        let one = ProvedValueRanges::empty().with_fact_transport(Some(std::sync::Arc::new(single)));
        let two = ProvedValueRanges::empty().with_fact_transport(Some(std::sync::Arc::new(both)));
        verify_range_transport_boundary(&two, &two, boundary).expect("both edges preserved");
        verify_range_transport_boundary(&two, &one, boundary).expect_err("first edge lost");
        verify_range_transport_boundary(&one, &two, boundary).expect_err("first edge forged");
    }

    #[test]
    fn cross_stage_accounting_rejects_range_mutation_across_boundaries() {
        let upstream = sample_proved_ranges(32);
        let widened = sample_proved_ranges(128);

        let mutation_error = verify_cross_stage_proved_value_ranges(CrossStageProvedValueRanges {
            abstract_operations: &upstream,
            target_working: &upstream,
            execution_plan: &upstream,
            selected_stages: [&upstream; 5],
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
