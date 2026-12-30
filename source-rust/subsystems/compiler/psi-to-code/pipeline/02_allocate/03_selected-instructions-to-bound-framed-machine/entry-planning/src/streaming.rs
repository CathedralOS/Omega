// Streaming entry-planning and installation-binding interface consuming
// `FinalizedStreamedAllocation` without retaining `SelectedFunction` blocks
// or `MachineRows` on non-audit builds.

use std::sync::Arc;

use frame_planning::streaming::{
    FinalizedStreamedAllocation, StreamedFatalFaultCheck, StreamedFixedActivationFacts,
    StreamedStackFunctionRecord,
};
use installation_admission::{BoundInstallationAuthority, PlannedInstallationResources};
use installation_conditions::{
    InstalledBodyFaultPremises, InstalledInterruptStackRequirement, InstalledPhysicalStackRoot,
};
use machine_code::frame_demands::MachineFrameDemands;
use physical_program::{BoundBodyContracts, EmissionFacts};
use physical_recipes::imports as import_recipes;

use crate::imports::{BodyPreparationError, PhysicalImportProgram, PlannedFunctionBody};
use crate::installation_binding::installed_handlers::{
    Error as InstalledHandlerError, MeasuredInstalledHandler,
};
use crate::installation_binding::{
    BoundBodyPublication, BoundFunctionBody, RetainedHandlerMeasurements,
};
use crate::windows_internet::WindowsInternetProgram;

/// Compact prepared streamed body ready for hosted/physical/callable/private
/// entry planning, installed-handler measurement, and installation binding.
pub struct StreamedPreparedBody {
    program: PlannedFunctionBody,
    demands: Arc<MachineFrameDemands>,
    facts: EmissionFacts,
    installations: Arc<PlannedInstallationResources>,
    stack_records: Vec<StreamedStackFunctionRecord>,
    cpu_summaries: Vec<frame_planning::body_cpu::StreamedFunctionCpuSummary>,
    fixed_activation_facts: StreamedFixedActivationFacts,
    fatal_fault_check: StreamedFatalFaultCheck,
    ordered_machines: Vec<semantic_vocabulary::MachineId>,
    audit_allocation: Option<frame_planning::RetainedAllocation>,
    audit_machine: Option<frame_planning::RetainedPostAllocationMachine>,
    total_instructions: u64,
    traffic_metrics: frame_planning::AllocationTrafficMetrics,
}

impl StreamedPreparedBody {
    /// Header-only (42 KiB) or full-audit `PhysicalFrameProgram` for entry planners
    /// (`HostedProgramEntryRequest`, `PhysicalEntryPlanning`, `CallableEntryTransportPlanning`,
    /// `PrivateFunctionEntryPlanning`).
    pub fn program(&self) -> &PlannedFunctionBody {
        &self.program
    }

    pub fn facts(&self) -> &EmissionFacts {
        &self.facts
    }

    pub fn installations(&self) -> &Arc<PlannedInstallationResources> {
        &self.installations
    }

    pub fn total_instructions(&self) -> u64 {
        self.total_instructions
    }

    pub fn traffic_metrics(&self) -> frame_planning::AllocationTrafficMetrics {
        self.traffic_metrics
    }

    pub(crate) fn cpu_summaries(&self) -> &[frame_planning::body_cpu::StreamedFunctionCpuSummary] {
        &self.cpu_summaries
    }

    #[cfg(feature = "test-support")]
    pub fn plan_fixed_activation_transfer(
        &self,
        entry: crate::PlannedCallableEntryTransport,
    ) -> Result<
        (
            crate::fixed_activation::FixedActivationLayout,
            physical_recipes::fixed_activation::FixedTransferPlan<crate::PhysicalRecipeOrigin>,
        ),
        &'static str,
    > {
        crate::fixed_activation::plan_streamed_transfer_for_storage(
            &self.program.frame,
            entry,
            terminal_psi::TerminalActivationStorage::Fixed,
            &self.stack_records,
            &self.fixed_activation_facts,
        )
    }
}

/// Bound streamed body holding `BoundFunctionBody` (with header-only or full-audit
/// `PhysicalFrameProgram`), `MachineFrameDemands`, and optional audit replay records.
pub struct StreamedBoundBody {
    pub bound: BoundFunctionBody,
    pub demands: Arc<MachineFrameDemands>,
    pub audit_allocation: Option<frame_planning::RetainedAllocation>,
    pub audit_machine: Option<frame_planning::RetainedPostAllocationMachine>,
}

/// Prepare a `StreamedPreparedBody` from compact Stage 06 `FinalizedStreamedAllocation`.
pub fn prepare_streamed_function_body(
    allocation: FinalizedStreamedAllocation,
    body_facts: Arc<physical_program::NativeBodyFacts>,
) -> Result<StreamedPreparedBody, BodyPreparationError> {
    let FinalizedStreamedAllocation {
        header_frame_program,
        demands,
        physical_facts,
        stack_records,
        cpu_summaries,
        import_facts,
        fixed_activation_facts,
        fatal_fault_check,
        audit_allocation,
        audit_machine,
        ordered_machines,
        total_instructions,
        traffic_metrics,
    } = allocation;

    let mut private_references = import_facts.private_references;
    if !private_references.is_sorted_by_key(|identity| identity.to_bytes()) {
        private_references.sort_unstable_by_key(|identity| identity.to_bytes());
    }
    private_references.dedup();
    if private_references.iter().any(|identity| {
        !identity.is_valid() || identity.caller() != header_frame_program.instructions.psi
    }) {
        return Err(BodyPreparationError::Imports(
            "private function reference escaped its exact physical program namespace",
        ));
    }

    let locator_refs: Vec<target::NormalizedImportLocatorRef<'_>> = import_facts
        .import_locators
        .iter()
        .map(target::NormalizedImportLocator::as_ref)
        .collect();
    let windows_internet: Option<WindowsInternetProgram> =
        crate::imports::plan_windows_internet_companion(&locator_refs);
    let cpu_probe = if import_facts.has_aarch64_cpu_probe {
        Some(
            import_recipes::cpu_probe(header_frame_program.instructions.target)
                .map_err(BodyPreparationError::Imports)?,
        )
    } else {
        None
    };
    let imports: PhysicalImportProgram = crate::imports::plan_import_program(
        header_frame_program.instructions.target,
        import_facts
            .import_locators
            .into_iter()
            .chain(cpu_probe.map(Into::into)),
    )
    .map_err(BodyPreparationError::Imports)?;

    let (semantic, installations) =
        crate::imports::open_carried_body_facts(body_facts, &private_references)
            .map_err(BodyPreparationError::Imports)?;
    let physical = physical_facts.map_err(BodyPreparationError::Imports)?;

    Ok(StreamedPreparedBody {
        program: PlannedFunctionBody {
            frame: header_frame_program,
            private_references,
            imports,
            windows_internet,
        },
        demands,
        facts: EmissionFacts { semantic, physical },
        installations,
        stack_records,
        cpu_summaries,
        fixed_activation_facts,
        fatal_fault_check,
        ordered_machines,
        audit_allocation,
        audit_machine,
        total_instructions,
        traffic_metrics,
    })
}

/// Measure one retained installed interrupt handler from its compact `StreamedPreparedBody`.
pub fn measure_streamed_installed_handler(
    identity: function_identity::MachineFunctionIdentity,
    body: &StreamedPreparedBody,
    entry: &crate::PlannedPrivateEntry,
) -> Result<MeasuredInstalledHandler, InstalledHandlerError> {
    let bridge = entry.bridge().ok_or(InstalledHandlerError::Mismatch(
        "installed handler has no arrival bridge",
    ))?;
    let frame = &body.program.frame;
    let facts = &body.facts;
    let authority = body.installations.as_ref();
    let cpu = entry.cpu_state();

    let execution =
        authority
            .installed_entry_execution()
            .ok_or(InstalledHandlerError::Mismatch(
                "installed body stack demand has no exact execution domain",
            ))?;
    let placement_index =
        identity
            .callback_thunk_placement_index()
            .ok_or(InstalledHandlerError::Mismatch(
                "installed stack demand has no private placement",
            ))?;
    let program = &frame.instructions;
    if function_identity::MachineFunctionIdentity::callback_thunk(program.psi, placement_index)
        != Some(identity)
        || execution.entry().callback_function != identity
        || execution.entry().placement_index != placement_index
        || execution.entry().entry().machine() != program.entry
        || execution.entry().entry().inbound() != &bridge.request().inbound
        || facts.physical.calls.physical_identity != program.identity
        || facts.physical.stack.psi != program.psi
        || facts.physical.stack.target != program.machine.target
        || bridge.request().target != program.machine.target
    {
        return Err(InstalledHandlerError::Mismatch(
            "installed stack demand changed its original private body",
        ));
    }
    cpu.require_body(
        frame,
        program.entry,
        bridge.request().inbound.state.preemption,
    )
    .map_err(InstalledHandlerError::Cpu)?;
    let entry_plan = bridge
        .installed_interrupt()
        .ok_or(InstalledHandlerError::Mismatch(
            "installed stack demand has no admitted arrival bridge",
        ))?;
    let body_demand = machine_code::physical_stack::derive_physical_stack_demand(
        &facts.physical.stack,
        machine_code::physical_stack::StackEntry::Primary(program.entry),
        Vec::new(),
    )
    .map_err(InstalledHandlerError::Demand)?;

    let fault_exclusion = if execution.scope().fatal_entries().is_empty() {
        None
    } else {
        if execution.scope().interrupt_delivery_assumption().is_none() {
            return Err(InstalledHandlerError::Mismatch(
                "installed fatal closure lacks its delivery condition",
            ));
        }
        if program.psi != facts.semantic.program.psi
            || program.entry != facts.semantic.program.entry
            || program.machine.target != authority.program().target
        {
            return Err(InstalledHandlerError::Mismatch(
                "installed fault analysis changed its body or target",
            ));
        }
        match &body.fatal_fault_check {
            StreamedFatalFaultCheck::ForeignDependency => {
                return Err(InstalledHandlerError::Mismatch(
                    "installed quiet closure has an unresolved foreign or private execution dependency",
                ));
            }
            StreamedFatalFaultCheck::Mismatch(reason) => {
                return Err(InstalledHandlerError::Mismatch(reason));
            }
            StreamedFatalFaultCheck::FaultSurface {
                machine,
                instruction,
                detail,
            } => {
                return Err(InstalledHandlerError::InstalledFaultSurface {
                    machine: *machine,
                    instruction: *instruction,
                    detail: Arc::clone(detail),
                });
            }
            StreamedFatalFaultCheck::NotApplicable => {
                return Err(InstalledHandlerError::Mismatch(
                    "installed fatal closure was not verified during streaming allocation",
                ));
            }
            StreamedFatalFaultCheck::Verified => {}
        }
        installation_admission::ram::validate(
            &facts.semantic.program,
            &facts.physical.calls,
            authority.installed_interrupts(),
            execution,
            &body.ordered_machines,
        )
        .map_err(InstalledHandlerError::Memory)?;
        cpu.require_without_floating_state()
            .map_err(InstalledHandlerError::Cpu)?;
        Some(InstalledBodyFaultPremises {
            physical_program_identity: program.identity,
        })
    };

    let requirement = InstalledInterruptStackRequirement {
        installation_machine: execution.scope().machine(),
        arrival: None,
        fault_exclusion,
        psi: program.psi,
        target: program.machine.target,
        operation: execution.scope().operation(),
        placement_index,
        entry: program.entry,
        entry_plan,
        body_bytes: body_demand
            .ceiling_bytes()
            .ok_or(InstalledHandlerError::Mismatch(
                "installed stack requires a finite demand without hosted foreign calls",
            ))?,
        bridge_bytes: bridge.frame_bytes(),
        call_stack_bias: bridge.call_stack_bias(),
        alignment: body_demand
            .stack_alignment()
            .max(u32::from(bridge.request().internal.stack_alignment)),
    };
    requirement
        .required_bytes()
        .ok_or(InstalledHandlerError::Overflow)?;
    Ok(MeasuredInstalledHandler(requirement))
}

/// Bind a `StreamedPreparedBody` against retained handler measurements and an
/// optional physical stack root, sealing `BoundInstallationAuthority` and any
/// fixed-activation transfer routines without retaining full function IR.
pub fn bind_streamed_function_body(
    body: StreamedPreparedBody,
    handlers: &RetainedHandlerMeasurements,
    root: Option<InstalledPhysicalStackRoot>,
) -> Result<StreamedBoundBody, &'static str> {
    let StreamedPreparedBody {
        program,
        demands,
        facts,
        installations: resources,
        stack_records,
        cpu_summaries,
        fixed_activation_facts,
        fatal_fault_check: _,
        ordered_machines: _,
        audit_allocation,
        audit_machine,
        total_instructions: _,
        traffic_metrics: _,
    } = body;

    let requirements = resources.installed_stack_requirements();
    let measured = if requirements.is_empty() {
        Vec::new()
    } else {
        requirements
            .iter()
            .map(|guard| handlers.measure_guard(guard))
            .collect::<Result<Vec<_>, _>>()?
    };
    let installations = Arc::new(BoundInstallationAuthority::verify(
        &program.frame.instructions,
        &program.frame.frame,
        resources,
        measured,
        root,
    )?);

    let mut fixed_activations: Vec<
        bound_framed_machine::entries::BoundFixedActivationCall<crate::PhysicalRecipeOrigin>,
    > = Vec::with_capacity(fixed_activation_facts.bindings.len());
    for binding in &fixed_activation_facts.bindings {
        if binding.fixed_activation().is_some()
            && !fixed_activations
                .iter()
                .any(|planned| &planned.parts().call().binding == binding)
        {
            fixed_activations.push(crate::fixed_activation::plan_streamed_call(
                &program.frame,
                installations.for_entry_planning(),
                binding,
                &stack_records,
                &cpu_summaries,
                &fixed_activation_facts,
            )?);
        }
    }

    let publication: BoundBodyPublication = Arc::new(BoundBodyContracts {
        facts,
        installations: Arc::clone(&installations),
    });
    let subject = publication.encoding_subject(program.frame.frame.shared_plan())?;
    let retain_original = publication.facts.semantic.retains_stage_inputs();
    let check_branches = publication.needs_installed_branch_checks();
    let encoding_requirements = machine_code::layout::BoundEncodingRequirements::new(
        subject,
        publication,
        retain_original,
        check_branches,
    );
    let bound = BoundFunctionBody::from_binding(
        bound_framed_machine::issuer::BINDER,
        program,
        installations,
        fixed_activations,
        encoding_requirements,
    );
    Ok(StreamedBoundBody {
        bound,
        demands,
        audit_allocation,
        audit_machine,
    })
}
