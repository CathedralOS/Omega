//! Assemble the root and its private callables into the requested image.

// Mechanism (Notes Last Updated: 2026-12-18)
//
// We coordinate register-machine image preparation from an `AdmittedRealization`
// down to `ProgramImageInput` (single image) or `CohortImageInput` (multi-entry
// test cohort):
//   1. `plan_callables::plan_program` lowers the root to target operations and
//      closes the transitive set of reachable private callback bodies.
//   2. `object_emission::{emit_realization_object, emit_cohort_realization_object}`
//      plans installed handlers and physical frames (`callback_thunks`), derives
//      closed call-graph stack demand (`body_resources`), binds measured handler
//      requirements, encodes and publishes each body (`callable_objects`), and
//      composes the fragment object.
//   3. For single executables, we settle the ELF interpreter against the published
//      object before handing the `ProgramImageInput` back to `register::produce`.
//
// Cohort preparation refuses UEFI, physical-entry, private-entry-RAM,
// access-view, and shared-library roots upfront because a cohort shares one
// compiled image across free-Unit hosted test entries.

// Scope Boundary
//
// We assemble the fragment object and image inputs for register-machine targets
// that emit relocatable objects (x86-64, AArch64). Final executable image
// linking lives in `native_artifact`, while standalone tape/static backends
// (`register::alpha`, `register::riscv64`) and Wasm (`stack`) bypass this module.

mod body_resources;
mod callable_objects;
#[path = "callback_thunks/callback_thunks.rs"]
mod callback_thunks;
#[path = "components/components.rs"]
pub(crate) mod components;
mod object_emission;
pub(crate) mod plan_callables;

use crate::driver::AdmittedRealization;
use crate::driver::observations::NativePipelineObservation;
use diagnostics::Diagnostic;
use provider_admission::realization_error;
use published_object_verification::RetainedStageInputs;

use self::object_emission::emit_realization_object;

pub(super) enum ForeignExportInboundSpec {
    Boundary {
        machine: semantic_vocabulary::MachineId,
        inbound: calling_conventions::BoundaryEntryPlan,
        inbound_ordinals: Box<[u32]>,
    },
    Plain {
        machine: semantic_vocabulary::MachineId,
        parameter_order: Box<[terminal_psi::BoundaryParameterKind]>,
    },
}

pub(super) struct PlannedProgramImage<'proposal> {
    retain_object_readback: bool,
    pcc_psi_index: native_pcc_verifier::PsiVerificationIndex,
    bodies: self::plan_callables::PlannedProgramBodies<'proposal>,
    runtime_provisions: Option<
        crate::driver::runtime::NativeRuntimePlan<
            crate::driver::runtime::NativeForeignAdapterRequest,
        >,
    >,
    image_request: target::ExecutableImageEmissionRequest,
    foreign_export_specs: Box<[ForeignExportInboundSpec]>,
}

fn foreign_export_boundary_ordinals(
    boundary: &terminal_psi::BoundaryMachineDeclaration,
    body: &terminal_psi::TerminalMachine,
    application: &calling_conventions::BoundaryCallingApplication,
) -> Result<Box<[u32]>, Vec<Diagnostic>> {
    if !boundary.has_valid_parameter_order()
        || boundary.scalar_parameters.len() != body.parameters.len()
        || boundary.structural_parameters.len() != body.structural_parameters.len()
    {
        return Err(realization_error(
            "foreign export entry ABI",
            "export body and requirement formal lanes differ",
        ));
    }
    let projection = application
        .call_projection()
        .map_err(|reason| realization_error("foreign export entry ABI", reason))?;
    const UNASSIGNED_ORDINAL: u32 = u32::MAX;
    let mut ordinals = vec![UNASSIGNED_ORDINAL; boundary.parameter_order.len()];
    let mut populated = 0usize;
    for parameter in projection.parameters() {
        let calling_conventions::BoundaryNativeParameterOrigin::SemanticFormal { formal_ordinal } =
            parameter.origin
        else {
            return Err(realization_error(
                "foreign export entry ABI",
                "private callback formals cannot be materialized on a direct foreign export",
            ));
        };
        if parameter.native_ordinal == UNASSIGNED_ORDINAL {
            return Err(realization_error(
                "foreign export entry ABI",
                "native parameter ordinal exceeds compact u32 table capacity",
            ));
        }
        let slot = ordinals.get_mut(formal_ordinal as usize).ok_or_else(|| {
            realization_error(
                "foreign export entry ABI",
                "export formal roster differs from its calling application",
            )
        })?;
        if *slot == UNASSIGNED_ORDINAL {
            populated += 1;
        }
        *slot = parameter.native_ordinal;
    }
    if populated != boundary.parameter_order.len() {
        return Err(realization_error(
            "foreign export entry ABI",
            "export formal roster differs from its calling application",
        ));
    }
    let mapped = boundary
        .parameter_positions(terminal_psi::BoundaryParameterKind::Scalar)
        .chain(boundary.parameter_positions(terminal_psi::BoundaryParameterKind::Structural))
        .map(|formal| {
            ordinals
                .get(formal)
                .copied()
                .filter(|&ordinal| ordinal != UNASSIGNED_ORDINAL)
                .ok_or_else(|| {
                    realization_error(
                        "foreign export entry ABI",
                        "export formal has no native parameter",
                    )
                })
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(mapped.into_boxed_slice())
}

fn collect_foreign_export_specs(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    planning: &self::plan_callables::NativeProgramPlanningRequest<'_, '_, '_>,
    image_request: &target::ExecutableImageEmissionRequest,
) -> Result<Box<[ForeignExportInboundSpec]>, Vec<Diagnostic>> {
    let target::ExecutableImageEmissionRequest::ForeignSharedLibrary(shared) = image_request else {
        return Ok(Box::from([]));
    };
    let module = artifact.semantic_module();
    let target = planning.admission.providers.target();
    let settled_calling = &planning.proposal.boundary_applications().calling;
    let mut exported_machines = Vec::new();
    for export in &shared.exports {
        match &export.target {
            target::ForeignSharedLibraryExportTarget::Function { machine_id } => {
                let machine =
                    semantic_vocabulary::MachineId::new(*machine_id).ok_or_else(|| {
                        realization_error(
                            "foreign export entry ABI",
                            "exported function has invalid machine identifier",
                        )
                    })?;
                exported_machines.push(machine);
            }
            target::ForeignSharedLibraryExportTarget::Data { relocations, .. } => {
                for relocation in relocations {
                    let machine = semantic_vocabulary::MachineId::new(relocation.target_machine_id)
                        .ok_or_else(|| {
                            realization_error(
                                "foreign export entry ABI",
                                "exported callback relocation has invalid machine identifier",
                            )
                        })?;
                    exported_machines.push(machine);
                }
            }
            target::ForeignSharedLibraryExportTarget::Unresolved => {
                return Err(realization_error(
                    "foreign export entry ABI",
                    "foreign shared library export lost its resolved target",
                ));
            }
        }
    }
    if exported_machines.len() > 1 {
        exported_machines.sort_unstable();
        exported_machines.dedup();
    }
    let mut specs = Vec::with_capacity(exported_machines.len());
    for machine in exported_machines {
        let body = module.machine(machine).ok_or_else(|| {
            realization_error(
                "foreign export entry ABI",
                "exported machine is absent from the Terminal module",
            )
        })?;
        let mut resolved_boundary: Option<(calling_conventions::BoundaryEntryPlan, Box<[u32]>)> =
            None;
        for candidate in &module.interfaces.provider_candidates {
            if candidate.candidate != machine {
                continue;
            }
            let Ok(declaration) = module.boundary_calling_abi(candidate.boundary) else {
                continue;
            };
            let key = declaration
                .identity(&module.identities)
                .map_err(|reason| realization_error("foreign export entry ABI", reason))?;
            let mut matching_apps = settled_calling
                .iter()
                .filter(|application| application.abi == key && application.target == target);
            let application = matching_apps.next().ok_or_else(|| {
                realization_error(
                    "foreign export entry ABI",
                    "exported boundary machine lost its settled calling application",
                )
            })?;
            if matching_apps.next().is_some() {
                return Err(realization_error(
                    "foreign export entry ABI",
                    "exported boundary machine has competing calling applications",
                ));
            }
            let boundary = module.boundary_machine(candidate.boundary).ok_or_else(|| {
                realization_error(
                    "foreign export entry ABI",
                    "exported boundary candidate lost its requirement declaration",
                )
            })?;
            let ordinals = foreign_export_boundary_ordinals(boundary, body, application)?;
            let inbound = application.plan.plan().clone();
            if let Some((existing_inbound, existing_ordinals)) = &resolved_boundary {
                if *existing_inbound != inbound || *existing_ordinals != ordinals {
                    return Err(realization_error(
                        "foreign export entry ABI",
                        "exported machine satisfies boundaries with competing inbound calling plans",
                    ));
                }
            } else {
                resolved_boundary = Some((inbound, ordinals));
            }
        }
        if let Some((inbound, inbound_ordinals)) = resolved_boundary {
            specs.push(ForeignExportInboundSpec::Boundary {
                machine,
                inbound,
                inbound_ordinals,
            });
        } else {
            if body.parameters.iter().any(|parameter| {
                parameter.scalar_type == semantic_vocabulary::ScalarType::UnsizedBoolean
            }) {
                return Err(realization_error(
                    "foreign export entry ABI",
                    "exported machine parameter uses unsized `bool` across a foreign ABI boundary; use a sized Boolean such as `bool8`",
                ));
            }
            if matches!(
                body.result,
                terminal_psi::TerminalMachineResult::Scalar(ref result)
                    if result.scalar_type == semantic_vocabulary::ScalarType::UnsizedBoolean
            ) {
                return Err(realization_error(
                    "foreign export entry ABI",
                    "exported machine result uses unsized `bool` across a foreign ABI boundary; use a sized Boolean such as `bool8`",
                ));
            }
            body.validate_parameter_order()
                .map_err(|reason| realization_error("foreign export entry ABI", reason))?;
            specs.push(ForeignExportInboundSpec::Plain {
                machine,
                parameter_order: body.parameter_order.clone().into_boxed_slice(),
            });
        }
    }
    Ok(specs.into_boxed_slice())
}

// Use the same admitted scope as lowering for both program and component bodies.
// On Win64 only direct-only machines use the private register convention.
fn verification_index(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    execution: &target_bound_program::PreparedNativeExecution,
    context: &'static str,
) -> Result<native_pcc_verifier::PsiVerificationIndex, Vec<Diagnostic>> {
    let scope = execution.scope();
    let direct_only = artifact
        .semantic_module()
        .machines
        .iter()
        .map(|machine| machine.id)
        .filter(|&machine| scope.permits_extended_arguments(machine));
    native_pcc_verifier::PsiVerificationIndex::from_admitted_program_with(
        artifact,
        direct_only,
        &crate::driver::register::RegisterWorkers,
    )
    .map_err(|error| realization_error(context, error))
}

fn plan_verified_bodies<'proposal, 'contract>(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    admitted: provider_realization::abstract_lowering::AdmittedNativeRealization<'contract>,
    planning: &plan_callables::NativeProgramPlanningRequest<'_, 'proposal, 'contract>,
    observation: &NativePipelineObservation,
) -> Result<
    (
        plan_callables::PlannedProgramBodies<'proposal>,
        native_pcc_verifier::PsiVerificationIndex,
    ),
    Vec<Diagnostic>,
> {
    // Root reach precedes private callback planning. Inlined callees can own obligations
    // even without an emitted body, so retain the full independent index.
    let (program, index) = worker_budget::join(
        || self::plan_callables::plan_program(admitted, planning, observation),
        || verification_index(artifact, planning.execution, "proof verification"),
    );
    let bodies = program?.bodies;
    let pcc_psi_index = index?;
    Ok((bodies, pcc_psi_index))
}

pub(super) fn plan_program_image<'proposal>(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    realization: AdmittedRealization<'_>,
    planning: &self::plan_callables::NativeProgramPlanningRequest<'_, 'proposal, '_>,
    image_request: target::ExecutableImageEmissionRequest,
    observation: &NativePipelineObservation,
) -> Result<PlannedProgramImage<'proposal>, Vec<Diagnostic>> {
    let AdmittedRealization {
        mut admitted,
        entry_settlement,
        runtime_provisions,
    } = realization;
    if let Some(entry) = entry_settlement {
        if runtime_provisions
            .as_ref()
            .is_none_or(|runtime| runtime.private_entry_ram() != entry.private_entry_ram())
        {
            return Err(realization_error(
                "runtime provisions",
                "runtime private RAM differs from the checked entry",
            ));
        }
        admitted
            .input
            .retain_program_entry(&entry)
            .map_err(|reason| realization_error("ProgramEntry access-view custody", reason))?;
    }
    let foreign_export_specs = collect_foreign_export_specs(artifact, planning, &image_request)?;
    let (bodies, pcc_psi_index) = plan_verified_bodies(artifact, admitted, planning, observation)?;
    Ok(PlannedProgramImage {
        retain_object_readback: planning.retain_object_readback,
        pcc_psi_index,
        bodies,
        runtime_provisions,
        image_request,
        foreign_export_specs,
    })
}

pub(super) fn emit_program_image(
    planned: PlannedProgramImage<'_>,
    elf_interpreter: Option<&target::NormalizedElfInterpreterPlan>,
    observation: &NativePipelineObservation,
) -> Result<(native_artifact::ProgramImageInput, RetainedStageInputs), Vec<Diagnostic>> {
    let PlannedProgramImage {
        retain_object_readback,
        pcc_psi_index,
        bodies,
        runtime_provisions,
        image_request,
        foreign_export_specs,
    } = planned;
    let is_shared_library = matches!(
        image_request,
        target::ExecutableImageEmissionRequest::ForeignSharedLibrary(_)
    );
    let emitted = emit_realization_object(
        &pcc_psi_index,
        retain_object_readback,
        bodies,
        runtime_provisions,
        is_shared_library,
        &foreign_export_specs,
        observation,
    )?;
    let stage_inputs = emitted.stage_inputs;
    let emitted = emitted.object;
    let image_request = emitted
        .object()
        .settle_elf_loader(image_request, elf_interpreter)
        .map_err(|error| vec![error.diagnostic().clone()])?;
    Ok((
        native_artifact::ProgramImageInput {
            published: emitted,
            image: image_request,
        },
        stage_inputs,
    ))
}

pub(super) fn plan_cohort_program_image<'proposal>(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    realization: AdmittedRealization<'_>,
    planning: &self::plan_callables::NativeProgramPlanningRequest<'_, 'proposal, '_>,
    image_request: target::ExecutableImageEmissionRequest,
    observation: &NativePipelineObservation,
) -> Result<PlannedProgramImage<'proposal>, Vec<Diagnostic>> {
    let AdmittedRealization {
        admitted,
        entry_settlement,
        runtime_provisions,
    } = realization;
    if cohort_image_rejects_entry(
        entry_settlement.as_ref().is_some_and(|entry| {
            entry.source().target_slot().owner == target::TargetProfile::UefiX64
        }),
        entry_settlement
            .as_ref()
            .is_some_and(|entry| entry.physical_entry_machine().is_some()),
        entry_settlement
            .as_ref()
            .is_some_and(|entry| !entry.private_entry_ram().is_empty()),
        entry_settlement
            .as_ref()
            .is_some_and(|entry| !entry.access_view_establishments().is_empty()),
        matches!(
            image_request,
            target::ExecutableImageEmissionRequest::ForeignSharedLibrary(_)
        ),
    ) {
        return Err(realization_error(
            "cohort image preparation",
            "cohort native compilation requires free-Unit hosted entries",
        ));
    }
    let (bodies, pcc_psi_index) = plan_verified_bodies(artifact, admitted, planning, observation)?;
    Ok(PlannedProgramImage {
        retain_object_readback: planning.retain_object_readback,
        pcc_psi_index,
        bodies,
        runtime_provisions,
        image_request,
        foreign_export_specs: Box::from([]),
    })
}

pub(super) fn emit_cohort_program_image(
    planned: PlannedProgramImage<'_>,
    elf_interpreter: Option<target::NormalizedElfInterpreterPlan>,
    cohort_entries: &[semantic_vocabulary::MachineId],
    observation: &NativePipelineObservation,
) -> Result<
    (
        native_artifact::CohortImageInput,
        image_emission::HostedCohortDispatch,
    ),
    Vec<Diagnostic>,
> {
    let PlannedProgramImage {
        retain_object_readback,
        pcc_psi_index,
        bodies,
        runtime_provisions,
        image_request,
        foreign_export_specs: _,
    } = planned;
    let emitted = self::object_emission::emit_cohort_realization_object(
        &pcc_psi_index,
        retain_object_readback,
        bodies,
        runtime_provisions,
        cohort_entries,
        observation,
    )?;
    Ok((
        native_artifact::CohortImageInput {
            published: emitted.object,
            image: image_request,
            elf_interpreter,
        },
        emitted.cohort_dispatch,
    ))
}

fn cohort_image_rejects_entry(
    is_uefi: bool,
    has_physical_entry: bool,
    has_private_entry_ram: bool,
    has_access_view_establishments: bool,
    is_shared_library: bool,
) -> bool {
    is_uefi
        || has_physical_entry
        || has_private_entry_ram
        || has_access_view_establishments
        || is_shared_library
}

pub(crate) fn selected_physical_pipeline_failed(
    selections: &optimization_core::OptimizationSelections,
    architecture: target::Architecture,
    error: crate::driver::register::compile_body::OptimizedVerifiedPhysicalPipelineError,
) -> Vec<Diagnostic> {
    if let Some(optimization) = error.unimplemented_optimization() {
        return crate::driver::register::compile_body::unimplemented_optimization(
            optimization,
            architecture,
        );
    }
    if selections.is_empty() {
        return realization_error("identity physical pipeline", error);
    }
    let names = selections
        .as_slice()
        .iter()
        .map(|optimization| optimization.build_case_name())
        .collect::<Vec<_>>()
        .join("`, `");
    vec![
        Diagnostic::error(format!(
            "selected optimization{} `{names}` failed in the complete verified optimizer pipeline during selected/physical validation: {error}; no alternate compiler route was run and no output was installed",
            if selections.as_slice().len() == 1 {
                ""
            } else {
                "s"
            },
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::SelectedOptimizationFailed),
    ]
}

#[cfg(test)]
mod tests {
    use super::cohort_image_rejects_entry;

    #[test]
    fn cohort_image_rejects_only_non_free_unit_hosted_entries() {
        assert!(!cohort_image_rejects_entry(
            false, false, false, false, false
        ));
        assert!(cohort_image_rejects_entry(true, false, false, false, false));
        assert!(cohort_image_rejects_entry(false, true, false, false, false));
        assert!(cohort_image_rejects_entry(false, false, true, false, false));
        assert!(cohort_image_rejects_entry(false, false, false, true, false));
        assert!(cohort_image_rejects_entry(false, false, false, false, true));
    }
}

#[cfg(test)]
mod pcc_tests;
