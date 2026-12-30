// Support module for `driver::image`: closes physical callback/handler plans
// and installation requirements before encoding the root and private bodies,
// then publishes the composed single-entry or cohort fragment object. Optimized
// physical references decide membership; merely available callbacks never become
// emission roots.

use super::callback_thunks::{PreparedCallbackBodies, prepare_installed_callbacks};
use super::selected_physical_pipeline_failed;
use crate::driver::register::compile_body::{self, BodyEmissionError};
use diagnostics::Diagnostic;
use native_artifact::{
    CohortFragmentObject, FragmentObjectPublicationRequest, PublishedFragmentObject,
    publish_cohort_fragment_object, publish_fragment_object,
};
use provider_admission::realization_error;
use published_object_verification::RetainedStageInputs;

pub(crate) struct EmittedRealizationObject {
    pub stage_inputs: RetainedStageInputs,
    pub object: PublishedFragmentObject,
}

pub(crate) struct EmittedCohortRealizationObject {
    pub object: CohortFragmentObject,
    pub cohort_dispatch: image_emission::HostedCohortDispatch,
}

/// The root and the closed private roster advance together. The next stage
/// receives its input only after every body in the current stage succeeds.
struct BodyRoster<Root, Private> {
    root: Root,
    private: Vec<Private>, // Declaration-ordered; parallel workers preserve this order on collect.
}

impl<Root, Private: Send> BodyRoster<Root, Private> {
    fn try_map<NextRoot, NextPrivate: Send, Error: Send>(
        self,
        root: impl FnOnce(Root) -> Result<NextRoot, Error>,
        private: impl Fn(Private) -> Result<NextPrivate, Error> + Send + Sync,
    ) -> Result<BodyRoster<NextRoot, NextPrivate>, Error> {
        let root = root(self.root)?;
        let private = if self.private.is_empty() {
            Vec::new()
        } else if worker_budget::current_workers() > 1 && self.private.len() > 1 {
            use worker_budget::prelude::*;
            // Collect in declaration order so the same body owns the first
            // diagnostic and each object keeps its original position.
            let outcomes: Vec<_> = self.private.into_par_iter().map(private).collect();
            outcomes.into_iter().collect::<Result<_, _>>()?
        } else {
            self.private
                .into_iter()
                .map(private)
                .collect::<Result<_, _>>()?
        };
        Ok(BodyRoster { root, private })
    }
}

fn plan_foreign_export_entries(
    body: &entry_planning::streaming::StreamedPreparedBody,
    specs: &[super::ForeignExportInboundSpec],
) -> Result<Vec<entry_planning::PlannedCallableEntryTransport>, Vec<Diagnostic>> {
    if specs.is_empty() {
        return Ok(Vec::new());
    }
    let frame = &body.program().frame;
    let target = frame.instructions.target;
    let carrier = runtime_abi::target_carrier_layout(target);
    let pointer_bytes = u32::try_from(carrier.pointer_byte_size).map_err(|_| {
        realization_error(
            "foreign export entry ABI",
            "target pointer size exceeds u32",
        )
    })?;
    let pointer_align = u16::try_from(carrier.pointer_byte_alignment).map_err(|_| {
        realization_error(
            "foreign export entry ABI",
            "target pointer alignment exceeds u16",
        )
    })?;
    let foreign_shape = |shape: calling_conventions::ValueShape| match shape.class {
        calling_conventions::ValueClass::BorrowedReference
        | calling_conventions::ValueClass::BorrowedScalarReference => {
            calling_conventions::ValueShape::integer(pointer_bytes, pointer_align)
        }
        calling_conventions::ValueClass::Integer
        | calling_conventions::ValueClass::IntegerAggregate
        | calling_conventions::ValueClass::Float
        | calling_conventions::ValueClass::Vector128
        | calling_conventions::ValueClass::HomogeneousFloatAggregate { .. }
        | calling_conventions::ValueClass::SystemVAggregate { .. } => shape,
    };
    let mut planned = Vec::with_capacity(specs.len());
    for spec in specs {
        let entry = match spec {
            super::ForeignExportInboundSpec::Boundary {
                machine,
                inbound,
                inbound_ordinals,
            } => entry_planning::plan(entry_planning::ForeignExportEntryPlanning {
                body,
                machine: *machine,
                inbound,
                inbound_ordinals,
            })
            .map_err(|error| realization_error("foreign export entry ABI", error))?,
            super::ForeignExportInboundSpec::Plain {
                machine,
                parameter_order,
            } => {
                let abi = frame
                    .instructions
                    .contracts
                    .function_abi(*machine)
                    .ok_or_else(|| {
                        realization_error(
                            "foreign export entry ABI",
                            "exported machine has no physical ABI",
                        )
                    })?;
                let scalar_count = abi.scalar_parameters.len();
                let total_parameters = scalar_count + abi.structural_parameters.len();
                if parameter_order.len() != total_parameters
                    || abi.call_plan.parameters.len() != total_parameters
                {
                    return Err(realization_error(
                        "foreign export entry ABI",
                        "exported machine parameter order differs from its physical ABI",
                    ));
                }
                let mut inbound_parameters = Vec::with_capacity(total_parameters);
                let mut inbound_ordinals = vec![u32::MAX; total_parameters];
                let mut scalar_cursor = 0usize;
                let mut structural_cursor = 0usize;
                for (declared_ordinal, &kind) in parameter_order.iter().enumerate() {
                    let internal_ordinal = match kind {
                        terminal_psi::BoundaryParameterKind::Scalar => {
                            let position = scalar_cursor;
                            scalar_cursor += 1;
                            position
                        }
                        terminal_psi::BoundaryParameterKind::Structural => {
                            let position = scalar_count + structural_cursor;
                            structural_cursor += 1;
                            position
                        }
                    };
                    let internal_parameter = abi
                        .call_plan
                        .parameters
                        .get(internal_ordinal)
                        .ok_or_else(|| {
                            realization_error(
                                "foreign export entry ABI",
                                "exported machine parameter index exceeds its ABI",
                            )
                        })?;
                    inbound_parameters.push(foreign_shape(internal_parameter.shape));
                    inbound_ordinals[internal_ordinal] =
                        u32::try_from(declared_ordinal).map_err(|_| {
                            realization_error(
                                "foreign export entry ABI",
                                "exported machine parameter ordinal overflows",
                            )
                        })?;
                }
                if scalar_cursor != scalar_count
                    || structural_cursor != abi.structural_parameters.len()
                    || inbound_ordinals.contains(&u32::MAX)
                {
                    return Err(realization_error(
                        "foreign export entry ABI",
                        "exported machine parameter order is not a valid permutation",
                    ));
                }
                let result = abi
                    .call_plan
                    .result
                    .as_ref()
                    .map(|placement| foreign_shape(placement.shape));
                let signature = calling_conventions::CallSignature {
                    parameters: inbound_parameters,
                    result,
                };
                let validated = calling_conventions::evaluate_ordinary_boundary_entry_plan(
                    calling_conventions::CallingPolicy::native_for_target(target),
                    &signature,
                )
                .map_err(|error| {
                    realization_error(
                        "foreign export entry ABI",
                        format!("exported machine has no ordinary target calling plan: {error}"),
                    )
                })?;
                entry_planning::plan(entry_planning::ForeignExportEntryPlanning {
                    body,
                    machine: *machine,
                    inbound: validated.plan(),
                    inbound_ordinals: &inbound_ordinals,
                })
                .map_err(|error| realization_error("foreign export entry ABI", error))?
            }
        };
        planned.push(entry);
    }
    Ok(planned)
}

pub(crate) fn emit_realization_object(
    pcc_index: &native_pcc_verifier::PsiVerificationIndex,
    retain_object_readback: bool,
    roster: super::plan_callables::PlannedProgramBodies<'_>,
    runtime_provisions: Option<
        crate::driver::runtime::NativeRuntimePlan<
            crate::driver::runtime::NativeForeignAdapterRequest,
        >,
    >,
    is_shared_library: bool,
    foreign_export_specs: &[super::ForeignExportInboundSpec],
    observation: &crate::driver::observations::NativePipelineObservation,
) -> Result<EmittedRealizationObject, Vec<Diagnostic>> {
    let (target, prepared_callbacks) = PreparedCallbackBodies::from_roster(roster)?;
    let physical_root = target
        .plan
        .semantic_facts()
        .admission
        .program_entry()
        .filter(|entry| entry.source.target_slot().owner == target::TargetProfile::UefiX64)
        .and_then(|entry| {
            entry.physical_entry_machine().map(|adapter| {
                installation_conditions::InstalledPhysicalStackRoot {
                    semantic_entry: entry.checked_entry.terminal_entry(),
                    adapter,
                }
            })
        });
    if physical_root.is_some_and(|entry| entry.adapter != target.plan.execution_plan().plan().entry)
    {
        return Err(realization_error(
            "installed arrival stack",
            "physical entry differs from the emitted root",
        ));
    }
    let requirements =
        prepare_installed_callbacks(&target.plan, &prepared_callbacks, physical_root)?;
    let selections = target.plan.selections().clone();
    let architecture = target.plan.execution_plan().plan().target.architecture;
    let root_error = |error| match error {
        BodyEmissionError::Physical(error) => {
            selected_physical_pipeline_failed(&selections, architecture, error)
        }
        BodyEmissionError::Installation(reason) => {
            realization_error("installed handler stack", reason)
        }
        BodyEmissionError::Object(diagnostics) => diagnostics,
    };
    let physical = compile_body::stream_physical_body(
        target,
        None,
        requirements,
        retain_object_readback,
        observation,
    )
    .map_err(root_error)?;
    let private_bodies = prepared_callbacks.finish_physical()?;
    let program_entry = physical.stage.facts().semantic.admission.program_entry();
    if is_shared_library {
        // Validate whole-call-graph stack demand for shared libraries too
        // (`wiki/spec/resources/storage.md`, `wiki/spec/resources/entry_stacks.md`).
        let shared_demand = super::body_resources::plan(&physical, &private_bodies, None)?;
        if let Some(ceiling) = shared_demand.ceiling_bytes()
            && let Some(profile) = program_entry.map(|entry| entry.source.target_slot().owner)
            && matches!(
                profile,
                target::TargetProfile::IosArm64 | target::TargetProfile::IosArm64Simulator
            )
            && ceiling > target::IOS_LOADER_STACK_LIMIT_BYTES
        {
            return Err(realization_error(
                "shared library stack demand",
                format!(
                    "composed stack demand ({ceiling} bytes) exceeds iOS target limit ({} bytes)",
                    target::IOS_LOADER_STACK_LIMIT_BYTES
                ),
            ));
        }
    }
    let hosted_entry = if !is_shared_library
        && entry_planning::HostedProgramEntryRequest::is_needed(
            &physical.stage.program().frame,
            &physical.stage.facts().semantic.program,
            program_entry.map(|entry| entry.source.target_slot().owner),
        ) {
        let demand = super::body_resources::plan(&physical, &private_bodies, None)?;
        let receiver = program_entry.and_then(|entry| entry.hosted_receiver.clone());
        Some(
            entry_planning::plan(entry_planning::HostedProgramEntryRequest {
                frame: &physical.stage.program().frame,
                program: &physical.stage.facts().semantic.program,
                cohort_member: None,
                receiver,
                demand,
            })
            .map_err(|error| vec![error])?,
        )
    } else {
        None
    };
    let physical_entry = program_entry
        .filter(|entry| entry.source.target_slot().owner == target::TargetProfile::UefiX64)
        .map(|entry| {
            let physical_machine = entry.physical_entry_machine().ok_or_else(|| {
                realization_error(
                    "physical program entry",
                    "semantic entry requires an explicitly selected checked physical adapter",
                )
            })?;
            if physical.stage.program().frame.instructions.entry != physical_machine {
                return Err(realization_error(
                    "physical program entry",
                    "physical root is not the selected physical entry",
                ));
            }
            let calling = entry.physical_calling.as_ref().ok_or_else(|| {
                realization_error("physical program entry", "missing physical calling plan")
            })?;
            let contract = entry.physical_contract.as_ref().ok_or_else(|| {
                realization_error(
                    "physical program entry",
                    "missing selected physical entry contract",
                )
            })?;
            let private_entries = private_bodies
                .iter()
                .map(|body| entry_planning::PrivatePhysicalEntry {
                    psi: body.callable.body.stage.program().frame.instructions.psi,
                    target: body.callable.body.stage.program().frame.instructions.target,
                    installations: body
                        .callable
                        .body
                        .stage
                        .installations()
                        .for_entry_planning(),
                    entry: &body.entry,
                })
                .collect::<Vec<_>>();
            entry_planning::plan(entry_planning::PhysicalEntryPlanning(
                entry_planning::PhysicalEntryPlanningRequest {
                    frame: &physical.stage.program().frame,
                    selection: entry.physical_arrival.clone().ok_or_else(|| {
                        realization_error("physical image entry", "missing admitted physical entry")
                    })?,
                    installations: physical.stage.installations().for_entry_planning(),
                    private_entries: &private_entries,
                    physical: calling.plan(),
                    contract,
                    demand: super::body_resources::plan(&physical, &private_bodies, None)?,
                },
            ))
            .map_err(|error| vec![error])
        })
        .transpose()?;
    let foreign_export_entries =
        plan_foreign_export_entries(&physical.stage, foreign_export_specs)?;
    let handlers =
        super::callback_thunks::retained_handler_measurements(&physical, &private_bodies)?;
    let root_instructions = observation
        .timings
        .is_enabled()
        .then(|| physical.stage.total_instructions());
    let physical = observation.timings.measure_counted(
        artifacts::compile_timings::StageMeta::new("Native binding", "PreparedRoot", "BoundRoot"),
        || physical.bind(&handlers, physical_root),
        |result| {
            let input = root_instructions.unwrap_or(0);
            match result {
                Ok(_) => artifacts::compile_timings::BoundaryCounts::new(
                    input,
                    "machine_instructions",
                    input,
                    "machine_instructions",
                ),
                Err(_) => {
                    artifacts::compile_timings::BoundaryCounts::input(input, "machine_instructions")
                }
            }
        },
    )?;
    let private_bodies = private_bodies
        .into_iter()
        .map(|body| body.bind(&handlers))
        .collect::<Result<Vec<_>, _>>()?;
    let hosted_entry =
        hosted_entry.map(|entry| entry_planning::plan(entry_planning::HostedEntryBinding(entry)));
    let physical_entry = physical_entry
        .map(|entry| entry_planning::plan(entry_planning::PhysicalEntryBinding(entry)));
    let foreign_export_entries: Vec<_> = foreign_export_entries
        .into_iter()
        .map(|entry| entry_planning::plan(entry_planning::CallableEntryBinding(entry)))
        .collect();
    let runtime_provisions = runtime_provisions.map(|runtime| {
        runtime.map_adapters(|request| {
            crate::driver::runtime::foreign_adapters::plan(request)
                .map(|planned| entry_planning::plan(entry_planning::ForeignAdapterBinding(planned)))
        })
    });
    // Body membership, entry transport and installation resources are now closed.
    // Encoding consumes these plans and cannot discover or request another body.
    let runtime_provisions = runtime_provisions
        .map(|runtime| runtime.map_adapters(crate::driver::runtime::foreign_adapters::encode));
    let hosted_entry = hosted_entry
        .map(placement::encoding::encode)
        .transpose()
        .map_err(|error| vec![error])?;
    let physical_entry = physical_entry
        .map(placement::encoding::encode)
        .transpose()
        .map_err(|error| vec![error])?;
    let foreign_export_entries = foreign_export_entries
        .into_iter()
        .map(|entry| {
            placement::encoding::encode(entry)
                .map_err(|error| realization_error("foreign export entry encoding", error))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let runtime_provisions = runtime_provisions
        .map(|runtime| runtime.map_adapters(crate::driver::runtime::foreign_adapters::publish));
    let hosted_entry = hosted_entry
        .map(placement::publish)
        .transpose()
        .map_err(|error| vec![error])?;
    let physical_entry = physical_entry
        .map(placement::publish)
        .transpose()
        .map_err(|error| vec![error])?;
    let foreign_export_entries = foreign_export_entries
        .into_iter()
        .map(|entry| {
            placement::publish(entry)
                .map_err(|error| realization_error("foreign export entry layout", error))
        })
        .collect::<Result<Vec<_>, _>>()?;
    // Pipeline encode -> object publication per body so only one body's
    // encoding, resolved layout, and placed fragments stay live at a time.
    let objects = BodyRoster {
        root: physical,
        private: private_bodies,
    }
    .try_map(
        |body| {
            compile_body::publish_streamed_body_with_index(body, pcc_index, observation)
                .map_err(root_error)
        },
        |body| body.publish_object(pcc_index),
    )?;
    let mut private_functions = Vec::with_capacity(objects.private.len());
    let mut private_inputs = Vec::new();
    for body in objects.private {
        if let Some(inputs) = body.stage_originals {
            private_inputs.push((body.object.identity, inputs));
        }
        private_functions.push(body.object);
    }
    let body_object_count = (1 + private_functions.len()) as u64;
    // Keep composition inputs when an audit requested originals, replay is
    // attached, or any body carries a native code layout pool that final image
    // assembly still needs to resolve.
    let retain_composition_source = objects.root.originals.is_some()
        || objects
            .root
            .projection
            .object()
            .retained_body_replay()
            .is_some()
        || objects
            .root
            .projection
            .object()
            .has_native_code_layout_pool()
        || private_functions
            .iter()
            .any(|private_body| private_body.body.has_native_code_layout_pool());
    let object = observation.timings.measure_counted(
        artifacts::compile_timings::StageMeta::new("Native 09", "BodyObjects", "FragmentObject"),
        || {
            publish_fragment_object(
                objects.root.projection,
                FragmentObjectPublicationRequest {
                    runtime: runtime_provisions,
                    physical_entry,
                    hosted_entry,
                    private_functions: &private_functions,
                    foreign_export_entries: &foreign_export_entries,
                    retain_composition_source,
                },
            )
        },
        |result| match result {
            Ok(published) => artifacts::compile_timings::BoundaryCounts::new(
                body_object_count,
                "objects",
                published.object().emitted_byte_count(),
                "emitted_bytes",
            ),
            Err(_) => {
                artifacts::compile_timings::BoundaryCounts::input(body_object_count, "objects")
            }
        },
    )?;
    let stage_inputs = RetainedStageInputs::from_bodies(objects.root.originals, private_inputs)
        .map_err(|error| vec![error])?;
    Ok(EmittedRealizationObject {
        stage_inputs,
        object,
    })
}

pub(crate) fn emit_cohort_realization_object(
    pcc_index: &native_pcc_verifier::PsiVerificationIndex,
    retain_object_readback: bool,
    roster: super::plan_callables::PlannedProgramBodies<'_>,
    runtime_provisions: Option<
        crate::driver::runtime::NativeRuntimePlan<
            crate::driver::runtime::NativeForeignAdapterRequest,
        >,
    >,
    cohort_entries: &[semantic_vocabulary::MachineId],
    observation: &crate::driver::observations::NativePipelineObservation,
) -> Result<EmittedCohortRealizationObject, Vec<Diagnostic>> {
    let (target, prepared_callbacks) = PreparedCallbackBodies::from_roster(roster)?;
    let requirements = prepare_installed_callbacks(&target.plan, &prepared_callbacks, None)?;
    let selections = target.plan.selections().clone();
    let architecture = target.plan.execution_plan().plan().target.architecture;
    let root_error = |error| match error {
        BodyEmissionError::Physical(error) => {
            selected_physical_pipeline_failed(&selections, architecture, error)
        }
        BodyEmissionError::Installation(reason) => {
            realization_error("installed handler stack", reason)
        }
        BodyEmissionError::Object(diagnostics) => diagnostics,
    };
    let physical = compile_body::stream_physical_body(
        target,
        None,
        requirements,
        retain_object_readback,
        observation,
    )
    .map_err(root_error)?;
    let private_bodies = prepared_callbacks.finish_physical()?;
    let native_target = physical.stage.program().frame.instructions.target;
    let mut max_known_stack_bytes = 0u64;
    let mut any_requires_host_stack = false;
    for &entry_id in cohort_entries {
        let demand = super::body_resources::plan(&physical, &private_bodies, Some(entry_id))?;
        max_known_stack_bytes = max_known_stack_bytes.max(demand.known_stack_bytes());
        any_requires_host_stack |= demand.requires_host_stack();
    }
    let shim_stack_overhead = if native_target == target::NativeTarget::windows_x64() {
        80
    } else if native_target == target::NativeTarget::windows_arm64() {
        48
    } else if native_target.object_format == target::ObjectFormat::MachO {
        16
    } else if native_target == target::NativeTarget::linux_x64() {
        8
    } else {
        0
    };
    let linux_stack = if native_target.object_format == target::ObjectFormat::Elf {
        Some(
            machine_code::hosted_entry::LinuxStack::plan(
                native_target,
                max_known_stack_bytes,
                shim_stack_overhead,
                any_requires_host_stack,
            )
            .ok_or_else(|| {
                realization_error(
                    "hosted cohort stack",
                    "Linux cohort stack requirement exceeds the supported mapping limit",
                )
            })?,
        )
    } else {
        None
    };
    let windows_imports = if native_target.object_format == target::ObjectFormat::Coff {
        Some(
            machine_code::hosted_entry::windows_cohort_import_program(native_target)
                .map_err(|reason| realization_error("hosted cohort imports", reason))?,
        )
    } else {
        None
    };
    let max_known_stack_bytes = max_known_stack_bytes
        .checked_add(shim_stack_overhead)
        .ok_or_else(|| {
            realization_error("hosted cohort stack", "cohort stack reserve overflows")
        })?;
    let cohort_dispatch = image_emission::HostedCohortDispatch {
        entries: cohort_entries.to_vec(),
        max_known_stack_bytes,
        linux_stack,
        windows_imports,
    };
    let handlers =
        super::callback_thunks::retained_handler_measurements(&physical, &private_bodies)?;
    let physical = physical.bind(&handlers, None)?;
    let private_bodies = private_bodies
        .into_iter()
        .map(|body| body.bind(&handlers))
        .collect::<Result<Vec<_>, _>>()?;
    let runtime_provisions = runtime_provisions.map(|runtime| {
        runtime.map_adapters(|request| {
            crate::driver::runtime::foreign_adapters::plan(request)
                .map(|planned| entry_planning::plan(entry_planning::ForeignAdapterBinding(planned)))
        })
    });
    let runtime_provisions = runtime_provisions
        .map(|runtime| runtime.map_adapters(crate::driver::runtime::foreign_adapters::encode));
    let runtime_provisions = runtime_provisions
        .map(|runtime| runtime.map_adapters(crate::driver::runtime::foreign_adapters::publish));
    let objects = BodyRoster {
        root: physical,
        private: private_bodies,
    }
    .try_map(
        |body| {
            compile_body::publish_streamed_body_with_index(body, pcc_index, observation)
                .map_err(root_error)
        },
        |body| body.publish_object(pcc_index),
    )?;
    let mut private_functions = Vec::with_capacity(objects.private.len());
    for body in objects.private {
        private_functions.push(body.object);
    }
    let object = publish_cohort_fragment_object(
        objects.root.projection,
        FragmentObjectPublicationRequest {
            runtime: runtime_provisions,
            physical_entry: None,
            hosted_entry: None,
            private_functions: &private_functions,
            foreign_export_entries: &[],
            retain_composition_source: true,
        },
    )?;
    Ok(EmittedCohortRealizationObject {
        object,
        cohort_dispatch,
    })
}

#[cfg(test)]
mod tests {
    use super::BodyRoster;
    use std::sync::Mutex;

    #[test]
    fn image_emission_waits_for_the_last_private_object() {
        let bodies = ["root", "callback", "installed handler"];
        for refused in [None, Some("installed handler")] {
            let events = Mutex::new(Vec::new());
            let construct = |body| {
                events.lock().unwrap().push(body);
                if refused == Some(body) {
                    Err(body)
                } else {
                    Ok(body)
                }
            };
            let result = BodyRoster {
                root: bodies[0],
                private: bodies[1..].to_vec(),
            }
            .try_map(construct, construct)
            .inspect(|_| events.lock().unwrap().push("image"));
            let mut expected = bodies.to_vec();
            match refused {
                Some(reason) => assert_eq!(result.err(), Some(reason)),
                None => {
                    let objects = result.unwrap();
                    assert_eq!(objects.root, bodies[0]);
                    assert_eq!(objects.private.as_slice(), &bodies[1..]);
                    expected.push("image");
                }
            }
            let mut events = events.into_inner().unwrap();
            assert_eq!(events.len(), expected.len());
            // Private callbacks may finish in either order. Both must finish
            // after the root and before the image can be published.
            events[1..bodies.len()].sort_unstable();
            expected[1..bodies.len()].sort_unstable();
            assert_eq!(events, expected);
        }
    }
}
