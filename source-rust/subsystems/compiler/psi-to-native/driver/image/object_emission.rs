// Close physical callback/handler plans and installation requirements before
// encoding the root or any private body. Optimized physical references decide
// membership; merely available callbacks do not become emission roots.

use super::callback_thunks::{PreparedCallbackBodies, prepare_installed_callbacks};
use super::selected_physical_pipeline_failed;
use crate::driver::compile_body::{self, BodyEmissionError};
use diagnostics::Diagnostic;
use native_artifact::{
    FragmentObjectPublicationRequest, PublishedFragmentObject, publish_fragment_object,
};
use provider_admission::realization_error;
use published_object_verification::NativeStageReplay;
use target_bound_proposal::ValidatedNativeProgramEntrySettlement;

pub(crate) struct EmittedRealizationObject {
    pub stage_replay: NativeStageReplay,
    pub physical_originals: native_artifact::NativePhysicalOriginals,
    pub object: PublishedFragmentObject,
}

/// The root and the closed private roster advance together. The next stage
/// receives its input only after every body in the current stage succeeds.
struct BodyRoster<Root, Private> {
    root: Root,
    private: Vec<Private>,
}

impl<Root, Private: Send> BodyRoster<Root, Private> {
    fn try_map<NextRoot, NextPrivate: Send, Error: Send>(
        self,
        root: impl FnOnce(Root) -> Result<NextRoot, Error>,
        private: impl Fn(Private) -> Result<NextPrivate, Error> + Send + Sync,
    ) -> Result<BodyRoster<NextRoot, NextPrivate>, Error> {
        let root = root(self.root)?;
        let private = if worker_budget::current_workers() > 1 && self.private.len() > 1 {
            use rayon::prelude::*;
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

pub(crate) fn emit_realization_object(
    roster: super::plan_callables::PlannedProgramBodies<'_>,
    program_entry: Option<&ValidatedNativeProgramEntrySettlement>,
    runtime_provisions: Option<
        crate::driver::runtime::NativeRuntimePlan<
            crate::driver::runtime::NativeForeignAdapterRequest,
        >,
    >,
    is_shared_library: bool,
    observation: &crate::driver::observations::NativePipelineObservation,
) -> Result<EmittedRealizationObject, Vec<Diagnostic>> {
    let (target, prepared_callbacks) = PreparedCallbackBodies::from_roster(roster)?;
    let physical_root = program_entry
        .filter(|entry| entry.source().target_slot().owner == target::TargetProfile::UefiX64)
        .and_then(|entry| {
            entry.physical_entry_machine().map(|adapter| {
                installation_conditions::InstalledPhysicalStackRoot {
                    semantic_entry: entry.checked_entry().terminal_entry(),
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
    let physical = compile_body::prepare_physical_body(target, None, requirements, observation)
        .map_err(root_error)?;
    let private_bodies = prepared_callbacks.finish_physical()?;
    let hosted_entry = if !is_shared_library
        && entry_planning::HostedProgramEntryRequest::is_needed(
            &physical.stage.program().frame,
            &physical.stage.facts().semantic.program,
            program_entry.map(|entry| entry.source().target_slot().owner),
        ) {
        let demand = super::body_resources::plan(&physical, &private_bodies)?;
        let program = &physical.stage.program().frame.instructions;
        let receiver = program_entry
            .map(|entry| {
                entry.admit_hosted_receiver(
                    program.target,
                    program.contracts.profile(),
                    &physical.stage.facts().semantic.admission,
                    physical
                        .stage
                        .facts()
                        .semantic
                        .program
                        .functions
                        .iter()
                        .find(|function| function.machine == program.entry),
                    program.contracts.function_abi(program.entry),
                )
            })
            .transpose()
            .map_err(|error| vec![error])?;
        Some(
            entry_planning::plan(entry_planning::HostedProgramEntryPlanning(
                entry_planning::HostedProgramEntryRequest {
                    frame: &physical.stage.program().frame,
                    program: &physical.stage.facts().semantic.program,
                    receiver,
                    demand,
                },
            ))
            .map_err(|error| vec![error])?,
        )
    } else {
        None
    };
    let physical_entry = program_entry
        .filter(|entry| entry.source().target_slot().owner == target::TargetProfile::UefiX64)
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
            let calling = entry.physical_calling_plan().ok_or_else(|| {
                realization_error("physical program entry", "missing physical calling plan")
            })?;
            let contract = entry
                .storage_entry()
                .and_then(|storage| storage.physical_contract())
                .ok_or_else(|| {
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
                    selection: entry
                        .admit_physical_entry(&physical.stage.facts().semantic.admission)
                        .map_err(|reason| realization_error("physical image entry", reason))?,
                    installations: physical.stage.installations().for_entry_planning(),
                    private_entries: &private_entries,
                    physical: calling.plan(),
                    contract,
                    demand: super::body_resources::plan(&physical, &private_bodies)?,
                },
            ))
            .map_err(|error| vec![error])
        })
        .transpose()?;
    let handlers =
        super::callback_thunks::retained_handler_measurements(&physical, &private_bodies)?;
    let root_instructions = observation.timings.is_enabled().then(|| {
        physical
            .stage
            .program()
            .frame
            .instructions
            .instruction_count()
    });
    let physical = observation.timings.measure_counted(
        artifacts::compile_timings::StageMeta::new("Native binding", "PreparedRoot", "BoundRoot"),
        || physical.bind(&handlers, physical_root),
        |result| {
            let input = root_instructions.unwrap_or(0);
            match result {
                Ok(bound) => artifacts::compile_timings::BoundaryCounts::new(
                    input,
                    "machine_instructions",
                    bound.stage.program().frame.instructions.instruction_count(),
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
        .map(native_encoding::encode)
        .transpose()
        .map_err(|error| vec![error])?;
    let physical_entry = physical_entry
        .map(native_encoding::encode)
        .transpose()
        .map_err(|error| vec![error])?;
    let runtime_provisions = runtime_provisions
        .map(|runtime| runtime.map_adapters(crate::driver::runtime::foreign_adapters::place));
    let hosted_entry = hosted_entry
        .map(placement::resolve)
        .transpose()
        .map_err(|error| vec![error])?;
    let physical_entry = physical_entry
        .map(placement::resolve)
        .transpose()
        .map_err(|error| vec![error])?;
    let runtime_provisions = runtime_provisions
        .map(|runtime| runtime.map_adapters(crate::driver::runtime::foreign_adapters::construct));
    let hosted_entry = hosted_entry.map(object_file::publish);
    let physical_entry = physical_entry.map(object_file::publish);
    // Pipeline encode -> layout -> object construction per body so only one body's
    // encoding, resolved layout, and placed fragments stay live at a time.
    let objects = BodyRoster {
        root: physical,
        private: private_bodies,
    }
    .try_map(
        |body| {
            let encoded =
                compile_body::encode_physical_body(body, observation).map_err(root_error)?;
            let laid_out =
                compile_body::layout_encoded_body(encoded, observation).map_err(root_error)?;
            let text_bytes = observation
                .timings
                .is_enabled()
                .then(|| laid_out.text_byte_count());
            observation.timings.measure_counted(
                artifacts::compile_timings::StageMeta::new(
                    "Native 14",
                    "PlacedFunctions",
                    "BodyObjects",
                ),
                || compile_body::construct_body_object(laid_out).map_err(root_error),
                |result| {
                    let input = text_bytes.unwrap_or(0);
                    match result {
                        Ok(object) => artifacts::compile_timings::BoundaryCounts::new(
                            input,
                            "emitted_bytes",
                            object.projection.object().emitted_byte_count(),
                            "emitted_bytes",
                        ),
                        Err(_) => artifacts::compile_timings::BoundaryCounts::input(
                            input,
                            "emitted_bytes",
                        ),
                    }
                },
            )
        },
        |body| {
            let encoded = body.encode()?;
            let laid_out = encoded.layout()?;
            let text_bytes = observation
                .timings
                .is_enabled()
                .then(|| laid_out.text_byte_count());
            observation.timings.measure_counted(
                artifacts::compile_timings::StageMeta::new(
                    "Native 14",
                    "PlacedFunctions",
                    "BodyObjects",
                ),
                || laid_out.construct_object(),
                |result| {
                    let input = text_bytes.unwrap_or(0);
                    match result {
                        Ok(object) => artifacts::compile_timings::BoundaryCounts::new(
                            input,
                            "emitted_bytes",
                            object.object.body.emitted_byte_count(),
                            "emitted_bytes",
                        ),
                        Err(_) => artifacts::compile_timings::BoundaryCounts::input(
                            input,
                            "emitted_bytes",
                        ),
                    }
                },
            )
        },
    )?;
    let mut private_functions = Vec::with_capacity(objects.private.len());
    let mut private_originals = Vec::with_capacity(objects.private.len());
    let mut private_replays = Vec::new();
    for body in objects.private {
        if let Some(inputs) = body.stage_originals {
            private_replays.push((body.object.identity, inputs));
        }
        private_originals.push((body.object.identity, body.physical_original));
        private_functions.push(body.object);
    }
    let physical_originals = native_artifact::NativePhysicalOriginals::new(private_originals)
        .map_err(|reason| realization_error("private physical originals", reason))?;
    let body_object_count = (1 + private_functions.len()) as u64;
    let object = observation.timings.measure_counted(
        artifacts::compile_timings::StageMeta::new("Native 15", "BodyObjects", "FragmentObject"),
        || {
            publish_fragment_object(
                objects.root.projection,
                FragmentObjectPublicationRequest {
                    runtime: runtime_provisions,
                    program_entry,
                    physical_entry,
                    hosted_entry,
                    private_functions: &private_functions,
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
    let stage_replay = NativeStageReplay::from_bodies(objects.root.originals, private_replays)
        .map_err(|error| vec![error])?;
    Ok(EmittedRealizationObject {
        stage_replay,
        physical_originals,
        object,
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
