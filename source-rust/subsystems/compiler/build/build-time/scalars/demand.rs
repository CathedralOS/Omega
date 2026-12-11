use psi_scalar_applications::{ScalarApplicationObservations, ScalarConditionSelection};
use semantic_vocabulary::{MachineId, ScalarApplicationId, ScalarType, ValueId};
use terminal_interpreter::{
    TerminalProgram, TerminalRuntimeSupplies, TerminalRuntimeSupplyRequest,
};
use terminal_psi::{ScalarApplication, ScalarRangeObservation};

pub(super) struct Job<'artifact> {
    pub application: ScalarApplicationId,
    pub execution: Execution<'artifact>,
    dependencies: Vec<ScalarApplicationId>,
    pub results: Vec<(ValueId, ScalarType)>,
    pub additional_results: bool,
}

pub(super) enum Execution<'artifact> {
    Layout,
    Entry {
        machine: MachineId,
        installation: TerminalRuntimeSupplies,
        // Imports the selected target executes for this entry; `None`
        // when the entry demands no import.
        realized_imports: Option<Box<dyn super::AdmittedImportRealizations>>,
        prerequisites: psi_scalar_applications::ScalarEntryPrerequisites<'artifact>,
    },
}

pub(super) struct DiscoveredJobs<'artifact> {
    pub jobs: Vec<Job<'artifact>>,
    job_slots: Vec<u32>,
}

impl DiscoveredJobs<'_> {
    pub(super) fn job_position(&self, application: ScalarApplicationId) -> Option<usize> {
        let slot = usize::try_from(application.get().checked_sub(1)?).ok()?;
        let position = *self.job_slots.get(slot)?;
        (position != u32::MAX).then_some(position as usize)
    }
}

struct SeenApplications {
    dense: Vec<bool>,
    overflow: Vec<ScalarApplicationId>,
}

impl SeenApplications {
    fn new(declaration_count: usize) -> Self {
        Self {
            dense: vec![false; declaration_count],
            overflow: Vec::new(),
        }
    }

    fn extend_unique(
        &mut self,
        target: &mut Vec<ScalarApplicationId>,
        additions: impl IntoIterator<Item = ScalarApplicationId>,
    ) {
        for addition in additions {
            let is_new = match usize::try_from(addition.get() - 1)
                .ok()
                .and_then(|slot| self.dense.get_mut(slot))
            {
                Some(slot_seen) => {
                    if *slot_seen {
                        false
                    } else {
                        *slot_seen = true;
                        true
                    }
                }
                None => {
                    if self.overflow.contains(&addition) {
                        false
                    } else {
                        self.overflow.push(addition);
                        true
                    }
                }
            };
            if is_new {
                target.push(addition);
            }
        }
    }
}

pub(super) fn discover<'artifact>(
    program: &TerminalProgram<'_>,
    observations: &ScalarApplicationObservations<'artifact>,
    requested: &[ScalarApplicationId],
    conditions: &mut ScalarConditionSelection<'_>,
    import_realizations: Option<&dyn super::TargetImportRealizations>,
) -> Result<DiscoveredJobs<'artifact>, String> {
    let declaration_count = observations
        .artifact()
        .module()
        .scalars
        .scalar_applications
        .declarations()
        .len();
    let mut demanded = Vec::new();
    let mut seen = SeenApplications::new(declaration_count);
    seen.extend_unique(&mut demanded, requested.iter().copied());
    seen.extend_unique(&mut demanded, conditions.applications()?);
    let mut jobs = Vec::new();
    let mut job_slots = vec![u32::MAX; declaration_count];
    let mut discovered = 0;
    while discovered < demanded.len() {
        let batch_end = demanded.len();
        conditions.include_applications(&demanded[discovered..batch_end]);
        seen.extend_unique(&mut demanded, conditions.applications()?);
        for position in discovered..batch_end {
            let application = demanded[position];
            let declaration = observations
                .artifact()
                .module()
                .scalars
                .scalar_applications
                .declaration(application)
                .ok_or("scalar evaluation dependency is absent")?;
            let (execution, dependencies) = match declaration {
                ScalarApplication::Missing => {
                    return Err("scalar evaluation dependency is absent".into());
                }
                ScalarApplication::LayoutObservation { .. } => (
                    Execution::Layout,
                    observations.layout_dependencies(application)?,
                ),
                ScalarApplication::Evaluate { entry, .. } => {
                    let machine = observations.entry(application)?;
                    conditions.include_evaluation_entry(machine)?;
                    seen.extend_unique(&mut demanded, conditions.applications()?);
                    let installation = program
                        .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
                            native_code_layouts: None,
                            entry: Some(*entry),
                            installation: Some(observations.providers()),
                            target_machines: observations.targets(),
                            target_layouts: observations.layouts(),
                            host_imports: &[],
                            external_completions: &[],
                            x86_flags: None,
                            memory_ordering: None,
                        })
                        .map_err(|error| format!("scalar evaluation supplies: {error:?}"))?;
                    let requirements = program
                        .execution_requirements(Some(&installation))
                        .map_err(|error| format!("scalar evaluation dependencies: {error:?}"))?;
                    // A constant may reach an operation its target
                    // executes without a checked body, such as a
                    // canonical float operation. Only the target's owner
                    // knows which those are, so we ask it for exactly the
                    // imports this entry demands and refuse the rest.
                    let realized_imports = match import_realizations {
                        Some(realizations) if !requirements.imports.is_empty() => {
                            Some(realizations.admit(&requirements.imports)?)
                        }
                        _ => None,
                    };
                    let has_unrealized = requirements.imports.iter().any(|boundary| {
                        realized_imports
                            .as_ref()
                            .is_none_or(|realized| !realized.realizes(*boundary))
                    });
                    if !requirements.missing_providers.is_empty() || has_unrealized {
                        let unrealized = requirements
                            .imports
                            .iter()
                            .copied()
                            .filter(|boundary| {
                                realized_imports
                                    .as_ref()
                                    .is_none_or(|realized| !realized.realizes(*boundary))
                            })
                            .collect::<Vec<_>>();
                        let module = observations.artifact().module();
                        let names = |boundaries: &[_]| boundary_names(module, boundaries);
                        return Err(format!(
                            "cannot evaluate constant scalar; missing providers: [{}]; operations unsupported on target `{}` during constant evaluation: [{}]",
                            names(&requirements.missing_providers),
                            observations.target().unwrap_or("<unscoped>"),
                            names(&unrealized),
                        ));
                    }
                    if !requirements.external_completions.is_empty() {
                        return Err(
                            "scalar evaluation needs an unavailable external completion".into()
                        );
                    }
                    seen.extend_unique(&mut demanded, requirements.scalar_entry_conditions);
                    let prerequisites = psi_scalar_applications::ScalarEntryPrerequisites::prepare(
                        observations,
                        application,
                    )?;
                    let prerequisite_applications = prerequisites.applications()?;
                    (
                        Execution::Entry {
                            machine,
                            installation,
                            realized_imports,
                            prerequisites,
                        },
                        {
                            let mut dependencies = requirements.scalar_applications;
                            extend_unique(&mut dependencies, prerequisite_applications);
                            dependencies
                        },
                    )
                }
            };
            seen.extend_unique(&mut demanded, dependencies.iter().copied());
            let job_position = u32::try_from(jobs.len())
                .map_err(|_| "scalar evaluation job table exceeds its index namespace")?;
            if let Ok(slot) = usize::try_from(application.get() - 1)
                && let Some(entry_slot) = job_slots.get_mut(slot)
            {
                *entry_slot = job_position;
            }
            jobs.push(Job {
                application,
                execution,
                dependencies,
                results: Vec::new(),
                additional_results: false,
            });
        }
        discovered = batch_end;
    }
    Ok(DiscoveredJobs { jobs, job_slots })
}

// A diagnostic names an operation by its callable identity, which is what
// the author can find in source; the slot number is only a fallback.
fn boundary_names(
    module: &terminal_psi::TerminalModule,
    boundaries: &[semantic_vocabulary::BoundaryMachineId],
) -> String {
    use std::fmt::Write;
    let mut out = String::new();
    for (index, boundary) in boundaries.iter().enumerate() {
        if index > 0 {
            out.push_str(", ");
        }
        match terminal_psi::find_boundary_machine(&module.interfaces.boundary_machines, *boundary)
            .and_then(|declaration| module.identities.text(declaration.identity))
            .filter(|identity| !identity.is_empty())
        {
            Some(identity) => {
                let _ = write!(&mut out, "`{identity}`");
            }
            None => {
                let _ = write!(&mut out, "{boundary:?}");
            }
        }
    }
    out
}

pub(super) fn execution_order(discovered: &DiscoveredJobs) -> Result<Vec<usize>, String> {
    let jobs = &discovered.jobs;
    if jobs.is_empty() {
        return Ok(Vec::new());
    }
    if jobs.len() == 1 && jobs[0].dependencies.is_empty() {
        return Ok(vec![0]);
    }
    const UNVISITED: u8 = 0;
    const VISITING: u8 = 1;
    const COMPLETED: u8 = 2;

    let mut state = vec![UNVISITED; jobs.len()];
    let mut order = Vec::with_capacity(jobs.len());
    let mut pending = Vec::new();
    for root in 0..jobs.len() {
        if state[root] == COMPLETED {
            continue;
        }
        state[root] = VISITING;
        pending.push((root, 0usize));
        while let Some((position, next_dependency)) = pending.last_mut() {
            let position = *position;
            if *next_dependency == jobs[position].dependencies.len() {
                state[position] = COMPLETED;
                order.push(position);
                pending.pop();
                continue;
            }
            let dependency = jobs[position].dependencies[*next_dependency];
            *next_dependency += 1;
            let dependency_position = discovered
                .job_position(dependency)
                .ok_or("scalar execution dependency was not discovered")?;
            if state[dependency_position] == VISITING {
                let reason = match &jobs[position].execution {
                    Execution::Entry { prerequisites, .. } => {
                        prerequisites.dependency_reason(dependency)?
                    }
                    Execution::Layout => None,
                };
                if let Some(reason) = reason {
                    return Err(format!(
                        "constant evaluation cannot prove its own precondition ({reason}): dependency cycle at {}",
                        dependency.get()
                    ));
                }
                return Err(format!(
                    "A constant calculation depends on its own unfinished result; scalar evaluation has a dependency cycle at application {}",
                    dependency.get()
                ));
            }
            if state[dependency_position] == UNVISITED {
                state[dependency_position] = VISITING;
                pending.push((dependency_position, 0));
            }
        }
    }
    Ok(order)
}

pub(super) fn retain_entry_results(
    observations: &ScalarApplicationObservations<'_>,
    conditions: &ScalarConditionSelection<'_>,
    discovered: &mut DiscoveredJobs,
) -> Result<(), String> {
    for observation in conditions.observations()? {
        let ScalarRangeObservation::EntryResult {
            application,
            machine,
            result,
            scalar_type,
        } = observation
        else {
            continue;
        };
        let job_position = discovered
            .job_position(*application)
            .ok_or("scalar condition entry was not discovered")?;
        let job = &mut discovered.jobs[job_position];
        if !matches!(&job.execution, Execution::Entry { machine: entry, .. } if entry == machine) {
            return Err("scalar condition names another evaluation root".into());
        }
        if observations.value(*application)?.is_some()
            && let Err(reason) =
                observations.entry_result(*application, *machine, *result, *scalar_type)
        {
            if observations.extends_completed_application(*application) {
                // A later phase can ask for an additional local result. That
                // expanded output request needs a real, separately charged
                // execution; an identical completed request never runs again.
                job.additional_results = true;
            } else {
                return Err(reason);
            }
        }
        push_unique(&mut job.results, (*result, *scalar_type));
    }
    Ok(())
}
fn extend_unique<T: PartialEq>(target: &mut Vec<T>, additions: impl IntoIterator<Item = T>) {
    for addition in additions {
        push_unique(target, addition);
    }
}
fn push_unique<T: PartialEq>(target: &mut Vec<T>, addition: T) {
    if !target.contains(&addition) {
        target.push(addition);
    }
}
