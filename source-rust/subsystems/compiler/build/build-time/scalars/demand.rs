// Discovers demanded scalar applications, validates their provider/import requirements, and computes topological execution order.
use psi_scalar_applications::{ScalarApplicationObservations, ScalarConditionSelection};
use semantic_vocabulary::{MachineId, ScalarApplicationId, ScalarType, ValueId};
use terminal_interpreter::{
    TerminalProgram, TerminalRuntimeSupplies, TerminalRuntimeSupplyRequest,
};
use terminal_psi::{ScalarApplication, ScalarRangeObservation};

pub(super) struct Job<'artifact, A> {
    pub application: ScalarApplicationId,
    pub execution: Execution<'artifact, A>,
    dependencies: Vec<ScalarApplicationId>, // Direct layout, scalar, and prerequisite applications that must finish first.
    pub results: Vec<(ValueId, ScalarType)>, // Entry-local results requested by scalar range conditions.
    pub additional_results: bool, // True when a later phase asks for new local results on an already-evaluated application.
}

pub(super) enum Execution<'artifact, A> {
    Layout,
    Entry {
        machine: MachineId,
        installation: TerminalRuntimeSupplies,
        // Imports the selected target executes for this entry; `None`
        // when the entry demands no import.
        realized_imports: Option<A>,
        prerequisites: psi_scalar_applications::ScalarEntryPrerequisites<'artifact>,
    },
}

pub(super) struct DiscoveredJobs<'artifact, A> {
    pub jobs: Vec<Job<'artifact, A>>,
    job_handles: JobHandles,
}

impl<A> DiscoveredJobs<'_, A> {
    pub(super) fn job_position(&self, application: ScalarApplicationId) -> Option<usize> {
        self.job_handles.position(application)
    }
}

// Discovery emits one job per demanded application, in first-demand order.
// We store 1-based job indices in `by_application` so 0 doubles as the unseen
// sentinel without a separate bitmap.
struct JobHandles {
    by_application: std::sync::Arc<[u32]>, // Indexed by `application.get() - 1`; 0 means not yet queued.
}

impl JobHandles {
    fn new(declaration_count: usize) -> Self {
        Self {
            by_application: std::sync::Arc::from(vec![0; declaration_count]),
        }
    }

    fn position(&self, application: ScalarApplicationId) -> Option<usize> {
        let slot = usize::try_from(application.get() - 1).ok()?;
        self.by_application
            .get(slot)?
            .checked_sub(1)
            .map(|index| index as usize)
    }

    fn extend_unique(
        &mut self,
        demanded: &mut Vec<ScalarApplicationId>,
        additions: impl IntoIterator<Item = ScalarApplicationId>,
    ) -> Result<(), String> {
        let by_application = std::sync::Arc::get_mut(&mut self.by_application)
            .expect("job handles table is uniquely owned");
        for application in additions {
            let Some(handle) = usize::try_from(application.get() - 1)
                .ok()
                .and_then(|slot| by_application.get_mut(slot))
            else {
                // Queue malformed requests in order for the declaration diagnostic.
                push_unique(demanded, application);
                continue;
            };
            if *handle == 0 {
                *handle = u32::try_from(demanded.len() + 1)
                    .map_err(|_| "scalar evaluation job table exceeds its index namespace")?;
                demanded.push(application);
            }
        }
        Ok(())
    }
}

pub(super) fn discover<'artifact, R: super::TargetImportRealizations>(
    program: &TerminalProgram<'_>,
    observations: &ScalarApplicationObservations<'artifact>,
    requested: &[ScalarApplicationId],
    conditions: &mut ScalarConditionSelection<'_>,
    import_realizations: Option<&R>,
) -> Result<DiscoveredJobs<'artifact, R::Admitted>, String> {
    use super::AdmittedImportRealizations as _;
    let declaration_count = observations
        .artifact()
        .module()
        .scalars
        .scalar_applications
        .declarations()
        .len();
    let mut demanded = Vec::new();
    let mut job_handles = JobHandles::new(declaration_count);
    job_handles.extend_unique(&mut demanded, requested.iter().copied())?;
    job_handles.extend_unique(&mut demanded, conditions.applications()?)?;
    let mut jobs = Vec::with_capacity(demanded.len());
    let mut discovered = 0;
    while discovered < demanded.len() {
        let batch_end = demanded.len();
        conditions.include_applications(&demanded[discovered..batch_end]);
        job_handles.extend_unique(&mut demanded, conditions.applications()?)?;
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
                    job_handles.extend_unique(&mut demanded, conditions.applications()?)?;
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
                        .execution_requirements(
                            terminal_interpreter::TerminalExecutionRequirementsRequest::installed(
                                &installation,
                            ),
                        )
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
                    job_handles
                        .extend_unique(&mut demanded, requirements.scalar_entry_conditions)?;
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
            job_handles.extend_unique(&mut demanded, dependencies.iter().copied())?;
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
    Ok(DiscoveredJobs { jobs, job_handles })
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

// Iterative three-color DFS over the discovered dependency graph. We distinguish
// prerequisite cycles from ordinary value cycles so precondition self-dependencies
// report their specific prerequisite reason.
pub(super) fn execution_order<A>(discovered: &DiscoveredJobs<'_, A>) -> Result<Vec<usize>, String> {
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

pub(super) fn retain_entry_results<A>(
    observations: &ScalarApplicationObservations<'_>,
    conditions: &ScalarConditionSelection<'_>,
    discovered: &mut DiscoveredJobs<'_, A>,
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roots_with_the_same_dependencies_complete_in_demand_order() {
        let mut job_handles = JobHandles::new(16);
        let mut demanded = Vec::new();
        job_handles
            .extend_unique(
                &mut demanded,
                (1..=16).map(|id| ScalarApplicationId::new(id).unwrap()),
            )
            .unwrap();
        let jobs = demanded
            .iter()
            .enumerate()
            .map(|(position, &application)| Job {
                application,
                execution: Execution::<crate::scalars::NoImportRealizations>::Layout,
                dependencies: if position < 8 {
                    demanded[8..].to_vec()
                } else {
                    Vec::new()
                },
                results: Vec::new(),
                additional_results: false,
            })
            .collect();
        let discovered = DiscoveredJobs { jobs, job_handles };
        assert_eq!(
            execution_order(&discovered).unwrap(),
            [8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7]
        );
    }

    #[test]
    fn job_handles_preserve_first_demand_across_batches() {
        let id = |value| ScalarApplicationId::new(value).unwrap();
        let mut handles = JobHandles::new(99);
        let mut demanded = Vec::new();
        handles
            .extend_unique(&mut demanded, [id(25), id(99), id(25)])
            .unwrap();
        handles
            .extend_unique(&mut demanded, [id(10), id(99), id(40)])
            .unwrap();
        assert_eq!(demanded, [id(25), id(99), id(10), id(40)]);
        for (position, &application) in demanded.iter().enumerate() {
            assert_eq!(handles.position(application), Some(position));
        }
        assert_eq!(handles.position(id(30)), None);
        assert_eq!(handles.position(id(100)), None);
        let unknown = id(u64::MAX);
        handles
            .extend_unique(&mut demanded, [unknown, unknown])
            .unwrap();
        assert_eq!(demanded[4..], [unknown]);
        assert_eq!(handles.position(unknown), None);
    }
}
