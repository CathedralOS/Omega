// Discovers compiler scalar-evaluation roots by jointly closing synchronous calls, proof declarations, and by-value storage types.

use super::{SynchronousCallGraph, VisitedCallables, scalar_conditions::ScalarConditionDemand};
use crate::scalar_conditions::{invocation_declarations, proof_provider_edges};
use arena::IdSet;
use semantic_vocabulary::{MachineId, ScalarApplicationId};
use terminal_psi::{ScalarApplication, TargetMachineCallable};

impl SynchronousCallGraph<'_> {
    /// Find compiler evaluation roots in the selected Product closure. Layout
    /// observations and ordinary storage use the same by-value type graph, and
    /// proof-only observations use the same condition selector as evaluation.
    pub fn scalar_evaluation_roots(
        &self,
        roots: &[MachineId],
        target: Option<&str>,
    ) -> Result<Vec<TargetMachineCallable>, String> {
        let module = self.module;
        let selected = &self.boundary_calls;
        use std::collections::VecDeque;
        use terminal_psi::{ArrayExtent, OperationKind, StructuralTypeShape};

        if module.scalars.scalar_applications.declarations().is_empty() {
            return Ok(Vec::new());
        }
        let scope = &module.scalars.scalar_applications.proof_scope;
        let conditions = &module.scalars.scalar_applications.conditions;
        let mut condition_demand = ScalarConditionDemand::new(conditions)?;
        let has_invocation_conditions = condition_demand.has_invocation_conditions();
        let mut proof_entries = Vec::new();
        let mut proof_providers = Vec::new();
        if has_invocation_conditions {
            proof_providers = proof_provider_edges(scope, selected.iter().copied())?;
            proof_entries.reserve(roots.len());
            for &root in roots {
                proof_entries.push(
                    scope
                        .callable_declaration(TargetMachineCallable::Machine(root))
                        .ok_or("scalar demand root has no checked proof declaration")?,
                );
            }
        }
        let mut pending = VecDeque::new();
        let mut current_applications = VecDeque::new();
        let mut discovered = IdSet::<ScalarApplicationId>::new();
        let enqueue = |pending: &mut VecDeque<_>,
                       discovered: &mut IdSet<ScalarApplicationId>,
                       application| {
            if discovered.insert(application) {
                pending.push_back(application);
            }
        };
        condition_demand.include_module(|application| {
            enqueue(&mut pending, &mut discovered, application);
        })?;
        let mut selected_proof_machines = Vec::<bool>::new();
        let applications = scope.applications();
        let _ = target;
        let mut proof_walk = has_invocation_conditions
            .then(|| applications.invocation_machines_walk(&proof_providers));
        let mut callable_roots = roots
            .iter()
            .copied()
            .map(TargetMachineCallable::Machine)
            .collect::<Vec<_>>();
        let mut evaluated_seen = VisitedCallables::default();
        let mut evaluated = Vec::new();
        let mut visited_callables = VisitedCallables::default();
        let storage =
            crate::storage::type_graph::StorageTypeGraph::new(module.types.structural_types.iter())
                .map_err(|error| format!("scalar demand storage declarations: {error:?}"))?;
        let mut storage = storage.reachability();
        let mut storage_roots = Vec::new();
        loop {
            if !proof_entries.is_empty()
                && let Some(walk) = proof_walk.as_mut()
            {
                let machines = walk(&proof_entries);
                let declarations = invocation_declarations(scope, &proof_entries, &machines);
                proof_entries.clear();
                condition_demand.include_invocation(&machines, &declarations, |application| {
                    enqueue(&mut pending, &mut discovered, application);
                })?;
                for &declaration in &machines {
                    let slot = declaration.0 as usize;
                    if slot >= selected_proof_machines.len() {
                        selected_proof_machines.resize(slot + 1, false);
                    }
                    selected_proof_machines[slot] = true;
                }
            }
            if !callable_roots.is_empty() {
                storage_roots.clear();
                for machine in self
                    .visit_callables(std::mem::take(&mut callable_roots), &mut visited_callables)?
                    .machines
                {
                    storage_roots.extend(
                        machine
                            .structural_parameters
                            .iter()
                            .map(|parameter| parameter.structural_type),
                    );
                    storage_roots.extend(
                        machine
                            .block_structural_parameters()
                            .map(|parameter| parameter.structural_type),
                    );
                    storage_roots.extend(
                        machine
                            .structural_places
                            .iter()
                            .filter_map(|place| place.kind.produced_structural_type()),
                    );
                    storage_roots.extend(
                        machine
                            .result
                            .structural()
                            .map(|result| result.structural_type),
                    );
                    for operation in machine.operations() {
                        if let OperationKind::ReadScalarApplication { application } = operation.kind
                        {
                            enqueue(&mut pending, &mut discovered, application);
                        }
                        storage_roots.extend(
                            operation
                                .result
                                .structural()
                                .map(|result| result.structural_type),
                        );
                    }
                }
                storage
                    .visit(storage_roots.iter().copied(), |declaration| {
                        if let StructuralTypeShape::FixedArray {
                            length: ArrayExtent::Application(application),
                            ..
                        } = declaration.shape
                        {
                            enqueue(&mut pending, &mut discovered, application);
                        }
                    })
                    .map_err(|error| format!("scalar demand storage closure: {error:?}"))?;
            }
            std::mem::swap(&mut current_applications, &mut pending);
            if current_applications.is_empty() {
                break;
            }
            while let Some(application) = current_applications.pop_front() {
                condition_demand.include_application(application, |dependency| {
                    enqueue(&mut pending, &mut discovered, dependency);
                })?;
                match module
                    .scalars
                    .scalar_applications
                    .declaration(application)
                    .copied()
                {
                    Some(ScalarApplication::LayoutObservation { subject, .. }) => storage
                        .visit([subject], |declaration| {
                            if let StructuralTypeShape::FixedArray {
                                length: ArrayExtent::Application(application),
                                ..
                            } = declaration.shape
                            {
                                enqueue(&mut pending, &mut discovered, application);
                            }
                        })
                        .map_err(|error| format!("scalar demand storage closure: {error:?}"))?,
                    Some(ScalarApplication::Evaluate { entry, .. }) => {
                        if evaluated_seen.insert(entry) {
                            evaluated.push(entry);
                            callable_roots.push(entry);
                            if has_invocation_conditions {
                                let machine = match entry {
                                    TargetMachineCallable::Machine(machine) => Some(machine),
                                    TargetMachineCallable::Boundary(boundary) => selected
                                        .binary_search_by_key(&boundary, |(boundary, _)| *boundary)
                                        .ok()
                                        .map(|index| selected[index].1),
                                };
                                if let Some(machine) = machine {
                                    let declaration = scope
                                        .callable_declaration(TargetMachineCallable::Machine(
                                            machine,
                                        ))
                                        .ok_or(
                                            "scalar evaluation entry has no checked proof declaration",
                                        )?;
                                    if !selected_proof_machines
                                        .get(declaration.0 as usize)
                                        .copied()
                                        .unwrap_or(false)
                                    {
                                        proof_entries.push(declaration);
                                    }
                                }
                            }
                        }
                    }
                    _ => return Err("scalar demand names no retained declaration".into()),
                }
            }
        }
        evaluated.sort_unstable();
        Ok(evaluated)
    }
}
