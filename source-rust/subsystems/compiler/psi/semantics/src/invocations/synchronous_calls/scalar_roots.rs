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
        use std::borrow::Cow;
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
            let providers: Cow<'_, [(semantic_vocabulary::BoundaryMachineId, MachineId)]> =
                if let Some((boundary, entry)) = self.entry_bridge {
                    let mut merged = self.boundary_calls.clone();
                    match merged.binary_search_by_key(&boundary, |(id, _)| *id) {
                        Ok(index) => merged[index].1 = entry,
                        Err(index) => merged.insert(index, (boundary, entry)),
                    }
                    Cow::Owned(merged)
                } else {
                    Cow::Borrowed(&self.boundary_calls)
                };
            proof_providers = proof_provider_edges(scope, providers.iter().copied())?;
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
                                    TargetMachineCallable::Boundary(boundary) => {
                                        self.boundary_callee(boundary)?
                                    }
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

#[cfg(test)]
mod tests {
    use super::*;
    use numerics::integer_bounds::IntegerBoundStep;
    use proof_applications::ProofApplicationMachine;
    use semantic_vocabulary::{
        BoundaryCompletion, BoundaryMachineId, BoundaryRequirementKind, OperationId,
        ScalarConditionRole, ScalarType,
    };
    use terminal_psi::{
        BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
        NominalDeclarationIdentity, Operation, OperationKind, OperationResult,
        ProofCallableAssociation, ProofDeclarationId, ProofScopeDeclaration,
        ScalarConditionSubject, ScalarRangeObservation, ScalarRangeRequirement,
        TerminalIdentityIndex, TerminalIdentityTableBuilder, TerminalModule,
    };

    fn boundary_decl(id: u64, identity: TerminalIdentityIndex) -> BoundaryMachineDeclaration {
        BoundaryMachineDeclaration {
            id: BoundaryMachineId::new(id).unwrap(),
            declaration: None,
            numeric_intrinsic: None,
            role: BoundaryDeclarationRole::Callable,
            kind: BoundaryRequirementKind::Machine,
            completion: BoundaryCompletion::NormalReturn,
            unconditional_termination: false,
            identity,
            owner: NominalDeclarationIdentity::new(identity),
            attachment: None,
            parameter_order: Vec::new(),
            scalar_parameters: Vec::new(),
            crash_routes: Vec::new(),
            structural_parameters: Vec::new(),
            result: BoundaryMachineResult::Unit,
            result_reference_regions: Vec::new(),
            result_lifetimes: None,
            requires: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service: None,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
        }
    }

    #[test]
    fn scalar_evaluation_roots_follows_entry_bridge_into_proof_conditions() {
        let mut identities = TerminalIdentityTableBuilder::default();
        let req_name = identities.intern("bridge-req");

        let root_id = MachineId::new(1).unwrap();
        let bridge_body = MachineId::new(2).unwrap();
        let conditioned_target = MachineId::new(3).unwrap();
        let shadowed_body = MachineId::new(4).unwrap();
        let boundary = BoundaryMachineId::new(1).unwrap();

        let mut module = TerminalModule::for_entry(root_id);
        module.identities = identities.build();
        module.interfaces.boundary_machines = vec![boundary_decl(1, req_name)];

        let app1 = module
            .scalars
            .scalar_applications
            .insert(ScalarApplication::Evaluate {
                entry: TargetMachineCallable::Boundary(boundary),
                scalar_type: ScalarType::Boolean,
            })
            .unwrap();
        let app2 = module
            .scalars
            .scalar_applications
            .insert(ScalarApplication::Evaluate {
                entry: TargetMachineCallable::Machine(conditioned_target),
                scalar_type: ScalarType::Boolean,
            })
            .unwrap();

        module.machines = vec![
            crate::module_analyses::tests::machine(
                1,
                vec![Operation::unsuspended(
                    OperationId::new(1).unwrap(),
                    OperationResult::Unit,
                    OperationKind::ReadScalarApplication { application: app1 },
                )],
            ),
            crate::module_analyses::tests::machine(2, Vec::new()),
            crate::module_analyses::tests::machine(3, Vec::new()),
            crate::module_analyses::tests::machine(4, Vec::new()),
        ];

        let scope = &mut module.scalars.scalar_applications.proof_scope;
        for _ in 1..=5 {
            scope
                .declarations
                .insert(ProofScopeDeclaration::Nominal(req_name));
        }
        for ordinal in [1u32, 2, 3, 4] {
            scope.plan.machines.insert(ProofApplicationMachine {
                machine: ProofDeclarationId(ordinal),
                product_selected: true,
                ..Default::default()
            });
        }
        scope.callables.insert(ProofCallableAssociation::Callable {
            declaration: ProofDeclarationId(1),
            callable: TargetMachineCallable::Machine(root_id),
        });
        scope.callables.insert(ProofCallableAssociation::Callable {
            declaration: ProofDeclarationId(2),
            callable: TargetMachineCallable::Machine(bridge_body),
        });
        scope.callables.insert(ProofCallableAssociation::Callable {
            declaration: ProofDeclarationId(3),
            callable: TargetMachineCallable::Machine(conditioned_target),
        });
        scope.callables.insert(ProofCallableAssociation::Callable {
            declaration: ProofDeclarationId(4),
            callable: TargetMachineCallable::Machine(shadowed_body),
        });
        scope.callables.insert(ProofCallableAssociation::Callable {
            declaration: ProofDeclarationId(5),
            callable: TargetMachineCallable::Boundary(boundary),
        });

        module
            .scalars
            .scalar_applications
            .conditions
            .retain_range(
                ScalarConditionSubject::Declaration(ProofDeclarationId(2)),
                ScalarConditionRole::Prerequisite,
                ScalarRangeRequirement::AddressModel,
                vec![IntegerBoundStep::Observation(
                    ScalarRangeObservation::Application(app2),
                )],
            )
            .unwrap();

        // Bridge alone (without `boundary_calls`) must resolve `boundary` into `bridge_body`
        // and discover `conditioned_target` from `bridge_body`'s proof condition.
        let bridge_only =
            SynchronousCallGraph::new(&module, Some((boundary, bridge_body))).unwrap();
        let roots = bridge_only
            .scalar_evaluation_roots(&[root_id], None)
            .unwrap();
        assert_eq!(
            roots,
            vec![
                TargetMachineCallable::Machine(conditioned_target),
                TargetMachineCallable::Boundary(boundary),
            ]
        );

        // When both `entry_bridge` and `boundary_calls` name `boundary`, `entry_bridge` wins.
        let bridge_overrides = SynchronousCallGraph::new(&module, Some((boundary, bridge_body)))
            .unwrap()
            .with_boundary_calls([(boundary, shadowed_body)])
            .unwrap();
        let roots = bridge_overrides
            .scalar_evaluation_roots(&[root_id], None)
            .unwrap();
        assert_eq!(
            roots,
            vec![
                TargetMachineCallable::Machine(conditioned_target),
                TargetMachineCallable::Boundary(boundary),
            ]
        );
    }
}
