// Collects reached service and installation-bound requirements from a synchronous call closure and validates resolved provider ceilings.

use super::{SynchronousCallGraph, VisitedCallables};
use arena::IdSet;
use semantic_vocabulary::{BoundaryMachineId, MachineId, ServiceId};
use std::borrow::Cow;
use terminal_psi::{ExternalReach, TargetMachineCallable};

impl SynchronousCallGraph<'_> {
    /// Describe the services of the ordinary call closure while its
    /// installation-bound calls still name their exact requirements.
    pub fn service_reach_from(
        &self,
        root: MachineId,
        installation_requirements: &[BoundaryMachineId],
    ) -> Result<terminal_psi::TerminalRootServiceReach, String> {
        let installation_requirements = if installation_requirements.is_sorted() {
            Cow::Borrowed(installation_requirements)
        } else {
            let mut sorted = installation_requirements.to_vec();
            sorted.sort_unstable();
            Cow::Owned(sorted)
        };
        let closure = self.visit_callables_stopping_at(
            [TargetMachineCallable::Machine(root)],
            &mut VisitedCallables::default(),
            &installation_requirements,
            None,
        )?;
        let mut concrete_seen = IdSet::<ServiceId>::new();
        let mut expanded_ancestors = IdSet::<ServiceId>::new();
        let mut concrete = Vec::new();
        let mut push_service = |service: ServiceId| {
            if concrete_seen.insert(service) {
                concrete.push(service);
            }
        };
        let mut installation_dependencies = Vec::new();
        for body in closure.machines {
            for &service in body.declared_service_reach.iter().flatten() {
                push_service(service);
            }
            for operation in body.operations() {
                for service in
                    crate::storage::native_borrows::required_services(self.module, operation)?
                {
                    push_service(service);
                }
                if let Some(ExternalReach::InstructionService(Some(service))) =
                    operation.kind.external_reach()
                {
                    let mut pending = vec![service];
                    while let Some(current) = pending.pop() {
                        if !expanded_ancestors.insert(current) {
                            continue;
                        }
                        let row = self.module.service(current).ok_or_else(|| {
                            format!("service reach lost instruction service {current:?}")
                        })?;
                        push_service(current);
                        pending.extend_from_slice(&row.parents);
                    }
                }
            }
        }
        for called in closure.boundaries {
            let required = self
                .module
                .boundary_machine(called)
                .ok_or_else(|| format!("service reach lost boundary {called:?}"))?;
            if installation_requirements.binary_search(&called).is_ok() {
                if !required.service_reach_is_installation_bound {
                    return Err("installation reach names a fixed requirement".into());
                }
                installation_dependencies.push(terminal_psi::InstallationReachDependency {
                    requirement_identity: required.identity,
                    upper_bound: required.published_service_ceiling.clone(),
                });
            } else if required.service_reach_is_installation_bound {
                if self.boundary_callee(called)?.is_none() {
                    return Err("installation reach has no checked selected provider".into());
                }
            } else {
                for &service in &required.published_service_ceiling {
                    push_service(service);
                }
            }
        }
        concrete.sort_unstable();
        installation_dependencies.sort_unstable_by_key(|row| row.requirement_identity);
        if installation_dependencies
            .windows(2)
            .any(|pair| pair[0].requirement_identity == pair[1].requirement_identity)
        {
            return Err("installation reach repeats an exact requirement identity".into());
        }
        Ok(terminal_psi::TerminalRootServiceReach {
            concrete,
            installation_dependencies,
        })
    }

    /// Check the actual selected rows before executing this installed root.
    /// Symbolic child rows are resolved once in dependency order; an absent
    /// child or cycle cannot establish a parent's finite bound.
    pub fn validate_installed_service_reach(&self, root: MachineId) -> Result<(), String> {
        use graphs::reach::{ReachResolutionError, ReachRow, resolve};
        let closure = self.from_root(root)?;
        let mut required = Vec::new();
        for id in &closure.boundaries {
            let boundary = self
                .module
                .boundary_machine(*id)
                .ok_or("installed reach lost a boundary declaration")?;
            if boundary.service_reach_is_installation_bound {
                required.push(boundary);
            }
        }
        if required.is_empty() {
            return Ok(());
        }
        let mut positions = required
            .iter()
            .enumerate()
            .map(|(position, boundary)| (boundary.identity, position))
            .collect::<Vec<_>>();
        positions.sort_unstable();
        if positions.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err("installed reach has competing exact requirement identities".into());
        }
        let requirements = self.module.installation_reach_requirements();
        let mut rows = Vec::with_capacity(required.len());
        for boundary in &required {
            let selected = self
                .boundary_callee(boundary.id)?
                .ok_or("installation reach has no checked selected provider")?;
            let reach = self.service_reach_from(selected, &requirements)?;
            let dependencies = reach
                .installation_dependencies
                .iter()
                .map(|dependency| {
                    positions
                        .binary_search_by_key(&dependency.requirement_identity, |row| row.0)
                        .ok()
                        .map(|position| positions[position].1)
                })
                .collect();
            rows.push(ReachRow {
                fixed: reach.concrete,
                dependencies,
            });
        }
        let resolved = resolve(rows).map_err(|error| match error {
            ReachResolutionError::Unresolved(pending) => {
                let identities = pending
                    .iter()
                    .map(|(position, _)| {
                        self.module
                            .identities
                            .text(required[*position].identity)
                            .unwrap_or("<absent requirement identity>")
                    })
                    .collect::<Vec<_>>();
                format!(
                    "selected installation retains unresolved or cyclic reach rows: {}",
                    identities.join(", ")
                )
            }
            ReachResolutionError::InvalidDependency { row, dependency } => {
                format!("installed reach row {row} has invalid dependency {dependency}")
            }
        })?;
        for (boundary, row) in required.iter().zip(resolved) {
            if boundary
                .published_service_ceiling
                .windows(2)
                .any(|pair| pair[0] >= pair[1])
            {
                let identity = self
                    .module
                    .identities
                    .text(boundary.identity)
                    .ok_or("installed reach lost its exact requirement identity")?;
                return Err(format!(
                    "installation reach ceiling for `{identity}` is not canonical"
                ));
            }
            if row.iter().any(|service| {
                boundary
                    .published_service_ceiling
                    .binary_search(service)
                    .is_err()
            }) {
                let identity = self
                    .module
                    .identities
                    .text(boundary.identity)
                    .ok_or("installed reach lost its exact requirement identity")?;
                return Err(format!(
                    "installation reach resolution for `{identity}` exceeds its published upper bound"
                ));
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use language_core::descriptor_tables::{SegmentRegister, SegmentReload};
    use language_core::inline_assembly::AsmGlobalDescriptorTableOperation;
    use semantic_vocabulary::{
        BoundaryCompletion, BoundaryRequirementKind, OperationId, PlaceId, ValueId,
    };
    use terminal_psi::{
        BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
        NominalDeclarationIdentity, Operation, OperationKind, OperationResult, ServiceDeclaration,
        StructuralAccess, StructuralArgument, TerminalIdentityIndex, TerminalIdentityTableBuilder,
        TerminalModule,
    };

    fn service_decl(
        id: u64,
        identity: TerminalIdentityIndex,
        parents: &[u64],
    ) -> ServiceDeclaration {
        ServiceDeclaration {
            id: ServiceId::new(id).unwrap(),
            identity,
            parents: parents
                .iter()
                .map(|&parent| ServiceId::new(parent).unwrap())
                .collect(),
        }
    }

    fn installation_boundary(
        id: u64,
        identity: TerminalIdentityIndex,
        ceiling: Vec<ServiceId>,
    ) -> BoundaryMachineDeclaration {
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
            service_reach_is_installation_bound: true,
            owning_service: None,
            published_service_ceiling: ceiling,
            published_synchronous_entries: Vec::new(),
        }
    }

    #[test]
    fn service_reach_from_collects_all_instruction_services_and_transitive_parents() {
        let mut identities = TerminalIdentityTableBuilder::default();
        let grandparent_name = identities.intern("grandparent");
        let parent_name = identities.intern("parent");
        let child_name = identities.intern("child");
        let extra_names: [_; 4] = std::array::from_fn(|i| identities.intern(&format!("svc-{i}")));

        let grandparent = ServiceId::new(1).unwrap();
        let parent = ServiceId::new(2).unwrap();
        let child = ServiceId::new(3).unwrap();
        let svc4 = ServiceId::new(4).unwrap();
        let svc5 = ServiceId::new(5).unwrap();
        let svc6 = ServiceId::new(6).unwrap();
        let svc7 = ServiceId::new(7).unwrap();

        let place = PlaceId::new(1).unwrap();
        let argument = StructuralArgument::whole(place, StructuralAccess::SharedBorrow);
        let value = ValueId::new(1).unwrap();
        let operations = vec![
            Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Unit,
                OperationKind::ReadTaskRegister { service: child },
            ),
            Operation::unsuspended(
                OperationId::new(2).unwrap(),
                OperationResult::Unit,
                OperationKind::ActivateTaskRegister {
                    service: svc4,
                    entries: 1,
                    gdt: argument.clone(),
                    task_state: argument.clone(),
                    selector: value,
                    scratch: argument.clone(),
                },
            ),
            Operation::unsuspended(
                OperationId::new(3).unwrap(),
                OperationResult::Unit,
                OperationKind::ReloadSegmentDescriptors {
                    service: svc5,
                    entries: 1,
                    kind: SegmentReload::Code,
                    gdt: argument.clone(),
                    selector: value,
                    scratch: argument.clone(),
                },
            ),
            Operation::unsuspended(
                OperationId::new(4).unwrap(),
                OperationResult::Unit,
                OperationKind::ReadSegmentSelector {
                    service: svc6,
                    register: SegmentRegister::Code,
                },
            ),
            Operation::unsuspended(
                OperationId::new(5).unwrap(),
                OperationResult::Unit,
                OperationKind::GlobalDescriptorTable {
                    service: svc7,
                    operation: AsmGlobalDescriptorTableOperation::Store,
                    source: argument,
                },
            ),
        ];

        let mut machine = crate::module_analyses::tests::machine(1, operations);
        // Pre-seeding `child` in `declared_service_reach` must not skip expanding its ancestors.
        machine.contract.declared_service_reach = Some(vec![child]);
        let mut module = TerminalModule::for_entry(machine.id);
        module.identities = identities.build();
        module.interfaces.services = vec![
            service_decl(1, grandparent_name, &[]),
            service_decl(2, parent_name, &[1]),
            service_decl(3, child_name, &[2]),
            service_decl(4, extra_names[0], &[]),
            service_decl(5, extra_names[1], &[]),
            service_decl(6, extra_names[2], &[]),
            service_decl(7, extra_names[3], &[]),
        ];
        module.machines.push(machine);

        let graph = SynchronousCallGraph::new(&module).unwrap();
        let reach = graph
            .service_reach_from(MachineId::new(1).unwrap(), &[])
            .unwrap();
        assert_eq!(
            reach.concrete,
            vec![grandparent, parent, child, svc4, svc5, svc6, svc7]
        );
    }

    #[test]
    fn service_reach_from_refuses_absent_instruction_service_ancestor() {
        let mut identities = TerminalIdentityTableBuilder::default();
        let parent_name = identities.intern("parent");
        let child_name = identities.intern("child");
        let child = ServiceId::new(3).unwrap();
        let machine = crate::module_analyses::tests::machine(
            1,
            vec![Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Unit,
                OperationKind::ReadTaskRegister { service: child },
            )],
        );
        let mut module = TerminalModule::for_entry(machine.id);
        module.identities = identities.build();
        module.interfaces.services = vec![
            service_decl(2, parent_name, &[99]),
            service_decl(3, child_name, &[2]),
        ];
        module.machines.push(machine);

        let graph = SynchronousCallGraph::new(&module).unwrap();
        let error = graph
            .service_reach_from(MachineId::new(1).unwrap(), &[])
            .unwrap_err();
        assert!(error.contains("lost instruction service"), "{error}");
    }

    #[test]
    fn service_reach_from_accepts_unsorted_installation_requirements() {
        let mut identities = TerminalIdentityTableBuilder::default();
        let first_name = identities.intern("first-req");
        let second_name = identities.intern("second-req");
        let first = BoundaryMachineId::new(1).unwrap();
        let second = BoundaryMachineId::new(2).unwrap();

        let root = crate::module_analyses::tests::machine(
            1,
            vec![
                Operation::unsuspended(
                    OperationId::new(1).unwrap(),
                    OperationResult::Unit,
                    OperationKind::BoundaryCall {
                        boundary: first,
                        arguments: Vec::new().into(),
                        structural_arguments: Vec::new().into(),
                        completion_receipts: Vec::new().into(),
                        requirement_obligations: Vec::new().into(),
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(2).unwrap(),
                    OperationResult::Unit,
                    OperationKind::BoundaryCall {
                        boundary: second,
                        arguments: Vec::new().into(),
                        structural_arguments: Vec::new().into(),
                        completion_receipts: Vec::new().into(),
                        requirement_obligations: Vec::new().into(),
                    },
                ),
            ],
        );
        let provider_one = crate::module_analyses::tests::machine(2, Vec::new());
        let provider_two = crate::module_analyses::tests::machine(3, Vec::new());

        let mut module = TerminalModule::for_entry(root.id);
        module.identities = identities.build();
        module.interfaces.boundary_machines = vec![
            installation_boundary(1, first_name, Vec::new()),
            installation_boundary(2, second_name, Vec::new()),
        ];
        module.machines = vec![root, provider_one, provider_two];

        let graph = SynchronousCallGraph::new(&module)
            .unwrap()
            .with_boundary_calls([
                (first, MachineId::new(2).unwrap()),
                (second, MachineId::new(3).unwrap()),
            ])
            .unwrap();
        let reach = graph
            .service_reach_from(MachineId::new(1).unwrap(), &[second, first])
            .unwrap();
        assert_eq!(reach.installation_dependencies.len(), 2);
        assert_eq!(
            reach.installation_dependencies[0].requirement_identity,
            first_name
        );
        assert_eq!(
            reach.installation_dependencies[1].requirement_identity,
            second_name
        );
    }

    #[test]
    fn validate_installed_service_reach_enforces_transitive_instruction_services_and_canonical_ceiling()
     {
        let mut identities = TerminalIdentityTableBuilder::default();
        let grandparent_name = identities.intern("grandparent");
        let parent_name = identities.intern("parent");
        let child_name = identities.intern("child");
        let req_name = identities.intern("req");

        let grandparent = ServiceId::new(1).unwrap();
        let parent = ServiceId::new(2).unwrap();
        let child = ServiceId::new(3).unwrap();
        let boundary = BoundaryMachineId::new(1).unwrap();

        let root = crate::module_analyses::tests::machine(
            1,
            vec![Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Unit,
                OperationKind::BoundaryCall {
                    boundary,
                    arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    completion_receipts: Vec::new().into(),
                    requirement_obligations: Vec::new().into(),
                },
            )],
        );
        let provider = crate::module_analyses::tests::machine(
            2,
            vec![Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Unit,
                OperationKind::ReadTaskRegister { service: child },
            )],
        );

        let identity_table = identities.build();
        let build_module = |ceiling: Vec<ServiceId>| {
            let mut module = TerminalModule::for_entry(root.id);
            module.identities = identity_table.clone();
            module.interfaces.services = vec![
                service_decl(1, grandparent_name, &[]),
                service_decl(2, parent_name, &[1]),
                service_decl(3, child_name, &[2]),
            ];
            module.interfaces.boundary_machines = vec![installation_boundary(1, req_name, ceiling)];
            module.machines = vec![root.clone(), provider.clone()];
            module
        };

        // Omitting the transitive grandparent exceeds the ceiling.
        let missing_grandparent = build_module(vec![parent, child]);
        let graph = SynchronousCallGraph::new(&missing_grandparent)
            .unwrap()
            .with_boundary_calls([(boundary, provider.id)])
            .unwrap();
        let error = graph.validate_installed_service_reach(root.id).unwrap_err();
        assert!(
            error.contains("exceeds its published upper bound"),
            "{error}"
        );

        // Non-canonical (unsorted) ceiling is rejected even when containing all services.
        let unsorted_ceiling = build_module(vec![child, grandparent, parent]);
        let graph = SynchronousCallGraph::new(&unsorted_ceiling)
            .unwrap()
            .with_boundary_calls([(boundary, provider.id)])
            .unwrap();
        let error = graph.validate_installed_service_reach(root.id).unwrap_err();
        assert!(error.contains("is not canonical"), "{error}");

        // Canonical ceiling containing child + parent + grandparent succeeds.
        let valid = build_module(vec![grandparent, parent, child]);
        let graph = SynchronousCallGraph::new(&valid)
            .unwrap()
            .with_boundary_calls([(boundary, provider.id)])
            .unwrap();
        assert!(graph.validate_installed_service_reach(root.id).is_ok());
    }
}
