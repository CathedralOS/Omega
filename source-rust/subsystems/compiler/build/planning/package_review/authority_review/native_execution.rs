//! Report operations that load native images or enter foreign code distinctly,
//! retaining package ownership and call paths for each operation.
use super::super::input::PolicySource;
use diagnostics::Diagnostic;
use language_core::core_vocabulary::{CoreVocabulary, UnsafeAtom};
use review_evidence::record::PackageReviewNominalIdentity;
use semantic_vocabulary::{
    BoundaryMachineId, MachineId, ServiceId, TargetMachineCallable as Callable,
};
use std::collections::VecDeque;
use terminal_semantics::callable_values::{
    CallableBoundaryImplementation, reachable_callable_invocations,
};

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ReviewedNativeExecution {
    pub operations: Vec<ReviewedNativeExecutionOperation>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReviewedNativeExecutionOperation {
    pub callable: PackageReviewNominalIdentity,
    pub loads_native_image: bool,
    pub executes_foreign_code: bool,
    pub call_paths: Vec<Vec<PackageReviewNominalIdentity>>,
}

pub(in crate::planning::package_review) struct NativeExecutionInventory {
    pub report: ReviewedNativeExecution,
    pub services: Vec<ServiceId>,
}

impl PolicySource<'_> {
    pub(in crate::planning::package_review) fn native_execution(
        &self,
        inputs: &package_compilation::PackageCompilationInputs,
        selected: &compiler::SelectedProviderResult,
    ) -> Result<NativeExecutionInventory, Vec<Diagnostic>> {
        let package = inputs.root();
        let accepted = self.accepted();
        let typed = accepted.source();
        let module = accepted.module();
        let elaboration = accepted.closure().elaboration();

        let mut load_identities: Vec<String> = Vec::new();
        let mut foreign_identities: Vec<String> = Vec::new();
        for (id, row) in typed.service_reaches.all_definitions() {
            match typed.core_vocabulary(row.symbol) {
                Some(CoreVocabulary::NativeImageLoadService) => {
                    if let Some(identity) = typed.service_reach_application_identity(id) {
                        load_identities.push(identity);
                    }
                }
                Some(CoreVocabulary::UnsafeAtom(UnsafeAtom::ForeignCodeExecution)) => {
                    if let Some(identity) = typed.service_reach_application_identity(id) {
                        foreign_identities.push(identity);
                    } else if let Some(service) = module
                        .retained_core_unsafe_service(UnsafeAtom::ForeignCodeExecution)
                        .map_err(|reason| {
                            vec![Diagnostic::error(reason).with_refusal_kind(
                                diagnostics::BuildRefusalKind::PackageReviewInvalid,
                            )]
                        })?
                        && let Some(identity) = module.identities.text(service.identity)
                    {
                        foreign_identities.push(identity.to_owned());
                    }
                }
                _ => {}
            }
        }
        load_identities.sort_unstable();
        load_identities.dedup();
        foreign_identities.sort_unstable();
        foreign_identities.dedup();

        let mut load_services: Vec<ServiceId> = Vec::new();
        let mut foreign_services: Vec<ServiceId> = Vec::new();
        for row in &module.interfaces.services {
            let Some(identity) = module.identities.text(row.identity) else {
                continue;
            };
            if load_identities
                .binary_search_by(|entry| entry.as_str().cmp(identity))
                .is_ok()
            {
                load_services.push(row.id);
            }
            if foreign_identities
                .binary_search_by(|entry| entry.as_str().cmp(identity))
                .is_ok()
            {
                foreign_services.push(row.id);
            }
        }
        load_services.sort_unstable();
        foreign_services.sort_unstable();

        if load_services.is_empty() && foreign_services.is_empty() {
            return Ok(NativeExecutionInventory {
                report: ReviewedNativeExecution::default(),
                services: Vec::new(),
            });
        }

        let mut matched: Vec<(BoundaryMachineId, symbols::SymbolHandle, bool, bool)> = Vec::new();
        let mut cited_services = Vec::new();
        for (boundary, symbol) in elaboration.boundaries.iter() {
            let declaration = module.boundary_machine(boundary).ok_or_else(|| {
                vec![
                    Diagnostic::error("package review lost a checked boundary")
                        .with_refusal_kind(diagnostics::BuildRefusalKind::PackageReviewInvalid),
                ]
            })?;
            let mut loads = false;
            let mut foreign = false;
            for &service in &declaration.published_service_ceiling {
                if load_services.binary_search(&service).is_ok() {
                    loads = true;
                    cited_services.push(service);
                }
                if foreign_services.binary_search(&service).is_ok() {
                    foreign = true;
                    cited_services.push(service);
                }
            }
            if loads || foreign {
                matched.push((boundary, *symbol, loads, foreign));
            }
        }
        if matched.is_empty() {
            return Ok(NativeExecutionInventory {
                report: ReviewedNativeExecution::default(),
                services: Vec::new(),
            });
        }

        let call_paths_by_boundary =
            collect_boundary_call_paths(self, selected, package, &matched)?;
        let mut operations = Vec::new();
        for (index, (_, symbol, loads_native_image, executes_foreign_code)) in
            matched.into_iter().enumerate()
        {
            let call_paths = call_paths_by_boundary[index].clone();
            if !call_paths.is_empty() || self.owns(symbol, package)? {
                operations.push(ReviewedNativeExecutionOperation {
                    callable: self.nominal(symbol)?,
                    loads_native_image,
                    executes_foreign_code,
                    call_paths,
                });
            }
        }
        operations.sort_by(|left, right| left.callable.cmp(&right.callable));
        cited_services.sort_unstable();
        cited_services.dedup();
        Ok(NativeExecutionInventory {
            report: ReviewedNativeExecution { operations },
            services: cited_services,
        })
    }
}

fn collect_boundary_call_paths(
    input: &PolicySource<'_>,
    selected: &compiler::SelectedProviderResult,
    package: semantic_vocabulary::PackageKeyIdentity,
    targets: &[(BoundaryMachineId, symbols::SymbolHandle, bool, bool)],
) -> Result<Vec<Vec<Vec<PackageReviewNominalIdentity>>>, Vec<Diagnostic>> {
    let accepted = input.accepted();
    let module = accepted.module();
    let elaboration = accepted.closure().elaboration();

    let mut implementations = Vec::new();
    let mut provider_edges: Vec<(BoundaryMachineId, MachineId)> = Vec::new();
    if let Some(review) = selected.package_review() {
        for reviewed in review.provider_candidates.as_ref().map_err(Clone::clone)? {
            for &(boundary, machine) in &reviewed.candidates {
                implementations.push(CallableBoundaryImplementation { boundary, machine });
                provider_edges.push((boundary, machine));
            }
        }
    }
    implementations.sort_by_key(|row| (row.boundary, row.machine));
    implementations.dedup_by_key(|row| (row.boundary, row.machine));

    let mut roots: Vec<MachineId> = Vec::new();
    if let Some(Callable::Machine(entry)) = module.entry {
        roots.push(entry);
    }
    for (machine, symbol) in elaboration.machines.iter() {
        if input.owns(*symbol, package)? {
            let is_public = input
                .typed()
                .machines()
                .iter()
                .any(|m| m.symbol == *symbol && m.is_public);
            if is_public {
                roots.push(machine);
            }
        }
    }
    roots.sort_unstable();
    roots.dedup();
    if roots.is_empty() {
        return Ok(vec![Vec::new(); targets.len()]);
    }

    let analyses = terminal_semantics::ModuleAnalyses::new(module).map_err(|reason| {
        vec![
            Diagnostic::error(reason.to_string())
                .with_refusal_kind(diagnostics::BuildRefusalKind::PackageReviewInvalid),
        ]
    })?;
    let program = analyses
        .bound_callable_values(&implementations)
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::BuildRefusalKind::PackageReviewInvalid),
            ]
        })?;
    let reached =
        reachable_callable_invocations(&program, roots.iter().copied()).map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::BuildRefusalKind::PackageReviewInvalid),
            ]
        })?;

    let mut edges: Vec<(Callable, Callable)> = Vec::new();
    for row in &reached.invocations {
        let caller = Callable::Machine(row.caller);
        let source = if let Some(id) = row.invocation.boundary {
            let boundary = Callable::Boundary(id);
            edges.push((caller, boundary));
            boundary
        } else {
            caller
        };
        for &machine in &row.selected_machines {
            edges.push((source, Callable::Machine(machine)));
        }
    }
    for (boundary, machine) in provider_edges {
        edges.push((Callable::Boundary(boundary), Callable::Machine(machine)));
    }
    edges.sort_unstable();
    edges.dedup();

    let mut max_machine: usize = 0;
    let mut max_boundary: usize = 0;
    let mut track = |callable: Callable| match callable {
        Callable::Machine(id) => max_machine = max_machine.max(id.get() as usize + 1),
        Callable::Boundary(id) => max_boundary = max_boundary.max(id.get() as usize + 1),
    };
    for &root in &roots {
        track(Callable::Machine(root));
    }
    for &(boundary, _, _, _) in targets {
        track(Callable::Boundary(boundary));
    }
    for &(from, to) in &edges {
        track(from);
        track(to);
    }
    let total_nodes = max_machine + max_boundary;
    let node_index = |callable: Callable| -> usize {
        match callable {
            Callable::Machine(id) => id.get() as usize,
            Callable::Boundary(id) => max_machine + id.get() as usize,
        }
    };

    let mut result = vec![Vec::new(); targets.len()];
    let mut visited_gen: Vec<u32> = vec![0; total_nodes];
    let mut parent: Vec<Option<Callable>> = vec![None; total_nodes];
    let mut queue = VecDeque::new();
    let mut generation: u32 = 0;

    for root in roots {
        generation = generation.wrapping_add(1);
        if generation == 0 {
            visited_gen.fill(0);
            generation = 1;
        }
        queue.clear();
        let start = Callable::Machine(root);
        let start_idx = node_index(start);
        visited_gen[start_idx] = generation;
        parent[start_idx] = None;
        queue.push_back(start);
        while let Some(node) = queue.pop_front() {
            if let Callable::Boundary(boundary) = node
                && let Some(slot) = targets.iter().position(|(id, _, _, _)| *id == boundary)
            {
                let mut raw = Vec::new();
                let mut cursor = Some(node);
                while let Some(step) = cursor {
                    raw.push(step);
                    cursor = parent[node_index(step)];
                }
                raw.reverse();
                let mut named = Vec::with_capacity(raw.len());
                for step in raw {
                    let symbol = match step {
                        Callable::Machine(id) => elaboration.machines.get(id),
                        Callable::Boundary(id) => elaboration.boundaries.get(id),
                    }
                    .ok_or_else(|| {
                        vec![
                            Diagnostic::error(
                                "package review lost a callable on a native execution path",
                            )
                            .with_refusal_kind(diagnostics::BuildRefusalKind::PackageReviewInvalid),
                        ]
                    })?;
                    named.push(input.nominal(*symbol)?);
                }
                result[slot].push(named);
            }
            let edge_start = edges.partition_point(|&(from, _)| from < node);
            for &(from, next) in &edges[edge_start..] {
                if from != node {
                    break;
                }
                let next_idx = node_index(next);
                if visited_gen[next_idx] != generation {
                    visited_gen[next_idx] = generation;
                    parent[next_idx] = Some(node);
                    queue.push_back(next);
                }
            }
        }
    }
    for paths in &mut result {
        paths.sort();
        paths.dedup();
    }
    Ok(result)
}
