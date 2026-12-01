//! Report operations that load native images or enter foreign code distinctly,
//! retaining package ownership and call paths for each operation.
use super::super::input::PolicySource;
use diagnostics::Diagnostic;
use language_core::core_vocabulary::{CoreVocabulary, UnsafeAtom};
use review_evidence::record::PackageReviewNominalIdentity;
use semantic_vocabulary::{
    BoundaryMachineId, MachineId, ServiceId, TargetMachineCallable as Callable,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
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

        let mut load_identities = BTreeSet::new();
        let mut foreign_identities = BTreeSet::new();
        for (id, row) in typed.service_reaches.all_definitions() {
            match typed.core_vocabulary(row.symbol) {
                Some(CoreVocabulary::NativeImageLoadService) => {
                    if let Some(identity) = typed.service_reach_application_identity(id) {
                        load_identities.insert(identity);
                    }
                }
                Some(CoreVocabulary::UnsafeAtom(UnsafeAtom::ForeignCodeExecution)) => {
                    if let Some(identity) = typed.service_reach_application_identity(id) {
                        foreign_identities.insert(identity);
                    } else if let Some(service) = module
                        .retained_core_unsafe_service(UnsafeAtom::ForeignCodeExecution)
                        .map_err(|reason| {
                            vec![Diagnostic::error(reason).with_refusal_kind(
                                diagnostics::BuildRefusalKind::PackageReviewInvalid,
                            )]
                        })?
                        && let Some(identity) = module.identities.text(service.identity)
                    {
                        foreign_identities.insert(identity.to_owned());
                    }
                }
                _ => {}
            }
        }

        let mut load_services: Vec<ServiceId> = Vec::new();
        let mut foreign_services: Vec<ServiceId> = Vec::new();
        for row in &module.interfaces.services {
            let Some(identity) = module.identities.text(row.identity) else {
                continue;
            };
            if load_identities.contains(identity) {
                load_services.push(row.id);
            }
            if foreign_identities.contains(identity) {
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

    let mut edges: BTreeMap<Callable, BTreeSet<Callable>> = BTreeMap::new();
    for row in &reached.invocations {
        let caller = Callable::Machine(row.caller);
        let source = if let Some(id) = row.invocation.boundary {
            let boundary = Callable::Boundary(id);
            edges.entry(caller).or_default().insert(boundary);
            boundary
        } else {
            caller
        };
        for &machine in &row.selected_machines {
            edges
                .entry(source)
                .or_default()
                .insert(Callable::Machine(machine));
        }
    }
    for (boundary, machine) in provider_edges {
        edges
            .entry(Callable::Boundary(boundary))
            .or_default()
            .insert(Callable::Machine(machine));
    }

    let mut result = vec![Vec::new(); targets.len()];

    for root in roots {
        let start = Callable::Machine(root);
        let mut parent: BTreeMap<Callable, Option<Callable>> = BTreeMap::new();
        let mut queue = VecDeque::new();
        parent.insert(start, None);
        queue.push_back(start);
        while let Some(node) = queue.pop_front() {
            if let Callable::Boundary(boundary) = node
                && let Some(slot) = targets.iter().position(|(id, _, _, _)| *id == boundary)
            {
                let mut raw = Vec::new();
                let mut cursor = Some(node);
                while let Some(step) = cursor {
                    raw.push(step);
                    cursor = parent.get(&step).copied().flatten();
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
            if let Some(nexts) = edges.get(&node) {
                for &next in nexts {
                    if let std::collections::btree_map::Entry::Vacant(slot) = parent.entry(next) {
                        slot.insert(Some(node));
                        queue.push_back(next);
                    }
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
