// Support module for behavior-exclusions: walks the pre-optimization semantic
// call and boundary closure under selected provider plans, keeping prohibited
// behaviors distinct from retained-evidence gaps.

use crate::{BehaviorExclusion, BehaviorExclusionReceipt, BehaviorExclusions};
use diagnostics::Diagnostic;
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, InvocationSite, MachineId, OperationId, ScalarType, ServiceId,
};
use std::collections::VecDeque;
use terminal_psi::{
    OperationKind, ProviderCandidateConformance, TerminalModule, UnoptimizedBehaviorOperation,
    UnoptimizedMachineBehavior,
};

/// Verified exclusion receipt supplied by an independently compiled component
/// export for one exact boundary slot in the receiving consumer module.
#[derive(Clone, Copy)]
pub struct VerifiedComponentBoundaryExclusion<'a> {
    pub boundary: BoundaryMachineId,
    pub supplier_module: &'a TerminalModule,
    pub receipt: &'a BehaviorExclusionReceipt,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProhibitedSite {
    CrashTerminator {
        block: BlockId,
    },
    BoundaryCall {
        block: BlockId,
        site: InvocationSite,
        boundary: BoundaryMachineId,
    },
    CheckedInstruction {
        block: BlockId,
        operation: OperationId,
    },
}

impl ProhibitedSite {
    pub fn describe(&self, module: &terminal_psi::TerminalModule) -> String {
        match self {
            ProhibitedSite::CrashTerminator { block } => {
                format!("crash terminator in block {block}")
            }
            ProhibitedSite::BoundaryCall {
                block,
                site,
                boundary,
            } => {
                let identity = terminal_psi::find_boundary_machine(
                    &module.interfaces.boundary_machines,
                    *boundary,
                )
                .map(|declaration| {
                    module
                        .identities
                        .text(declaration.identity)
                        .unwrap_or("<undeclared boundary>")
                })
                .unwrap_or("<undeclared boundary>");
                match site {
                    semantic_vocabulary::InvocationSite::Operation(operation) => format!(
                        "call to boundary `{identity}` (block {block}, operation {operation})"
                    ),
                    semantic_vocabulary::InvocationSite::ExternalCompletion(edge) => format!(
                        "external completion to boundary `{identity}` (block {block}, edge {edge})"
                    ),
                    semantic_vocabulary::InvocationSite::InvokeNoNormal(edge) => {
                        format!("invocation of boundary `{identity}` (block {block}, edge {edge})")
                    }
                    semantic_vocabulary::InvocationSite::Cleanup {
                        edge,
                        action_ordinal,
                    } => {
                        format!(
                            "cleanup invocation of boundary `{identity}` (block {block}, edge {edge}, action {action_ordinal})"
                        )
                    }
                }
            }
            ProhibitedSite::CheckedInstruction { block, operation } => {
                format!("checked instruction (block {block}, operation {operation})")
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProhibitedBehavior {
    pub exclusion: BehaviorExclusion,
    pub entry: MachineId,
    pub machine: MachineId,
    pub site: ProhibitedSite,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvidenceGapKind {
    UnknownCallee(MachineId),
    UnknownBoundary(BoundaryMachineId),
    UnknownBoundaryService(BoundaryMachineId),
    ProviderRealization {
        boundary: BoundaryMachineId,
        target: std::sync::Arc<str>,
        reason: std::sync::Arc<str>,
    },
    UnknownEntry,
    MissingUnoptimizedBehavior(MachineId),
}

impl EvidenceGapKind {
    pub fn describe(&self) -> String {
        match self {
            EvidenceGapKind::UnknownCallee(callee) => {
                format!("call target machine {callee} is not retained in the module")
            }
            EvidenceGapKind::UnknownBoundary(boundary) => {
                format!("boundary {boundary} has no retained declaration")
            }
            EvidenceGapKind::UnknownBoundaryService(boundary) => {
                format!("invoked trait requirement {boundary} has no retained service owner")
            }
            EvidenceGapKind::UnknownEntry => {
                "the selected entry is not retained in the module".to_owned()
            }
            EvidenceGapKind::MissingUnoptimizedBehavior(machine) => {
                format!("machine {machine} has no retained unoptimized semantic operations")
            }
            EvidenceGapKind::ProviderRealization {
                boundary,
                target,
                reason,
            } => {
                format!(
                    "boundary {boundary} has incomplete provider evidence for deployment `{target}`: {reason}"
                )
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EvidenceGap {
    pub entry: MachineId,
    pub machine: MachineId,
    pub block: Option<BlockId>,
    pub operation: Option<OperationId>,
    pub kind: EvidenceGapKind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BehaviorExclusionVerdict {
    Satisfied,
    Prohibited,
    InsufficientEvidence,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct BehaviorExclusionReport {
    pub prohibited: Vec<ProhibitedBehavior>,
    pub gaps: Vec<EvidenceGap>,
}

impl BehaviorExclusionReport {
    pub fn verdict(&self) -> BehaviorExclusionVerdict {
        if !self.prohibited.is_empty() {
            BehaviorExclusionVerdict::Prohibited
        } else if !self.gaps.is_empty() {
            BehaviorExclusionVerdict::InsufficientEvidence
        } else {
            BehaviorExclusionVerdict::Satisfied
        }
    }
}

impl BehaviorExclusions {
    pub fn has_semantic_exclusions(&self) -> bool {
        !self.crash_causes().is_empty()
            || !self.services().is_empty()
            || !self.absent_service_identities().is_empty()
    }

    /// Check every admitted machine, including dynamically reached private
    /// entries. Without that roster a clean whole module is sufficient evidence.
    pub fn validate_semantic_scope(
        &self,
        module: &TerminalModule,
        entry: MachineId,
        selected_machines: Option<&[MachineId]>,
        providers: &build_providers::selections::SelectedProviderPlanFacts,
        deployment_target: &str,
    ) -> Result<(), Vec<Diagnostic>> {
        self.validate_semantic_scope_with_components(
            module,
            entry,
            selected_machines,
            providers,
            deployment_target,
            &[],
        )
    }

    pub fn validate_semantic_scope_with_components(
        &self,
        module: &TerminalModule,
        entry: MachineId,
        selected_machines: Option<&[MachineId]>,
        providers: &build_providers::selections::SelectedProviderPlanFacts,
        deployment_target: &str,
        verified_components: &[VerifiedComponentBoundaryExclusion<'_>],
    ) -> Result<(), Vec<Diagnostic>> {
        if !self.has_semantic_exclusions() {
            return Ok(());
        }
        let check = |entries: &[MachineId]| {
            establish_behavior_exclusions_with_components(
                module,
                entries,
                self,
                providers,
                deployment_target,
                verified_components,
            )
        };
        if let Some(machines) = selected_machines {
            if !machines.contains(&entry) {
                return Err(vec![
                    Diagnostic::error("selected behavior scope does not cover its entry")
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::BehaviorExclusionInvalid,
                        ),
                ]);
            }
            return check(machines).require_satisfied(module);
        }
        check(&[entry]).require_satisfied(module)?;
        let remaining = module
            .machines
            .iter()
            .map(|machine| machine.id)
            .filter(|machine| *machine != entry)
            .collect::<Vec<_>>();
        let report = check(&remaining);
        if report.verdict() != BehaviorExclusionVerdict::Satisfied {
            return Err(vec![Diagnostic::error(
                "behavior exclusions need the selected execution scope because the whole module cannot establish their absence",
            ).with_refusal_kind(diagnostics::NativeRefusalKind::BehaviorExclusionInvalid)]);
        }
        Ok(())
    }
}

impl BehaviorExclusionReport {
    fn require_satisfied(self, module: &TerminalModule) -> Result<(), Vec<Diagnostic>> {
        if self.verdict() == BehaviorExclusionVerdict::Satisfied {
            return Ok(());
        }
        let mut diagnostics = Vec::new();
        for finding in self.prohibited {
            let mut exclusion = finding.exclusion.describe(module);
            let mut qualified_service = String::new();
            if let BehaviorExclusion::Service(id) = finding.exclusion
                && let Some(identity) = module
                    .service(id)
                    .and_then(|row| module.identities.text(row.identity))
                && let Some(name) = short_service_name(identity)
            {
                // The short label is only for display. Always report the complete
                // declaration identity when two services could share that label.
                exclusion = format!("service `{name}`");
                qualified_service = format!(" (declaration `{identity}`)");
            }
            diagnostics.push(Diagnostic::error(format!(
                "behavior exclusion violated: {exclusion} is reachable in Terminal machine {} from entry {} at {}{qualified_service}",
                finding.machine, finding.entry, finding.site.describe(module)
            )).with_refusal_kind(diagnostics::NativeRefusalKind::BehaviorExclusionInvalid));
        }
        for gap in self.gaps {
            diagnostics.push(
                Diagnostic::error(format!(
                    "cannot establish behavior exclusions for entry {} in machine {}: {}",
                    gap.entry,
                    gap.machine,
                    gap.kind.describe()
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::BehaviorExclusionInvalid),
            );
        }
        Err(diagnostics)
    }
}

fn short_service_name(identity: &str) -> Option<&str> {
    let (_, tail) = identity.rsplit_once("::")?;
    let end = tail.find(['\\', ')', ',', '<']).unwrap_or(tail.len());
    let name = &tail[..end];
    (!name.is_empty()).then_some(name)
}

struct VisitedMachines {
    dense_limit: usize, // Capped at 1 << 20 so sparse/synthetic IDs cannot blow up bitset allocation.
    words: Vec<u64>, // Dense bitset indexed by 0-based `MachineId::get() - 1` below `dense_limit`.
    overflow: Vec<MachineId>, // Sorted fallback for IDs >= `dense_limit`.
}

impl VisitedMachines {
    fn new(machine_count: usize) -> Self {
        let dense_limit = machine_count.saturating_mul(2).clamp(64, 1 << 20);
        Self {
            dense_limit,
            words: vec![0u64; dense_limit.div_ceil(64)],
            overflow: Vec::new(),
        }
    }

    fn contains(&self, id: MachineId) -> bool {
        if let Some(slot) = usize::try_from(id.get())
            .ok()
            .and_then(|value| value.checked_sub(1))
            && slot < self.dense_limit
        {
            return (self.words[slot >> 6] & (1u64 << (slot & 63))) != 0;
        }
        self.overflow.binary_search(&id).is_ok()
    }

    fn insert(&mut self, id: MachineId) -> bool {
        if let Some(slot) = usize::try_from(id.get())
            .ok()
            .and_then(|value| value.checked_sub(1))
            && slot < self.dense_limit
        {
            let word = &mut self.words[slot >> 6];
            let bit = 1u64 << (slot & 63);
            if (*word & bit) != 0 {
                return false;
            }
            *word |= bit;
            return true;
        }
        match self.overflow.binary_search(&id) {
            Ok(_) => false,
            Err(insert_position) => {
                self.overflow.insert(insert_position, id);
                true
            }
        }
    }
}

// Services are strictly sorted by `ServiceId` in canonical `TerminalModule`s.
// Probe `id - 1` in O(1) before binary search, rejecting unsorted neighbors or
// duplicate identities.
fn service_index(module: &TerminalModule, id: ServiceId) -> Option<usize> {
    let services = &module.interfaces.services;
    if let Some(slot) = usize::try_from(id.get())
        .ok()
        .and_then(|value| value.checked_sub(1))
        && let Some(service) = services.get(slot)
        && service.id == id
    {
        if (slot != 0 && services[slot - 1].id >= id)
            || services.get(slot + 1).is_some_and(|row| row.id <= id)
        {
            return None;
        }
        return Some(slot);
    }
    let position = services
        .binary_search_by_key(&id, |service| service.id)
        .ok()?;
    if (position != 0 && services[position - 1].id >= id)
        || services.get(position + 1).is_some_and(|row| row.id <= id)
    {
        return None;
    }
    Some(position)
}

struct ClosureIndex {
    candidates_by_boundary: Option<Vec<(BoundaryMachineId, usize)>>, // Sorted (boundary, candidate_idx); None when <= 8 candidates.
    callback_targets: Vec<(MachineId, OperationId, MachineId)>, // Sorted by (registrar_machine, registrar_op) for range lookup.
    services_noncanonical: bool, // True if `module.interfaces.services` is unsorted or has duplicate IDs; fails closed.
    service_reaches_excluded: Vec<bool>, // Parallel to `module.interfaces.services`; true if service or any ancestor is excluded.
    target_plan_fingerprints: Vec<(usize, u64)>, // (plan_idx, report_fingerprint) filtered to `deployment_target`.
    components_by_boundary: Option<Vec<(BoundaryMachineId, usize)>>, // Stably sorted (boundary, component_idx); None when <= 8 components.
}

impl ClosureIndex {
    fn build(
        module: &TerminalModule,
        exclusions: &BehaviorExclusions,
        selected_provider_plans: &build_providers::selections::SelectedProviderPlanFacts,
        deployment_target: &str,
        verified_components: &[VerifiedComponentBoundaryExclusion<'_>],
    ) -> Self {
        let candidates_by_boundary = if module.interfaces.provider_candidates.len() > 8 {
            let mut rows: Vec<(BoundaryMachineId, usize)> = module
                .interfaces
                .provider_candidates
                .iter()
                .enumerate()
                .map(|(index, candidate)| (candidate.boundary, index))
                .collect();
            rows.sort_by_key(|&(boundary, _)| boundary);
            Some(rows)
        } else {
            None
        };

        let callback_targets = if module.interfaces.callback_applications.is_empty() {
            Vec::new()
        } else if module.machines.len() > 8 {
            let mut machines_by_callable: Vec<_> = module
                .machines
                .iter()
                .enumerate()
                .filter_map(|(index, machine)| {
                    machine
                        .declaration
                        .as_ref()
                        .map(|declaration| (declaration.callable, index))
                })
                .collect();
            machines_by_callable.sort_unstable_by_key(|&(callable, _)| callable);
            let mut targets = Vec::new();
            for callback in &module.interfaces.callback_applications {
                let callable = callback.body.callable;
                let start = machines_by_callable.partition_point(|&(key, _)| key < callable);
                for &(key, machine_index) in &machines_by_callable[start..] {
                    if key != callable {
                        break;
                    }
                    let candidate = &module.machines[machine_index];
                    if candidate.declaration.as_ref() == Some(&callback.body) {
                        targets.push((
                            callback.registrar_machine,
                            callback.registrar,
                            candidate.id,
                        ));
                    }
                }
            }
            targets.sort_by_key(|&(machine, operation, _)| (machine, operation));
            targets
        } else {
            let mut targets = Vec::new();
            for callback in &module.interfaces.callback_applications {
                for candidate in &module.machines {
                    if candidate.declaration.as_ref() == Some(&callback.body) {
                        targets.push((
                            callback.registrar_machine,
                            callback.registrar,
                            candidate.id,
                        ));
                    }
                }
            }
            targets.sort_by_key(|&(machine, operation, _)| (machine, operation));
            targets
        };

        let target_plan_fingerprints: Vec<(usize, u64)> = selected_provider_plans
            .plans()
            .iter()
            .enumerate()
            .filter(|(_, plan)| plan.target.as_ref() == deployment_target)
            .map(|(plan_index, plan)| (plan_index, plan.report_fingerprint()))
            .collect();

        let components_by_boundary = if verified_components.len() > 8 {
            let mut rows: Vec<(BoundaryMachineId, usize)> = verified_components
                .iter()
                .enumerate()
                .map(|(index, row)| (row.boundary, index))
                .collect();
            // Stable sort preserves first-entry semantics when duplicate boundaries appear.
            rows.sort_by_key(|&(boundary, _)| boundary);
            Some(rows)
        } else {
            None
        };

        // Build a reverse parent->child adjacency list using 1-based intrusive
        // indices (`0` = end of list) so we can propagate exclusions downward
        // in one worklist pass without allocating a `Vec` per service.
        let services = &module.interfaces.services;
        let services_noncanonical = !services.windows(2).all(|pair| pair[0].id < pair[1].id);
        let service_reaches_excluded =
            if services_noncanonical || exclusions.services().is_empty() || services.is_empty() {
                Vec::new()
            } else {
                let mut reaches = vec![false; services.len()];
                let mut child_head: Vec<u32> = Vec::new();
                let mut child_node: Vec<u32> = Vec::new();
                let mut child_next: Vec<u32> = Vec::new();
                let mut worklist = Vec::new();
                for (child_idx, service) in services.iter().enumerate() {
                    let mut excluded = exclusions.excludes_service(service.id);
                    for &parent in &service.parents {
                        if exclusions.excludes_service(parent) {
                            excluded = true;
                        }
                        if let Some(parent_idx) = service_index(module, parent) {
                            if child_head.is_empty() {
                                child_head.resize(services.len(), 0);
                            }
                            let edge_id = (child_node.len() + 1) as u32;
                            child_node.push(child_idx as u32);
                            child_next.push(child_head[parent_idx]);
                            child_head[parent_idx] = edge_id;
                        }
                    }
                    if excluded {
                        reaches[child_idx] = true;
                        worklist.push(child_idx);
                    }
                }
                if worklist.is_empty() {
                    Vec::new()
                } else {
                    if !child_head.is_empty() {
                        while let Some(node_index) = worklist.pop() {
                            let mut cursor = child_head[node_index];
                            while cursor != 0 {
                                let edge_slot = (cursor - 1) as usize;
                                let child_idx = child_node[edge_slot] as usize;
                                if !reaches[child_idx] {
                                    reaches[child_idx] = true;
                                    worklist.push(child_idx);
                                }
                                cursor = child_next[edge_slot];
                            }
                        }
                    }
                    reaches
                }
            };

        Self {
            candidates_by_boundary,
            callback_targets,
            services_noncanonical,
            service_reaches_excluded,
            target_plan_fingerprints,
            components_by_boundary,
        }
    }

    fn verified_component_for<'a>(
        &self,
        verified_components: &'a [VerifiedComponentBoundaryExclusion<'a>],
        boundary: BoundaryMachineId,
    ) -> Option<&'a VerifiedComponentBoundaryExclusion<'a>> {
        if let Some(rows) = &self.components_by_boundary {
            let start = rows.partition_point(|&(row_boundary, _)| row_boundary < boundary);
            rows.get(start)
                .filter(|&&(row_boundary, _)| row_boundary == boundary)
                .map(|&(_, index)| &verified_components[index])
        } else {
            verified_components
                .iter()
                .find(|row| row.boundary == boundary)
        }
    }

    fn service_can_reach_excluded(
        &self,
        module: &TerminalModule,
        exclusions: &BehaviorExclusions,
        service: ServiceId,
    ) -> bool {
        if self.services_noncanonical || exclusions.excludes_service(service) {
            return true;
        }
        if self.service_reaches_excluded.is_empty() {
            return false;
        }
        service_index(module, service).is_some_and(|index| self.service_reaches_excluded[index])
    }

    fn any_service_can_reach_excluded(
        &self,
        module: &TerminalModule,
        exclusions: &BehaviorExclusions,
        services: &[ServiceId],
    ) -> bool {
        services
            .iter()
            .any(|&service| self.service_can_reach_excluded(module, exclusions, service))
    }

    fn fill_candidates_for_boundary<'module>(
        &self,
        module: &'module TerminalModule,
        boundary: BoundaryMachineId,
        out: &mut Vec<&'module ProviderCandidateConformance>,
    ) {
        out.clear();
        let all = &module.interfaces.provider_candidates;
        if let Some(rows) = &self.candidates_by_boundary {
            let start = rows.partition_point(|&(row_boundary, _)| row_boundary < boundary);
            for &(row_boundary, index) in &rows[start..] {
                if row_boundary != boundary {
                    break;
                }
                out.push(&all[index]);
            }
        } else {
            out.extend(
                all.iter()
                    .filter(|candidate| candidate.boundary == boundary),
            );
        }
    }

    fn callback_targets_for(
        &self,
        machine: MachineId,
        operation: OperationId,
    ) -> &[(MachineId, OperationId, MachineId)] {
        if self.callback_targets.is_empty() {
            return &[];
        }
        let key = (machine, operation);
        let start =
            self.callback_targets
                .partition_point(|&(entry_machine, entry_operation, _)| {
                    (entry_machine, entry_operation) < key
                });
        let end = start
            + self.callback_targets[start..]
                .iter()
                .take_while(|&&(entry_machine, entry_operation, _)| {
                    (entry_machine, entry_operation) == key
                })
                .count();
        &self.callback_targets[start..end]
    }
}

pub fn establish_behavior_exclusions_with_components(
    module: &TerminalModule,
    entries: &[MachineId],
    exclusions: &BehaviorExclusions,
    selected_provider_plans: &build_providers::selections::SelectedProviderPlanFacts,
    deployment_target: &str,
    verified_components: &[VerifiedComponentBoundaryExclusion<'_>],
) -> BehaviorExclusionReport {
    let mut report = BehaviorExclusionReport::default();
    if !exclusions.has_semantic_exclusions() {
        return report;
    }
    let index = ClosureIndex::build(
        module,
        exclusions,
        selected_provider_plans,
        deployment_target,
        verified_components,
    );
    let mut visited_plain = VisitedMachines::new(module.machines.len());
    let mut candidates_buf = Vec::new();
    for &entry in entries {
        let Some(entry_body) = module.machine(entry) else {
            if visited_plain.contains(entry) {
                continue;
            }
            report.gaps.push(EvidenceGap {
                entry,
                machine: entry,
                block: None,
                operation: None,
                kind: EvidenceGapKind::UnknownEntry,
            });
            continue;
        };
        let open_callable_contracts: Vec<_> = entry_body
            .parameters
            .iter()
            .filter_map(|parameter| match parameter.scalar_type {
                ScalarType::Callable(contract) => Some(contract),
                ScalarType::UnsizedBoolean
                | ScalarType::BooleanBits(_)
                | ScalarType::Integer(_)
                | ScalarType::IeeeFloat(_) => None,
            })
            .collect();
        if open_callable_contracts.is_empty() && visited_plain.contains(entry) {
            continue;
        }
        let Some(machine) = module.unoptimized_machine_behavior(entry) else {
            report.gaps.push(EvidenceGap {
                entry,
                machine: entry,
                block: None,
                operation: None,
                kind: EvidenceGapKind::MissingUnoptimizedBehavior(entry),
            });
            continue;
        };
        // Entries that accept open callable parameters can supply external
        // implementations to `CallMachine` sites inside shared helpers already
        // visited under an earlier entry with no open callables; isolate their
        // traversal so those `CallMachine` contracts are always inspected.
        let mut entry_visited;
        let visited = if open_callable_contracts.is_empty() {
            &mut visited_plain
        } else {
            entry_visited = VisitedMachines::new(module.machines.len());
            &mut entry_visited
        };
        let mut pending = VecDeque::from([machine]);
        while let Some(machine) = pending.pop_front() {
            if !visited.insert(machine.machine) {
                continue;
            }
            inspect_machine(
                module,
                &index,
                entry,
                machine,
                exclusions,
                selected_provider_plans,
                deployment_target,
                verified_components,
                &open_callable_contracts,
                &mut candidates_buf,
                &mut report,
                &mut pending,
            );
        }
    }
    report
}

fn boundary_realization_coverage(
    module: &TerminalModule,
    index: &ClosureIndex,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
    candidates: &[&ProviderCandidateConformance],
    selected_provider_plans: &build_providers::selections::SelectedProviderPlanFacts,
) -> Result<(Vec<MachineId>, bool), String> {
    let mut bodies = Vec::new();
    let mut needs_contract = candidates.is_empty();
    let requirement_identities = {
        let mut identities: Vec<&str> = candidates
            .iter()
            .map(|candidate| {
                module
                    .identities
                    .text(candidate.requirement_identity)
                    .unwrap_or_default()
            })
            .collect();
        if identities.is_empty() {
            identities.extend(module.identities.text(boundary.identity));
        }
        identities.sort_unstable();
        identities.dedup();
        identities
    };
    let plans = selected_provider_plans.plans();
    for requirement_identity in requirement_identities {
        let mut constrained = false;
        let specialization =
            selected_provider_plans.specialized_requirement_row(requirement_identity);
        for &(plan_index, plan_fingerprint) in &index.target_plan_fingerprints {
            if specialization
                .is_some_and(|row| row.provider_plan_report_identity != plan_fingerprint)
            {
                continue;
            }
            let plan = &plans[plan_index];
            for row in &plan.rows {
                let row_matches = selected_provider_plans.selected_row_matches_requirement(
                    requirement_identity,
                    plan.identities.text(row.requirement_identity),
                    plan_fingerprint,
                );
                if !row_matches {
                    continue;
                }
                constrained = true;
                match &row.binding {
                    build_providers::plans::ProviderBinding::CheckedAdapter {
                        machine_identity,
                        machine_package_identity,
                    } => {
                        use terminal_semantics::provider_candidates::{
                            CheckedProviderQuery, CheckedProviderRow, selected_candidate_positions,
                        };

                        let query_row = CheckedProviderRow {
                            requirement: plan.identity_text(row.requirement_identity),
                            declared_requirement: plan
                                .identity_text(row.declared_requirement_identity),
                            machine: plan.identity_text(*machine_identity),
                            machine_package: *machine_package_identity,
                        };
                        let positions = selected_candidate_positions(
                            CheckedProviderQuery {
                                name: &plan.name,
                                declaration: plan
                                    .provider_declaration
                                    .as_deref()
                                    .unwrap_or_default(),
                                provider: &plan.provider_type,
                                surface: &plan.schema.declaration,
                                rows: std::slice::from_ref(&query_row),
                            },
                            module,
                        )?;
                        let start = bodies.len();
                        for position in positions.into_iter().flatten() {
                            let candidate = &module.interfaces.provider_candidates[position];
                            if candidate.boundary == boundary.id
                                && module.identities.text(candidate.requirement_identity)
                                    == Some(requirement_identity)
                                && specialization.is_none_or(|row| {
                                    selected_provider_plans
                                        .identities()
                                        .text(row.machine_identity)
                                        == module.identities.text(candidate.candidate_identity)
                                })
                            {
                                bodies.push(candidate.candidate);
                            }
                        }
                        if bodies.len() == start {
                            return Err(format!(
                                "checked provider `{}` has no retained realization of `{requirement_identity}` for this boundary",
                                plan.name,
                            ));
                        }
                    }
                    build_providers::plans::ProviderBinding::FunctionField { .. }
                    | build_providers::plans::ProviderBinding::Import { .. }
                    | build_providers::plans::ProviderBinding::Syscall { .. }
                    | build_providers::plans::ProviderBinding::CompilerIntrinsic { .. } => {
                        needs_contract = true
                    }
                }
            }
        }
        if !constrained {
            needs_contract = true;
            for candidate in candidates.iter().filter(|candidate| {
                module.identities.text(candidate.requirement_identity) == Some(requirement_identity)
            }) {
                bodies.push(candidate.candidate);
            }
        }
    }
    Ok((bodies, needs_contract))
}

fn inspect_machine<'module>(
    module: &'module TerminalModule,
    index: &ClosureIndex,
    entry: MachineId,
    machine: &'module UnoptimizedMachineBehavior,
    exclusions: &BehaviorExclusions,
    selected_provider_plans: &build_providers::selections::SelectedProviderPlanFacts,
    deployment_target: &str,
    verified_components: &[VerifiedComponentBoundaryExclusion<'_>],
    open_callable_contracts: &[semantic_vocabulary::CallableContractId],
    candidates_buf: &mut Vec<&'module ProviderCandidateConformance>,
    report: &mut BehaviorExclusionReport,
    pending: &mut VecDeque<&'module UnoptimizedMachineBehavior>,
) {
    for operation in &machine.operations {
        match *operation {
            UnoptimizedBehaviorOperation::Invocation {
                block,
                site,
                callee,
            } => {
                inspect_callee(
                    module,
                    entry,
                    machine.machine,
                    block,
                    site,
                    callee,
                    report,
                    pending,
                );
            }
            UnoptimizedBehaviorOperation::BoundaryInvocation {
                block,
                site,
                boundary,
            } => {
                inspect_boundary(
                    module,
                    index,
                    entry,
                    machine.machine,
                    block,
                    site,
                    boundary,
                    exclusions,
                    selected_provider_plans,
                    deployment_target,
                    verified_components,
                    candidates_buf,
                    report,
                    pending,
                );
            }
            UnoptimizedBehaviorOperation::InstructionService {
                block,
                operation,
                service,
            } => {
                if !exclusions.services().is_empty()
                    && index.service_can_reach_excluded(module, exclusions, service)
                {
                    for reached in invoked_services(module, [service]) {
                        if exclusions.excludes_service(reached) {
                            report.prohibited.push(ProhibitedBehavior {
                                exclusion: BehaviorExclusion::Service(reached),
                                entry,
                                machine: machine.machine,
                                site: ProhibitedSite::CheckedInstruction { block, operation },
                            });
                        }
                    }
                }
            }
            UnoptimizedBehaviorOperation::Crash { block, cause } => {
                if exclusions.excludes_crash_cause(cause) {
                    report.prohibited.push(ProhibitedBehavior {
                        exclusion: BehaviorExclusion::CrashCause(cause),
                        entry,
                        machine: machine.machine,
                        site: ProhibitedSite::CrashTerminator { block },
                    });
                }
            }
            UnoptimizedBehaviorOperation::NominalCleanup { block, callee } => {
                enqueue_callee(
                    module,
                    entry,
                    machine.machine,
                    block,
                    None,
                    callee,
                    report,
                    pending,
                );
            }
        }
    }
    // Follow selected runtime callbacks (`SelectMachine`) and registered
    // callback applications reachable from this machine, while leaving
    // dormant unreferenced bodies outside the checked closure.
    if let Some(machine_slot) = module
        .machines
        .iter()
        .position(|candidate| candidate.id == machine.machine)
    {
        let body = &module.machines[machine_slot];
        let mut visit_operation =
            |block_id: BlockId, operation_id: OperationId, kind: &OperationKind| {
                match kind {
                    OperationKind::SelectMachine { descriptor } => {
                        if let Some(selected) = module.execution.callables.descriptor(*descriptor) {
                            enqueue_callee(
                                module,
                                entry,
                                machine.machine,
                                block_id,
                                Some(operation_id),
                                selected.machine,
                                report,
                                pending,
                            );
                        }
                    }
                    OperationKind::CallMachine { contract, .. } => {
                        if open_callable_contracts.contains(contract)
                            && let Some(callable) = module.execution.callables.contract(*contract)
                        {
                            if !exclusions.services().is_empty()
                                && !callable.envelope.service_reach.is_empty()
                                && index.any_service_can_reach_excluded(
                                    module,
                                    exclusions,
                                    &callable.envelope.service_reach,
                                )
                            {
                                for service in invoked_services(
                                    module,
                                    callable.envelope.service_reach.iter().copied(),
                                ) {
                                    if exclusions.excludes_service(service) {
                                        report.prohibited.push(ProhibitedBehavior {
                                            exclusion: BehaviorExclusion::Service(service),
                                            entry,
                                            machine: machine.machine,
                                            site: ProhibitedSite::CheckedInstruction {
                                                block: block_id,
                                                operation: operation_id,
                                            },
                                        });
                                    }
                                }
                            }
                            if !exclusions.crash_causes().is_empty() {
                                for route in &callable.proof.crash_routes {
                                    if exclusions.excludes_crash_cause(route.cause) {
                                        report.prohibited.push(ProhibitedBehavior {
                                            exclusion: BehaviorExclusion::CrashCause(route.cause),
                                            entry,
                                            machine: machine.machine,
                                            site: ProhibitedSite::CheckedInstruction {
                                                block: block_id,
                                                operation: operation_id,
                                            },
                                        });
                                    }
                                }
                            }
                        }
                    }
                    OperationKind::BoundaryCall { .. } => {
                        for &(_, _, candidate_id) in
                            index.callback_targets_for(machine.machine, operation_id)
                        {
                            enqueue_callee(
                                module,
                                entry,
                                machine.machine,
                                block_id,
                                Some(operation_id),
                                candidate_id,
                                report,
                                pending,
                            );
                        }
                    }
                    // Named machine calls, instruction services, and crashes are
                    // already checked through `UnoptimizedMachineBehavior`.
                    OperationKind::CpuSupports { .. }
                    | OperationKind::ActivateTaskRegister { .. }
                    | OperationKind::PackedIntegerUnary { .. }
                    | OperationKind::PackedIntegerBinary { .. }
                    | OperationKind::PackedIntegerTernary { .. }
                    | OperationKind::PackedFloatUnary { .. }
                    | OperationKind::PackedFloatBinary { .. }
                    | OperationKind::PackedFloatTernary { .. }
                    | OperationKind::ReadTaskRegister { .. }
                    | OperationKind::ReloadSegmentDescriptors { .. }
                    | OperationKind::ReadSegmentSelector { .. }
                    | OperationKind::ReadScalarApplication { .. }
                    | OperationKind::EstablishNativeCodeLayout { .. }
                    | OperationKind::MachineAddress { .. }
                    | OperationKind::BorrowAt { .. }
                    | OperationKind::UpgradeMutability { .. }
                    | OperationKind::StorageAddress { .. }
                    | OperationKind::StorageAlignment { .. }
                    | OperationKind::FixedArrayLength { .. }
                    | OperationKind::GlobalDescriptorTable { .. }
                    | OperationKind::FxState { .. }
                    | OperationKind::EstablishAccessReference { .. }
                    | OperationKind::EstablishReference { .. }
                    | OperationKind::ReleaseReference { .. }
                    | OperationKind::EstablishScalarArray { .. }
                    | OperationKind::EstablishActivationClaim { .. }
                    | OperationKind::ReleaseActivationClaim { .. }
                    | OperationKind::SplitActivationClaim { .. }
                    | OperationKind::MergeActivationClaim { .. }
                    | OperationKind::EstablishStructuralArray { .. }
                    | OperationKind::EstablishZeroedStructural { .. }
                    | OperationKind::EstablishStructuralLocal { .. }
                    | OperationKind::EstablishPrimitiveLocal { .. }
                    | OperationKind::PrimitiveScalarRead { .. }
                    | OperationKind::StructuralByteSequenceFieldLength { .. }
                    | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                    | OperationKind::WriteOnlyPrimitiveStore { .. }
                    | OperationKind::ByteSequenceStore { .. }
                    | OperationKind::StructuralByteSequenceFieldStore { .. }
                    | OperationKind::StructuralByteViewFieldStore { .. }
                    | OperationKind::StructuralByteSequenceFieldRead { .. }
                    | OperationKind::StructuralScalarFieldStore { .. }
                    | OperationKind::MoveStructuralField { .. }
                    | OperationKind::StoreStructuralField { .. }
                    | OperationKind::EstablishScalarCase { .. }
                    | OperationKind::EstablishStructuralCase { .. }
                    | OperationKind::StructuralCaseMembership { .. }
                    | OperationKind::MoveStructuralValue { .. }
                    | OperationKind::DecomposeStructuralValue { .. }
                    | OperationKind::TransformContent { .. }
                    | OperationKind::StructuralLeafCopy { .. }
                    | OperationKind::StructuralCaseLeafCopy { .. }
                    | OperationKind::EstablishByteSequenceConcatenation { .. }
                    | OperationKind::EstablishByteSequenceLiteral { .. }
                    | OperationKind::ByteSequenceLength { .. }
                    | OperationKind::ByteSequenceRead { .. }
                    | OperationKind::ByteSequenceWrite { .. }
                    | OperationKind::ByteSequenceSubslice { .. }
                    | OperationKind::ByteSequencePredicate { .. }
                    | OperationKind::ByteSequenceEqual { .. }
                    | OperationKind::EstablishElementView { .. }
                    | OperationKind::EstablishMutableElementView { .. }
                    | OperationKind::ElementViewLength { .. }
                    | OperationKind::ElementViewRead { .. }
                    | OperationKind::ElementViewSubslice { .. }
                    | OperationKind::ElementViewFixedArray { .. }
                    | OperationKind::ElementViewWrite { .. }
                    | OperationKind::EstablishTrivialAffineLocal { .. }
                    | OperationKind::EstablishRecord { .. }
                    | OperationKind::Call { .. }
                    | OperationKind::CallUnit { .. }
                    | OperationKind::CallStructuralScalar { .. }
                    | OperationKind::CallStructural { .. }
                    | OperationKind::CallStructuralWithScalarArguments { .. }
                    | OperationKind::PortWrite { .. }
                    | OperationKind::RegisterAccess { .. }
                    | OperationKind::IntegerConstant { .. }
                    | OperationKind::BooleanConstant { .. }
                    | OperationKind::IeeeFloatConstant { .. }
                    | OperationKind::FloatResultPolicy { .. }
                    | OperationKind::IeeeFloatCompare { .. }
                    | OperationKind::ScalarRepresentationView { .. }
                    | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | OperationKind::ScalarStructuralField { .. }
                    | OperationKind::BooleanNot { .. }
                    | OperationKind::BooleanEqual { .. }
                    | OperationKind::IntegerEqual { .. }
                    | OperationKind::IntegerLessThan { .. }
                    | OperationKind::IntegerLessOrEqual { .. }
                    | OperationKind::IntegerBitwiseNot { .. }
                    | OperationKind::IntegerBitOp { .. }
                    | OperationKind::IntegerWiden { .. }
                    | OperationKind::IntegerExactCast { .. }
                    | OperationKind::IntegerBitwiseAnd { .. }
                    | OperationKind::IntegerBitwiseOr { .. }
                    | OperationKind::IntegerBitwiseXor { .. }
                    | OperationKind::WrappingIntegerShiftLeft { .. }
                    | OperationKind::WrappingIntegerShiftRight { .. }
                    | OperationKind::ExactIntegerShiftLeft { .. }
                    | OperationKind::ExactIntegerShiftRight { .. }
                    | OperationKind::ExactIntegerAdd { .. }
                    | OperationKind::ExactIntegerSubtract { .. }
                    | OperationKind::ExactIntegerMultiply { .. }
                    | OperationKind::ExactIntegerDivide { .. }
                    | OperationKind::ExactIntegerRemainder { .. }
                    | OperationKind::WrappingIntegerDivide { .. }
                    | OperationKind::WrappingIntegerRemainder { .. }
                    | OperationKind::SaturatingIntegerDivide { .. }
                    | OperationKind::SaturatingIntegerRemainder { .. }
                    | OperationKind::WrappingIntegerAdd { .. }
                    | OperationKind::SaturatingIntegerAdd { .. }
                    | OperationKind::WrappingIntegerSubtract { .. }
                    | OperationKind::SaturatingIntegerSubtract { .. }
                    | OperationKind::WrappingIntegerMultiply { .. }
                    | OperationKind::SaturatingIntegerMultiply { .. }
                    | OperationKind::TrappingInteger { .. }
                    | OperationKind::AtomicAccess { .. }
                    | OperationKind::ScalarSelect { .. }
                    | OperationKind::ScalarClassify { .. }
                    | OperationKind::ScalarDeclassify { .. }
                    | OperationKind::ReclassifyStorage { .. }
                    | OperationKind::AtomicFence { .. } => {}
                }
            };
        if let Some((slab, span)) = module.machine_body(machine_slot) {
            for (position, block_row) in slab.blocks(span).iter().enumerate() {
                let block_id = slab.block_fields(span, position).id;
                for op_row in slab.block_ops(block_row) {
                    if matches!(
                        op_row.op_tag(),
                        Some(
                            terminal_psi::machines::body_slab::OpTag::SelectMachine
                                | terminal_psi::machines::body_slab::OpTag::CallMachine
                        )
                    ) {
                        let operation = op_row.decode_operation(slab);
                        visit_operation(block_id, operation.id, &operation.kind);
                    }
                }
            }
        } else {
            for block in &body.blocks {
                for operation in &block.operations {
                    visit_operation(block.id, operation.id, &operation.kind);
                }
            }
        }
    }
}

fn inspect_callee<'module>(
    module: &'module TerminalModule,
    entry: MachineId,
    machine: MachineId,
    block: BlockId,
    invocation: InvocationSite,
    callee: MachineId,
    report: &mut BehaviorExclusionReport,
    pending: &mut VecDeque<&'module UnoptimizedMachineBehavior>,
) {
    enqueue_callee(
        module,
        entry,
        machine,
        block,
        invocation.operation(),
        callee,
        report,
        pending,
    );
}

fn enqueue_callee<'module>(
    module: &'module TerminalModule,
    entry: MachineId,
    machine: MachineId,
    block: BlockId,
    operation: Option<OperationId>,
    callee: MachineId,
    report: &mut BehaviorExclusionReport,
    pending: &mut VecDeque<&'module UnoptimizedMachineBehavior>,
) {
    let kind = if let Some(target) = module.unoptimized_machine_behavior(callee) {
        pending.push_back(target);
        return;
    } else if module.machine(callee).is_none() {
        EvidenceGapKind::UnknownCallee(callee)
    } else {
        EvidenceGapKind::MissingUnoptimizedBehavior(callee)
    };
    report.gaps.push(EvidenceGap {
        entry,
        machine,
        block: Some(block),
        operation,
        kind,
    });
}

fn inspect_boundary<'module>(
    module: &'module TerminalModule,
    index: &ClosureIndex,
    entry: MachineId,
    machine: MachineId,
    block: BlockId,
    invocation: InvocationSite,
    called_boundary: BoundaryMachineId,
    exclusions: &BehaviorExclusions,
    selected_provider_plans: &build_providers::selections::SelectedProviderPlanFacts,
    deployment_target: &str,
    verified_components: &[VerifiedComponentBoundaryExclusion<'_>],
    candidates_buf: &mut Vec<&'module ProviderCandidateConformance>,
    report: &mut BehaviorExclusionReport,
    pending: &mut VecDeque<&'module UnoptimizedMachineBehavior>,
) {
    let boundary = called_boundary;
    let Some(declaration) =
        terminal_psi::find_boundary_machine(&module.interfaces.boundary_machines, boundary)
    else {
        report.gaps.push(EvidenceGap {
            entry,
            machine,
            block: Some(block),
            operation: invocation.operation(),
            kind: EvidenceGapKind::UnknownBoundary(boundary),
        });
        return;
    };
    let site = ProhibitedSite::BoundaryCall {
        block,
        site: invocation,
        boundary,
    };
    if declaration.kind == terminal_psi::BoundaryRequirementKind::Trait
        && declaration.owning_service.is_none()
    {
        report.gaps.push(EvidenceGap {
            entry,
            machine,
            block: Some(block),
            operation: invocation.operation(),
            kind: EvidenceGapKind::UnknownBoundaryService(boundary),
        });
    }
    // Fixed service reach declared directly on the boundary always counts,
    // even when a silent provider is selected (physical silence does not erase
    // a semantic service invocation). Broad installation-bound ceilings
    // (`published_service_ceiling` when `fixed_service_reach` is narrower)
    // defer to the verified selected implementation when complete checked
    // evidence is available, and remain binding conservatively otherwise.
    if !exclusions.services().is_empty()
        && !declaration.fixed_service_reach.is_empty()
        && index.any_service_can_reach_excluded(
            module,
            exclusions,
            &declaration.fixed_service_reach,
        )
    {
        for service in invoked_services(module, declaration.fixed_service_reach.iter().copied()) {
            if exclusions.excludes_service(service) {
                report.prohibited.push(ProhibitedBehavior {
                    exclusion: BehaviorExclusion::Service(service),
                    entry,
                    machine,
                    site: site.clone(),
                });
            }
        }
    }
    let component_verified = index
        .verified_component_for(verified_components, boundary)
        .is_some_and(|component| {
            component_receipt_covers_exclusions(module, exclusions, component)
        });
    let (realizations, needs_contract) = if component_verified {
        (Vec::new(), false)
    } else {
        index.fill_candidates_for_boundary(module, boundary, candidates_buf);
        match boundary_realization_coverage(
            module,
            index,
            declaration,
            candidates_buf,
            selected_provider_plans,
        ) {
            Ok(coverage) => coverage,
            Err(reason) => {
                report.gaps.push(EvidenceGap {
                    entry,
                    machine,
                    block: Some(block),
                    operation: invocation.operation(),
                    kind: EvidenceGapKind::ProviderRealization {
                        boundary,
                        target: std::sync::Arc::from(deployment_target),
                        reason: reason.into(),
                    },
                });
                return;
            }
        }
    };
    if needs_contract {
        if !exclusions.services().is_empty()
            && !declaration.published_service_ceiling.is_empty()
            && index.any_service_can_reach_excluded(
                module,
                exclusions,
                &declaration.published_service_ceiling,
            )
        {
            for service in invoked_services(
                module,
                declaration.published_service_ceiling.iter().copied(),
            ) {
                if exclusions.excludes_service(service)
                    && !declaration.fixed_service_reach.contains(&service)
                {
                    report.prohibited.push(ProhibitedBehavior {
                        exclusion: BehaviorExclusion::Service(service),
                        entry,
                        machine,
                        site: site.clone(),
                    });
                }
            }
        }
        if !exclusions.crash_causes().is_empty() {
            for bucket in &declaration.crash_routes {
                if exclusions.excludes_crash_cause(bucket.cause) {
                    report.prohibited.push(ProhibitedBehavior {
                        exclusion: BehaviorExclusion::CrashCause(bucket.cause),
                        entry,
                        machine,
                        site: site.clone(),
                    });
                }
            }
        }
    }
    for realization in realizations {
        inspect_callee(
            module,
            entry,
            machine,
            block,
            invocation,
            realization,
            report,
            pending,
        );
    }
}

fn component_receipt_covers_exclusions(
    consumer_module: &TerminalModule,
    exclusions: &BehaviorExclusions,
    component: &VerifiedComponentBoundaryExclusion<'_>,
) -> bool {
    if component.receipt.verify_integrity().is_err() {
        return false;
    }
    let receipt_exclusions = component.receipt.exclusions();
    if !exclusions.crash_causes().iter().all(|cause| {
        receipt_exclusions
            .crash_causes()
            .binary_search(cause)
            .is_ok()
    }) {
        return false;
    }
    if exclusions.services().is_empty() && exclusions.absent_service_identities().is_empty() {
        return true;
    }
    let Ok(required) =
        crate::CanonicalBehaviorExclusionSet::from_behavior_exclusions(exclusions, consumer_module)
    else {
        return false;
    };
    for identity in required.service_identities() {
        if receipt_exclusions
            .service_identities()
            .binary_search(identity)
            .is_ok()
        {
            continue;
        }
        // A service absent from the supplier's validated service namespace
        // cannot be reached by that supplier's module.
        let declared_in_supplier =
            component
                .supplier_module
                .interfaces
                .services
                .iter()
                .any(|service| {
                    component.supplier_module.identities.text(service.identity) == Some(identity)
                });
        if declared_in_supplier {
            return false;
        }
    }
    true
}

fn invoked_services(
    module: &TerminalModule,
    roots: impl IntoIterator<Item = ServiceId>,
) -> Vec<ServiceId> {
    let mut pending: Vec<_> = roots.into_iter().collect();
    if pending.len() == 1
        && module
            .service(pending[0])
            .is_none_or(|declaration| declaration.parents.is_empty())
    {
        return pending;
    }
    let mut invoked = Vec::with_capacity(pending.len());
    while let Some(service) = pending.pop() {
        if invoked.contains(&service) {
            continue;
        }
        invoked.push(service);
        if let Some(declaration) = module.service(service) {
            pending.extend(declaration.parents.iter().copied());
        }
    }
    invoked
}

#[cfg(test)]
mod boundary_reach_tests {
    use super::*;
    use terminal_psi::{
        BoundaryCompletion, BoundaryDeclarationRole, BoundaryMachineDeclaration,
        BoundaryMachineResult, BoundaryRequirementKind, NominalDeclarationIdentity,
        ServiceDeclaration, TerminalIdentityTableBuilder,
    };

    fn module() -> TerminalModule {
        let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
        let mut identities = TerminalIdentityTableBuilder::default();
        let owner = identities.intern("package:owner::Interface");
        let parent = identities.intern("package:other::Parent");
        let child = identities.intern("package:other::Child");
        let callable = identities.intern("package:owner::Interface::read()");
        module.identities = identities.build();
        module.interfaces.services = vec![
            ServiceDeclaration {
                id: ServiceId::new(1).unwrap(),
                identity: owner,
                parents: Vec::new(),
            },
            ServiceDeclaration {
                id: ServiceId::new(2).unwrap(),
                identity: parent,
                parents: Vec::new(),
            },
            ServiceDeclaration {
                id: ServiceId::new(3).unwrap(),
                identity: child,
                parents: vec![ServiceId::new(2).unwrap()],
            },
        ];
        let boundary = BoundaryMachineDeclaration {
            id: BoundaryMachineId::new(1).unwrap(),
            declaration: None,
            numeric_intrinsic: None,
            role: BoundaryDeclarationRole::Callable,
            kind: BoundaryRequirementKind::Trait,
            completion: BoundaryCompletion::NormalReturn,
            unconditional_termination: false,
            identity: callable,
            owner: NominalDeclarationIdentity::new(owner),
            attachment: None,
            parameter_order: Vec::new(),
            scalar_parameters: Vec::new(),
            scalar_secret_parameters: Vec::new(),
            crash_routes: Vec::new(),
            structural_parameters: Vec::new(),
            result: BoundaryMachineResult::Unit,
            result_lifetimes: None,
            requires: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service: Some(ServiceId::new(1).unwrap()),
            published_synchronous_entries: Vec::new(),
            published_service_ceiling: Vec::new(),
        };
        module.interfaces.boundary_machines.push(boundary);
        module
    }

    #[test]
    fn service_exclusions_require_one_exact_declaration() {
        let mut module = module();
        let identity = "package:other::Child";
        assert_eq!(
            crate::service_for_exclusion(&module, identity),
            Ok(ServiceId::new(3).unwrap())
        );
        assert!(crate::service_for_exclusion(&module, "Child").is_err());
        assert!(crate::service_for_exclusion(&module, "package:absent::Child").is_err());
        let mut duplicate = module.interfaces.services[2].clone();
        duplicate.id = ServiceId::new(4).unwrap();
        module.interfaces.services.push(duplicate);
        assert!(crate::service_for_exclusion(&module, identity).is_err());
    }

    #[test]
    fn native_admission_checks_selected_preoptimization_bodies_and_missing_evidence() {
        use semantic_vocabulary::{ContractId, CrashCause, EdgeId};
        use terminal_psi::{
            Block, MachineContract, TerminalMachine, Terminator, UnoptimizedMachineBehavior,
        };

        let entry = MachineId::new(1).unwrap();
        let private = MachineId::new(2).unwrap();
        let block = BlockId::new(1).unwrap();
        let edge = EdgeId::new(1).unwrap();
        let machine = |id, terminator| TerminalMachine {
            call_formations: Default::default(),
            assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id,
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: block,
            blocks: vec![Block::plain(block, Vec::new(), terminator)].into(),
            contract: MachineContract::empty(ContractId::new(1).unwrap()),
        };
        let mut module = TerminalModule::for_entry(entry);
        module.machines = vec![
            machine(
                entry,
                Terminator::ReturnUnit {
                    edge,
                    cleanup_actions: Vec::new().into(),
                },
            ),
            machine(
                private,
                Terminator::Crash {
                    edge,
                    cause: CrashCause::Trap,
                    site_guard: Vec::new(),
                    frontier_lower_bound: Vec::new(),
                },
            ),
        ];
        module.execution.unoptimized_behavior = module
            .machines
            .iter()
            .map(UnoptimizedMachineBehavior::capture)
            .collect();
        // Native optimization has removed the Trap. The selected composition must
        // still answer for the original operation retained in the published input.
        module.machines[1].blocks[0].terminator = Terminator::ReturnUnit {
            edge,
            cleanup_actions: Vec::new().into(),
        };
        let exclusions =
            BehaviorExclusions::from_selections([BehaviorExclusion::CrashCause(CrashCause::Trap)]);
        let providers = build_providers::selections::SelectedProviderPlanFacts::default();
        let check = |module: &TerminalModule, scope: Option<&[MachineId]>| {
            exclusions.validate_semantic_scope(module, entry, scope, &providers, "linux_x86_64")
        };
        assert!(check(&module, Some(&[entry])).is_ok());
        let diagnostic = check(&module, Some(&[entry, private])).unwrap_err();
        assert!(
            diagnostic[0]
                .message
                .contains("behavior exclusion violated: crash cause Trap is reachable")
        );
        // Unsorted selected scopes still recognize `entry` and check every member.
        let unsorted_diagnostic = check(&module, Some(&[private, entry])).unwrap_err();
        assert!(
            unsorted_diagnostic[0]
                .message
                .contains("behavior exclusion violated: crash cause Trap is reachable")
        );
        assert!(
            check(&module, None).unwrap_err()[0]
                .message
                .contains("need the selected execution scope")
        );

        // A direct invocation brings the private body into even the single-entry scope.
        module.execution.unoptimized_behavior[0].operations.push(
            UnoptimizedBehaviorOperation::Invocation {
                block,
                site: InvocationSite::Operation(OperationId::new(1).unwrap()),
                callee: private,
            },
        );
        assert!(
            check(&module, Some(&[entry])).unwrap_err()[0]
                .message
                .contains("behavior exclusion violated")
        );
        module.execution.unoptimized_behavior[1].operations.clear();
        assert!(check(&module, None).is_ok());
        module.execution.unoptimized_behavior.pop();
        assert!(
            check(&module, Some(&[entry])).unwrap_err()[0]
                .message
                .contains("cannot establish behavior exclusions")
        );
    }

    fn inspect(module: &TerminalModule, excluded: ServiceId) -> BehaviorExclusionReport {
        inspect_with_providers(module, excluded, &Default::default())
    }

    fn inspect_with_providers(
        module: &TerminalModule,
        excluded: ServiceId,
        providers: &build_providers::selections::SelectedProviderPlanFacts,
    ) -> BehaviorExclusionReport {
        let exclusions =
            BehaviorExclusions::from_selections([BehaviorExclusion::Service(excluded)]);
        let index = ClosureIndex::build(module, &exclusions, providers, "linux_x86_64", &[]);
        let mut report = BehaviorExclusionReport::default();
        let mut candidates_buf = Vec::new();
        inspect_boundary(
            module,
            &index,
            MachineId::new(1).unwrap(),
            MachineId::new(1).unwrap(),
            BlockId::new(1).unwrap(),
            InvocationSite::Operation(OperationId::new(1).unwrap()),
            BoundaryMachineId::new(1).unwrap(),
            &exclusions,
            providers,
            "linux_x86_64",
            &[],
            &mut candidates_buf,
            &mut report,
            &mut VecDeque::new(),
        );
        report
    }

    #[test]
    fn visited_machines_and_service_reach_index_handle_dense_overflow_and_parents() {
        let mut visited = VisitedMachines::new(4);
        let small = MachineId::new(3).unwrap();
        let large = MachineId::new(999_999_999).unwrap();
        assert!(!visited.contains(small));
        assert!(visited.insert(small));
        assert!(visited.contains(small));
        assert!(!visited.insert(small));
        assert!(!visited.contains(large));
        assert!(visited.insert(large));
        assert!(visited.contains(large));
        assert!(!visited.insert(large));

        let module = module();
        let owner = ServiceId::new(1).unwrap();
        let parent = ServiceId::new(2).unwrap();
        let child = ServiceId::new(3).unwrap();
        let exclusions = BehaviorExclusions::from_selections([BehaviorExclusion::Service(parent)]);
        let empty_providers = build_providers::selections::SelectedProviderPlanFacts::default();
        let index = ClosureIndex::build(&module, &exclusions, &empty_providers, "", &[]);
        assert!(!index.service_can_reach_excluded(&module, &exclusions, owner));
        assert!(index.service_can_reach_excluded(&module, &exclusions, parent));
        assert!(index.service_can_reach_excluded(&module, &exclusions, child));

        let mut unsorted = module.clone();
        unsorted.interfaces.services.reverse();
        let unsorted_index = ClosureIndex::build(&unsorted, &exclusions, &empty_providers, "", &[]);
        assert!(unsorted_index.service_can_reach_excluded(&unsorted, &exclusions, owner));

        let mut duplicate = module;
        duplicate
            .interfaces
            .services
            .push(duplicate.interfaces.services[0].clone());
        let duplicate_index =
            ClosureIndex::build(&duplicate, &exclusions, &empty_providers, "", &[]);
        assert!(duplicate_index.service_can_reach_excluded(&duplicate, &exclusions, owner));
    }

    #[test]
    fn checked_provider_coverage_follows_only_the_selected_package_and_requires_its_body() {
        use build_providers::plans::{
            ProviderBinding, ProviderPlan, ProviderPlanRow, ServiceMethod,
        };
        use semantic_vocabulary::PackageKeyIdentity;
        use terminal_psi::{ProviderRefinement, ProviderSignature};

        let mut module = module();
        let boundary = &module.interfaces.boundary_machines[0];
        let requirement_name = module
            .identities
            .text(boundary.identity)
            .unwrap()
            .to_owned();
        let machine_name = "Provider::read()";
        let mut plan = ProviderPlan {
            name: "checked".into(),
            provider_declaration: Some("CheckedMap".into()),
            provider_type: "Provider".into(),
            target: "linux_x86_64".into(),
            ..ProviderPlan::default()
        };
        plan.provider_application = plan.identities.intern("Provider");
        let declaration = std::sync::Arc::make_mut(&mut plan.schema.declaration);
        declaration.trait_name = declaration.identities.intern("Interface");
        let requirement = declaration.identities.intern(&requirement_name);
        declaration.methods.push(ServiceMethod {
            name: "read".into(),
            requirement_owner: "Interface".into(),
            requirement_identity: requirement,
            ..ServiceMethod::default()
        });
        let selected_package = PackageKeyIdentity::from_digest([1; 32]);
        plan.origin_package_identity = selected_package;
        let other_package = PackageKeyIdentity::from_digest([2; 32]);
        let requirement_identity = plan.identities.intern(&requirement_name);
        plan.rows.push(ProviderPlanRow {
            method: "read".into(),
            requirement_identity,
            declared_requirement_identity: requirement_identity,
            calling_signature: None,
            requirement_lifetime_partition: Vec::new(),
            admitted_same_stack_bytes: 0,
            binding: ProviderBinding::CheckedAdapter {
                machine_identity: plan.identities.intern(machine_name),
                machine_package_identity: selected_package,
            },
        });
        let providers =
            build_providers::selections::SelectedProviderPlanFacts::from_selected_plans(vec![plan])
                .unwrap();
        let mut identities = std::mem::take(&mut module.identities).into_builder();
        let machine = identities.intern(machine_name);
        let candidate = ProviderCandidateConformance {
            boundary: boundary.id,
            requirement_identity: boundary.identity,
            source_requirement_identity: boundary.identity,
            declaration_application: Default::default(),
            receiving_application: Default::default(),
            receiving_region_arguments: Vec::new(),
            provider_identity: identities.intern("Provider"),
            provider_declaration: NominalDeclarationIdentity::new(identities.intern("CheckedMap")),
            candidate_identity: machine,
            source_candidate_identity: machine,
            source_candidate_package_identity: selected_package,
            candidate: MachineId::new(7).unwrap(),
            signature: ProviderSignature::empty(),
            refinement: ProviderRefinement::empty(),
        };
        module.identities = identities.build();
        let selected_machine = candidate.candidate;
        module.interfaces.provider_candidates = vec![
            ProviderCandidateConformance {
                candidate: MachineId::new(8).unwrap(),
                source_candidate_package_identity: other_package,
                ..candidate.clone()
            },
            candidate,
        ];
        let report = |module: &TerminalModule| {
            inspect_with_providers(module, ServiceId::new(1).unwrap(), &providers)
        };
        // Missing machine bodies expose exactly which selected calls were followed.
        let selected = report(&module);
        assert_eq!(selected.gaps.len(), 1, "{selected:?}");
        assert_eq!(
            selected.gaps[0].kind,
            EvidenceGapKind::UnknownCallee(selected_machine)
        );
        module.interfaces.provider_candidates.pop();
        for _ in 0..2 {
            let missing = report(&module);
            assert!(
                matches!(
                    missing.gaps.as_slice(),
                    [EvidenceGap {
                        kind: EvidenceGapKind::ProviderRealization { .. },
                        ..
                    }]
                ),
                "{missing:?}",
            );
            module.interfaces.provider_candidates.clear();
        }
    }

    #[test]
    fn boundary_exclusions_follow_declared_reach_without_implicit_ownership() {
        let mut module = module();
        let owner = ServiceId::new(1).unwrap();
        let empty = inspect(&module, owner);
        assert!(empty.prohibited.is_empty(), "{empty:?}");
        assert!(empty.gaps.is_empty(), "{empty:?}");
        module.interfaces.boundary_machines[0]
            .fixed_service_reach
            .push(owner);
        let reached = inspect(&module, owner);
        assert!(
            reached
                .prohibited
                .iter()
                .any(|row| row.exclusion == BehaviorExclusion::Service(owner)),
            "{reached:?}"
        );
        module.interfaces.boundary_machines[0]
            .fixed_service_reach
            .clear();
        module.interfaces.boundary_machines[0]
            .fixed_service_reach
            .push(ServiceId::new(3).unwrap());
        let reached = inspect(&module, ServiceId::new(2).unwrap());
        assert!(
            reached
                .prohibited
                .iter()
                .any(|row| row.exclusion == BehaviorExclusion::Service(ServiceId::new(2).unwrap())),
            "{reached:?}"
        );
        assert!(
            inspect(&module, ServiceId::new(1).unwrap())
                .prohibited
                .is_empty()
        );
        module.interfaces.boundary_machines[0]
            .fixed_service_reach
            .clear();
        module.interfaces.boundary_machines[0]
            .published_service_ceiling
            .push(owner);
        let report = inspect(&module, owner);
        assert!(
            report
                .prohibited
                .iter()
                .any(|row| row.exclusion == BehaviorExclusion::Service(owner)),
            "{report:?}"
        );
    }

    #[test]
    fn installation_bound_ceiling_defers_to_silent_checked_adapter_while_fixed_reach_still_rejects()
    {
        use build_providers::plans::{
            ProviderBinding, ProviderPlan, ProviderPlanRow, ServiceMethod,
        };
        use semantic_vocabulary::{ContractId, EdgeId, PackageKeyIdentity};
        use terminal_psi::{
            Block, MachineContract, ProviderRefinement, ProviderSignature, TerminalMachine,
            Terminator, UnoptimizedMachineBehavior,
        };

        let mut module = module();
        let console = ServiceId::new(2).unwrap();
        let entry = MachineId::new(1).unwrap();
        let silent = MachineId::new(7).unwrap();
        let block = BlockId::new(1).unwrap();
        let edge = EdgeId::new(1).unwrap();
        let plain = |id| TerminalMachine {
            call_formations: Default::default(),
            assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id,
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: block,
            blocks: vec![Block::plain(
                block,
                Vec::new(),
                Terminator::ReturnUnit {
                    edge,
                    cleanup_actions: Vec::new().into(),
                },
            )]
            .into(),
            contract: MachineContract::empty(ContractId::new(1).unwrap()),
        };
        module.machines = vec![plain(entry), plain(silent)];
        module.execution.unoptimized_behavior = module
            .machines
            .iter()
            .map(UnoptimizedMachineBehavior::capture)
            .collect();
        let boundary = &module.interfaces.boundary_machines[0];
        let requirement_name = module
            .identities
            .text(boundary.identity)
            .unwrap()
            .to_owned();
        let machine_name = "Silent::read()";
        let selected_package = PackageKeyIdentity::from_digest([9; 32]);
        let mut plan = ProviderPlan {
            name: "silent".into(),
            provider_declaration: Some("Silent".into()),
            provider_type: "Silent".into(),
            target: "linux_x86_64".into(),
            origin_package_identity: selected_package,
            ..ProviderPlan::default()
        };
        plan.provider_application = plan.identities.intern("Silent");
        let declaration = std::sync::Arc::make_mut(&mut plan.schema.declaration);
        declaration.trait_name = declaration.identities.intern("Interface");
        let req = declaration.identities.intern(&requirement_name);
        declaration.methods.push(ServiceMethod {
            name: "read".into(),
            requirement_owner: "Interface".into(),
            requirement_identity: req,
            ..ServiceMethod::default()
        });
        let req_id = plan.identities.intern(&requirement_name);
        plan.rows.push(ProviderPlanRow {
            method: "read".into(),
            requirement_identity: req_id,
            declared_requirement_identity: req_id,
            calling_signature: None,
            requirement_lifetime_partition: Vec::new(),
            admitted_same_stack_bytes: 0,
            binding: ProviderBinding::CheckedAdapter {
                machine_identity: plan.identities.intern(machine_name),
                machine_package_identity: selected_package,
            },
        });
        let providers =
            build_providers::selections::SelectedProviderPlanFacts::from_selected_plans(vec![plan])
                .unwrap();
        let mut identities = std::mem::take(&mut module.identities).into_builder();
        let machine = identities.intern(machine_name);
        let candidate = ProviderCandidateConformance {
            boundary: boundary.id,
            requirement_identity: boundary.identity,
            source_requirement_identity: boundary.identity,
            declaration_application: Default::default(),
            receiving_application: Default::default(),
            receiving_region_arguments: Vec::new(),
            provider_identity: identities.intern("Silent"),
            provider_declaration: NominalDeclarationIdentity::new(identities.intern("Silent")),
            candidate_identity: machine,
            source_candidate_identity: machine,
            source_candidate_package_identity: selected_package,
            candidate: silent,
            signature: ProviderSignature::empty(),
            refinement: ProviderRefinement::empty(),
        };
        module.identities = identities.build();
        module.interfaces.provider_candidates = vec![candidate];

        // Case 1: Installation-bound broad allowance (`reaches <= Console`):
        // `published_service_ceiling = [console]`, `fixed_service_reach = []`.
        // Selecting the verified silent checked adapter satisfies `exclude_service::<Console>`.
        module.interfaces.boundary_machines[0].service_reach_is_installation_bound = true;
        module.interfaces.boundary_machines[0].published_service_ceiling = vec![console];
        module.interfaces.boundary_machines[0]
            .fixed_service_reach
            .clear();
        let silent_report = inspect_with_providers(&module, console, &providers);
        assert_eq!(
            silent_report.verdict(),
            BehaviorExclusionVerdict::Satisfied,
            "{silent_report:?}"
        );

        // Case 2: Explicit semantic Console boundary invocation (`reaches Console`):
        // `fixed_service_reach = [console]`. Even with the exact same silent checked
        // adapter, the semantic service exclusion rejects.
        module.interfaces.boundary_machines[0].service_reach_is_installation_bound = false;
        module.interfaces.boundary_machines[0].fixed_service_reach = vec![console];
        let fixed_report = inspect_with_providers(&module, console, &providers);
        assert_eq!(
            fixed_report.verdict(),
            BehaviorExclusionVerdict::Prohibited,
            "{fixed_report:?}"
        );
    }

    #[test]
    fn open_callable_contract_on_later_entry_still_inspects_shared_helper_and_entry() {
        use semantic_vocabulary::{
            CallableContractId, ContractId, CrashCause, EdgeId, ScalarQualificationSetId, ValueId,
        };
        use terminal_psi::{
            Block, CrashRouteBucket, MachineContract, Operation, OperationResult,
            TerminalCallableContract, TerminalCallableEnvelope, TerminalCallableTermination,
            TerminalMachine, TerminalMachineResult, Terminator, UnoptimizedMachineBehavior,
            ValueDeclaration,
        };

        let mut module = module();
        let entry_a = MachineId::new(1).unwrap();
        let entry_b = MachineId::new(2).unwrap();
        let helper = MachineId::new(3).unwrap();
        let block = BlockId::new(1).unwrap();
        let edge = EdgeId::new(1).unwrap();
        let contract = CallableContractId::new(1).unwrap();
        let parent_service = ServiceId::new(2).unwrap();
        let child_service = ServiceId::new(3).unwrap();

        let mut identities = std::mem::take(&mut module.identities).into_builder();
        let contract_identity = identities.intern("open_callback");
        module.identities = identities.build();

        let mut callable_proof = MachineContract::empty(ContractId::new(1).unwrap());
        callable_proof.crash_routes.push(CrashRouteBucket {
            cause: CrashCause::Trap,
            alternatives: Vec::new(),
        });
        module
            .execution
            .callables
            .contracts
            .push(TerminalCallableContract {
                id: contract,
                identity: contract_identity,
                requirement: None,
                scalar_parameters: Vec::new(),
                parameter_order: Vec::new(),
                structural_parameters: Vec::new(),
                result: BoundaryMachineResult::Unit,
                proof_result: TerminalMachineResult::Unit,
                entry_claim_paths: Vec::new(),
                result_claim_paths: Vec::new(),
                proof: callable_proof,
                evidence_contract: Vec::new(),
                envelope: TerminalCallableEnvelope {
                    service_reach: vec![child_service],
                    invocations: Vec::new(),
                    suspends: false,
                    blocks: false,
                    termination: TerminalCallableTermination::NotGuaranteed,
                },
            });

        let make_machine = |id, parameters, operations| {
            let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
            contract.parameters = parameters;
            let mut entry_block = Block::plain(
                block,
                Vec::new(),
                Terminator::ReturnUnit {
                    edge,
                    cleanup_actions: Vec::new().into(),
                },
            );
            entry_block.operations = operations;
            TerminalMachine {
                call_formations: Default::default(),
                assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
                assembly_verbatim: false,
                id,
                attachment: None,
                ranked_scc: None,
                structural_places: Default::default(),
                block_entry_claims: Default::default(),
                loan_completions: Default::default(),
                content_identity_reshuffles: Default::default(),
                content_partition_compositions: Default::default(),
                entry: block,
                blocks: vec![entry_block].into(),
                contract,
            }
        };

        let callable_parameter = vec![ValueDeclaration {
            id: ValueId::new(1).unwrap(),
            scalar_type: ScalarType::Callable(contract),
            qualifications: ScalarQualificationSetId::ZERO,
            secrecy: Default::default(),
        }];
        let helper_call_op = Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::CallMachine {
                callee: ValueId::new(1).unwrap(),
                contract,
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                claim_transfers: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
                crash_continuations: Vec::new().into(),
            },
        );
        module.machines = vec![
            make_machine(entry_a, Vec::new(), Default::default()),
            make_machine(entry_b, callable_parameter.clone(), Default::default()),
            make_machine(helper, callable_parameter, vec![helper_call_op].into()),
        ];
        module.execution.unoptimized_behavior = module
            .machines
            .iter()
            .map(UnoptimizedMachineBehavior::capture)
            .collect();
        // Both `entry_a` (no open callable) and `entry_b` (open callable `contract`) invoke `helper`.
        for caller_index in [0usize, 1usize] {
            module.execution.unoptimized_behavior[caller_index]
                .operations
                .push(UnoptimizedBehaviorOperation::Invocation {
                    block,
                    site: InvocationSite::Operation(OperationId::new(1).unwrap()),
                    callee: helper,
                });
        }

        let providers = build_providers::selections::SelectedProviderPlanFacts::default();
        let trap_exclusions =
            BehaviorExclusions::from_selections([BehaviorExclusion::CrashCause(CrashCause::Trap)]);
        let service_exclusions =
            BehaviorExclusions::from_selections([BehaviorExclusion::Service(parent_service)]);

        // Positive twin: `entry_a` alone has no open callable parameter.
        assert_eq!(
            establish_behavior_exclusions_with_components(
                &module,
                &[entry_a],
                &trap_exclusions,
                &providers,
                "linux_x86_64",
                &[],
            )
            .verdict(),
            BehaviorExclusionVerdict::Satisfied
        );

        // Negative twin 1: `entry_a` visiting `helper` first must not mask `entry_b`'s open callable.
        assert_eq!(
            establish_behavior_exclusions_with_components(
                &module,
                &[entry_a, entry_b],
                &trap_exclusions,
                &providers,
                "linux_x86_64",
                &[],
            )
            .verdict(),
            BehaviorExclusionVerdict::Prohibited
        );
        assert_eq!(
            establish_behavior_exclusions_with_components(
                &module,
                &[entry_a, entry_b],
                &service_exclusions,
                &providers,
                "linux_x86_64",
                &[],
            )
            .verdict(),
            BehaviorExclusionVerdict::Prohibited
        );

        // Negative twin 2: `entry_a` visiting `helper` first must not skip `helper` itself as a later entry.
        assert_eq!(
            establish_behavior_exclusions_with_components(
                &module,
                &[entry_a, helper],
                &trap_exclusions,
                &providers,
                "linux_x86_64",
                &[],
            )
            .verdict(),
            BehaviorExclusionVerdict::Prohibited
        );

        // WaveBodySlab parity: clearing `machine.blocks` after packing produces identical verdicts.
        let mut slab_module = module.clone();
        slab_module.pack_wave_bodies_and_clear_blocks();
        assert!(slab_module.machines.iter().all(|row| row.blocks.is_empty()));
        assert_eq!(
            establish_behavior_exclusions_with_components(
                &slab_module,
                &[entry_a, entry_b],
                &service_exclusions,
                &providers,
                "linux_x86_64",
                &[],
            )
            .verdict(),
            BehaviorExclusionVerdict::Prohibited
        );
        assert_eq!(
            establish_behavior_exclusions_with_components(
                &slab_module,
                &[entry_a, helper],
                &trap_exclusions,
                &providers,
                "linux_x86_64",
                &[],
            )
            .verdict(),
            BehaviorExclusionVerdict::Prohibited
        );
    }
}
