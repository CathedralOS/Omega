#![deny(clippy::wildcard_enum_match_arm)]
// Proof-application reachability computes which machines, declarations, and
// concrete invocation edges a scope actually uses once static callback binders,
// provider realizations, affine cleanup targets, and dynamic realizations are
// expanded. A `ProofApplicationPlan` holds the product-selected machines and
// declaration dependency rows in flat arenas; `ProofApplications` pairs that
// plan with any `ProofApplicationCalls` summary (such as `ProofCallGraph`) and
// lazily caches sorted machine/state/dependency indices in `OnceLock`s.
//
// `walk_applications<const COLLECT_DETAILS: bool>` specializes the traversal:
// membership and incremental `invocation_machines_walk` queries instantiate
// `COLLECT_DETAILS = false` so they skip recording `raw_calls` and
// `ProofInvocationEdge`s, while detailed reachability queries instantiate
// `true` and deduplicate `raw_calls` while preserving first-seen order.
// `VisitedApplications` keeps visited-set overhead flat by handling the common
// empty-binding case with a `Vec<bool>` bitmap and chaining bound applications
// per machine slot in an intrusive `u32` list.

// This module operates purely on opaque `Declaration` tokens and arena-backed
// call summaries through `ProofApplicationCalls`; it does not inspect ASTs,
// types, or Psi instructions directly.

// Unit tests covering binder expansion, dependency closures, capture, and
// incremental walks live in `mod tests` at the bottom of this file.

//! Queries proof applications from the declarations and calls carried in one scope.
#![forbid(unsafe_code)]

use arena::{Arena, HandleSpan};

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ProofApplicationMachine<Declaration: 'static> {
    pub machine: Declaration,
    pub states: HandleSpan<Declaration>,
    pub binders: HandleSpan<Declaration>,
    pub dynamic_realizations: HandleSpan<Declaration>,
    pub product_selected: bool,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ProofDeclarationDependencies<Declaration: 'static> {
    pub declaration: Declaration,
    pub dependencies: HandleSpan<Declaration>,
    pub signatures: HandleSpan<Declaration>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ProofApplicationPlan<Declaration: 'static> {
    pub machines: Arena<ProofApplicationMachine<Declaration>>,
    pub symbols: Arena<Declaration>,
    pub declaration_dependencies: Arena<ProofDeclarationDependencies<Declaration>>,
    pub declarations: HandleSpan<Declaration>,
    pub obligation_owners: HandleSpan<Declaration>,
    pub provider_candidates: Arena<(Declaration, Declaration)>,
    pub has_obligations: bool,
    pub unscoped_recipe: bool,
}

impl<Declaration: Copy + Eq + Default + 'static> ProofApplicationPlan<Declaration> {
    pub fn callable(&self, symbol: Declaration) -> Option<Declaration> {
        self.called_machine(symbol).map(|row| row.machine)
    }

    /// The product-selected machine named by `symbol`, or else the one that
    /// declares `symbol` as one of its states.
    fn called_machine(&self, symbol: Declaration) -> Option<&ProofApplicationMachine<Declaration>> {
        let selected = || {
            self.machines
                .iter()
                .map(|(_, row)| row)
                .filter(|row| row.product_selected)
        };
        selected().find(|row| row.machine == symbol).or_else(|| {
            selected().find(|row| self.symbols.span_or_empty(row.states).contains(&symbol))
        })
    }

    pub fn declaration_closure(&self, declarations: &[Declaration]) -> Vec<Declaration> {
        let mut roots = self.declaration_dependencies(declarations);
        self.retain_declaration_signatures(&mut roots);
        roots
    }

    #[cfg(test)]
    fn declaration_membership(&self, machines: &[Declaration]) -> Vec<Declaration> {
        let mut roots = self.declaration_dependencies(machines);
        roots.retain(|root| !machines.contains(root));
        self.retain_declaration_signatures(&mut roots);
        roots
    }

    fn declaration_dependencies(&self, declarations: &[Declaration]) -> Vec<Declaration> {
        let mut roots = declarations.to_vec();
        if self.declaration_dependencies.is_empty() || roots.is_empty() {
            return roots;
        }
        let mut next = 0;
        while let Some(owner) = roots.get(next).copied() {
            next += 1;
            for (_, row) in self
                .declaration_dependencies
                .iter()
                .filter(|(_, row)| row.declaration == owner)
            {
                for dependency in self.symbols.span_or_empty(row.dependencies) {
                    if !roots.contains(dependency) {
                        roots.push(*dependency);
                    }
                }
            }
        }
        roots
    }

    fn retain_declaration_signatures(&self, roots: &mut Vec<Declaration>) {
        if self.declaration_dependencies.is_empty() || roots.is_empty() {
            return;
        }
        // Snapshot the dependency-closure prefix so signatures appended by
        // earlier rows cannot spuriously match later rows based on row order.
        let dependency_count = roots.len();
        for (_, row) in self.declaration_dependencies.iter() {
            if roots[..dependency_count].contains(&row.declaration) {
                roots.extend(self.symbols.span_or_empty(row.signatures));
            }
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
struct Binding<Declaration> {
    parameter: Declaration,
    selected: Declaration,
    arguments: Vec<Binding<Declaration>>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct Application<Declaration> {
    machine: Declaration,
    bindings: Vec<Binding<Declaration>>,
}

/// Flat visited-application table replacing `vec![Vec::new(); slot_count]`.
/// Empty-binding applications use an O(1) `seen_empty` bitmap with zero clones;
/// bound applications are chained per machine slot in a flat intrusive `u32` list.
struct VisitedApplications<Declaration> {
    seen_empty: Vec<bool>,
    bound_head: Vec<u32>,
    bound_nodes: Vec<(Application<Declaration>, u32)>,
}

impl<Declaration: Copy + Eq> VisitedApplications<Declaration> {
    const NO_NODE: u32 = u32::MAX;

    fn new(slot_count: usize) -> Self {
        Self {
            seen_empty: vec![false; slot_count],
            bound_head: vec![Self::NO_NODE; slot_count],
            bound_nodes: Vec::new(),
        }
    }

    #[inline]
    fn slot_count(&self) -> usize {
        self.seen_empty.len()
    }

    fn insert(&mut self, machine_slot: usize, application: &Application<Declaration>) -> bool {
        if application.bindings.is_empty() {
            if self.seen_empty[machine_slot] {
                return false;
            }
            self.seen_empty[machine_slot] = true;
            return true;
        }
        let mut node = self.bound_head[machine_slot];
        while node != Self::NO_NODE {
            let (existing, next) = &self.bound_nodes[node as usize];
            if existing == application {
                return false;
            }
            node = *next;
        }
        let next = self.bound_head[machine_slot];
        self.bound_head[machine_slot] = self.bound_nodes.len() as u32;
        self.bound_nodes.push((application.clone(), next));
        true
    }
}

impl<Declaration: Copy> Application<Declaration> {
    pub fn machine(&self) -> Declaration {
        self.machine
    }
}

pub struct ProofInvocationEdge<Declaration> {
    pub source: Application<Declaration>,
    pub target: Application<Declaration>,
    pub call_ordinal: Option<usize>,
    pub provider: bool,
    pub static_delegation: bool,
}

pub struct ProofApplications<'a, Declaration: 'static, Calls> {
    plan: &'a ProofApplicationPlan<Declaration>,
    operational: &'a Calls,
    rows: std::sync::OnceLock<MachineRows<'a, Declaration>>,
    dependency_rows: std::sync::OnceLock<Vec<&'a ProofDeclarationDependencies<Declaration>>>,
}

struct MachineRows<'a, Declaration: 'static> {
    rows: Vec<&'a ProofApplicationMachine<Declaration>>,
    by_machine: Vec<(Declaration, usize)>,
    by_state: Vec<(Declaration, usize)>,
}

pub struct ProofApplicationReachability<Declaration> {
    pub machines: Vec<Declaration>,
    pub calls: Vec<Declaration>,
    pub invocations: Vec<ProofInvocationEdge<Declaration>>,
}

impl<'a, Declaration: Copy + Eq + Default + 'static, Calls: ProofApplicationCalls<Declaration>>
    ProofApplications<'a, Declaration, Calls>
{
    pub fn new(plan: &'a ProofApplicationPlan<Declaration>, operational: &'a Calls) -> Self {
        Self {
            plan,
            operational,
            rows: std::sync::OnceLock::new(),
            dependency_rows: std::sync::OnceLock::new(),
        }
    }

    fn rows(&self) -> &MachineRows<'a, Declaration> {
        self.rows.get_or_init(|| {
            let rows = self
                .plan
                .machines
                .iter()
                .map(|(_, row)| row)
                .collect::<Vec<_>>();
            let mut by_machine = rows
                .iter()
                .enumerate()
                .map(|(position, row)| (row.machine, position))
                .collect::<Vec<_>>();
            if by_machine.len() > 1
                && !by_machine.is_sorted_by_key(|(symbol, _)| Calls::declaration_order(*symbol))
            {
                by_machine.sort_by_key(|(symbol, _)| Calls::declaration_order(*symbol));
            }
            let mut by_state = rows
                .iter()
                .enumerate()
                .flat_map(|(position, row)| {
                    self.plan
                        .symbols
                        .span_or_empty(row.states)
                        .iter()
                        .map(move |state| (*state, position))
                })
                .collect::<Vec<_>>();
            if by_state.len() > 1
                && !by_state.is_sorted_by_key(|(symbol, _)| Calls::declaration_order(*symbol))
            {
                by_state.sort_by_key(|(symbol, _)| Calls::declaration_order(*symbol));
            }
            MachineRows {
                rows,
                by_machine,
                by_state,
            }
        })
    }

    fn dependency_rows(&self) -> &[&'a ProofDeclarationDependencies<Declaration>] {
        self.dependency_rows.get_or_init(|| {
            let mut rows = self
                .plan
                .declaration_dependencies
                .iter()
                .map(|(_, row)| row)
                .collect::<Vec<_>>();
            if rows.len() > 1
                && !rows.is_sorted_by_key(|row| Calls::declaration_order(row.declaration))
            {
                rows.sort_by_key(|row| Calls::declaration_order(row.declaration));
            }
            rows
        })
    }

    fn matching_machine_slot(
        &self,
        symbol: Declaration,
        accepts: fn(&ProofApplicationMachine<Declaration>) -> bool,
    ) -> Option<(usize, &'a ProofApplicationMachine<Declaration>)> {
        let rows = self.rows();
        let find = |sorted: &[(Declaration, usize)]| {
            if sorted.is_empty() {
                return None;
            }
            let key = Calls::declaration_order(symbol);
            let first_key = Calls::declaration_order(sorted[0].0);
            if key < first_key || key > Calls::declaration_order(sorted[sorted.len() - 1].0) {
                return None;
            }
            let start = if key == first_key {
                0
            } else {
                1 + sorted[1..].partition_point(|(row, _)| Calls::declaration_order(*row) < key)
            };
            sorted[start..]
                .iter()
                .take_while(|(row, _)| Calls::declaration_order(*row) == key)
                .filter(|(row, _)| *row == symbol)
                .map(|(_, position)| (*position, rows.rows[*position]))
                .find(|(_, row)| accepts(row))
        };
        find(&rows.by_machine).or_else(|| find(&rows.by_state))
    }

    fn called_machine(
        &self,
        symbol: Declaration,
    ) -> Option<&'a ProofApplicationMachine<Declaration>> {
        self.called_machine_slot(symbol).map(|(_, row)| row)
    }

    fn called_machine_slot(
        &self,
        symbol: Declaration,
    ) -> Option<(usize, &'a ProofApplicationMachine<Declaration>)> {
        self.matching_machine_slot(symbol, |row| row.product_selected)
    }

    pub fn declarations(&self) -> &[Declaration] {
        self.plan.symbols.span_or_empty(self.plan.declarations)
    }

    fn declaration_membership_indexed(&self, machines: &[Declaration]) -> Vec<Declaration> {
        const LINEAR_LIMIT: usize = 16;
        if self.plan.declaration_dependencies.is_empty() || machines.is_empty() {
            return Vec::new();
        }
        let dependency_rows = self.dependency_rows();
        let machine_orders: Vec<(Calls::Order, Declaration)> = if machines.len() > LINEAR_LIMIT {
            let mut orders: Vec<(Calls::Order, Declaration)> = machines
                .iter()
                .map(|&machine| (Calls::declaration_order(machine), machine))
                .collect();
            if !orders.is_sorted_by_key(|(order, _)| order) {
                orders.sort_unstable_by(|left, right| left.0.cmp(&right.0));
            }
            orders
        } else {
            Vec::new()
        };
        let is_machine = |candidate: Declaration| -> bool {
            if machine_orders.is_empty() {
                machines.contains(&candidate)
            } else {
                let key = Calls::declaration_order(candidate);
                if key < machine_orders[0].0 || key > machine_orders[machine_orders.len() - 1].0 {
                    return false;
                }
                let start = if key == machine_orders[0].0 {
                    0
                } else {
                    1 + machine_orders[1..].partition_point(|(order, _)| *order < key)
                };
                machine_orders[start..]
                    .iter()
                    .take_while(|(order, _)| *order == key)
                    .any(|(_, machine)| *machine == candidate)
            }
        };

        let mut visited_rows = vec![0u64; dependency_rows.len().div_ceil(64)];
        let mut worklist = machines.to_vec();
        let mut declarations = Vec::new();
        let mut worklist_head = 0usize;
        while worklist_head < worklist.len() {
            let owner = worklist[worklist_head];
            worklist_head += 1;
            let owner_key = Calls::declaration_order(owner);
            let first_dep_key = Calls::declaration_order(dependency_rows[0].declaration);
            if owner_key < first_dep_key
                || owner_key
                    > Calls::declaration_order(
                        dependency_rows[dependency_rows.len() - 1].declaration,
                    )
            {
                continue;
            }
            let start = if owner_key == first_dep_key {
                0
            } else {
                1 + dependency_rows[1..]
                    .partition_point(|row| Calls::declaration_order(row.declaration) < owner_key)
            };
            if start >= dependency_rows.len()
                || Calls::declaration_order(dependency_rows[start].declaration) != owner_key
            {
                continue;
            }
            let owner_is_machine = is_machine(owner);
            for (offset, &row) in dependency_rows[start..].iter().enumerate() {
                if Calls::declaration_order(row.declaration) != owner_key {
                    break;
                }
                if row.declaration != owner {
                    continue;
                }
                let row_index = start + offset;
                let word_index = row_index >> 6;
                let bit = 1u64 << (row_index & 63);
                if (visited_rows[word_index] & bit) != 0 {
                    continue;
                }
                visited_rows[word_index] |= bit;
                if !owner_is_machine {
                    declarations.extend_from_slice(self.plan.symbols.span_or_empty(row.signatures));
                }
                for &dependency in self.plan.symbols.span_or_empty(row.dependencies) {
                    if !is_machine(dependency) {
                        declarations.push(dependency);
                    }
                    worklist.push(dependency);
                }
            }
        }
        declarations
    }

    fn initial_pending(
        &self,
        selected_product: bool,
        roots: Option<&[Declaration]>,
    ) -> Vec<Application<Declaration>> {
        let mut pending = roots
            .into_iter()
            .flatten()
            .map(|root| Application {
                machine: *root,
                bindings: Vec::new(),
            })
            .collect::<Vec<_>>();
        if roots.is_none() && selected_product {
            for (_, machine) in self.plan.machines.iter() {
                if machine.product_selected {
                    pending.push(Application {
                        machine: machine.machine,
                        bindings: Vec::new(),
                    });
                }
            }
        }
        pending
    }

    pub fn membership(
        &self,
        selected_product: bool,
        providers: &[(Declaration, Declaration)],
        roots: Option<&[Declaration]>,
    ) -> (Vec<Declaration>, Vec<Declaration>) {
        let provider_index = index_provider_edges::<Declaration, Calls>(providers);
        let mut visited = VisitedApplications::new(self.rows().rows.len());
        let machines = self
            .walk_applications::<false>(
                &provider_index,
                self.initial_pending(selected_product, roots),
                &mut visited,
            )
            .machines;
        let mut declarations = self.declaration_membership_indexed(&machines);
        if declarations.len() > 1 {
            let mut needs_sort = false;
            let mut needs_dedup = false;
            for pair in declarations.windows(2) {
                match Calls::declaration_order(pair[0]).cmp(&Calls::declaration_order(pair[1])) {
                    std::cmp::Ordering::Less => {}
                    std::cmp::Ordering::Equal => needs_dedup = true,
                    std::cmp::Ordering::Greater => {
                        needs_sort = true;
                        needs_dedup = true;
                        break;
                    }
                }
            }
            if needs_sort {
                declarations
                    .sort_unstable_by_key(|declaration| Calls::declaration_order(*declaration));
            }
            if needs_dedup {
                declarations.dedup();
            }
        }
        (machines, declarations)
    }

    pub fn reachability(
        &self,
        selected_product: bool,
        provider_edges: &[(Declaration, Declaration)],
        roots: Option<&[Declaration]>,
    ) -> ProofApplicationReachability<Declaration> {
        let provider_index = index_provider_edges::<Declaration, Calls>(provider_edges);
        let mut visited = VisitedApplications::new(self.rows().rows.len());
        self.walk_applications::<true>(
            &provider_index,
            self.initial_pending(selected_product, roots),
            &mut visited,
        )
    }

    pub fn invocation_reachability(
        &self,
        provider_edges: &[(Declaration, Declaration)],
        roots: &[Declaration],
    ) -> ProofApplicationReachability<Declaration> {
        let provider_index = index_provider_edges::<Declaration, Calls>(provider_edges);
        let mut visited = VisitedApplications::new(self.rows().rows.len());
        self.walk_applications::<true>(&provider_index, invocation_roots(roots), &mut visited)
    }

    /// Reuses the same proof invocation walk as new roots become known.
    /// The selected provider edges stay fixed for the walk.
    pub fn invocation_machines_walk<'walk>(
        &'walk self,
        provider_edges: &'walk [(Declaration, Declaration)],
    ) -> impl FnMut(&[Declaration]) -> Vec<Declaration> + 'walk {
        let provider_index = index_provider_edges::<Declaration, Calls>(provider_edges);
        let mut visited = VisitedApplications::new(self.rows().rows.len());
        move |roots| {
            self.walk_applications::<false>(&provider_index, invocation_roots(roots), &mut visited)
                .machines
        }
    }

    fn walk_applications<const COLLECT_DETAILS: bool>(
        &self,
        provider_index: &[(Calls::Order, Declaration, Declaration)],
        mut pending: Vec<Application<Declaration>>,
        visited: &mut VisitedApplications<Declaration>,
    ) -> ProofApplicationReachability<Declaration> {
        let mut machines = Vec::new();
        let mut seen_machines = vec![false; visited.slot_count()];
        let mut raw_calls: Vec<(Calls::Order, usize, Declaration)> = Vec::new();
        let mut invocations = Vec::new();
        while let Some(mut application) = pending.pop() {
            if COLLECT_DETAILS && application.machine != Declaration::default() {
                raw_calls.push((
                    Calls::declaration_order(application.machine),
                    raw_calls.len(),
                    application.machine,
                ));
            }
            let Some((machine_slot, machine)) = self.called_machine_slot(application.machine)
            else {
                continue;
            };
            application.machine = machine.machine;
            if !visited.insert(machine_slot, &application) {
                continue;
            }
            if !seen_machines[machine_slot] {
                seen_machines[machine_slot] = true;
                machines.push(machine.machine);
            }
            let mut call_ordinal = 0;
            let has_summary = self.operational.visit_calls(machine.machine, |call| {
                if COLLECT_DETAILS {
                    for coordinate in [call.state, call.operator] {
                        if coordinate != Declaration::default() {
                            raw_calls.push((
                                Calls::declaration_order(coordinate),
                                raw_calls.len(),
                                coordinate,
                            ));
                        }
                    }
                }
                let selected = application
                    .bindings
                    .iter()
                    .find(|binding| binding.parameter == call.binder);
                let (callee, bindings) = match selected {
                    Some(selected) => (selected.selected, selected.arguments.clone()),
                    None => (
                        call.callee,
                        resolve_bindings(self.operational, call.arguments, &application.bindings),
                    ),
                };
                let invoked = Application {
                    machine: callee,
                    bindings,
                };
                if COLLECT_DETAILS {
                    invocations.push(ProofInvocationEdge {
                        source: application.clone(),
                        target: invoked.clone(),
                        call_ordinal: Some(call_ordinal),
                        provider: false,
                        static_delegation: selected.is_some(),
                    });
                }
                pending.push(invoked);
                if !provider_index.is_empty() {
                    let requirement_machine = self.called_machine(callee).map(|row| row.machine);
                    let mut candidates = [callee; 4];
                    let mut candidate_count = 1usize;
                    if let Some(requirement_machine) = requirement_machine
                        && requirement_machine != callee
                    {
                        candidates[candidate_count] = requirement_machine;
                        candidate_count += 1;
                    }
                    for extra in [call.state, call.operator] {
                        if !candidates[..candidate_count].contains(&extra) {
                            candidates[candidate_count] = extra;
                            candidate_count += 1;
                        }
                    }
                    for &candidate in &candidates[..candidate_count] {
                        let key = Calls::declaration_order(candidate);
                        if key < provider_index[0].0
                            || key > provider_index[provider_index.len() - 1].0
                        {
                            continue;
                        }
                        let start = if key == provider_index[0].0 {
                            0
                        } else {
                            1 + provider_index[1..].partition_point(|(ord, _, _)| *ord < key)
                        };
                        for (ord, requirement, realization) in &provider_index[start..] {
                            if *ord != key {
                                break;
                            }
                            if *requirement == candidate {
                                pending.push(Application {
                                    machine: *realization,
                                    bindings: Vec::new(),
                                });
                                if COLLECT_DETAILS {
                                    invocations.push(ProofInvocationEdge {
                                        source: application.clone(),
                                        target: Application {
                                            machine: *realization,
                                            bindings: Vec::new(),
                                        },
                                        call_ordinal: Some(call_ordinal),
                                        provider: true,
                                        static_delegation: false,
                                    });
                                }
                            }
                        }
                    }
                }
                call_ordinal += 1;
            });
            if !has_summary {
                continue;
            }
            self.operational.visit_cleanup(machine.machine, |target| {
                if COLLECT_DETAILS {
                    invocations.push(ProofInvocationEdge {
                        source: application.clone(),
                        target: Application {
                            machine: target,
                            bindings: Vec::new(),
                        },
                        call_ordinal: None,
                        provider: false,
                        static_delegation: false,
                    });
                }
                pending.push(Application {
                    machine: target,
                    bindings: Vec::new(),
                });
            });
            for &realization in self
                .plan
                .symbols
                .span_or_empty(machine.dynamic_realizations)
            {
                if COLLECT_DETAILS {
                    invocations.push(ProofInvocationEdge {
                        source: application.clone(),
                        target: Application {
                            machine: realization,
                            bindings: Vec::new(),
                        },
                        call_ordinal: None,
                        provider: false,
                        static_delegation: false,
                    });
                }
                pending.push(Application {
                    machine: realization,
                    bindings: Vec::new(),
                });
            }
        }
        if COLLECT_DETAILS {
            for edge in &mut invocations {
                if let Some(machine) = self.called_machine(edge.target.machine) {
                    edge.target.machine = machine.machine;
                }
            }
            if raw_calls.len() > 1 {
                let mut needs_sort = false;
                let mut needs_dedup = false;
                for pair in raw_calls.windows(2) {
                    match pair[0].0.cmp(&pair[1].0) {
                        std::cmp::Ordering::Less => {}
                        std::cmp::Ordering::Equal => needs_dedup = true,
                        std::cmp::Ordering::Greater => {
                            needs_sort = true;
                            needs_dedup = true;
                            break;
                        }
                    }
                }
                if needs_sort {
                    raw_calls.sort_unstable_by(|left, right| {
                        left.0.cmp(&right.0).then(left.1.cmp(&right.1))
                    });
                }
                if needs_dedup {
                    raw_calls.dedup_by(|right, left| left.0 == right.0);
                    if needs_sort
                        && raw_calls.len() > 1
                        && !raw_calls.is_sorted_by_key(|&(_, first_seen, _)| first_seen)
                    {
                        raw_calls.sort_unstable_by_key(|&(_, first_seen, _)| first_seen);
                    }
                }
            }
        }
        let calls = if COLLECT_DETAILS {
            raw_calls.into_iter().map(|(_, _, decl)| decl).collect()
        } else {
            Vec::new()
        };
        ProofApplicationReachability {
            machines,
            calls,
            invocations,
        }
    }
}

fn index_provider_edges<Declaration: Copy, Calls: ProofApplicationCalls<Declaration>>(
    provider_edges: &[(Declaration, Declaration)],
) -> Vec<(Calls::Order, Declaration, Declaration)> {
    let mut index: Vec<(Calls::Order, Declaration, Declaration)> = provider_edges
        .iter()
        .map(|&(requirement, realization)| {
            (
                Calls::declaration_order(requirement),
                requirement,
                realization,
            )
        })
        .collect();
    if index.len() > 1 && !index.is_sorted_by_key(|(order, _, _)| order) {
        index.sort_by(|left, right| left.0.cmp(&right.0));
    }
    index
}

fn invocation_roots<Declaration: Copy>(roots: &[Declaration]) -> Vec<Application<Declaration>> {
    roots
        .iter()
        .map(|&machine| Application {
            machine,
            bindings: Vec::new(),
        })
        .collect()
}

const MAX_BINDING_DEPTH: usize = 256;

fn resolve_bindings<Declaration: Copy + Eq, Calls: ProofApplicationCalls<Declaration>>(
    plan: &Calls,
    arguments: Calls::Bindings,
    enclosing: &[Binding<Declaration>],
) -> Vec<Binding<Declaration>> {
    let mut active = Vec::new();
    resolve_bindings_guarded(plan, arguments, enclosing, &mut active)
}

fn resolve_bindings_guarded<Declaration: Copy + Eq, Calls: ProofApplicationCalls<Declaration>>(
    plan: &Calls,
    arguments: Calls::Bindings,
    enclosing: &[Binding<Declaration>],
    active: &mut Vec<Calls::Bindings>,
) -> Vec<Binding<Declaration>> {
    if active.len() >= MAX_BINDING_DEPTH || active.contains(&arguments) {
        return Vec::new();
    }
    active.push(arguments);
    let mut resolved = Vec::new();
    plan.visit_bindings(arguments, |parameter, selected, arguments| {
        let binding = match enclosing
            .iter()
            .find(|binding| binding.parameter == selected)
        {
            Some(enclosing) => Binding {
                parameter,
                selected: enclosing.selected,
                arguments: enclosing.arguments.clone(),
            },
            None => Binding {
                parameter,
                selected,
                arguments: resolve_bindings_guarded(plan, arguments, enclosing, active),
            },
        };
        resolved.push(binding);
    });
    active.pop();
    resolved
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ProofApplicationCall<Declaration, Bindings> {
    pub binder: Declaration,
    pub callee: Declaration,
    pub state: Declaration,
    pub operator: Declaration,
    pub arguments: Bindings,
}

pub trait ProofApplicationCalls<Declaration> {
    type Bindings: Copy + PartialEq;
    type Order: Ord;

    fn declaration_order(declaration: Declaration) -> Self::Order;

    fn visit_calls(
        &self,
        machine: Declaration,
        visit: impl FnMut(ProofApplicationCall<Declaration, Self::Bindings>),
    ) -> bool;
    fn visit_bindings(
        &self,
        bindings: Self::Bindings,
        visit: impl FnMut(Declaration, Declaration, Self::Bindings),
    );
    fn visit_cleanup(&self, machine: Declaration, visit: impl FnMut(Declaration));
}

#[derive(Debug, Clone, Default)]
pub struct ProofCallGraph<Declaration: 'static> {
    machines: Arena<ProofCallMachine<Declaration>>,
    pub calls:
        Arena<ProofApplicationCall<Declaration, HandleSpan<ProofStaticBinding<Declaration>>>>,
    pub bindings: Arena<ProofStaticBinding<Declaration>>,
    pub cleanup: Arena<Declaration>,
    // Only insert_machine can mutate the arena. Keep matching handles in
    // insertion order among equal declarations, including before finalization.
    machine_index: Vec<(Declaration, arena::Handle<ProofCallMachine<Declaration>>)>,
    split_runs: bool,
}

// The derived index does not participate in graph equality.
impl<Declaration: PartialEq> PartialEq for ProofCallGraph<Declaration> {
    fn eq(&self, other: &Self) -> bool {
        self.machines == other.machines
            && self.calls == other.calls
            && self.bindings == other.bindings
            && self.cleanup == other.cleanup
    }
}

impl<Declaration: Eq> Eq for ProofCallGraph<Declaration> {}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ProofCallMachine<Declaration: 'static> {
    pub machine: Declaration,
    pub calls:
        HandleSpan<ProofApplicationCall<Declaration, HandleSpan<ProofStaticBinding<Declaration>>>>,
    pub cleanup: HandleSpan<Declaration>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ProofStaticBinding<Declaration: 'static> {
    pub parameter: Declaration,
    pub selected: Declaration,
    pub arguments: HandleSpan<ProofStaticBinding<Declaration>>,
}

impl<Declaration: Copy + Eq + Default + 'static> ProofApplicationCalls<Declaration>
    for ProofCallGraph<Declaration>
where
    Declaration: Ord,
{
    type Bindings = HandleSpan<ProofStaticBinding<Declaration>>;
    type Order = Declaration;

    fn declaration_order(declaration: Declaration) -> Declaration {
        declaration
    }

    fn visit_calls(
        &self,
        machine: Declaration,
        mut visit: impl FnMut(ProofApplicationCall<Declaration, Self::Bindings>),
    ) -> bool {
        let Some(row) = self.machine_row(machine) else {
            return false;
        };
        for call in self.calls.span_or_empty(row.calls) {
            visit(call.clone());
        }
        true
    }

    fn visit_bindings(
        &self,
        bindings: Self::Bindings,
        mut visit: impl FnMut(Declaration, Declaration, Self::Bindings),
    ) {
        for binding in self.bindings.span_or_empty(bindings) {
            visit(binding.parameter, binding.selected, binding.arguments);
        }
    }

    fn visit_cleanup(&self, machine: Declaration, mut visit: impl FnMut(Declaration)) {
        if let Some(row) = self.machine_row(machine) {
            for target in self.cleanup.span_or_empty(row.cleanup) {
                visit(*target);
            }
        }
    }
}

impl<Declaration: Default + 'static> ProofCallGraph<Declaration> {
    pub fn machines(&self) -> &Arena<ProofCallMachine<Declaration>> {
        &self.machines
    }
}

impl<Declaration: Copy + Ord + Default + 'static> ProofCallGraph<Declaration> {
    pub fn insert_machine(
        &mut self,
        row: ProofCallMachine<Declaration>,
    ) -> arena::Handle<ProofCallMachine<Declaration>> {
        let machine = row.machine;
        let handle = self.machines.insert(row);
        self.split_runs |= self
            .machine_index
            .last()
            .is_some_and(|(last, _)| *last > machine);
        self.machine_index.push((machine, handle));
        if self.split_runs {
            // Each set bit in the length denotes a sorted run, largest first.
            // Coalesce only the runs affected by this append. Ordered producers
            // never sort, and reverse-order input avoids repeated suffix shifts.
            let length = self.machine_index.len();
            let merged = 1usize << length.trailing_zeros();
            self.machine_index[length - merged..].sort_by_key(|&(id, _)| id);
            self.split_runs = merged != length;
        }
        handle
    }

    pub fn index_machines(&mut self) {
        if self.split_runs {
            self.machine_index.sort_by_key(|&(id, _)| id);
            self.split_runs = false;
        }
    }

    fn machine_row(&self, machine: Declaration) -> Option<&ProofCallMachine<Declaration>> {
        let mut remaining = self.machine_index.as_slice();
        while !remaining.is_empty() {
            let length = if self.split_runs {
                1usize << remaining.len().ilog2()
            } else {
                remaining.len()
            };
            let (run, rest) = remaining.split_at(length);
            let position = run.partition_point(|&(id, _)| id < machine);
            if let Some(&(id, handle)) = run.get(position)
                && id == machine
            {
                return Some(self.machines.get(handle));
            }
            remaining = rest;
        }
        None
    }
}

impl<Declaration: Copy + Eq + Default + 'static> ProofApplicationPlan<Declaration> {
    pub fn try_map<Mapped: Copy + Eq + Default + 'static, Error>(
        &self,
        mut map: impl FnMut(Declaration) -> Result<Mapped, Error>,
    ) -> Result<ProofApplicationPlan<Mapped>, Error> {
        let mut result = ProofApplicationPlan {
            has_obligations: self.has_obligations,
            unscoped_recipe: self.unscoped_recipe,
            ..Default::default()
        };
        result.machines.reserve(self.machines.len());
        result.symbols.reserve(self.symbols.len());
        result
            .declaration_dependencies
            .reserve(self.declaration_dependencies.len());
        result
            .provider_candidates
            .reserve(self.provider_candidates.len());
        for (_, machine) in self.machines.iter() {
            let states = map_span(&self.symbols, machine.states, &mut result.symbols, &mut map)?;
            let binders = map_span(
                &self.symbols,
                machine.binders,
                &mut result.symbols,
                &mut map,
            )?;
            let dynamic_realizations = map_span(
                &self.symbols,
                machine.dynamic_realizations,
                &mut result.symbols,
                &mut map,
            )?;
            result.machines.insert(ProofApplicationMachine {
                machine: map(machine.machine)?,
                states,
                binders,
                dynamic_realizations,
                product_selected: machine.product_selected,
            });
        }
        for (_, row) in self.declaration_dependencies.iter() {
            let declaration = map(row.declaration)?;
            let dependencies = map_span(
                &self.symbols,
                row.dependencies,
                &mut result.symbols,
                &mut map,
            )?;
            let signatures =
                map_span(&self.symbols, row.signatures, &mut result.symbols, &mut map)?;
            result
                .declaration_dependencies
                .insert(ProofDeclarationDependencies {
                    declaration,
                    dependencies,
                    signatures,
                });
        }
        result.declarations = map_span(
            &self.symbols,
            self.declarations,
            &mut result.symbols,
            &mut map,
        )?;
        result.obligation_owners = map_span(
            &self.symbols,
            self.obligation_owners,
            &mut result.symbols,
            &mut map,
        )?;
        for (_, (requirement, implementation)) in self.provider_candidates.iter() {
            result
                .provider_candidates
                .insert((map(*requirement)?, map(*implementation)?));
        }
        Ok(result)
    }
}

fn map_span<Declaration: Copy + Default, Mapped: Default, Error>(
    source: &Arena<Declaration>,
    span: HandleSpan<Declaration>,
    destination: &mut Arena<Mapped>,
    map: &mut impl FnMut(Declaration) -> Result<Mapped, Error>,
) -> Result<HandleSpan<Mapped>, Error> {
    destination.try_insert_many(source.span_or_empty(span).iter().map(|value| map(*value)))
}

impl<Declaration: Copy + Ord + Default + 'static> ProofCallGraph<Declaration> {
    pub fn capture<
        Source: Copy + Eq + Default + 'static,
        Calls: ProofApplicationCalls<Source>,
        Error,
    >(
        source: &Calls,
        machines: impl IntoIterator<Item = Source>,
        map: &mut impl FnMut(Source) -> Result<Declaration, Error>,
    ) -> Result<Self, Error> {
        let mut result = Self::default();
        let mut calls_scratch = Vec::new();
        let mut cleanup_scratch = Vec::new();
        let mut bindings_scratch = Vec::new();
        let mut active_bindings = Vec::new();
        for machine in machines {
            calls_scratch.clear();
            let present = source.visit_calls(machine, |call| {
                calls_scratch.push((|| {
                    Ok(ProofApplicationCall {
                        binder: map(call.binder)?,
                        callee: map(call.callee)?,
                        state: map(call.state)?,
                        operator: map(call.operator)?,
                        arguments: result.capture_bindings(
                            source,
                            call.arguments,
                            map,
                            &mut bindings_scratch,
                            &mut active_bindings,
                        )?,
                    })
                })());
            });
            if !present {
                continue;
            }
            let calls = result.calls.try_insert_many(calls_scratch.drain(..))?;
            cleanup_scratch.clear();
            source.visit_cleanup(machine, |target| cleanup_scratch.push(map(target)));
            let cleanup = result.cleanup.try_insert_many(cleanup_scratch.drain(..))?;
            result.insert_machine(ProofCallMachine {
                machine: map(machine)?,
                calls,
                cleanup,
            });
        }
        result.index_machines();
        Ok(result)
    }

    fn capture_bindings<Source: Copy, Calls: ProofApplicationCalls<Source>, Error>(
        &mut self,
        source: &Calls,
        arguments: Calls::Bindings,
        map: &mut impl FnMut(Source) -> Result<Declaration, Error>,
        bindings_scratch: &mut Vec<Result<ProofStaticBinding<Declaration>, Error>>,
        active: &mut Vec<Calls::Bindings>,
    ) -> Result<HandleSpan<ProofStaticBinding<Declaration>>, Error> {
        if active.len() >= MAX_BINDING_DEPTH || active.contains(&arguments) {
            return Ok(HandleSpan::default());
        }
        active.push(arguments);
        let frame_start = bindings_scratch.len();
        source.visit_bindings(arguments, |parameter, selected, child_arguments| {
            let entry = (|| {
                Ok(ProofStaticBinding {
                    parameter: map(parameter)?,
                    selected: map(selected)?,
                    arguments: self.capture_bindings(
                        source,
                        child_arguments,
                        map,
                        bindings_scratch,
                        active,
                    )?,
                })
            })();
            bindings_scratch.push(entry);
        });
        active.pop();
        if bindings_scratch.len() == frame_start {
            return Ok(HandleSpan::default());
        }
        self.bindings
            .try_insert_many(bindings_scratch.drain(frame_start..))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn symbol(ordinal: u32) -> u32 {
        ordinal
    }

    fn machine(plan: &mut ProofApplicationPlan<u32>, ordinal: u32) {
        plan.machines.insert(ProofApplicationMachine {
            machine: symbol(ordinal),
            product_selected: true,
            ..Default::default()
        });
    }

    #[test]
    fn product_selection_gates_callable_and_state_resolution() {
        let mut plan = ProofApplicationPlan::<u32>::default();
        let states = plan.symbols.insert_many([2]);
        let handle = plan.machines.insert(ProofApplicationMachine {
            machine: 1,
            states,
            ..Default::default()
        });
        assert_eq!(plan.callable(1), None);
        assert_eq!(plan.callable(2), None);
        plan.machines.get_mut(handle).product_selected = true;
        assert_eq!(plan.callable(1), Some(1));
        assert_eq!(plan.callable(2), Some(1));
    }

    #[test]
    fn static_binder_applications_reach_distinct_selected_targets() {
        let mut plan = ProofApplicationPlan::<u32>::default();
        machine(&mut plan, 1);
        let binders = plan.symbols.insert_many([10]);
        plan.machines.insert(ProofApplicationMachine {
            machine: 2,
            binders,
            product_selected: true,
            ..Default::default()
        });
        machine(&mut plan, 4);
        machine(&mut plan, 5);
        let mut graph = ProofCallGraph::<u32>::default();
        let first = graph.bindings.insert_many([ProofStaticBinding {
            parameter: 10,
            selected: 4,
            ..Default::default()
        }]);
        let second = graph.bindings.insert_many([ProofStaticBinding {
            parameter: 10,
            selected: 5,
            ..Default::default()
        }]);
        let calls = graph.calls.insert_many([
            ProofApplicationCall {
                callee: 2,
                arguments: first,
                ..Default::default()
            },
            ProofApplicationCall {
                callee: 2,
                arguments: second,
                ..Default::default()
            },
        ]);
        graph.insert_machine(ProofCallMachine {
            machine: 1,
            calls,
            ..Default::default()
        });
        let calls = graph.calls.insert_many([ProofApplicationCall {
            binder: 10,
            ..Default::default()
        }]);
        graph.insert_machine(ProofCallMachine {
            machine: 2,
            calls,
            ..Default::default()
        });
        let mut reached = ProofApplications::new(&plan, &graph)
            .membership(false, &[], Some(&[1]))
            .0;
        reached.sort_unstable();
        assert_eq!(reached, [1, 2, 4, 5]);
    }

    #[test]
    fn repeated_declaration_payloads_contribute_all_formation_dependencies() {
        let mut plan = ProofApplicationPlan::default();
        for (owner, dependencies) in [(1, vec![2]), (2, vec![3]), (2, vec![4]), (4, vec![2, 5])] {
            let dependencies = plan
                .symbols
                .insert_many(dependencies.into_iter().map(symbol));
            plan.declaration_dependencies
                .insert(ProofDeclarationDependencies {
                    declaration: symbol(owner),
                    dependencies,
                    ..Default::default()
                });
        }
        assert_eq!(
            plan.declaration_membership(&[symbol(1)]),
            [2, 3, 4, 5].map(symbol)
        );
    }

    #[test]
    fn indexed_declaration_membership_matches_plan_closure_across_large_cycles() {
        let mut plan = ProofApplicationPlan::<u32>::default();
        for machine_id in 1..=20 {
            machine(&mut plan, machine_id);
        }
        // Insert unsorted, repeated declaration dependency rows with cycles and signatures.
        for owner in (1..=30).rev() {
            let next_dep = if owner == 30 { 21 } else { owner + 1 };
            let dependencies = plan.symbols.insert_many([next_dep]);
            let signatures = if owner > 20 {
                plan.symbols.insert_many([owner + 100])
            } else {
                HandleSpan::default()
            };
            plan.declaration_dependencies
                .insert(ProofDeclarationDependencies {
                    declaration: owner,
                    dependencies,
                    signatures,
                });
        }
        let extra = plan.symbols.insert_many([31]);
        plan.declaration_dependencies
            .insert(ProofDeclarationDependencies {
                declaration: 22,
                dependencies: extra,
                ..Default::default()
            });
        let graph = ProofCallGraph::<u32>::default();
        let applications = ProofApplications::new(&plan, &graph);
        let (machines, indexed_declarations) = applications.membership(true, &[], None);
        let mut baseline = plan.declaration_membership(&machines);
        baseline.sort_unstable();
        baseline.dedup();
        assert_eq!(indexed_declarations, baseline);
        assert!(indexed_declarations.contains(&31));
        assert!(indexed_declarations.contains(&125));
        assert!(!indexed_declarations.contains(&1));
    }

    #[test]
    fn machine_index_tracks_unordered_appends_and_first_duplicates() {
        let mut graph = ProofCallGraph::<u32>::default();
        let mut first = [None; 19];
        for sequence in 0..65 {
            let machine = (sequence * 13 + 7) % 19;
            let cleanup = graph.cleanup.insert_many([sequence]);
            let handle = graph.insert_machine(ProofCallMachine {
                machine,
                cleanup,
                ..Default::default()
            });
            first[machine as usize].get_or_insert(handle);
            if sequence % 11 == 5 {
                graph.index_machines();
            }
            for (identity, expected) in first.iter().enumerate() {
                assert_eq!(
                    graph.machine_row(identity as u32),
                    expected.map(|handle| graph.machines().get(handle))
                );
            }
            assert!(graph.machine_row(99).is_none());
        }
    }

    #[test]
    fn invocation_roots_only_reach_demanded_and_selected_providers() {
        let mut plan = ProofApplicationPlan::<u32>::default();
        machine(&mut plan, 1);
        machine(&mut plan, 2);
        machine(&mut plan, 3);
        let mut graph = ProofCallGraph::<u32>::default();
        let calls = graph.calls.insert_many([ProofApplicationCall {
            callee: 10,
            ..Default::default()
        }]);
        graph.insert_machine(ProofCallMachine {
            machine: 1,
            calls,
            ..Default::default()
        });
        let applications = ProofApplications::new(&plan, &graph);
        let reached = applications.invocation_reachability(&[(10, 2)], &[1]);
        assert_eq!(reached.machines, [1, 2]);
        assert!(reached.calls.contains(&10));
        let product = applications.reachability(true, &[(10, 2)], None);
        assert!(product.machines.contains(&3));
    }

    #[test]
    fn capture_preserves_nested_bindings_and_cleanup() {
        let mut source = ProofCallGraph::<u32>::default();
        let nested_leaf = source.bindings.insert_many([ProofStaticBinding {
            parameter: 30,
            selected: 40,
            ..Default::default()
        }]);
        let outer_bindings = source.bindings.insert_many([
            ProofStaticBinding {
                parameter: 10,
                selected: 20,
                arguments: nested_leaf,
            },
            ProofStaticBinding {
                parameter: 11,
                selected: 21,
                ..Default::default()
            },
        ]);
        let calls = source.calls.insert_many([ProofApplicationCall {
            callee: 2,
            arguments: outer_bindings,
            ..Default::default()
        }]);
        let cleanup = source.cleanup.insert_many([99]);
        source.insert_machine(ProofCallMachine {
            machine: 1,
            calls,
            cleanup,
        });
        source.index_machines();

        let captured =
            ProofCallGraph::capture(&source, [1u32, 999u32], &mut |id| Ok::<u32, ()>(id + 100))
                .expect("capture succeeds");
        assert_eq!(captured.machines().len(), 1);
        let (_, row) = captured.machines().iter().next().unwrap();
        assert_eq!(row.machine, 101);
        assert_eq!(captured.cleanup.span_or_empty(row.cleanup), &[199]);
        let captured_calls = captured.calls.span_or_empty(row.calls);
        assert_eq!(captured_calls.len(), 1);
        let captured_outer = captured.bindings.span_or_empty(captured_calls[0].arguments);
        assert_eq!(captured_outer.len(), 2);
        assert_eq!(captured_outer[0].parameter, 110);
        assert_eq!(captured_outer[0].selected, 120);
        let captured_inner = captured.bindings.span_or_empty(captured_outer[0].arguments);
        assert_eq!(captured_inner.len(), 1);
        assert_eq!(captured_inner[0].parameter, 130);
        assert_eq!(captured_inner[0].selected, 140);
        assert_eq!(captured_outer[1].parameter, 111);
        assert_eq!(captured_outer[1].selected, 121);
        assert!(
            captured
                .bindings
                .span_or_empty(captured_outer[1].arguments)
                .is_empty()
        );
    }

    #[test]
    fn incremental_machines_walk_matches_detailed_reachability() {
        let mut plan = ProofApplicationPlan::<u32>::default();
        let dynamic = plan.symbols.insert_many([5]);
        plan.machines.insert(ProofApplicationMachine {
            machine: 1,
            dynamic_realizations: dynamic,
            product_selected: true,
            ..Default::default()
        });
        machine(&mut plan, 2);
        machine(&mut plan, 3);
        machine(&mut plan, 4);
        machine(&mut plan, 5);

        let mut graph = ProofCallGraph::<u32>::default();
        let calls1 = graph.calls.insert_many([ProofApplicationCall {
            callee: 10,
            ..Default::default()
        }]);
        let cleanup1 = graph.cleanup.insert_many([4]);
        graph.insert_machine(ProofCallMachine {
            machine: 1,
            calls: calls1,
            cleanup: cleanup1,
        });
        let calls3 = graph.calls.insert_many([ProofApplicationCall {
            callee: 2,
            ..Default::default()
        }]);
        graph.insert_machine(ProofCallMachine {
            machine: 3,
            calls: calls3,
            ..Default::default()
        });
        graph.index_machines();

        let providers = [(10, 2)];
        let applications = ProofApplications::new(&plan, &graph);
        let mut walk = applications.invocation_machines_walk(&providers);
        let mut batch1 = walk(&[1]);
        batch1.sort_unstable();
        assert_eq!(batch1, [1, 2, 4, 5]);
        // Machine 2 was already visited in batch 1, so root 3 only yields machine 3.
        assert_eq!(walk(&[3]), [3]);
        assert!(walk(&[1]).is_empty());

        let mut detailed = applications
            .reachability(false, &providers, Some(&[1]))
            .machines;
        detailed.sort_unstable();
        assert_eq!(detailed, batch1);
    }

    #[test]
    fn visited_applications_dedups_empty_and_distinct_bound_applications_per_slot() {
        let mut visited = VisitedApplications::<u32>::new(4);
        let empty = Application {
            machine: 10,
            bindings: Vec::new(),
        };
        assert!(visited.insert(1, &empty));
        assert!(!visited.insert(1, &empty));
        assert!(visited.bound_nodes.is_empty());

        let bound_a = Application {
            machine: 10,
            bindings: vec![Binding {
                parameter: 1,
                selected: 20,
                arguments: Vec::new(),
            }],
        };
        let bound_b = Application {
            machine: 10,
            bindings: vec![Binding {
                parameter: 1,
                selected: 30,
                arguments: Vec::new(),
            }],
        };
        assert!(visited.insert(1, &bound_a));
        assert!(!visited.insert(1, &bound_a));
        assert!(visited.insert(1, &bound_b));
        assert!(!visited.insert(1, &bound_b));
        assert!(!visited.insert(1, &empty));
        assert_eq!(visited.bound_nodes.len(), 2);
    }

    #[test]
    fn cyclic_bindings_terminate_cleanly_while_shared_dag_siblings_expand() {
        // Positive: shared non-cyclic DAG (two sibling bindings reusing one leaf span).
        let mut dag = ProofCallGraph::<u32>::default();
        let leaf = dag.bindings.insert_many([ProofStaticBinding {
            parameter: 30,
            selected: 4,
            ..Default::default()
        }]);
        let siblings = dag.bindings.insert_many([
            ProofStaticBinding {
                parameter: 10,
                selected: 2,
                arguments: leaf,
            },
            ProofStaticBinding {
                parameter: 20,
                selected: 3,
                arguments: leaf,
            },
        ]);
        let resolved = resolve_bindings(&dag, siblings, &[]);
        assert_eq!(resolved.len(), 2);
        assert_eq!(resolved[0].arguments.len(), 1);
        assert_eq!(resolved[1].arguments.len(), 1);
        let calls = dag.calls.insert_many([ProofApplicationCall {
            callee: 2,
            arguments: siblings,
            ..Default::default()
        }]);
        dag.insert_machine(ProofCallMachine {
            machine: 1,
            calls,
            ..Default::default()
        });
        let captured = ProofCallGraph::capture(&dag, [1u32], &mut |id| Ok::<u32, ()>(id)).unwrap();
        let (_, row) = captured.machines().iter().next().unwrap();
        let captured_outer = captured
            .bindings
            .span_or_empty(captured.calls.span_or_empty(row.calls)[0].arguments);
        assert_eq!(captured_outer.len(), 2);
        assert_eq!(
            captured
                .bindings
                .span_or_empty(captured_outer[0].arguments)
                .len(),
            1
        );
        assert_eq!(
            captured
                .bindings
                .span_or_empty(captured_outer[1].arguments)
                .len(),
            1
        );

        // Negative: cyclic binding spans (self-cycle and 2-node mutual cycle) must not overflow stack.
        let mut cyclic = ProofCallGraph::<u32>::default();
        let span_a = cyclic.bindings.insert_many([ProofStaticBinding {
            parameter: 10,
            selected: 2,
            arguments: HandleSpan::default(),
        }]);
        let span_b = cyclic.bindings.insert_many([ProofStaticBinding {
            parameter: 20,
            selected: 3,
            arguments: span_a,
        }]);
        let (handle_a, _) = cyclic.bindings.iter().next().unwrap();
        cyclic.bindings.get_mut(handle_a).arguments = span_b;
        let cyclic_calls = cyclic.calls.insert_many([ProofApplicationCall {
            callee: 2,
            arguments: span_a,
            ..Default::default()
        }]);
        cyclic.insert_machine(ProofCallMachine {
            machine: 1,
            calls: cyclic_calls,
            ..Default::default()
        });

        let mut plan = ProofApplicationPlan::<u32>::default();
        machine(&mut plan, 1);
        machine(&mut plan, 2);
        let reached = ProofApplications::new(&plan, &cyclic)
            .reachability(false, &[], Some(&[1]))
            .machines;
        assert_eq!(reached, [1, 2]);
        let captured =
            ProofCallGraph::capture(&cyclic, [1u32], &mut |id| Ok::<u32, ()>(id)).unwrap();
        assert_eq!(captured.machines().len(), 1);
    }

    #[test]
    fn declaration_closure_signature_collection_is_order_independent() {
        let build = |reverse: bool| {
            let mut plan = ProofApplicationPlan::<u32>::default();
            let sig_b = plan.symbols.insert_many([2]);
            let sig_c = plan.symbols.insert_many([3]);
            let rows = [
                ProofDeclarationDependencies {
                    declaration: 1,
                    dependencies: HandleSpan::default(),
                    signatures: sig_b,
                },
                ProofDeclarationDependencies {
                    declaration: 2,
                    dependencies: HandleSpan::default(),
                    signatures: sig_c,
                },
            ];
            let ordered = if reverse {
                [rows[1].clone(), rows[0].clone()]
            } else {
                rows
            };
            for row in ordered {
                plan.declaration_dependencies.insert(row);
            }
            plan.declaration_closure(&[1])
        };
        assert_eq!(build(false), vec![1, 2]);
        assert_eq!(build(true), vec![1, 2]);
    }
}
