//! First-floor exclusive lock-order summaries and cycle checking.
//!
//! Each machine body is summarized once, callee-first, by a forward dataflow
//! pass that joins possibly-held locks by union and definitely-written release
//! stores by intersection. Work is polynomial in the size of the body and the
//! locks it touches, with no path-count or lock-count cutoff.

use super::facts::Facts;
use super::progress::{PrivateWaitFailure, ProgressFailure};
use super::selected::{SelectedCall, Summaries};
use super::spin::{CellUpdate, SpinCondition, SpinWait, constant};
use crate::entry_values::TerminalScalarValue as Scalar;
use semantic_vocabulary::{BlockId, BoundaryMachineId, MachineId, OperationId, PlaceId, ValueId};
use terminal_psi::{
    AtomicAccessEvent, Operation, OperationKind, StructuralAccess, StructuralArgument,
    StructuralPathSegment, TargetMachineCallable, TerminalActivationOrigin,
    TerminalAffineCleanupAction, TerminalMachine, TerminalModule, Terminator,
};

/// A fixed-path lock subject relative to one structural parameter of a machine.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct LockSubject {
    pub parameter: usize,
    pub path: Vec<StructuralPathSegment>,
}

impl LockSubject {
    pub(in crate::synchronization) fn from_spin_subject(
        subject: &super::spin::Subject,
    ) -> Option<Self> {
        let path = subject.fixed_path()?;
        Some(Self {
            parameter: subject.parameter,
            path,
        })
    }

    pub(in crate::synchronization) fn to_spin_subject(&self) -> Option<super::spin::Subject> {
        super::spin::Subject::from_fixed(self.parameter, &self.path)
    }

    pub fn extended(&self, suffix: &[StructuralPathSegment]) -> Option<Self> {
        if !suffix.iter().all(|seg| {
            matches!(
                seg,
                StructuralPathSegment::Field(_) | StructuralPathSegment::FixedIndex(_)
            )
        }) {
            return None;
        }
        let mut path = self.path.clone();
        path.extend_from_slice(suffix);
        Some(Self {
            parameter: self.parameter,
            path,
        })
    }
}

/// Resolved lock identity within a machine body or concurrent composition.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum LockResource {
    Formal(LockSubject),
    Local {
        allocation: usize,
        path: Vec<StructuralPathSegment>,
    },
}

impl LockResource {
    pub fn formal(parameter: usize, path: Vec<StructuralPathSegment>) -> Self {
        Self::Formal(LockSubject { parameter, path })
    }

    pub fn local(allocation: usize, path: Vec<StructuralPathSegment>) -> Self {
        Self::Local { allocation, path }
    }

    fn extended(&self, suffix: &[StructuralPathSegment]) -> Option<Self> {
        if !suffix.iter().all(|seg| {
            matches!(
                seg,
                StructuralPathSegment::Field(_) | StructuralPathSegment::FixedIndex(_)
            )
        }) {
            return None;
        }
        Some(match self {
            Self::Formal(subject) => Self::Formal(subject.extended(suffix)?),
            Self::Local { allocation, path } => {
                let mut extended = path.clone();
                extended.extend_from_slice(suffix);
                Self::Local {
                    allocation: *allocation,
                    path: extended,
                }
            }
        })
    }

    fn as_formal(&self) -> Option<&LockSubject> {
        match self {
            Self::Formal(subject) => Some(subject),
            Self::Local { .. } => None,
        }
    }
}

/// Strict lock-ordering constraint: `before` may be held while waiting to acquire `after`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LockOrderEdge<R = LockSubject> {
    pub before: R,
    pub after: R,
    pub machine: MachineId,
    pub operation: OperationId,
}

/// Returned owned guard whose cleanup releases one or more formal locks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReturnedGuardLock {
    pub cleanup: MachineId,
    pub references: Vec<ReturnedGuardReference>,
    pub cleanup_stores: Vec<(LockSubject, Scalar)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReturnedGuardReference {
    pub field: Vec<StructuralPathSegment>,
    pub source: LockSubject,
}

/// Compact, normalized lock-order summary for one machine body.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LockOrderSummary {
    /// Formal lock subjects that this machine may wait to acquire.
    pub acquires: Vec<LockSubject>,
    /// Formal lock subjects that may still be held when this machine returns normally,
    /// paired with their blocking spin condition when known.
    pub(in crate::synchronization) holds_on_return: Vec<(LockSubject, SpinCondition)>,
    /// Formal lock subjects definitely written with a literal scalar on every normal return.
    pub(in crate::synchronization) definite_stores: Vec<(LockSubject, Scalar)>,
    /// Strict ordering constraints `before < after` among formal lock subjects.
    pub constraints: Vec<LockOrderEdge<LockSubject>>,
    /// If this machine returns an owned guard, the locks its cleanup releases.
    pub returned_guard: Option<ReturnedGuardLock>,
    /// First unresolved call encountered while a lock may be held.
    pub unknown_while_holding: Option<(MachineId, OperationId)>,
}

impl LockOrderSummary {
    /// Whether this summary acquires or constrains any formal lock.
    pub fn has_lock_behavior(&self) -> bool {
        !self.acquires.is_empty()
            || !self.holds_on_return.is_empty()
            || !self.constraints.is_empty()
            || self.returned_guard.is_some()
    }

    pub(in crate::synchronization) fn map_subjects(
        &mut self,
        mut translate: impl FnMut(&mut super::spin::Subject) -> Option<()>,
    ) -> Option<()> {
        let mut map_one = |subject: &mut LockSubject| -> Option<()> {
            let mut spin_subject = subject.to_spin_subject()?;
            translate(&mut spin_subject)?;
            *subject = LockSubject::from_spin_subject(&spin_subject)?;
            Some(())
        };
        for subject in &mut self.acquires {
            map_one(subject)?;
        }
        self.acquires.sort();
        self.acquires.dedup();

        for (subject, _) in &mut self.holds_on_return {
            map_one(subject)?;
        }
        self.holds_on_return.sort_by(|a, b| a.0.cmp(&b.0));

        for (subject, _) in &mut self.definite_stores {
            map_one(subject)?;
        }
        self.definite_stores.sort_by(|a, b| a.0.cmp(&b.0));

        for edge in &mut self.constraints {
            map_one(&mut edge.before)?;
            map_one(&mut edge.after)?;
        }
        dedup_edges(&mut self.constraints);

        if let Some(guard) = &mut self.returned_guard {
            for (subject, _) in &mut guard.cleanup_stores {
                map_one(subject)?;
            }
            guard.cleanup_stores.sort_by(|a, b| a.0.cmp(&b.0));
        }
        Some(())
    }
}

/// Extract a nonrecursive exclusive lock acquisition from a single-cell `SpinWait`.
fn exclusive_acquisition(wait: &SpinWait) -> Option<(LockSubject, SpinCondition)> {
    let cell = wait.single_cell()?;
    let subject = LockSubject::from_spin_subject(&cell.subject)?;
    let mut enabled = cell.while_value;
    enabled.positive = !enabled.positive;
    let update = cell.update.try_map(|operand| operand.literal())?;
    let held = match update {
        CellUpdate::Replace(value) => value,
        CellUpdate::CompareExchange {
            expected,
            replacement,
        } if enabled.sole_blocked_value() == Some(expected) => replacement,
        _ => return None,
    };
    if cell.while_value.matches(held) != Some(true) {
        return None;
    }
    Some((subject, cell.while_value))
}

/// Compute the normalized lock-order summary for `entry` and its reachable callees.
pub fn lock_order_summary(
    module: &TerminalModule,
    entry: MachineId,
    boundary: impl Fn(BoundaryMachineId) -> Option<SelectedCall>,
) -> Option<LockOrderSummary> {
    let mut analyzer = Analyzer::new(module, &boundary);
    analyzer.summarize_machine(entry).map(|body| body.summary)
}

/// Check `entry` and any concurrently prepared activations (`OwnedActivation::Prepare`)
/// for lock-order violations.
///
/// - When `check_entry_self_loops` is true, any self-reacquisition (`A < A`) in `entry`
///   reports `Deadlock` (used when path-exact `private_cells` bailed out on large branching).
/// - Any multi-lock acquisition cycle (`A < B < ... < A`) across concurrent prepared
///   activations reports `LockOrderCycle`, and any self-loop in a worker reports `Deadlock`.
pub fn check_lock_order(
    module: &TerminalModule,
    entry: MachineId,
    boundary: impl Fn(BoundaryMachineId) -> Option<SelectedCall>,
    check_entry_self_loops: bool,
) -> Option<PrivateWaitFailure> {
    let mut analyzer = Analyzer::new(module, &boundary);
    let body = analyzer.summarize_machine(entry)?;

    // 1. Definite self-reacquisition (`A < A`) when path-exact analysis did not cover entry.
    if check_entry_self_loops
        && let Some(self_loop) = body.all_constraints.iter().find(|e| e.before == e.after)
    {
        return Some(PrivateWaitFailure {
            machine: self_loop.machine,
            operation: self_loop.operation,
            cause: ProgressFailure::Deadlock,
        });
    }

    // 2. If `entry` prepares concurrent activations, compose all participants'
    //    constraints over their actual shared lock arguments and check acyclicity.
    if !body.prepared_workers.is_empty() {
        let mut combined = Vec::new();
        for prepared in &body.prepared_workers {
            let Some(worker) = analyzer.summarize_machine(prepared.entry_machine) else {
                continue;
            };
            if let Some(self_loop) = worker.all_constraints.iter().find(|e| e.before == e.after) {
                return Some(PrivateWaitFailure {
                    machine: self_loop.machine,
                    operation: self_loop.operation,
                    cause: ProgressFailure::Deadlock,
                });
            }
            for edge in &worker.summary.constraints {
                if let (Some(before), Some(after)) = (
                    substitute_resource(&edge.before, &prepared.arguments),
                    substitute_resource(&edge.after, &prepared.arguments),
                ) {
                    insert_edge(
                        &mut combined,
                        LockOrderEdge {
                            before,
                            after,
                            machine: edge.machine,
                            operation: edge.operation,
                        },
                    );
                }
            }
        }
        // Include entry's own constraints if entry also acquires locks while workers exist.
        for edge in &body.all_constraints {
            insert_edge(&mut combined, edge.clone());
        }
        if let Some(failure) = find_cycle(&combined) {
            return Some(failure);
        }
    }

    None
}

/// Compose any set of concurrent participants' lock-order summaries over their
/// shared actual `LockResource` bindings and check for self-loops or cycles.
pub fn check_concurrent_lock_order(
    participants: &[(&LockOrderSummary, &[Option<LockResource>])],
) -> Option<PrivateWaitFailure> {
    let mut combined: Vec<LockOrderEdge<LockResource>> = Vec::new();
    for (summary, actuals) in participants {
        for edge in &summary.constraints {
            if let (Some(before), Some(after)) = (
                substitute_resource(&edge.before, actuals),
                substitute_resource(&edge.after, actuals),
            ) {
                insert_edge(
                    &mut combined,
                    LockOrderEdge {
                        before,
                        after,
                        machine: edge.machine,
                        operation: edge.operation,
                    },
                );
            }
        }
    }
    find_cycle(&combined)
}

fn substitute_resource(
    subject: &LockSubject,
    actuals: &[Option<LockResource>],
) -> Option<LockResource> {
    let base = actuals.get(subject.parameter)?.as_ref()?;
    base.extended(&subject.path)
}

/// Check a directed constraint graph for self-loops (`Deadlock`) or multi-node
/// cycles (`LockOrderCycle`) in O(V + E) time.
pub fn find_cycle<R: Ord>(edges: &[LockOrderEdge<R>]) -> Option<PrivateWaitFailure> {
    // Check self-loops first: reacquiring a nonrecursive lock is an immediate deadlock.
    for edge in edges {
        if edge.before == edge.after {
            return Some(PrivateWaitFailure {
                machine: edge.machine,
                operation: edge.operation,
                cause: ProgressFailure::Deadlock,
            });
        }
    }
    if edges.len() < 2 {
        return None;
    }

    // Collect dense node table (sorted unique resources).
    let mut nodes: Vec<&R> = Vec::with_capacity(edges.len() * 2);
    for edge in edges {
        nodes.push(&edge.before);
        nodes.push(&edge.after);
    }
    nodes.sort_unstable();
    nodes.dedup();

    let node_index = |r: &R| nodes.binary_search(&r).expect("node indexed");
    let mut adj: Vec<Vec<(usize, MachineId, OperationId)>> = vec![Vec::new(); nodes.len()];
    for edge in edges {
        let u = node_index(&edge.before);
        let v = node_index(&edge.after);
        adj[u].push((v, edge.machine, edge.operation));
    }

    // Iterative 3-color DFS: 0 = unvisited, 1 = on stack, 2 = done.
    let mut color = vec![0u8; nodes.len()];
    for start in 0..nodes.len() {
        if color[start] != 0 {
            continue;
        }
        color[start] = 1;
        let mut stack = vec![(start, 0usize)];
        while let Some((u, next_idx)) = stack.last_mut() {
            let u = *u;
            if *next_idx < adj[u].len() {
                let (v, machine, operation) = adj[u][*next_idx];
                *next_idx += 1;
                if color[v] == 1 {
                    return Some(PrivateWaitFailure {
                        machine,
                        operation,
                        cause: ProgressFailure::LockOrderCycle,
                    });
                }
                if color[v] == 0 {
                    color[v] = 1;
                    stack.push((v, 0));
                }
            } else {
                color[u] = 2;
                stack.pop();
            }
        }
    }
    None
}

fn insert_edge<R: Ord>(edges: &mut Vec<LockOrderEdge<R>>, edge: LockOrderEdge<R>) {
    match edges.binary_search_by(|existing| {
        existing
            .before
            .cmp(&edge.before)
            .then_with(|| existing.after.cmp(&edge.after))
    }) {
        Ok(_) => {}
        Err(pos) => edges.insert(pos, edge),
    }
}

fn dedup_edges<R: Ord>(edges: &mut Vec<LockOrderEdge<R>>) {
    edges.sort_by(|a, b| a.before.cmp(&b.before).then_with(|| a.after.cmp(&b.after)));
    edges.dedup_by(|a, b| a.before == b.before && a.after == b.after);
}

#[derive(Clone)]
struct PreparedWorker {
    entry_machine: MachineId,
    arguments: Vec<Option<LockResource>>,
}

#[derive(Clone)]
struct BodyAnalysis {
    summary: LockOrderSummary,
    all_constraints: Vec<LockOrderEdge<LockResource>>,
    prepared_workers: Vec<PreparedWorker>,
}

/// Value of a local place during polynomial-time lock-order dataflow.
#[derive(Clone, PartialEq, Eq)]
enum LockBinding {
    /// Direct storage (a formal parameter or local allocation).
    Resource(LockResource),
    /// A reference/borrow pointing to `LockResource` (dereferenced via `Segment::Referent`).
    Reference(LockResource),
    /// A struct/record holding field-level reference bindings and optional guard cleanup.
    Record {
        fields: Vec<(Vec<StructuralPathSegment>, LockResource)>,
        guard: Option<GuardBinding>,
    },
}

#[derive(Clone, PartialEq, Eq)]
struct GuardBinding {
    cleanup: MachineId,
    cleanup_stores: Vec<(LockResource, Scalar)>,
}

struct Analyzer<'m, 'b, B> {
    module: &'m TerminalModule,
    boundary: &'b B,
    spins: Summaries,
    completed: Facts<MachineId, Option<BodyAnalysis>>,
    visiting: Facts<MachineId, ()>,
    prepared_by_boundary: Facts<BoundaryMachineId, MachineId>,
}

impl<'m, 'b, B: Fn(BoundaryMachineId) -> Option<SelectedCall>> Analyzer<'m, 'b, B> {
    fn new(module: &'m TerminalModule, boundary: &'b B) -> Self {
        let mut prepared_by_boundary = Facts::default();
        for demand in &module.execution.task_activation_demands {
            if let TerminalActivationOrigin::Caller(prepared) = demand.origin {
                prepared_by_boundary.insert(prepared.preparation, prepared.entry_machine);
            }
        }
        Self {
            module,
            boundary,
            spins: Summaries::default(),
            completed: Facts::default(),
            visiting: Facts::default(),
            prepared_by_boundary,
        }
    }

    fn summarize_machine(&mut self, id: MachineId) -> Option<BodyAnalysis> {
        if let Some(cached) = self.completed.get(&id) {
            return cached.clone();
        }
        if self.visiting.insert(id, ()).is_some() {
            return None;
        }
        let result = self.compute_machine(id);
        self.visiting.remove(&id);
        self.completed.insert(id, result.clone());
        result
    }

    fn compute_machine(&mut self, id: MachineId) -> Option<BodyAnalysis> {
        let machine = self.module.machine(id)?;

        // Check if this machine itself is a primitive exclusive lock acquisition spin loop.
        if let Some(wait) = self.spins.get(self.module, id, self.boundary)
            && let Some((subject, condition)) = exclusive_acquisition(&wait)
        {
            return Some(BodyAnalysis {
                summary: LockOrderSummary {
                    acquires: vec![subject.clone()],
                    holds_on_return: vec![(subject, condition)],
                    ..LockOrderSummary::default()
                },
                all_constraints: Vec::new(),
                prepared_workers: Vec::new(),
            });
        }

        let block_count = machine.blocks.len();
        if block_count == 0 {
            return None;
        }

        // Map BlockId -> dense block index for flat Vec storage.
        let mut block_indices: Facts<BlockId, usize> = Facts::default();
        for (idx, block) in machine.blocks.iter().enumerate() {
            block_indices.insert(block.id, idx);
        }
        let entry_idx = *block_indices.get(&machine.entry)?;

        // Allocate stable local IDs per (block_idx, op_idx) so revisiting a block
        // in the fixed-point worklist always produces the exact same LockResource ID.
        let mut next_alloc_base = vec![0usize; block_count];
        let mut cursor = 0usize;
        for (idx, block) in machine.blocks.iter().enumerate() {
            next_alloc_base[idx] = cursor;
            cursor += block.operations.len() + 1;
        }

        // Initial place bindings at machine entry.
        let mut entry_places: Facts<PlaceId, LockBinding> = Facts::default();
        for (param_idx, formal) in machine.structural_parameters.iter().enumerate() {
            entry_places.insert(
                formal.place,
                LockBinding::Resource(LockResource::formal(param_idx, Vec::new())),
            );
        }

        let mut reachable = vec![false; block_count];
        let mut block_held: Vec<Vec<(LockResource, SpinCondition)>> = vec![Vec::new(); block_count];
        let mut block_stores: Vec<Option<Vec<(LockResource, Scalar)>>> = vec![None; block_count];
        let mut block_places: Vec<Facts<PlaceId, LockBinding>> =
            vec![Facts::default(); block_count];

        reachable[entry_idx] = true;
        block_stores[entry_idx] = Some(Vec::new());
        block_places[entry_idx] = entry_places;

        let mut worklist = vec![entry_idx];
        let mut in_queue = vec![false; block_count];
        in_queue[entry_idx] = true;

        let mut all_acquires: Vec<LockResource> = Vec::new();
        let mut all_constraints: Vec<LockOrderEdge<LockResource>> = Vec::new();
        let mut exit_held: Vec<(LockResource, SpinCondition)> = Vec::new();
        let mut exit_stores: Option<Vec<(LockResource, Scalar)>> = None;
        let mut unknown_while_holding: Option<(MachineId, OperationId)> = None;
        let mut prepared_workers: Vec<PreparedWorker> = Vec::new();
        let mut returned_place: Option<LockBinding> = None;

        while let Some(b_idx) = worklist.pop() {
            in_queue[b_idx] = false;
            let block = &machine.blocks[b_idx];
            let mut held = block_held[b_idx].clone();
            let mut def_stores = block_stores[b_idx].clone().unwrap_or_default();
            let mut places = block_places[b_idx].clone();
            let mut scalars: Facts<ValueId, Scalar> = Facts::default();
            let alloc_base = next_alloc_base[b_idx];

            for (op_idx, op) in block.operations.iter().enumerate() {
                if let Some(value) = constant(op) {
                    if let Some(res) = op.result.scalar() {
                        scalars.insert(res.id, value);
                    }
                    continue;
                }

                if let Some(call) = op.declared_invocation() {
                    self.step_declared_call(
                        machine,
                        op,
                        &call,
                        &mut places,
                        &mut held,
                        &mut def_stores,
                        &mut all_acquires,
                        &mut all_constraints,
                        &mut unknown_while_holding,
                        &mut prepared_workers,
                    );
                    continue;
                }

                if let Some(call) = op.kind.callable_invocation() {
                    // Runtime callback: check if any lock is held; if we cannot resolve
                    // every target, record unknown_while_holding.
                    if !held.is_empty() {
                        let resolved = resolve_callback_targets(self.module, machine, &call);
                        if let Some(targets) = resolved {
                            let mut merged_held = held.clone();
                            let mut merged_stores: Option<Vec<(LockResource, Scalar)>> = None;
                            for target in targets {
                                if let Some(callee) = self.summarize_machine(target) {
                                    let mut arm_held = held.clone();
                                    let mut arm_stores = def_stores.clone();
                                    apply_callee_summary(
                                        &callee.summary,
                                        call.structural_arguments,
                                        &places,
                                        machine.id,
                                        op.id,
                                        &mut arm_held,
                                        &mut arm_stores,
                                        &mut all_acquires,
                                        &mut all_constraints,
                                    );
                                    union_held(&mut merged_held, &arm_held);
                                    intersect_stores(&mut merged_stores, &arm_stores);
                                } else {
                                    unknown_while_holding.get_or_insert((machine.id, op.id));
                                }
                            }
                            held = merged_held;
                            if let Some(s) = merged_stores {
                                def_stores = s;
                            }
                        } else {
                            unknown_while_holding.get_or_insert((machine.id, op.id));
                        }
                    }
                    continue;
                }

                // Ordinary non-call operation: track local allocations, references,
                // record fields, moves, and atomic stores (releases).
                match &op.kind {
                    OperationKind::EstablishZeroedStructural {}
                    | OperationKind::EstablishStructuralLocal {} => {
                        if let Some(res) = op.result.structural() {
                            places.insert(
                                res.place,
                                LockBinding::Resource(LockResource::local(
                                    alloc_base + op_idx,
                                    Vec::new(),
                                )),
                            );
                        }
                    }
                    OperationKind::EstablishReference {
                        source,
                        storage: None,
                    } => {
                        if let Some(res) = op.result.structural()
                            && let Some(target) =
                                resolve_resource(&places, source.place, &source.path)
                        {
                            places.insert(res.place, LockBinding::Reference(target));
                        }
                    }
                    OperationKind::EstablishRecord { fields, .. } => {
                        if let Some(res) = op.result.structural() {
                            let mut field_refs = Vec::new();
                            if let Some(ty) = self.module.structural_type(res.structural_type)
                                && let Some(direct) = ty.shape.direct_fields()
                            {
                                for init in fields {
                                    if let terminal_psi::RecordFieldValue::Structural(src) =
                                        &init.value
                                        && let Some(field_decl) =
                                            terminal_psi::live_field_by_id(direct, init.field)
                                        && let Some(target) = resolve_reference_or_resource(
                                            &places, src.place, &src.path,
                                        )
                                    {
                                        field_refs.push((
                                            vec![StructuralPathSegment::Field(field_decl.identity)],
                                            target,
                                        ));
                                    }
                                }
                            }
                            if !field_refs.is_empty() {
                                places.insert(
                                    res.place,
                                    LockBinding::Record {
                                        fields: field_refs,
                                        guard: None,
                                    },
                                );
                            }
                        }
                    }
                    OperationKind::MoveStructuralValue { source } => {
                        if let Some(res) = op.result.structural()
                            && source.path.is_empty()
                            && let Some(binding) = places.get(&source.place).cloned()
                        {
                            places.insert(res.place, binding);
                        }
                    }
                    OperationKind::StoreStructuralField {
                        destination,
                        path,
                        field,
                        value,
                        ..
                    } => {
                        let mut full_path = path.clone();
                        if let Some(field_id) = field
                            && let Some(root_ty) = machine.structural_place_type(*destination)
                            && let Some(decl) = crate::projected_field_declaration(
                                self.module.types.structural_types.iter(),
                                root_ty,
                                path,
                                *field_id,
                            )
                        {
                            full_path.push(StructuralPathSegment::Field(decl.identity));
                        }
                        if full_path.is_empty() {
                            if value.path.is_empty()
                                && let Some(binding) = places.get(&value.place).cloned()
                            {
                                places.insert(*destination, binding);
                            }
                        } else if let Some(target) =
                            resolve_reference_or_resource(&places, value.place, &value.path)
                        {
                            match places.get_mut(destination) {
                                Some(LockBinding::Record { fields, .. }) => {
                                    if let Some(entry) =
                                        fields.iter_mut().find(|(p, _)| *p == full_path)
                                    {
                                        entry.1 = target;
                                    } else {
                                        fields.push((full_path, target));
                                    }
                                }
                                _ => {
                                    places.insert(
                                        *destination,
                                        LockBinding::Record {
                                            fields: vec![(full_path, target)],
                                            guard: None,
                                        },
                                    );
                                }
                            }
                        }
                    }
                    OperationKind::MoveStructuralField {
                        source,
                        path,
                        field,
                    } => {
                        if let Some(res) = op.result.structural() {
                            let mut full_path = path.clone();
                            if let Some(field_id) = field
                                && let Some(root_ty) = machine.structural_place_type(*source)
                                && let Some(decl) = crate::projected_field_declaration(
                                    self.module.types.structural_types.iter(),
                                    root_ty,
                                    path,
                                    *field_id,
                                )
                            {
                                full_path.push(StructuralPathSegment::Field(decl.identity));
                            }
                            if let Some(target) =
                                resolve_reference_or_resource(&places, *source, &full_path)
                            {
                                places.insert(res.place, LockBinding::Reference(target));
                            }
                        }
                    }
                    OperationKind::StructuralLeafCopy { source, path } => {
                        if let Some(res) = op.result.structural()
                            && let Some(target) =
                                resolve_reference_or_resource(&places, *source, path)
                        {
                            places.insert(res.place, LockBinding::Reference(target));
                        }
                    }
                    OperationKind::AtomicAccess {
                        place,
                        path,
                        event: AtomicAccessEvent::Store { value, .. },
                        resident_obligation: None,
                    } => {
                        if let Some(target) = resolve_resource(&places, *place, path)
                            && let Some(&scalar) = scalars.get(value)
                        {
                            apply_atomic_store(&target, scalar, &mut held, &mut def_stores);
                        }
                    }
                    _ => {}
                }
            }

            // Apply owned cleanup actions on the block's terminator edges.
            match &block.terminator {
                Terminator::ReturnUnit {
                    cleanup_actions, ..
                } => {
                    self.apply_cleanups(cleanup_actions, &places, &mut held, &mut def_stores);
                    union_held(&mut exit_held, &held);
                    intersect_stores(&mut exit_stores, &def_stores);
                }
                Terminator::Return {
                    cleanup_actions, ..
                } => {
                    self.apply_cleanups(cleanup_actions, &places, &mut held, &mut def_stores);
                    union_held(&mut exit_held, &held);
                    intersect_stores(&mut exit_stores, &def_stores);
                }
                Terminator::ReturnStructural {
                    source,
                    cleanup_actions,
                    ..
                } => {
                    if let Some(binding) = places.get(source).cloned() {
                        returned_place = Some(binding);
                    }
                    self.apply_cleanups(cleanup_actions, &places, &mut held, &mut def_stores);
                    union_held(&mut exit_held, &held);
                    intersect_stores(&mut exit_stores, &def_stores);
                }
                Terminator::Jump {
                    target,
                    structural_arguments,
                    cleanup_actions,
                    ..
                } => {
                    let mut edge_held = held;
                    let mut edge_stores = def_stores;
                    self.apply_cleanups(cleanup_actions, &places, &mut edge_held, &mut edge_stores);
                    propagate_edge(
                        machine,
                        *target,
                        structural_arguments,
                        &places,
                        &edge_held,
                        &edge_stores,
                        &block_indices,
                        &mut reachable,
                        &mut block_held,
                        &mut block_stores,
                        &mut block_places,
                        &mut worklist,
                        &mut in_queue,
                    );
                }
                Terminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    for edge in [when_true, when_false] {
                        let mut edge_held = held.clone();
                        let mut edge_stores = def_stores.clone();
                        self.apply_cleanups(
                            &edge.cleanup_actions,
                            &places,
                            &mut edge_held,
                            &mut edge_stores,
                        );
                        propagate_edge(
                            machine,
                            edge.target,
                            &edge.structural_arguments,
                            &places,
                            &edge_held,
                            &edge_stores,
                            &block_indices,
                            &mut reachable,
                            &mut block_held,
                            &mut block_stores,
                            &mut block_places,
                            &mut worklist,
                            &mut in_queue,
                        );
                    }
                }
                Terminator::StructuralCase { cases, .. } => {
                    for edge in cases {
                        let mut edge_held = held.clone();
                        let mut edge_stores = def_stores.clone();
                        self.apply_cleanups(
                            &edge.cleanup_actions,
                            &places,
                            &mut edge_held,
                            &mut edge_stores,
                        );
                        propagate_edge(
                            machine,
                            edge.target,
                            &edge.structural_arguments,
                            &places,
                            &edge_held,
                            &edge_stores,
                            &block_indices,
                            &mut reachable,
                            &mut block_held,
                            &mut block_stores,
                            &mut block_places,
                            &mut worklist,
                            &mut in_queue,
                        );
                    }
                }
                Terminator::Crash { .. }
                | Terminator::EliminateEmpty { .. }
                | Terminator::ExternalCompletion { .. }
                | Terminator::InvokeNoNormal { .. } => {}
            }
        }

        // Check if this machine constructs an owned guard whose cleanup releases formal locks.
        let returned_guard = self.extract_returned_guard(machine, returned_place.as_ref());

        // Project formal-only facts into the published LockOrderSummary.
        let mut formal_acquires: Vec<LockSubject> = all_acquires
            .iter()
            .filter_map(|r| r.as_formal().cloned())
            .collect();
        formal_acquires.sort();
        formal_acquires.dedup();

        let formal_holds: Vec<(LockSubject, SpinCondition)> = exit_held
            .into_iter()
            .filter_map(|(r, c)| Some((r.as_formal()?.clone(), c)))
            .collect();

        let formal_stores: Vec<(LockSubject, Scalar)> = exit_stores
            .unwrap_or_default()
            .into_iter()
            .filter_map(|(r, s)| Some((r.as_formal()?.clone(), s)))
            .collect();

        let mut formal_constraints: Vec<LockOrderEdge<LockSubject>> = all_constraints
            .iter()
            .filter_map(|e| {
                Some(LockOrderEdge {
                    before: e.before.as_formal()?.clone(),
                    after: e.after.as_formal()?.clone(),
                    machine: e.machine,
                    operation: e.operation,
                })
            })
            .collect();
        dedup_edges(&mut formal_constraints);

        Some(BodyAnalysis {
            summary: LockOrderSummary {
                acquires: formal_acquires,
                holds_on_return: formal_holds,
                definite_stores: formal_stores,
                constraints: formal_constraints,
                returned_guard,
                unknown_while_holding,
            },
            all_constraints,
            prepared_workers,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn step_declared_call(
        &mut self,
        machine: &TerminalMachine,
        op: &Operation,
        call: &terminal_psi::ModuleInvocationInputs<'_, TargetMachineCallable>,
        places: &mut Facts<PlaceId, LockBinding>,
        held: &mut Vec<(LockResource, SpinCondition)>,
        def_stores: &mut Vec<(LockResource, Scalar)>,
        all_acquires: &mut Vec<LockResource>,
        all_constraints: &mut Vec<LockOrderEdge<LockResource>>,
        unknown_while_holding: &mut Option<(MachineId, OperationId)>,
        prepared_workers: &mut Vec<PreparedWorker>,
    ) {
        // Check if this is `OwnedActivation::Prepare`: record the worker entry and its
        // actual structural arguments for concurrent lock-order composition.
        if let TargetMachineCallable::Boundary(slot) = call.callee
            && let Some(&worker_entry) = self.prepared_by_boundary.get(&slot)
        {
            let arguments: Vec<Option<LockResource>> = call
                .structural_arguments
                .iter()
                .map(|arg| resolve_reference_or_resource(places, arg.place, &arg.path))
                .collect();
            prepared_workers.push(PreparedWorker {
                entry_machine: worker_entry,
                arguments,
            });
            return;
        }

        let resolved = SelectedCall::resolve(call.callee, self.boundary);
        match resolved {
            Some(SelectedCall::Local(callee_id)) => {
                if let Some(callee) = self.summarize_machine(callee_id) {
                    apply_callee_summary(
                        &callee.summary,
                        call.structural_arguments,
                        places,
                        machine.id,
                        op.id,
                        held,
                        def_stores,
                        all_acquires,
                        all_constraints,
                    );
                    bind_returned_guard(&callee.summary, op, call.structural_arguments, places);
                } else if !held.is_empty() {
                    unknown_while_holding.get_or_insert((machine.id, op.id));
                }
            }
            Some(SelectedCall::ImportedWait(wait)) => {
                if let Some((subject, condition)) = exclusive_acquisition(&wait) {
                    let summary = LockOrderSummary {
                        acquires: vec![subject.clone()],
                        holds_on_return: vec![(subject, condition)],
                        ..LockOrderSummary::default()
                    };
                    apply_callee_summary(
                        &summary,
                        call.structural_arguments,
                        places,
                        machine.id,
                        op.id,
                        held,
                        def_stores,
                        all_acquires,
                        all_constraints,
                    );
                }
            }
            Some(SelectedCall::ImportedLockOrder(summary)) => {
                apply_callee_summary(
                    &summary,
                    call.structural_arguments,
                    places,
                    machine.id,
                    op.id,
                    held,
                    def_stores,
                    all_acquires,
                    all_constraints,
                );
                bind_returned_guard(&summary, op, call.structural_arguments, places);
            }
            Some(SelectedCall::ImportedEffects(_)) => {
                // Imported NormalEffects are already checked by private_cells; if a
                // component also needs lock-order constraints, AdmittedComponentProvider
                // supplies ImportedLockOrder.
            }
            Some(SelectedCall::PendingProvider) => {}
            Some(SelectedCall::UnresolvedImport) | None => {
                if !held.is_empty() {
                    // Ignore inert boundary calls that cannot touch any lock.
                    let is_inert = match call.callee {
                        TargetMachineCallable::Boundary(slot) => {
                            self.module.boundary_machine(slot).is_some_and(|row| {
                                call.structural_arguments.is_empty()
                                    && row.published_service_ceiling.is_empty()
                                    && row.published_synchronous_entries.is_empty()
                            })
                        }
                        TargetMachineCallable::Machine(_) => false,
                    };
                    if !is_inert {
                        unknown_while_holding.get_or_insert((machine.id, op.id));
                    }
                }
            }
        }
    }

    fn apply_cleanups(
        &mut self,
        actions: &[TerminalAffineCleanupAction],
        places: &Facts<PlaceId, LockBinding>,
        held: &mut Vec<(LockResource, SpinCondition)>,
        def_stores: &mut Vec<(LockResource, Scalar)>,
    ) {
        for action in actions {
            let TerminalAffineCleanupAction::InvokeOwned(invocation) = action else {
                continue;
            };
            let Some(binding) = places.get(&invocation.subject.place) else {
                continue;
            };
            if let LockBinding::Record {
                guard: Some(guard), ..
            } = binding
                && guard.cleanup == invocation.cleanup_machine
            {
                for (resource, scalar) in &guard.cleanup_stores {
                    apply_atomic_store(resource, *scalar, held, def_stores);
                }
            } else if let LockBinding::Record {
                fields,
                guard: None,
            } = binding
                && let Some(destructor) = self.summarize_machine(invocation.cleanup_machine)
            {
                for (store_subj, scalar) in &destructor.summary.definite_stores {
                    if store_subj.parameter == 0
                        && let Some(target) = match_record_field(fields, &store_subj.path)
                    {
                        apply_atomic_store(&target, *scalar, held, def_stores);
                    }
                }
            }
        }
    }

    fn extract_returned_guard(
        &mut self,
        machine: &TerminalMachine,
        returned: Option<&LockBinding>,
    ) -> Option<ReturnedGuardLock> {
        let guard = super::private_cells::guard_locks(self.module, machine.id, self.boundary)?;
        let cleanup_stores: Vec<(LockSubject, Scalar)> = guard
            .cleanup_writes
            .iter()
            .filter_map(|write| {
                let subject = LockSubject::from_spin_subject(&write.subject)?;
                let scalar = write.value.literal()?;
                Some((subject, scalar))
            })
            .collect();
        if cleanup_stores.is_empty() {
            return None;
        }
        let references = match returned {
            Some(LockBinding::Record { fields, .. }) => fields
                .iter()
                .filter_map(|(field_path, target)| {
                    Some(ReturnedGuardReference {
                        field: field_path.clone(),
                        source: target.as_formal()?.clone(),
                    })
                })
                .collect(),
            _ => Vec::new(),
        };
        Some(ReturnedGuardLock {
            cleanup: guard.cleanup,
            references,
            cleanup_stores,
        })
    }
}

fn match_record_field(
    fields: &[(Vec<StructuralPathSegment>, LockResource)],
    path: &[StructuralPathSegment],
) -> Option<LockResource> {
    for (prefix, target) in fields {
        if let Some(rest) = path.strip_prefix(prefix.as_slice()) {
            let rest = rest
                .strip_prefix(&[StructuralPathSegment::Referent])
                .unwrap_or(rest);
            return target.extended(rest);
        }
    }
    None
}

fn resolve_resource(
    places: &Facts<PlaceId, LockBinding>,
    place: PlaceId,
    path: &[StructuralPathSegment],
) -> Option<LockResource> {
    match places.get(&place)? {
        LockBinding::Resource(base) => base.extended(path),
        LockBinding::Reference(target) => {
            let rest = path
                .strip_prefix(&[StructuralPathSegment::Referent])
                .unwrap_or(path);
            target.extended(rest)
        }
        LockBinding::Record { fields, .. } => match_record_field(fields, path),
    }
}

fn resolve_reference_or_resource(
    places: &Facts<PlaceId, LockBinding>,
    place: PlaceId,
    path: &[StructuralPathSegment],
) -> Option<LockResource> {
    if path.is_empty()
        && let Some(LockBinding::Reference(target)) = places.get(&place)
    {
        return Some(target.clone());
    }
    resolve_resource(places, place, path)
}

#[allow(clippy::too_many_arguments)]
fn apply_callee_summary(
    callee: &LockOrderSummary,
    actuals: &[StructuralArgument],
    places: &Facts<PlaceId, LockBinding>,
    caller_machine: MachineId,
    call_op: OperationId,
    held: &mut Vec<(LockResource, SpinCondition)>,
    def_stores: &mut Vec<(LockResource, Scalar)>,
    all_acquires: &mut Vec<LockResource>,
    all_constraints: &mut Vec<LockOrderEdge<LockResource>>,
) {
    let resolved_actuals: Vec<Option<LockResource>> = actuals
        .iter()
        .map(|arg| {
            if !matches!(arg.access, terminal_psi::reading_borrow_pair_pattern!())
                && arg.access != StructuralAccess::Owned
            {
                return None;
            }
            resolve_reference_or_resource(places, arg.place, &arg.path)
        })
        .collect();

    // Every lock currently held in the caller must strictly precede every lock the callee acquires.
    for acq in &callee.acquires {
        let Some(after) = substitute_resource(acq, &resolved_actuals) else {
            continue;
        };
        if !all_acquires.contains(&after) {
            all_acquires.push(after.clone());
        }
        for (before, _) in held.iter() {
            insert_edge(
                all_constraints,
                LockOrderEdge {
                    before: before.clone(),
                    after: after.clone(),
                    machine: caller_machine,
                    operation: call_op,
                },
            );
        }
    }

    // Substitute callee's internal strict ordering constraints into the caller's coordinates.
    for edge in &callee.constraints {
        if let (Some(before), Some(after)) = (
            substitute_resource(&edge.before, &resolved_actuals),
            substitute_resource(&edge.after, &resolved_actuals),
        ) {
            insert_edge(
                all_constraints,
                LockOrderEdge {
                    before,
                    after,
                    machine: edge.machine,
                    operation: edge.operation,
                },
            );
        }
    }

    // Apply callee's definite release stores first (a release helper clears held locks).
    for (subject, scalar) in &callee.definite_stores {
        if let Some(target) = substitute_resource(subject, &resolved_actuals) {
            apply_atomic_store(&target, *scalar, held, def_stores);
        }
    }

    // Add locks that remain held when the callee returns normally.
    for (subject, condition) in &callee.holds_on_return {
        if let Some(target) = substitute_resource(subject, &resolved_actuals) {
            insert_held(held, target.clone(), *condition);
            def_stores.retain(|(r, _)| r != &target);
        }
    }
}

fn bind_returned_guard(
    callee: &LockOrderSummary,
    op: &Operation,
    actuals: &[StructuralArgument],
    places: &mut Facts<PlaceId, LockBinding>,
) {
    let Some(guard) = &callee.returned_guard else {
        return;
    };
    let Some(res) = op.result.structural() else {
        return;
    };
    let resolved_actuals: Vec<Option<LockResource>> = actuals
        .iter()
        .map(|arg| resolve_reference_or_resource(places, arg.place, &arg.path))
        .collect();
    let fields: Vec<(Vec<StructuralPathSegment>, LockResource)> = guard
        .references
        .iter()
        .filter_map(|r| {
            let target = substitute_resource(&r.source, &resolved_actuals)?;
            Some((r.field.clone(), target))
        })
        .collect();
    let cleanup_stores: Vec<(LockResource, Scalar)> = guard
        .cleanup_stores
        .iter()
        .filter_map(|(subj, scalar)| {
            let target = substitute_resource(subj, &resolved_actuals)?;
            Some((target, *scalar))
        })
        .collect();
    places.insert(
        res.place,
        LockBinding::Record {
            fields,
            guard: Some(GuardBinding {
                cleanup: guard.cleanup,
                cleanup_stores,
            }),
        },
    );
}

fn apply_atomic_store(
    target: &LockResource,
    scalar: Scalar,
    held: &mut Vec<(LockResource, SpinCondition)>,
    def_stores: &mut Vec<(LockResource, Scalar)>,
) {
    // Release `target` if the written literal satisfies the lock's non-blocking condition.
    held.retain(|(resource, cond)| {
        if resource != target {
            return true;
        }
        cond.matches(scalar) != Some(false)
    });
    match def_stores.binary_search_by(|(r, _)| r.cmp(target)) {
        Ok(i) => def_stores[i].1 = scalar,
        Err(i) => def_stores.insert(i, (target.clone(), scalar)),
    }
}

fn insert_held(
    held: &mut Vec<(LockResource, SpinCondition)>,
    resource: LockResource,
    condition: SpinCondition,
) -> bool {
    match held.binary_search_by(|(r, _)| r.cmp(&resource)) {
        Ok(_) => false,
        Err(i) => {
            held.insert(i, (resource, condition));
            true
        }
    }
}

fn union_held(
    dst: &mut Vec<(LockResource, SpinCondition)>,
    src: &[(LockResource, SpinCondition)],
) -> bool {
    let mut changed = false;
    for (resource, condition) in src {
        if insert_held(dst, resource.clone(), *condition) {
            changed = true;
        }
    }
    changed
}

fn intersect_stores(
    dst: &mut Option<Vec<(LockResource, Scalar)>>,
    src: &[(LockResource, Scalar)],
) -> bool {
    match dst {
        None => {
            *dst = Some(src.to_vec());
            true
        }
        Some(existing) => {
            let before = existing.len();
            existing.retain(|entry| src.contains(entry));
            existing.len() != before
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn propagate_edge(
    machine: &TerminalMachine,
    target: BlockId,
    structural_arguments: &[StructuralArgument],
    caller_places: &Facts<PlaceId, LockBinding>,
    edge_held: &[(LockResource, SpinCondition)],
    edge_stores: &[(LockResource, Scalar)],
    block_indices: &Facts<BlockId, usize>,
    reachable: &mut [bool],
    block_held: &mut [Vec<(LockResource, SpinCondition)>],
    block_stores: &mut [Option<Vec<(LockResource, Scalar)>>],
    block_places: &mut [Facts<PlaceId, LockBinding>],
    worklist: &mut Vec<usize>,
    in_queue: &mut [bool],
) {
    let Some(&succ_idx) = block_indices.get(&target) else {
        return;
    };
    let mut changed = false;
    if !reachable[succ_idx] {
        reachable[succ_idx] = true;
        changed = true;
        // Propagate ambient places + block structural parameters on first visit.
        let mut succ_places = caller_places.clone();
        if let Some(succ_block) = machine.blocks.get(succ_idx) {
            for (formal, actual) in succ_block
                .structural_parameters
                .iter()
                .zip(structural_arguments)
            {
                if actual.path.is_empty()
                    && let Some(binding) = caller_places.get(&actual.place).cloned()
                {
                    succ_places.insert(formal.place, binding);
                } else if let Some(res) =
                    resolve_reference_or_resource(caller_places, actual.place, &actual.path)
                {
                    succ_places.insert(formal.place, LockBinding::Resource(res));
                }
            }
        }
        block_places[succ_idx] = succ_places;
    }
    if union_held(&mut block_held[succ_idx], edge_held) {
        changed = true;
    }
    if intersect_stores(&mut block_stores[succ_idx], edge_stores) {
        changed = true;
    }
    if changed && !in_queue[succ_idx] {
        in_queue[succ_idx] = true;
        worklist.push(succ_idx);
    }
}

/// Resolve direct `SelectMachine` descriptors for a runtime callback parameter
/// when all possible values are statically visible in the machine's operations.
fn resolve_callback_targets(
    module: &TerminalModule,
    machine: &TerminalMachine,
    call: &terminal_psi::CallableInvocationInputs<'_>,
) -> Option<Vec<MachineId>> {
    let mut targets = Vec::new();
    for op in machine.operations() {
        if let OperationKind::SelectMachine { descriptor } = op.kind
            && op.result.scalar().is_some_and(|r| r.id == call.callee)
        {
            let row = module.execution.callables.descriptor(descriptor)?;
            let id = row.machine;
            if !targets.contains(&id) {
                targets.push(id);
            }
        }
    }
    (!targets.is_empty()).then_some(targets)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn id(n: u64) -> (MachineId, OperationId) {
        (MachineId::new(n).unwrap(), OperationId::new(n).unwrap())
    }

    fn lock(n: usize) -> LockResource {
        LockResource::local(n, Vec::new())
    }

    fn edge(a: usize, b: usize, witness: u64) -> LockOrderEdge<LockResource> {
        let (machine, operation) = id(witness);
        LockOrderEdge {
            before: lock(a),
            after: lock(b),
            machine,
            operation,
        }
    }

    #[test]
    fn acyclic_lock_order_passes_and_cycles_are_classified() {
        // Linear chain 0 < 1 < 2 < 3 is acyclic.
        let chain = vec![edge(0, 1, 1), edge(1, 2, 2), edge(2, 3, 3)];
        assert_eq!(find_cycle(&chain), None);

        // AB-BA 2-cycle reports LockOrderCycle.
        let ab_ba = vec![edge(0, 1, 1), edge(1, 0, 2)];
        let failure = find_cycle(&ab_ba).expect("expected cycle");
        assert_eq!(failure.cause, ProgressFailure::LockOrderCycle);

        // 3-cycle 0 < 1 < 2 < 0 reports LockOrderCycle.
        let three_cycle = vec![edge(0, 1, 1), edge(1, 2, 2), edge(2, 0, 3)];
        let failure = find_cycle(&three_cycle).expect("expected 3-cycle");
        assert_eq!(failure.cause, ProgressFailure::LockOrderCycle);

        // Self-loop 0 < 0 reports Deadlock.
        let self_loop = vec![edge(0, 1, 1), edge(1, 1, 2)];
        let failure = find_cycle(&self_loop).expect("expected self-loop deadlock");
        assert_eq!(failure.cause, ProgressFailure::Deadlock);
    }

    #[test]
    fn concurrent_composition_detects_cross_participant_inversion_and_aliasing() {
        let (m1, o1) = id(1);
        let (m2, o2) = id(2);
        let worker_ab = LockOrderSummary {
            acquires: vec![
                LockSubject {
                    parameter: 0,
                    path: vec![],
                },
                LockSubject {
                    parameter: 1,
                    path: vec![],
                },
            ],
            constraints: vec![LockOrderEdge {
                before: LockSubject {
                    parameter: 0,
                    path: vec![],
                },
                after: LockSubject {
                    parameter: 1,
                    path: vec![],
                },
                machine: m1,
                operation: o1,
            }],
            ..LockOrderSummary::default()
        };
        let worker_ba = LockOrderSummary {
            acquires: vec![
                LockSubject {
                    parameter: 0,
                    path: vec![],
                },
                LockSubject {
                    parameter: 1,
                    path: vec![],
                },
            ],
            constraints: vec![LockOrderEdge {
                before: LockSubject {
                    parameter: 1,
                    path: vec![],
                },
                after: LockSubject {
                    parameter: 0,
                    path: vec![],
                },
                machine: m2,
                operation: o2,
            }],
            ..LockOrderSummary::default()
        };

        // Consistent order: worker_ab(A, B) + worker_ba(B, A) -> both A < B -> passes.
        assert_eq!(
            check_concurrent_lock_order(&[
                (&worker_ab, &[Some(lock(0)), Some(lock(1))]),
                (&worker_ba, &[Some(lock(1)), Some(lock(0))]),
            ]),
            None
        );

        // Inverted order: worker_ab(A, B) + worker_ba(A, B) -> A < B and B < A -> LockOrderCycle.
        let inverted = check_concurrent_lock_order(&[
            (&worker_ab, &[Some(lock(0)), Some(lock(1))]),
            (&worker_ba, &[Some(lock(0)), Some(lock(1))]),
        ])
        .expect("expected lock-order cycle");
        assert_eq!(inverted.cause, ProgressFailure::LockOrderCycle);

        // Aliased arguments: worker_ab(A, A) -> A < A -> Deadlock.
        let aliased = check_concurrent_lock_order(&[(&worker_ab, &[Some(lock(0)), Some(lock(0))])])
            .expect("expected alias self-deadlock");
        assert_eq!(aliased.cause, ProgressFailure::Deadlock);
    }
}
