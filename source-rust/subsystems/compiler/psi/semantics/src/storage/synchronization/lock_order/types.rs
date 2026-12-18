// Core lock-order IR types (`LockSubject`, `LockResource`, `LockTargets`,
// `LockOrderEdge`, `ProtocolEvent`, `LockOrderSummary`) and their conflict,
// join, and coordinate-remapping operations.

use super::*;

/// A fixed-path lock subject relative to one structural parameter of a machine.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LockSubject {
    pub parameter: usize,
    pub path: Vec<StructuralPathSegment>,
}

impl LockSubject {
    /// Resolve an actual returned borrow against the formal whose storage it
    /// designates. A lifetime region alone cannot identify a lock.
    pub(in crate::storage::synchronization) fn from_returned_source(
        module: &TerminalModule,
        machine: &TerminalMachine,
        source: &terminal_psi::ReferenceOriginSource,
    ) -> Option<Self> {
        if source.extent != semantic_vocabulary::ReferenceOriginExtent::Projected {
            return None;
        }
        let (parameter, formal) = machine
            .structural_parameters
            .iter()
            .enumerate()
            .find(|(_, formal)| formal.place == source.place)?;
        let mut path = source
            .path
            .iter()
            .map(|projection| match projection {
                terminal_psi::ReferenceOriginProjection::Exact(segment) => Some(segment.clone()),
                terminal_psi::ReferenceOriginProjection::Element => None,
            })
            .collect::<Option<Vec<_>>>()?;
        let storage = crate::reference_source_storage_path(
            module.types.structural_types.iter(),
            formal.structural_type,
            &path,
        );
        path.truncate(storage.len());
        Some(Self { parameter, path })
    }

    pub(in crate::storage::synchronization) fn from_spin_subject(
        subject: &super::super::spin::Subject,
    ) -> Option<Self> {
        let path = subject.fixed_path()?;
        Some(Self {
            parameter: subject.parameter,
            path,
        })
    }

    pub(in crate::storage::synchronization) fn to_spin_subject(
        &self,
    ) -> Option<super::super::spin::Subject> {
        super::super::spin::Subject::from_fixed(self.parameter, &self.path)
    }

    pub fn extended(&self, suffix: &[StructuralPathSegment]) -> Option<Self> {
        if suffix.is_empty() {
            return Some(self.clone());
        }
        if !suffix.iter().all(|seg| {
            matches!(
                seg,
                StructuralPathSegment::Field(_)
                    | StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::Referent
            )
        }) {
            return None;
        }
        let mut path = Vec::with_capacity(self.path.len() + suffix.len());
        path.extend_from_slice(&self.path);
        path.extend_from_slice(suffix);
        Some(Self {
            parameter: self.parameter,
            path,
        })
    }

    pub(super) fn conflicts_with(&self, other: &Self) -> bool {
        self.parameter == other.parameter
            && crate::structural_paths_may_overlap(&self.path, &other.path)
    }
}

/// Symmetry-preserving overlap check for lock resources and formal subjects
/// (e.g. `FixedIndex(0)` overlapping `AllElements` or `ProviderResult` aliases).
pub trait ConflictCheck {
    fn conflicts_with(&self, other: &Self) -> bool;
}

impl ConflictCheck for LockSubject {
    fn conflicts_with(&self, other: &Self) -> bool {
        LockSubject::conflicts_with(self, other)
    }
}

impl ConflictCheck for LockResource {
    fn conflicts_with(&self, other: &Self) -> bool {
        LockResource::conflicts_with(self, other)
    }
}

/// Resolved lock identity within a machine body or concurrent composition.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LockResource {
    Formal(LockSubject),
    /// Before provider installation a returned reference has a symbolic subject.
    /// Composition checks the same operations again with the selected body's origins.
    ProviderResult {
        machine: MachineId,
        operation: OperationId,
        path: Vec<StructuralPathSegment>,
        input_regions: std::sync::Arc<[LockResource]>,
    },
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

    /// Lifetimes bound where an installed provider may borrow. They cannot
    /// establish that writing one of its inputs writes the returned field.
    pub(super) fn input_regions(&self) -> &[Self] {
        match self {
            Self::ProviderResult { input_regions, .. } => input_regions,
            _ => std::slice::from_ref(self),
        }
    }

    fn shares_region(&self, other: &Self) -> bool {
        let (left, right) = match (self, other) {
            (Self::Formal(left), Self::Formal(right)) if left.parameter == right.parameter => {
                (&left.path, &right.path)
            }
            (
                Self::Local {
                    allocation: a,
                    path: left,
                },
                Self::Local {
                    allocation: b,
                    path: right,
                },
            ) if a == b => (left, right),
            _ => return false,
        };
        left.starts_with(right) || right.starts_with(left)
    }

    pub(super) fn alias_needs_provider(&self, other: &Self) -> bool {
        (matches!(self, Self::ProviderResult { .. })
            || matches!(other, Self::ProviderResult { .. }))
            && self.input_regions().iter().any(|left| {
                other
                    .input_regions()
                    .iter()
                    .any(|right| left.shares_region(right))
            })
    }

    pub(super) fn has_wildcard(&self) -> bool {
        let path = match self {
            Self::Formal(subject) => &subject.path,
            Self::Local { path, .. } | Self::ProviderResult { path, .. } => path,
        };
        path.iter()
            .any(|seg| matches!(seg, StructuralPathSegment::AllElements))
    }

    pub(super) fn conflicts_with(&self, other: &Self) -> bool {
        if self == other || self.alias_needs_provider(other) {
            return true;
        }
        match (self, other) {
            (Self::Formal(left), Self::Formal(right)) => left.conflicts_with(right),
            (
                Self::Local {
                    allocation: a,
                    path: left,
                },
                Self::Local {
                    allocation: b,
                    path: right,
                },
            ) => a == b && crate::structural_paths_may_overlap(left, right),
            _ => false,
        }
    }

    pub(super) fn extended(&self, suffix: &[StructuralPathSegment]) -> Option<Self> {
        if suffix.is_empty() {
            return Some(self.clone());
        }
        if suffix.iter().any(|seg| {
            matches!(
                seg,
                StructuralPathSegment::Case(_) | StructuralPathSegment::RepresentationView { .. }
            )
        }) {
            return None;
        }
        let mut extended = self.clone();
        let target_path = match &mut extended {
            Self::Formal(subject) => &mut subject.path,
            Self::Local { path, .. } | Self::ProviderResult { path, .. } => path,
        };
        target_path.reserve(suffix.len());
        for seg in suffix {
            match seg {
                StructuralPathSegment::Field(_)
                | StructuralPathSegment::FixedIndex(_)
                | StructuralPathSegment::Referent => target_path.push(seg.clone()),
                StructuralPathSegment::RuntimeIndex { .. }
                | StructuralPathSegment::FixedRange { .. }
                | StructuralPathSegment::AllElements => {
                    target_path.push(StructuralPathSegment::AllElements);
                }
                StructuralPathSegment::Case(_)
                | StructuralPathSegment::RepresentationView { .. } => {
                    unreachable!("validated above");
                }
            }
        }
        Some(extended)
    }

    pub(super) fn as_formal(&self) -> Option<&LockSubject> {
        match self {
            Self::Formal(subject) => Some(subject),
            Self::Local { .. } | Self::ProviderResult { .. } => None,
        }
    }
}

/// Predecessor block and successor position distinguish two edges from the same block.
pub(super) type IncomingEdge = (usize, usize);

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct BranchTargets {
    join: (MachineId, BlockId), // The single most recent join block that correlated these arms.
    targets: Vec<LockResource>, // Sorted union of every arm's targets.
    arms: Vec<(IncomingEdge, Vec<LockResource>)>, // Sorted by `IncomingEdge`; each arm's list is sorted.
}

/// Union of two strictly sorted sets. Each caller supplies the entire key:
/// a resource for aliases, or a (resource, condition) pair for possible holds.
pub(super) fn merge_sorted_set<T: Clone + Ord>(target: &mut Vec<T>, incoming: &[T]) -> bool {
    if incoming.is_empty() {
        return false;
    }
    if target.is_empty() {
        target.extend_from_slice(incoming);
        return true;
    }
    if let (Some(last_target), Some(first_incoming)) = (target.last(), incoming.first())
        && last_target < first_incoming
    {
        target.extend_from_slice(incoming);
        return true;
    }
    let mut target_index = 0;
    let mut incoming_index = 0;
    let mut all_present = true;
    while incoming_index < incoming.len() {
        if target_index >= target.len() {
            all_present = false;
            break;
        }
        match target[target_index].cmp(&incoming[incoming_index]) {
            std::cmp::Ordering::Less => target_index += 1,
            std::cmp::Ordering::Equal => {
                target_index += 1;
                incoming_index += 1;
            }
            std::cmp::Ordering::Greater => {
                all_present = false;
                break;
            }
        }
    }
    if all_present {
        return false;
    }
    let mut merged = Vec::with_capacity(target.len() + incoming.len());
    let mut old_iter = target.drain(..).peekable();
    let mut incoming_slice = incoming;
    while let (Some(old_head), Some(new_head)) = (old_iter.peek(), incoming_slice.first()) {
        match old_head.cmp(new_head) {
            std::cmp::Ordering::Less => merged.push(old_iter.next().unwrap()),
            std::cmp::Ordering::Equal => {
                merged.push(old_iter.next().unwrap());
                incoming_slice = &incoming_slice[1..];
            }
            std::cmp::Ordering::Greater => {
                merged.push(new_head.clone());
                incoming_slice = &incoming_slice[1..];
            }
        }
    }
    merged.extend(old_iter);
    merged.extend_from_slice(incoming_slice);
    *target = merged;
    true
}

impl BranchTargets {
    fn add(&mut self, edge: IncomingEdge, locks: &[LockResource]) -> bool {
        let arm = match self.arms.last() {
            None => {
                self.arms.push((edge, Vec::new()));
                &mut self.arms[0].1
            }
            Some(&(last_edge, _)) => match last_edge.cmp(&edge) {
                std::cmp::Ordering::Less => {
                    self.arms.push((edge, Vec::new()));
                    &mut self.arms.last_mut().unwrap().1
                }
                std::cmp::Ordering::Equal => &mut self.arms.last_mut().unwrap().1,
                std::cmp::Ordering::Greater => match edge.cmp(&self.arms[0].0) {
                    std::cmp::Ordering::Less => {
                        self.arms.insert(0, (edge, Vec::new()));
                        &mut self.arms[0].1
                    }
                    std::cmp::Ordering::Equal => &mut self.arms[0].1,
                    std::cmp::Ordering::Greater => {
                        let last_index = self.arms.len() - 1;
                        if last_index <= 1 {
                            self.arms.insert(1, (edge, Vec::new()));
                            &mut self.arms[1].1
                        } else {
                            match self.arms[1..last_index].binary_search_by_key(&edge, |arm| arm.0)
                            {
                                Ok(offset) => &mut self.arms[1 + offset].1,
                                Err(offset) => {
                                    let arm_index = 1 + offset;
                                    self.arms.insert(arm_index, (edge, Vec::new()));
                                    &mut self.arms[arm_index].1
                                }
                            }
                        }
                    }
                },
            },
        };
        let changed = merge_sorted_set(arm, locks);
        merge_sorted_set(&mut self.targets, locks);
        changed
    }
}

/// Preserve the selected incoming edge when two lock subjects share a choice.
/// Only the most recent differing join is retained, so nested branches never
/// require a table of paths through the body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum LockTargets {
    One(LockResource),
    Several(Vec<LockResource>),
    ByEdge(Box<BranchTargets>),
}

fn sorted_contains_lock_resource(sorted: &[LockResource], target: &LockResource) -> bool {
    let Some(first) = sorted.first() else {
        return false;
    };
    match target.cmp(first) {
        std::cmp::Ordering::Less => return false,
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Greater => {}
    }
    let last_index = sorted.len() - 1;
    match target.cmp(&sorted[last_index]) {
        std::cmp::Ordering::Greater => return false,
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Less => {}
    }
    if last_index <= 1 {
        return false;
    }
    sorted[1..last_index].binary_search(target).is_ok()
}

impl LockTargets {
    pub(super) fn resources(&self) -> &[LockResource] {
        match self {
            Self::One(lock) => std::slice::from_ref(lock),
            Self::Several(locks) => locks,
            Self::ByEdge(branches) => &branches.targets,
        }
    }

    // A possible write through a wildcard invalidates a previous fact
    // about any overlapping element, even if it cannot prove a new fact.
    pub(super) fn may_write(&self, resource: &LockResource) -> bool {
        self.resources()
            .iter()
            .any(|target| target.conflicts_with(resource))
    }

    pub(super) fn exact(&self) -> Option<&LockResource> {
        match self.resources() {
            [lock] if !lock.has_wildcard() => Some(lock),
            _ => None,
        }
    }

    pub(super) fn forget_edges(&mut self) -> bool {
        if let Self::ByEdge(branches) = self {
            *self = Self::Several(std::mem::take(&mut branches.targets));
            true
        } else {
            false
        }
    }

    pub(super) fn join_edge(
        &mut self,
        other: &Self,
        join: (MachineId, BlockId),
        previous: &[IncomingEdge],
        edge: IncomingEdge,
    ) -> bool {
        if let Self::ByEdge(branches) = self
            && branches.join == join
        {
            return branches.add(edge, other.resources());
        }
        if self == other {
            return false;
        }
        let mut branches = BranchTargets {
            join,
            targets: Vec::new(),
            arms: Vec::with_capacity(previous.len() + 1),
        };
        for &prior in previous {
            branches.add(prior, self.resources());
        }
        branches.add(edge, other.resources());
        *self = Self::ByEdge(Box::new(branches));
        true
    }

    pub(super) fn can_pair(&self, left: &LockResource, other: &Self, right: &LockResource) -> bool {
        if let (Self::ByEdge(a), Self::ByEdge(b)) = (self, other)
            && a.join == b.join
        {
            let mut left_index = 0;
            let mut right_index = 0;
            while left_index < a.arms.len() && right_index < b.arms.len() {
                match a.arms[left_index].0.cmp(&b.arms[right_index].0) {
                    std::cmp::Ordering::Less => left_index += 1,
                    std::cmp::Ordering::Greater => right_index += 1,
                    std::cmp::Ordering::Equal => {
                        if sorted_contains_lock_resource(&a.arms[left_index].1, left)
                            && sorted_contains_lock_resource(&b.arms[right_index].1, right)
                        {
                            return true;
                        }
                        left_index += 1;
                        right_index += 1;
                    }
                }
            }
            return false;
        }
        true
    }

    pub(super) fn include(&mut self, incoming: &Self) -> bool {
        if self == incoming {
            return false;
        }
        let mut changed = self.forget_edges();
        let incoming_resources = incoming.resources();
        match self {
            Self::One(old) => {
                if incoming_resources.len() == 1 && &incoming_resources[0] == old {
                    return changed;
                }
                let mut targets = vec![old.clone()];
                changed |= merge_sorted_set(&mut targets, incoming_resources);
                if targets.len() > 1 {
                    *self = Self::Several(targets);
                }
            }
            Self::Several(targets) => {
                changed |= merge_sorted_set(targets, incoming_resources);
            }
            Self::ByEdge(_) => unreachable!(),
        }
        changed
    }

    pub(super) fn remap(&self, resolve: impl Fn(&LockResource) -> Option<Self>) -> Option<Self> {
        if let Self::ByEdge(branches) = self {
            let mut mapped = BranchTargets {
                join: branches.join,
                targets: Vec::new(),
                arms: Vec::with_capacity(branches.arms.len()),
            };
            for (edge, targets) in &branches.arms {
                for target in targets {
                    mapped.add(*edge, resolve(target)?.resources());
                }
            }
            return Some(Self::ByEdge(Box::new(mapped)));
        }
        let (first, rest) = self.resources().split_first()?;
        let mut mapped = resolve(first)?;
        for target in rest {
            mapped.include(&resolve(target)?);
        }
        Some(mapped)
    }

    pub(super) fn extended(&self, suffix: &[StructuralPathSegment]) -> Option<Self> {
        if suffix.is_empty() {
            return Some(self.clone());
        }
        self.remap(|target| target.extended(suffix).map(Self::One))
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

/// One ordered synchronization event performed by a machine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::storage::synchronization) enum ProtocolEvent<R = LockSubject> {
    /// Exclusive lock acquisition on `subject` (blocking while `while_value` matches).
    AcquireLock {
        subject: R,
        while_value: SpinCondition,
        machine: MachineId,
        operation: OperationId,
    },
    /// Read-only spin-wait on `subject` while `while_value` matches.
    /// `held_locks` records every lock that may be held in the CFG at this wait point.
    WaitSignal {
        subject: R,
        while_value: SpinCondition,
        held_locks: Vec<R>,
        machine: MachineId,
        operation: OperationId,
    },
    /// Atomic store publishing a literal `value` to `subject` (signal publish, reset, or lock release).
    /// `guaranteed` is `true` only when every crash-free path from entry must execute this write.
    WriteSignal {
        subject: R,
        value: Scalar,
        guaranteed: bool,
    },
    /// Non-literal atomic store or read-modify-write (`Swap`/`CompareExchange`/`Fetch*`)
    /// that may reset a signal back into its wait state.
    MayResetSignal { subject: R },
}

impl<R> ProtocolEvent<R> {
    /// An acquisition or wait may reach any candidate. A write can promise a
    /// release to one particular lock only when its target is established.
    pub(super) fn bind_targets(
        &self,
        resolve: impl Fn(&R) -> Option<LockTargets>,
        held_before: &[LockResource],
        events: &mut Vec<ProtocolEvent<LockResource>>,
    ) -> Option<()> {
        let subject = match self {
            Self::AcquireLock { subject, .. }
            | Self::WaitSignal { subject, .. }
            | Self::WriteSignal { subject, .. }
            | Self::MayResetSignal { subject } => subject,
        };
        let targets = resolve(subject)?;
        let mut held = Vec::new();
        if let Self::WaitSignal { held_locks, .. } = self {
            held.extend_from_slice(held_before);
            for lock in held_locks {
                held.extend_from_slice(resolve(lock)?.resources());
            }
            sort_dedup_if_needed(&mut held);
        }
        let resources = targets.resources();
        let exact_target = targets.exact().is_some();
        let last = resources.len().saturating_sub(1);
        for (idx, target) in resources.iter().enumerate() {
            let subject = target.clone();
            events.push(match self {
                Self::AcquireLock {
                    while_value,
                    machine,
                    operation,
                    ..
                } => ProtocolEvent::AcquireLock {
                    subject,
                    while_value: *while_value,
                    machine: *machine,
                    operation: *operation,
                },
                Self::WaitSignal {
                    while_value,
                    machine,
                    operation,
                    ..
                } => ProtocolEvent::WaitSignal {
                    subject,
                    while_value: *while_value,
                    machine: *machine,
                    operation: *operation,
                    held_locks: if idx == last {
                        std::mem::take(&mut held)
                    } else {
                        held.clone()
                    },
                },
                Self::WriteSignal {
                    value, guaranteed, ..
                } => ProtocolEvent::WriteSignal {
                    subject,
                    value: *value,
                    guaranteed: *guaranteed && exact_target,
                },
                Self::MayResetSignal { .. } => ProtocolEvent::MayResetSignal { subject },
            });
        }
        Some(())
    }
}

/// Returned owned guard whose cleanup releases one or more formal locks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::storage::synchronization) struct ReturnedGuardLock {
    pub(in crate::storage::synchronization) cleanup: MachineId, // Producer-local destructor machine ID.
    pub(in crate::storage::synchronization) cleanup_stores: Vec<(LockSubject, Scalar)>, // Formal locks released by cleanup.
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::storage::synchronization) struct ReturnedLockReference {
    pub(in crate::storage::synchronization) field: Vec<StructuralPathSegment>, // Path inside the returned structural value.
    pub(in crate::storage::synchronization) sources: Vec<LockSubject>, // Empty when no complete fixed-path origin exists.
}

/// Compact, normalized lock-order summary for one machine body.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LockOrderSummary {
    /// Formal lock subjects that this machine may wait to acquire.
    pub acquires: Vec<LockSubject>,
    /// Formal lock subjects that may still be held when this machine returns normally,
    /// paired with their blocking spin condition when known.
    pub(in crate::storage::synchronization) holds_on_return: Vec<(LockSubject, SpinCondition)>,
    /// Formal lock subjects definitely written with a literal scalar on every normal return.
    pub(in crate::storage::synchronization) definite_stores: Vec<(LockSubject, Scalar)>,
    /// Strict ordering constraints `before < after` among formal lock subjects.
    pub constraints: Vec<LockOrderEdge<LockSubject>>,
    /// Formal lock subjects that may be held while maskable interrupts are enabled,
    /// paired with the witnessing `(machine, operation)`.
    pub held_while_unmasked: Vec<(LockSubject, MachineId, OperationId)>,
    /// Whether this machine may enable maskable interrupts (directly or via callees).
    pub enables_interrupts: bool,
    /// Whether this machine definitely executes an unmasked point (`sti`) on
    /// every normal return path (Must-unmask, unlike the May flag `enables_interrupts`).
    pub(in crate::storage::synchronization) definitely_enables_interrupts: bool,
    /// Whether this machine definitely leaves maskable interrupts disabled on normal return.
    pub masks_on_return: bool,
    /// All normal exits have interrupts enabled. An earlier enable followed by
    /// a disable or a mixed join does not establish this postcondition.
    pub(in crate::storage::synchronization) unmasked_on_return: bool,
    /// Actual parameter origins of each returned reference. An empty source
    /// list means that this field has no complete fixed-path correspondence.
    pub(in crate::storage::synchronization) returned_references: Vec<ReturnedLockReference>,
    /// If this machine returns an owned guard, the locks its cleanup releases.
    pub(in crate::storage::synchronization) returned_guard: Option<ReturnedGuardLock>,
    /// Ordered read-only signal waits and literal atomic signal publications.
    pub(in crate::storage::synchronization) protocol_events: Vec<ProtocolEvent<LockSubject>>,
    /// A helper used a lock or signal whose identity could not be established at the call.
    pub(in crate::storage::synchronization) unresolved_binding: Option<PrivateWaitFailure>,
    /// First unresolved call encountered while a lock may be held.
    pub unknown_while_holding: Option<(MachineId, OperationId)>,
    /// First unresolved runtime callback encountered anywhere in this machine
    /// (even when no lock is held at the call site).
    pub(in crate::storage::synchronization) unknown_call: Option<(MachineId, OperationId)>,
    /// Whether this machine may fail to return normally due to an unproved loop
    /// or non-terminating callee (excluding explicitly modeled `SpinWait`s).
    pub(in crate::storage::synchronization) may_diverge: bool,
    /// Whether this machine (or a callee) prepares concurrent workers via
    /// `OwnedActivation::Prepare`.
    pub(in crate::storage::synchronization) prepares_workers: bool,
    /// First `WaitSignal` on a non-formal resource (e.g. `Local` or `ProviderResult`)
    /// that cannot be projected into `protocol_events`.
    pub(in crate::storage::synchronization) nonformal_wait: Option<(MachineId, OperationId)>,
    /// First non-inert opaque boundary call encountered anywhere in this machine
    /// (e.g. `OwnedActivation::Step` or host service call); promotes to
    /// `unknown_while_holding` if invoked by a caller holding an exclusive lock.
    pub(in crate::storage::synchronization) opaque_boundary_call: Option<(MachineId, OperationId)>,
    /// Whether this machine (or a callee/cleanup/callback) may crash or abort
    /// without returning normally, which would leak any lock held by a caller.
    pub(in crate::storage::synchronization) may_crash: bool,
    /// Exact set of formal atomic cells observed (read or RMW) by this machine
    /// and its callees; `None` whenever any observation touches local/unknown
    /// storage or an opaque call/callback.
    pub(in crate::storage::synchronization) observed_atomics: Option<Vec<LockSubject>>,
    /// When `unresolved_binding` came exclusively from an unmodeled atomic-dependent
    /// cycle whose observed cells are all known formal subjects and whose cycle
    /// unmasks interrupts, carries those subjects so `StaticInterruptWork` can
    /// prove an installed interrupt handler writes every one of them.
    pub(in crate::storage::synchronization) interrupt_wait_subjects: Option<Vec<LockSubject>>,
    /// Formal structural parameter indices on which this machine (or a callee)
    /// enters an unmodeled atomic-dependent cycle awaiting an external writer.
    pub(in crate::storage::synchronization) cycle_wait_formals: Vec<usize>,
    /// Exact formal atomic cells observed inside unresolved `cycle_wait_formals`
    /// wait cycles (excluding non-cycle atomic/boundary operations such as
    /// wakers or thread spawners in the same machine); `None` if unknown.
    pub(in crate::storage::synchronization) cycle_wait_atomics: Option<Vec<LockSubject>>,
    /// Formal structural fields shared with an asynchronous native callback on
    /// every normal return path, along with the exact wait fields (if any) that
    /// block the callback from reaching that mutation.
    pub(in crate::storage::synchronization) spawns_async_workers_on:
        Vec<AsyncBackedField<LockSubject>>,
    /// Exact formal atomic fields unconditionally written (non-CAS, non-noop)
    /// before every normal return path, with no preceding crash risk.
    pub(in crate::storage::synchronization) guaranteed_writes: Vec<LockSubject>,
    /// Exact write effects (`StoreConst`, `FetchOrConst`, `FetchAndConst`, or
    /// fail-closed `Unknown`) guaranteed on formal atomic fields before every
    /// normal return path, with no preceding crash risk.
    pub(in crate::storage::synchronization) guaranteed_write_effects: Vec<(
        LockSubject,
        crate::storage::synchronization::sync_model::WriteEffect,
    )>,
    /// Exact wait predicates required on formal atomic cells observed in an
    /// interrupt-wait cycle (e.g. `(prior & 1) == 1` from `claim_pending`).
    pub(in crate::storage::synchronization) interrupt_wait_predicates: Vec<(
        LockSubject,
        crate::storage::synchronization::sync_model::ValuePredicate,
    )>,
    /// Predicates on formal atomic cells proved whenever this machine returns
    /// a specific structural sum case (and whether the read strictly consumed
    /// the cell to zero via `fetch_and(0)` or `swap(0)`).
    pub(in crate::storage::synchronization) returned_case_predicates:
        Vec<ReturnedCasePredicate<LockSubject>>,
    /// When every normal return path of this machine returns the exact same
    /// structural sum case (e.g. a helper constructing `WakeClaim::Claimed`),
    /// carries that case so callers can associate branch predicates with it.
    pub(in crate::storage::synchronization) returned_case:
        Option<semantic_vocabulary::StructuralCaseId>,
}

/// Predicate on an atomic cell proved when a machine returns `case`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::storage::synchronization) struct ReturnedCasePredicate<S> {
    pub case: semantic_vocabulary::StructuralCaseId,
    pub subject: S,
    pub predicate: crate::storage::synchronization::sync_model::ValuePredicate,
    pub consumed_to_zero: bool,
}

/// One field-level atomic mutation backed by a spawned asynchronous worker.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::storage::synchronization) struct AsyncBackedField<S> {
    pub mutated: S,
    /// `None` when the worker reaches the mutation without first traversing a
    /// non-`Terminates` control cycle or blocking call. Otherwise `Some(waits)`
    /// lists the exact fields observed in the worker's blocking waits.
    pub blocked_on: Option<Vec<S>>,
}

impl LockOrderSummary {
    /// Whether this summary acquires, waits on, or constrains any formal lock or signal.
    pub fn has_lock_behavior(&self) -> bool {
        self.unresolved_binding.is_some()
            || !self.acquires.is_empty()
            || !self.holds_on_return.is_empty()
            || !self.constraints.is_empty()
            || !self.held_while_unmasked.is_empty()
            || self.returned_guard.is_some()
            || !self.protocol_events.is_empty()
    }

    /// Whether calling this summary requires the caller to discharge a
    /// synchronization progress condition (locks, waits, workers, divergence,
    /// or unresolved callbacks/cycles). Pure lock-context hazards
    /// (`opaque_boundary_call`, `enables_interrupts`, `may_crash`) are
    /// enforced by `lock_order` whenever a caller holds a lock or masks
    /// interrupts, and do not impose a progress obligation on callers holding
    /// no locks.
    pub fn has_progress_obligation(&self) -> bool {
        self.has_lock_behavior()
            || self.unknown_call.is_some()
            || self.unknown_while_holding.is_some()
            || self.may_diverge
            || self.prepares_workers
            || self.nonformal_wait.is_some()
            || !self.cycle_wait_formals.is_empty()
    }

    /// Whether this summary has any synchronization, interrupt, divergence,
    /// crash, worker-preparation, or unknown-call effect that must not be
    /// downgraded to an inert closed import.
    pub fn has_nontrivial_summary(&self) -> bool {
        self.has_progress_obligation()
            || self.enables_interrupts
            || self.masks_on_return
            || self.unmasked_on_return
            || self.may_crash
            || self.opaque_boundary_call.is_some()
    }

    pub(in crate::storage::synchronization) fn map_subjects(
        &mut self,
        mut translate: impl FnMut(&mut super::super::spin::Subject) -> Option<()>,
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
        sort_dedup_if_needed(&mut self.acquires);

        for (subject, _) in &mut self.holds_on_return {
            map_one(subject)?;
        }
        if self.holds_on_return.len() > 1 && !self.holds_on_return.is_sorted_by(|a, b| a.0 <= b.0) {
            self.holds_on_return.sort_by(|a, b| a.0.cmp(&b.0));
        }

        for (subject, _) in &mut self.definite_stores {
            map_one(subject)?;
        }
        if self.definite_stores.len() > 1 && !self.definite_stores.is_sorted_by(|a, b| a.0 <= b.0) {
            self.definite_stores.sort_by(|a, b| a.0.cmp(&b.0));
        }

        for edge in &mut self.constraints {
            map_one(&mut edge.before)?;
            map_one(&mut edge.after)?;
        }
        dedup_edges(&mut self.constraints);

        for (subject, _, _) in &mut self.held_while_unmasked {
            map_one(subject)?;
        }
        dedup_unmasked(&mut self.held_while_unmasked);

        if let Some(guard) = &mut self.returned_guard {
            for (subject, _) in &mut guard.cleanup_stores {
                map_one(subject)?;
            }
            if guard.cleanup_stores.len() > 1
                && !guard.cleanup_stores.is_sorted_by(|a, b| a.0 <= b.0)
            {
                guard.cleanup_stores.sort_by(|a, b| a.0.cmp(&b.0));
            }
        }

        for event in &mut self.protocol_events {
            match event {
                ProtocolEvent::AcquireLock { subject, .. }
                | ProtocolEvent::WriteSignal { subject, .. }
                | ProtocolEvent::MayResetSignal { subject } => map_one(subject)?,
                ProtocolEvent::WaitSignal {
                    subject,
                    held_locks,
                    ..
                } => {
                    map_one(subject)?;
                    for lock in held_locks {
                        map_one(lock)?;
                    }
                }
            }
        }
        if let Some(subjects) = &mut self.observed_atomics {
            for subject in subjects.iter_mut() {
                map_one(subject)?;
            }
            sort_dedup_if_needed(subjects);
        }
        if let Some(subjects) = &mut self.cycle_wait_atomics {
            for subject in subjects.iter_mut() {
                map_one(subject)?;
            }
            sort_dedup_if_needed(subjects);
        }
        if let Some(subjects) = &mut self.interrupt_wait_subjects {
            for subject in subjects.iter_mut() {
                map_one(subject)?;
            }
            sort_dedup_if_needed(subjects);
        }
        for param in &mut self.cycle_wait_formals {
            let mut subject = LockSubject {
                parameter: *param,
                path: Vec::new(),
            };
            map_one(&mut subject)?;
            *param = subject.parameter;
        }
        sort_dedup_if_needed(&mut self.cycle_wait_formals);
        let mut mapped_spawns: Vec<AsyncBackedField<LockSubject>> = Vec::new();
        for mut entry in std::mem::take(&mut self.spawns_async_workers_on) {
            if map_one(&mut entry.mutated).is_none() {
                continue;
            }
            let blocked_on = match entry.blocked_on {
                None => None,
                Some(waits) => {
                    let mut mapped_waits = Vec::with_capacity(waits.len());
                    for mut w in waits {
                        if map_one(&mut w).is_some() && !mapped_waits.contains(&w) {
                            mapped_waits.push(w);
                        }
                    }
                    Some(mapped_waits)
                }
            };
            if let Some(existing) = mapped_spawns
                .iter_mut()
                .find(|e| e.mutated == entry.mutated)
            {
                match (&mut existing.blocked_on, blocked_on) {
                    (_, None) => existing.blocked_on = None,
                    (None, _) => {}
                    (Some(ew), Some(nw)) => {
                        for w in nw {
                            if !ew.contains(&w) {
                                ew.push(w);
                            }
                        }
                    }
                }
            } else {
                mapped_spawns.push(AsyncBackedField {
                    mutated: entry.mutated,
                    blocked_on,
                });
            }
        }
        self.spawns_async_workers_on = mapped_spawns;
        for subject in &mut self.guaranteed_writes {
            map_one(subject)?;
        }
        sort_dedup_if_needed(&mut self.guaranteed_writes);
        let mut mapped_effects: Vec<(
            LockSubject,
            crate::storage::synchronization::sync_model::WriteEffect,
        )> = Vec::with_capacity(self.guaranteed_write_effects.len());
        for (mut subject, effect) in std::mem::take(&mut self.guaranteed_write_effects) {
            map_one(&mut subject)?;
            mapped_effects.push((subject, effect));
        }
        if mapped_effects.len() > 1 && !mapped_effects.is_sorted_by(|left, right| left.0 < right.0)
        {
            if !mapped_effects.is_sorted_by(|left, right| left.0 <= right.0) {
                mapped_effects.sort_unstable_by(|left, right| left.0.cmp(&right.0));
            }
            let mut write_cursor = 0usize;
            for read_cursor in 1..mapped_effects.len() {
                if mapped_effects[read_cursor].0 == mapped_effects[write_cursor].0 {
                    let next_effect = mapped_effects[write_cursor]
                        .1
                        .meet(mapped_effects[read_cursor].1);
                    mapped_effects[write_cursor].1 = next_effect;
                } else {
                    write_cursor += 1;
                    if write_cursor != read_cursor {
                        mapped_effects.swap(write_cursor, read_cursor);
                    }
                }
            }
            mapped_effects.truncate(write_cursor + 1);
        }
        self.guaranteed_write_effects = mapped_effects;
        for (subject, _) in &mut self.interrupt_wait_predicates {
            map_one(subject)?;
        }
        sort_dedup_if_needed(&mut self.interrupt_wait_predicates);
        let mut mapped_cases: Vec<ReturnedCasePredicate<LockSubject>> = Vec::new();
        for mut entry in std::mem::take(&mut self.returned_case_predicates) {
            if map_one(&mut entry.subject).is_some() {
                mapped_cases.push(entry);
            }
        }
        sort_dedup_if_needed(&mut mapped_cases);
        self.returned_case_predicates = mapped_cases;
        Some(())
    }
}

pub(super) fn sort_dedup_if_needed<T: Ord>(items: &mut Vec<T>) {
    if items.len() <= 1 || items.windows(2).all(|pair| pair[0] < pair[1]) {
        return;
    }
    if !items.is_sorted() {
        items.sort_unstable();
    }
    items.dedup();
}
