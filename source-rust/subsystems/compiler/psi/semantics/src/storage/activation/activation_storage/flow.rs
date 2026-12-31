// Interprocedural suspension discovery and intraprocedural state-space dataflow for `activation_storage`, tracking live activation claims, splits/merges, derived loans, peak co-live demand, and cycle lifetimes.

use semantic_vocabulary::{
    ClaimId, MachineId, OperationId, PlaceId, StructuralCaseId, StructuralTypeId,
};
use terminal_psi::StructuralResultClaimBinding;
use terminal_psi::{
    OperationKind as O, StructuralAccess, StructuralArgument, StructuralPathSegment as P,
    StructuralTypeShape, TerminalMachine, TerminalModule, Terminator,
};

type Place = terminal_psi::types::descriptor_locations::DescriptorLocation<PlaceId, P>;
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Live {
    site: OperationId,
    bound: u64,
    place: Place,
    claim: ClaimId,
    pending: Option<(Place, StructuralCaseId)>, // `Some` until the enclosing sum-case branch confirms the grant; rejected branches drop it.
    counts_demand: bool, // False on the rejected-outcome ghost entry of a split/merge so co-live demand is not double-counted.
    split_origin: Option<OperationId>, // Split operation that produced this child; `MergeActivationClaim` requires matching origin and roles 1/2.
    split_role: u8,                    // 0 = unsplit, 1 = lower split child, 2 = upper split child.
}
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Loan {
    site: OperationId, // Originating activation claim site that cannot split or release while this loan lives.
    place: Place,
    origin: OperationId, // Operation that formed this loan; prevents conflating two live occurrences of one formation.
    parents: Vec<OperationId>, // Sorted ancestor loan origins; a parent loan cannot end while a derived child loan remains live.
}
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord)]
struct State {
    live: Vec<Live>,
    loans: Vec<Loan>,
}

trait PlaceExt {
    fn argument(argument: &StructuralArgument) -> Self;
    fn under(&self, parent: &Self) -> bool;
    fn relocated(&self, source: &Self, destination: &Self) -> Self;
}

impl PlaceExt for Place {
    fn argument(argument: &StructuralArgument) -> Self {
        Self {
            root: argument.place,
            path: argument.path.to_vec(),
        }
    }
    fn under(&self, parent: &Self) -> bool {
        parent.contains(self)
    }
    fn relocated(&self, source: &Self, destination: &Self) -> Self {
        self.transported(source, destination)
            .expect("relocated place must lie under source")
    }
}

impl State {
    fn validate_paths(
        &self,
        types: &[terminal_psi::StructuralTypeDeclaration],
        roots: &[(PlaceId, StructuralTypeId)],
        claim_types: &[StructuralTypeId],
    ) -> Result<(), &'static str> {
        if self.live.is_empty() && self.loans.is_empty() {
            return Ok(());
        }
        let tip = |place: &Place| -> Result<StructuralTypeId, &'static str> {
            if place.path.len() > types.len().saturating_mul(2)
                || place
                    .path
                    .iter()
                    .any(|segment| !matches!(segment, P::Field(_) | P::Case(_) | P::FixedIndex(_)))
            {
                return Err("activation transport requires a finite inline carrier path");
            }
            let root = sorted_index_by_u64_id(roots, place.root.get(), |(id, _)| id.get())
                .map(|index| roots[index].1)
                .ok_or("activation carrier has no typed root declaration")?;
            crate::runtime_structural_path_tip(types.iter(), root, &place.path)
                .map(|row| row.id)
                .ok_or("activation transport has an invalid typed carrier path")
        };
        for live in &self.live {
            let mut id = tip(&live.place)?;
            let mut seen = Vec::new();
            while sorted_index_by_u64_id(claim_types, id.get(), |row| row.get()).is_none() {
                if seen.contains(&id) {
                    return Err("activation carrier alias contains a cycle");
                }
                seen.push(id);
                id = terminal_psi::find_structural_type(types, id)
                    .and_then(|row| row.quotient_carrier)
                    .ok_or("activation custody no longer names its exact claim carrier")?;
            }
            if let Some((subject, _)) = &live.pending {
                tip(subject)?;
            }
        }
        for loan in &self.loans {
            tip(&loan.place)?;
        }
        Ok(())
    }
    fn select(&mut self, place: &Place, case: StructuralCaseId, positive: bool) {
        self.live.retain_mut(|live| {
            let Some((subject, established)) = &live.pending else {
                return true;
            };
            if subject != place {
                return true;
            }
            let active = (*established == case) == positive;
            if active {
                live.pending = None;
                live.counts_demand = true;
            }
            active
        });
    }
    fn has_site(&self, place: &Place) -> bool {
        self.live
            .iter()
            .any(|live| live.place.under(place) || place.under(&live.place))
            || self
                .loans
                .iter()
                .any(|loan| loan.place.under(place) || place.under(&loan.place))
    }
    fn sites(&self, place: &Place) -> Vec<OperationId> {
        let mut sites: Vec<_> = self
            .live
            .iter()
            .filter(|live| live.place.under(place) || place.under(&live.place))
            .map(|live| live.site)
            .chain(
                self.loans
                    .iter()
                    .filter(|loan| loan.place.under(place) || place.under(&loan.place))
                    .map(|loan| loan.site),
            )
            .collect();
        sort_dedup_if_needed(&mut sites);
        sites
    }
    fn assemble(&mut self, source: &Place, destination: &Place) {
        if self.loans.is_empty() {
            self.relocate(source, destination);
            return;
        }
        let originals: Vec<_> = self
            .loans
            .iter()
            .filter(|loan| loan.place.under(source))
            .cloned()
            .collect();
        self.relocate(source, destination);
        self.loans.extend(originals);
    }
    fn copy_value(&mut self, source: &Place, destination: &Place) -> Result<(), &'static str> {
        if !self.live.is_empty() || !self.loans.is_empty() {
            let mut prefix = Place {
                root: source.root,
                path: Vec::with_capacity(source.path.len()),
            };
            let mut inline = true;
            for segment in &source.path {
                if matches!(segment, P::Referent) && self.has_site(&prefix) {
                    return Err(
                        "activation-bearing copy needs exact reference backing correspondence",
                    );
                }
                if inline {
                    match segment {
                        P::Field(_) | P::Case(_) | P::FixedIndex(_) => {
                            prefix.path.push(segment.clone());
                        }
                        _ => inline = false,
                    }
                }
            }
        }
        if self.live.iter().any(|live| live.place.under(source)) {
            return Err("activation claim cannot be copied");
        }
        if self.loans.is_empty() {
            return Ok(());
        }
        let copies: Vec<_> = self
            .loans
            .iter()
            .filter(|loan| loan.place.under(source))
            .map(|loan| Loan {
                site: loan.site,
                place: loan.place.relocated(source, destination),
                origin: loan.origin,
                parents: loan.parents.clone(),
            })
            .collect();
        self.loans.extend(copies);
        Ok(())
    }
    fn relocate(&mut self, source: &Place, destination: &Place) {
        for live in &mut self.live {
            if live.place.under(source) {
                live.place = live.place.relocated(source, destination);
            }
            if let Some((subject, _)) = &mut live.pending
                && subject.under(source)
            {
                *subject = subject.relocated(source, destination);
            }
        }
        for loan in &mut self.loans {
            if loan.place.under(source) {
                loan.place = loan.place.relocated(source, destination);
            }
        }
    }
    fn parents(&self, source: &Place) -> Vec<OperationId> {
        let mut parents: Vec<_> = self
            .loans
            .iter()
            .filter(|loan| loan.place.under(source) || source.under(&loan.place))
            .flat_map(|loan| std::iter::once(loan.origin).chain(loan.parents.iter().copied()))
            .collect();
        sort_dedup_if_needed(&mut parents);
        parents
    }
    fn formation_is_live(&self, origin: OperationId) -> bool {
        self.loans
            .iter()
            .any(|loan| loan.origin == origin || loan.parents.contains(&origin))
    }
    fn retire_carriers(&mut self, place: &Place) {
        self.loans.retain(|loan| !loan.place.under(place));
    }
    fn close_loans(&mut self, place: &Place) -> Result<(), &'static str> {
        if self.loans.is_empty() {
            return Ok(());
        }
        let mut ended: Vec<_> = self
            .loans
            .iter()
            .filter(|loan| loan.place.under(place))
            .map(|loan| loan.origin)
            .filter(|origin| {
                !self
                    .loans
                    .iter()
                    .any(|loan| loan.origin == *origin && !loan.place.under(place))
            })
            .collect();
        if ended.is_empty() {
            self.retire_carriers(place);
            return Ok(());
        }
        sort_dedup_if_needed(&mut ended);
        if self
            .loans
            .iter()
            .filter(|loan| !loan.place.under(place))
            .any(|loan| {
                loan.parents
                    .iter()
                    .any(|parent| sorted_contains(&ended, parent))
            })
        {
            return Err("activation parent loan cannot end before its derived child loan");
        }
        self.retire_carriers(place);
        Ok(())
    }
    fn rebind_claims(&mut self, claims: &[StructuralResultClaimBinding], root: PlaceId) {
        for live in &mut self.live {
            if live.place.root == root
                && let Some(binding) = claims
                    .iter()
                    .find(|binding| binding.path.as_ref() == live.place.path.as_slice())
            {
                live.claim = binding.claim;
            }
        }
    }
}

fn sort_dedup_if_needed<T: Ord>(items: &mut Vec<T>) {
    if items.len() > 1 && !items.windows(2).all(|pair| pair[0] < pair[1]) {
        items.sort_unstable();
        items.dedup();
    }
}

fn sorted_contains<T: Ord>(sorted: &[T], target: &T) -> bool {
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

fn insert_sorted_unique<T: Ord>(sorted: &mut Vec<T>, value: T) -> bool {
    let Some(last) = sorted.last() else {
        sorted.push(value);
        return true;
    };
    match last.cmp(&value) {
        std::cmp::Ordering::Less => {
            sorted.push(value);
            return true;
        }
        std::cmp::Ordering::Equal => return false,
        std::cmp::Ordering::Greater => {}
    }
    match value.cmp(&sorted[0]) {
        std::cmp::Ordering::Less => {
            sorted.push(value);
            sorted.rotate_right(1);
            return true;
        }
        std::cmp::Ordering::Equal => return false,
        std::cmp::Ordering::Greater => {}
    }
    let last_index = sorted.len() - 1;
    if last_index <= 1 {
        sorted.push(value);
        sorted[1..].rotate_right(1);
        return true;
    }
    match sorted[1..last_index].binary_search(&value) {
        Ok(_) => false,
        Err(insert_index) => {
            sorted.push(value);
            sorted[1 + insert_index..].rotate_right(1);
            true
        }
    }
}

fn sorted_index_by_u64_id<T>(sorted: &[T], target: u64, key: impl Fn(&T) -> u64) -> Option<usize> {
    let first = key(sorted.first()?);
    if target <= first {
        return (target == first).then_some(0);
    }
    let last_index = sorted.len() - 1;
    let last = key(&sorted[last_index]);
    if target >= last {
        return (target == last).then_some(last_index);
    }
    if last_index <= 1 {
        return None;
    }
    if let Some(slot) = target
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted
            .get(slot)
            .is_some_and(|candidate| key(candidate) == target)
    {
        return Some(slot);
    }
    if let Some(offset) = target
        .checked_sub(first)
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted
            .get(offset)
            .is_some_and(|candidate| key(candidate) == target)
    {
        return Some(offset);
    }
    sorted[1..last_index]
        .binary_search_by_key(&target, key)
        .ok()
        .map(|slot| 1 + slot)
}

fn contains_claim(
    types: &[terminal_psi::StructuralTypeDeclaration],
    type_id: StructuralTypeId,
    claim_types: &[StructuralTypeId],
    visiting: &mut Vec<StructuralTypeId>,
) -> bool {
    if visiting.contains(&type_id) {
        return false;
    }
    let Some(row) = terminal_psi::find_structural_type(types, type_id) else {
        return false;
    };
    if sorted_index_by_u64_id(claim_types, type_id.get(), |row| row.get()).is_some() {
        return true;
    }
    visiting.push(type_id);
    let result = row
        .quotient_carrier
        .is_some_and(|carrier| contains_claim(types, carrier, claim_types, visiting))
        || row
            .shape
            .fields()
            .filter_map(|field| field.field_type.as_structural())
            .any(|type_id| contains_claim(types, type_id, claim_types, visiting))
        || matches!(&row.shape, StructuralTypeShape::FixedArray {element, length} if *length != terminal_psi::ArrayExtent::Literal(0) && contains_claim(types, *element, claim_types, visiting));
    visiting.pop();
    result
}

fn field_segment(
    types: &[terminal_psi::StructuralTypeDeclaration],
    roots: &[(PlaceId, StructuralTypeId)],
    place: PlaceId,
    path: &[P],
    id: semantic_vocabulary::StructuralFieldId,
) -> Result<P, &'static str> {
    // Field ordinals are local to a record or variant payload. Resolve the
    // containing place before looking up its declaration.
    let root = sorted_index_by_u64_id(roots, place.get(), |(candidate, _)| candidate.get())
        .map(|index| roots[index].1)
        .ok_or("activation field has no declared root")?;
    let (carrier, case) = match path.split_last() {
        Some((P::Case(case), carrier)) => (carrier, Some(*case)),
        _ => (path, None),
    };
    let owner = crate::runtime_structural_path_tip(types.iter(), root, carrier)
        .ok_or("activation field has no declared carrier")?;
    let mut fields = owner
        .shape
        .fields_with_case()
        .filter(|(payload, field)| field.id == id && payload.map(|declared| declared.id) == case);
    match (fields.next(), fields.next()) {
        (Some((_, field)), None) => Ok(P::Field(field.identity)),
        (None, _) => Err("activation transport field is absent"),
        _ => Err("activation field identity is ambiguous"),
    }
}

fn build_establish_references(
    blocks: &[terminal_psi::Block],
) -> Vec<(PlaceId, &StructuralArgument)> {
    let mut references = Vec::new();
    for block in blocks {
        for operation in &block.operations {
            if let O::EstablishReference {
                source,
                storage: None,
            } = &operation.kind
                && let Some(result) = operation.result.structural()
            {
                references.push((result.place, source));
            }
        }
    }
    if references.len() > 1 {
        if !references.is_sorted_by_key(|(place, _)| *place) {
            // Preserve first-occurrence semantics across duplicate result places.
            references.sort_by_key(|(place, _)| *place);
        }
        references.dedup_by_key(|(place, _)| *place);
    }
    references
}

fn referenced_subject(
    establish_references: &[(PlaceId, &StructuralArgument)],
    formations: usize,
    mut place: Place,
) -> Place {
    if establish_references.is_empty() {
        return place;
    }
    for _ in 0..formations {
        let Some((P::Referent, rest)) = place.path.split_first() else {
            break;
        };
        let Some(entry_index) =
            sorted_index_by_u64_id(establish_references, place.root.get(), |(root, _)| {
                root.get()
            })
        else {
            break;
        };
        let source = establish_references[entry_index].1;
        let mut path = Vec::with_capacity(source.path.len() + rest.len());
        path.extend_from_slice(&source.path);
        path.extend_from_slice(rest);
        place = Place {
            root: source.place,
            path,
        };
    }
    place
}

fn call_arguments(kind: &O) -> Option<&[StructuralArgument]> {
    match kind {
        O::CallUnit {
            structural_arguments,
            ..
        }
        | O::CallStructuralScalar {
            structural_arguments,
            ..
        }
        | O::CallStructural {
            structural_arguments,
            ..
        }
        | O::CallStructuralWithScalarArguments {
            structural_arguments,
            ..
        }
        | O::BoundaryCall {
            structural_arguments,
            ..
        } => Some(structural_arguments),
        _ => None,
    }
}

/// Cycle-scoped lifetime classification derived from the authoritative
/// activation-storage dataflow.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CycleClaimLifetime {
    /// Every reachable path that establishes this claim releases it before
    /// leaving the cyclic component, returning to its establishing block, or
    /// re-entering any cycle entry header.
    Iteration,
    /// At least one reachable path keeps the claim live past the cyclic
    /// component or across an iteration boundary, or the site is unreachable.
    Activation,
}

/// Read-only summary of one machine's validated activation-storage dataflow.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct MachineActivationFlow {
    peak_demand: u64,
    established_sites: Vec<OperationId>, // Sorted; sites absent here were unreachable and fail closed to `Activation`.
    live_at_block_entries: Vec<(OperationId, semantic_vocabulary::BlockId)>, // Sorted by `(site, block)` for partition-point lookup.
}

impl MachineActivationFlow {
    pub fn peak_demand(&self) -> u64 {
        self.peak_demand
    }

    pub fn cycle_claim_lifetime(
        &self,
        machine: &TerminalMachine,
        site: OperationId,
        origin_block: semantic_vocabulary::BlockId,
        cycle: &[semantic_vocabulary::BlockId],
    ) -> CycleClaimLifetime {
        if self.established_sites.binary_search(&site).is_err() {
            return CycleClaimLifetime::Activation;
        }
        let sorted_cycle = cycle.windows(2).all(|pair| pair[0] <= pair[1]);
        let in_cycle = |block: semantic_vocabulary::BlockId| -> bool {
            if sorted_cycle {
                cycle.binary_search(&block).is_ok()
            } else {
                cycle.contains(&block)
            }
        };
        let start = self
            .live_at_block_entries
            .partition_point(|(entry_site, _)| *entry_site < site);
        let cycle_entries = std::cell::LazyCell::new(|| {
            let mut entries = Vec::new();
            if in_cycle(machine.entry) {
                entries.push(machine.entry);
            }
            for block in &machine.blocks {
                if in_cycle(block.id) {
                    continue;
                }
                for target in block.terminator.successor_targets() {
                    if in_cycle(target) {
                        entries.push(target);
                    }
                }
            }
            sort_dedup_if_needed(&mut entries);
            entries
        });
        for &(_, block) in self.live_at_block_entries[start..]
            .iter()
            .take_while(|(entry_site, _)| *entry_site == site)
        {
            if !in_cycle(block)
                || block == origin_block
                || cycle_entries.binary_search(&block).is_ok()
            {
                return CycleClaimLifetime::Activation;
            }
        }
        CycleClaimLifetime::Iteration
    }
}

/// Prepared module-level activation-storage analyzer reusable across machines.
pub struct ModuleActivationFlow<'module> {
    prepared: ModuleActivation<'module>,
}

impl<'module> ModuleActivationFlow<'module> {
    pub fn new(module: &'module TerminalModule) -> Result<Self, &'static str> {
        Ok(Self {
            prepared: ModuleActivation::new(module)?,
        })
    }

    pub fn analyze_machine(
        &self,
        machine: &TerminalMachine,
    ) -> Result<MachineActivationFlow, &'static str> {
        self.prepared.analyze_machine(machine)
    }
}

pub fn validate_machine(
    module: &TerminalModule,
    machine: &TerminalMachine,
) -> Result<u64, &'static str> {
    ModuleActivation::new(module)?.validate_machine(machine)
}

pub fn validate_module(module: &TerminalModule) -> Result<(), &'static str> {
    let prepared = ModuleActivation::new(module)?;
    for machine in &module.machines {
        prepared.validate_machine(machine)?;
    }
    Ok(())
}

struct ModuleActivation<'module> {
    module: &'module TerminalModule,
    claim_types: Vec<StructuralTypeId>,
    known: Vec<MachineId>,
    suspending: Vec<MachineId>,
}

fn may_suspend(
    operation: &terminal_psi::Operation,
    known: &[MachineId],
    machines: &[MachineId],
) -> bool {
    operation.suspension_crossing.is_some()
        || matches!(operation.kind, O::BoundaryCall { .. })
        || operation.kind.direct_callee().is_some_and(|callee| {
            sorted_index_by_u64_id(known, callee.get(), |id| id.get()).is_none()
                || sorted_index_by_u64_id(machines, callee.get(), |id| id.get()).is_some()
        })
}

impl<'module> ModuleActivation<'module> {
    fn new(module: &'module TerminalModule) -> Result<Self, &'static str> {
        let mut claim_types = Vec::new();
        for (machine_slot, _) in module.machines.iter().enumerate() {
            let body = crate::module_analyses::body_cursor::MachineBodyRef::from_module(
                module,
                machine_slot,
            );
            for block_slot in 0..body.len() {
                for op_index in 0..body.block_op_count(block_slot) {
                    if let Some((_, row)) = body.slab_op_row(block_slot, op_index)
                        && row.op_tag()
                            != Some(
                                terminal_psi::machines::body_slab::OpTag::EstablishActivationClaim,
                            )
                    {
                        continue;
                    }
                    let operation = body.op_at(block_slot, op_index);
                    if matches!(operation.kind, O::EstablishActivationClaim { .. }) {
                        claim_types
                            .push(super::activation_claim_shape(module, &operation)?.claim_type);
                    }
                }
            }
        }
        sort_dedup_if_needed(&mut claim_types);
        let mut known: Vec<_> = module.machines.iter().map(|machine| machine.id).collect();
        sort_dedup_if_needed(&mut known);
        let machine_count = known.len();
        let known_dense = known
            .iter()
            .enumerate()
            .all(|(slot, id)| usize::try_from(id.get() - 1).ok() == Some(slot));
        let known_slot = |id: MachineId| -> Option<usize> {
            if known_dense {
                let slot = usize::try_from(id.get() - 1).ok()?;
                (slot < machine_count).then_some(slot)
            } else {
                sorted_index_by_u64_id(&known, id.get(), |candidate| candidate.get())
            }
        };
        let mut is_suspending = vec![false; machine_count];
        let mut caller_head = vec![usize::MAX; machine_count];
        let mut caller_src: Vec<usize> = Vec::new();
        let mut caller_next: Vec<usize> = Vec::new();
        let mut worklist: Vec<usize> = Vec::new();
        let mut machine_callees: Vec<usize> = Vec::new();
        for (machine_slot, machine) in module.machines.iter().enumerate() {
            let caller_slot =
                known_slot(machine.id).expect("module machine id is present in known");
            if is_suspending[caller_slot] {
                continue;
            }
            machine_callees.clear();
            let mut directly_suspending = false;
            let body = crate::module_analyses::body_cursor::MachineBodyRef::from_module(
                module,
                machine_slot,
            );
            'scan_machine: for block_slot in 0..body.len() {
                for op_index in 0..body.block_op_count(block_slot) {
                    let operation = body.op_at(block_slot, op_index);
                    if operation.suspension_crossing.is_some()
                        || matches!(operation.kind, O::BoundaryCall { .. })
                    {
                        directly_suspending = true;
                        break 'scan_machine;
                    }
                    if let Some(callee) = operation.kind.direct_callee() {
                        match known_slot(callee) {
                            None => {
                                directly_suspending = true;
                                break 'scan_machine;
                            }
                            Some(callee_slot) => machine_callees.push(callee_slot),
                        }
                    }
                }
                let terminator = body.terminator_at(block_slot);
                for (_, actions) in terminator.cleanup_rosters() {
                    for action in actions {
                        if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) =
                            action
                        {
                            match known_slot(cleanup.cleanup_machine) {
                                None => {
                                    directly_suspending = true;
                                    break 'scan_machine;
                                }
                                Some(callee_slot) => machine_callees.push(callee_slot),
                            }
                        }
                    }
                }
            }
            if directly_suspending {
                is_suspending[caller_slot] = true;
                worklist.push(caller_slot);
            } else {
                for callee_slot in machine_callees.drain(..) {
                    let head = caller_head[callee_slot];
                    if head == usize::MAX || caller_src[head] != caller_slot {
                        let edge_index = caller_src.len();
                        caller_src.push(caller_slot);
                        caller_next.push(head);
                        caller_head[callee_slot] = edge_index;
                    }
                }
            }
        }
        while let Some(callee_slot) = worklist.pop() {
            let mut edge_cursor = caller_head[callee_slot];
            while edge_cursor != usize::MAX {
                let caller_slot = caller_src[edge_cursor];
                if !is_suspending[caller_slot] {
                    is_suspending[caller_slot] = true;
                    worklist.push(caller_slot);
                }
                edge_cursor = caller_next[edge_cursor];
            }
        }
        let mut suspending = Vec::new();
        for (machine_slot, &machine_id) in known.iter().enumerate() {
            if is_suspending[machine_slot] {
                suspending.push(machine_id);
            }
        }
        Ok(Self {
            module,
            claim_types,
            known,
            suspending,
        })
    }

    fn validate_machine(&self, machine: &TerminalMachine) -> Result<u64, &'static str> {
        self.run_machine(machine, false).map(|(peak, _)| peak)
    }

    fn analyze_machine(
        &self,
        machine: &TerminalMachine,
    ) -> Result<MachineActivationFlow, &'static str> {
        self.run_machine(machine, true).map(|(_, summary)| summary)
    }

    fn run_machine(
        &self,
        machine: &TerminalMachine,
        record_lifetimes: bool,
    ) -> Result<(u64, MachineActivationFlow), &'static str> {
        let body = crate::module_analyses::body_cursor::MachineBodyRef::from_machine_in(
            self.module,
            machine,
        );
        let materialized: Option<Vec<terminal_psi::Block>> = match body {
            crate::module_analyses::body_cursor::MachineBodyRef::Blocks(_) => None,
            crate::module_analyses::body_cursor::MachineBodyRef::Slab { slab, span } => {
                Some(slab.materialize_blocks(span))
            }
        };
        let blocks: &[terminal_psi::Block] = match &materialized {
            Some(blocks) => blocks.as_slice(),
            None => machine.blocks.as_slice(),
        };
        let mut crossings: Vec<_> = blocks
            .iter()
            .flat_map(|block| &block.operations)
            .filter(|operation| may_suspend(operation, &self.known, &self.suspending))
            .map(|operation| operation.id)
            .collect();
        sort_dedup_if_needed(&mut crossings);
        run_flow(
            &self.module.types.structural_types,
            &machine.structural_parameters,
            &machine.block_entry_claims,
            machine.entry,
            blocks,
            &self.claim_types,
            &|operation| {
                sorted_index_by_u64_id(&crossings, operation.get(), |id| id.get()).is_some()
            },
            &|callee| {
                sorted_index_by_u64_id(&self.known, callee.get(), |id| id.get()).is_none()
                    || sorted_index_by_u64_id(&self.suspending, callee.get(), |id| id.get())
                        .is_some()
            },
            record_lifetimes,
        )
    }
}
fn run_flow(
    types: &[terminal_psi::StructuralTypeDeclaration],
    structural_parameters: &[terminal_psi::StructuralParameterDeclaration],
    block_entry_claims: &[terminal_psi::EntryClaim],
    entry: semantic_vocabulary::BlockId,
    blocks: &[terminal_psi::Block],
    claim_types: &[StructuralTypeId],
    may_suspend: &(impl Fn(OperationId) -> bool + ?Sized),
    machine_may_suspend: &(impl Fn(MachineId) -> bool + ?Sized),
    record_lifetimes: bool,
) -> Result<(u64, MachineActivationFlow), &'static str> {
    let mut visiting = Vec::new();
    if !claim_types.is_empty()
        && structural_parameters.iter().any(|parameter| {
            visiting.clear();
            parameter.access == StructuralAccess::Owned
                && contains_claim(types, parameter.structural_type, claim_types, &mut visiting)
        })
    {
        return Err("an owned activation claim cannot enter another activation");
    }
    let mut roots: Vec<(PlaceId, StructuralTypeId)> = structural_parameters
        .iter()
        .map(|parameter| (parameter.place, parameter.structural_type))
        .chain(blocks.iter().flat_map(|block| {
            block
                .structural_parameters
                .iter()
                .map(|parameter| (parameter.place, parameter.structural_type))
        }))
        .chain(
            blocks
                .iter()
                .flat_map(|block| &block.operations)
                .filter_map(|operation| operation.result.structural())
                .map(|result| (result.place, result.structural_type)),
        )
        .collect();
    if roots.len() > 1 && !roots.is_sorted_by_key(|(id, _)| *id) {
        roots.sort_unstable_by_key(|(id, _)| *id);
    }
    if roots
        .windows(2)
        .any(|pair| pair[0].0 == pair[1].0 && pair[0].1 != pair[1].1)
    {
        return Err("activation carrier root has inconsistent structural types");
    }
    roots.dedup_by_key(|(id, _)| *id);
    let mut locals: Vec<_> = blocks
        .iter()
        .flat_map(|block| &block.operations)
        .filter(|operation| matches!(operation.kind, O::EstablishStructuralLocal { .. }))
        .filter_map(|operation| operation.result.structural())
        .map(|result| result.place)
        .collect();
    sort_dedup_if_needed(&mut locals);
    let mut blocks_by_id: Vec<&terminal_psi::Block> = blocks.iter().collect();
    if blocks_by_id.len() > 1 && !blocks_by_id.is_sorted_by_key(|row| row.id) {
        blocks_by_id.sort_unstable_by_key(|row| row.id);
    }
    let establish_references = build_establish_references(blocks);
    let total_operations: usize = blocks.iter().map(|block| block.operations.len()).sum();
    let mut work = vec![(entry, State::default())];
    let mut seen: Vec<(semantic_vocabulary::BlockId, State)> = Vec::new();
    let mut established_sites: Vec<OperationId> = Vec::new();
    let mut maximum = 0;
    let mut observations: Vec<_> = blocks
        .iter()
        .flat_map(|block| &block.operations)
        .filter_map(|operation| {
            let O::StructuralCaseMembership { source, path, case } = &operation.kind else {
                return None;
            };
            Some((
                operation.result.scalar()?.id,
                (
                    referenced_subject(
                        &establish_references,
                        total_operations,
                        Place {
                            root: *source,
                            path: path.clone(),
                        },
                    ),
                    *case,
                ),
            ))
        })
        .collect();
    if observations.len() > 1 && !observations.is_sorted_by_key(|(value, _)| *value) {
        observations.sort_unstable_by_key(|(value, _)| *value);
    }
    while let Some((block, mut state)) = work.pop() {
        state.validate_paths(types, &roots, claim_types)?;
        let key = (block, state.clone());
        if !insert_sorted_unique(&mut seen, key) {
            continue;
        }
        let block = sorted_index_by_u64_id(&blocks_by_id, block.get(), |row| row.id.get())
            .map(|block_index| blocks_by_id[block_index])
            .ok_or("activation control target is absent")?;
        for operation in &block.operations {
            if !state.live.is_empty()
                && (operation.suspension_crossing.is_some() || may_suspend(operation.id))
                && state.live.iter().any(|live| live.pending.is_some())
            {
                return Err("live activation claims at suspension exceed this serial realization");
            }
            if (!state.live.is_empty() || !state.loans.is_empty())
                && let Some(arguments) = call_arguments(&operation.kind)
            {
                if operation.result.structural().is_some()
                    && arguments.iter().any(|argument| {
                        let from = Place::argument(argument);
                        state.live.iter().any(|live| live.place.under(&from))
                            || state.loans.iter().any(|loan| loan.place.under(&from))
                    })
                {
                    return Err(
                        "activation-derived structural call result needs a retained origin mapping",
                    );
                }
                if arguments.iter().any(|argument| {
                    argument.access == StructuralAccess::Owned
                        && state
                            .live
                            .iter()
                            .any(|live| live.place.under(&Place::argument(argument)))
                }) {
                    return Err(
                        "an owned activation claim cannot transfer to another activation or provider",
                    );
                }
            }
            match &operation.kind {
                O::EstablishActivationClaim {
                    bound,
                    established_case,
                    ..
                } => {
                    super::activation_claim_shape_in(types, operation)?;
                    if state.live.iter().any(|live| live.site == operation.id) {
                        return Err(
                            "simultaneous live instances of one activation site exceed this serial realization",
                        );
                    }
                    let result = operation
                        .result
                        .structural()
                        .ok_or("activation result is missing")?;
                    let [binding] = result.claims.as_slice() else {
                        return Err("activation result has no unique claim");
                    };
                    if record_lifetimes {
                        established_sites.push(operation.id);
                    }
                    state.live.push(Live {
                        site: operation.id,
                        bound: *bound,
                        claim: binding.claim,
                        place: Place {
                            root: result.place,
                            path: binding.path.to_vec(),
                        },
                        pending: Some((
                            Place {
                                root: result.place,
                                path: Vec::new(),
                            },
                            *established_case,
                        )),
                        counts_demand: true,
                        split_origin: None,
                        split_role: 0,
                    });
                }
                O::SplitActivationClaim {
                    source,
                    bound_at,
                    covered_case,
                    rejected_case,
                    ..
                } => {
                    let place = Place::argument(source);
                    let position = state
                        .live
                        .iter()
                        .position(|live| live.place == place && live.pending.is_none())
                        .ok_or("activation claim split has no established parent")?;
                    let parent = state.live.remove(position);
                    if state.loans.iter().any(|loan| loan.site == parent.site) {
                        return Err(
                            "activation claim cannot split while a captured loan remains live",
                        );
                    }
                    if *bound_at == 0 || *bound_at >= parent.bound {
                        return Err("activation claim split does not cover its parent");
                    }
                    let result = operation
                        .result
                        .structural()
                        .ok_or("activation split result is missing")?;
                    let root = Place {
                        root: result.place,
                        path: Vec::new(),
                    };
                    let binding = |role: u8| {
                        result.claims.iter().find(|binding| {
                            let covered = binding.path.iter().any(
                                |segment| matches!(segment, P::Case(case) if case == covered_case),
                            );
                            match role {
                                1 | 2 => covered,
                                _ => !covered,
                            }
                        })
                    };
                    let Some(lower_binding) = binding(1) else {
                        return Err("activation split result has no lower child");
                    };
                    let Some(upper_binding) = result.claims.iter().find(|candidate| {
                        candidate.claim != lower_binding.claim
                            && candidate.path.iter().any(
                                |segment| matches!(segment, P::Case(case) if case == covered_case),
                            )
                    }) else {
                        return Err("activation split result has no upper child");
                    };
                    let Some(restored) = result.claims.iter().find(|candidate| {
                        candidate.path.iter().any(
                            |segment| matches!(segment, P::Case(case) if case == rejected_case),
                        )
                    }) else {
                        return Err("activation split result has no restored parent");
                    };
                    let child = |bound, binding: &StructuralResultClaimBinding, role| Live {
                        site: parent.site,
                        bound,
                        claim: binding.claim,
                        place: Place {
                            root: result.place,
                            path: binding.path.to_vec(),
                        },
                        pending: Some((root.clone(), *covered_case)),
                        counts_demand: true,
                        split_origin: Some(operation.id),
                        split_role: role,
                    };
                    state.live.push(child(*bound_at, lower_binding, 1));
                    state
                        .live
                        .push(child(parent.bound - *bound_at, upper_binding, 2));
                    state.live.push(Live {
                        site: parent.site,
                        bound: parent.bound,
                        claim: restored.claim,
                        place: Place {
                            root: result.place,
                            path: restored.path.to_vec(),
                        },
                        pending: Some((root, *rejected_case)),
                        counts_demand: false,
                        split_origin: parent.split_origin,
                        split_role: parent.split_role,
                    });
                }
                O::MergeActivationClaim {
                    lower,
                    upper,
                    covered_case,
                    rejected_case,
                    ..
                } => {
                    let lower_place = Place::argument(lower);
                    let upper_place = Place::argument(upper);
                    if state.live.len() < 2 {
                        return Err("activation claim merge is not that split");
                    }
                    let upper_live = state.live.pop().expect("upper child");
                    let lower_live = state.live.pop().expect("lower child");
                    if lower_live.place != lower_place
                        || upper_live.place != upper_place
                        || lower_live.pending.is_some()
                        || upper_live.pending.is_some()
                        || lower_live.split_role != 1
                        || upper_live.split_role != 2
                        || lower_live.split_origin.is_none()
                        || lower_live.split_origin != upper_live.split_origin
                        || lower_live.bound + upper_live.bound == 0
                    {
                        return Err("activation claim merge is not that split");
                    }
                    let result = operation
                        .result
                        .structural()
                        .ok_or("activation merge result is missing")?;
                    let root = Place {
                        root: result.place,
                        path: Vec::new(),
                    };
                    let covered = result
                        .claims
                        .iter()
                        .find(|binding| {
                            binding.path.iter().any(
                                |segment| matches!(segment, P::Case(case) if case == covered_case),
                            )
                        })
                        .ok_or("activation merge result has no restored parent")?;
                    let rejected = result
                        .claims
                        .iter()
                        .filter(|binding| {
                            binding.path.iter().any(
                                |segment| matches!(segment, P::Case(case) if case == rejected_case),
                            )
                        })
                        .collect::<Vec<_>>();
                    let [rejected_lower, rejected_upper] = rejected.as_slice() else {
                        return Err("activation merge result has no returned children");
                    };
                    state.live.push(Live {
                        site: lower_live.site,
                        bound: lower_live.bound + upper_live.bound,
                        claim: covered.claim,
                        place: Place {
                            root: result.place,
                            path: covered.path.to_vec(),
                        },
                        pending: Some((root.clone(), *covered_case)),
                        counts_demand: true,
                        split_origin: None,
                        split_role: 0,
                    });
                    for (child, binding) in
                        [(&lower_live, rejected_lower), (&upper_live, rejected_upper)]
                    {
                        state.live.push(Live {
                            site: child.site,
                            bound: child.bound,
                            claim: binding.claim,
                            place: Place {
                                root: result.place,
                                path: binding.path.to_vec(),
                            },
                            pending: Some((root.clone(), *rejected_case)),
                            counts_demand: false,
                            split_origin: child.split_origin,
                            split_role: child.split_role,
                        });
                    }
                }
                O::ReleaseActivationClaim { source, claim } => {
                    let place = Place::argument(source);
                    let Some(live) = state.live.last() else {
                        return Err("activation release has no claim owned by this activation");
                    };
                    let same_home = live.claim == *claim
                        || !state.live.iter().any(|other| other.claim == *claim);
                    if live.place != place || live.pending.is_some() || !same_home {
                        return Err(
                            "activation claims must release in reverse establishment order in their owning activation",
                        );
                    }
                    if state.loans.iter().any(|loan| loan.site == live.site) {
                        return Err(
                            "activation claim cannot release while a captured loan remains live",
                        );
                    }
                    state.live.pop();
                }
                O::EstablishRecord { fields } | O::EstablishStructuralCase { fields, .. } => {
                    let result = operation
                        .result
                        .structural()
                        .ok_or("activation aggregate lost its result")?;
                    for field in fields {
                        if let terminal_psi::RecordFieldValue::Structural(argument) = &field.value {
                            let mut path = Vec::new();
                            if let O::EstablishStructuralCase { result_case, .. } = operation.kind {
                                path.push(P::Case(result_case));
                            }
                            path.push(field_segment(
                                types,
                                &roots,
                                result.place,
                                &path,
                                field.field,
                            )?);
                            state.assemble(
                                &Place::argument(argument),
                                &Place {
                                    root: result.place,
                                    path,
                                },
                            );
                        }
                    }
                    state.rebind_claims(&result.claims, result.place);
                }
                O::EstablishStructuralArray { elements } => {
                    let result = operation
                        .result
                        .structural()
                        .ok_or("activation array lost its result")?;
                    for (index, argument) in elements.iter().enumerate() {
                        state.assemble(
                            &Place::argument(argument),
                            &Place {
                                root: result.place,
                                path: vec![P::FixedIndex(index as u64)],
                            },
                        );
                    }
                    state.rebind_claims(&result.claims, result.place);
                }
                O::MoveStructuralField {
                    source,
                    path,
                    field,
                } => {
                    let result = operation
                        .result
                        .structural()
                        .ok_or("activation field move lost its result")?;
                    let mut path = path.clone();
                    if let Some(field) = field {
                        path.push(field_segment(types, &roots, *source, &path, *field)?);
                    }
                    state.relocate(
                        &Place {
                            root: *source,
                            path,
                        },
                        &Place {
                            root: result.place,
                            path: Vec::new(),
                        },
                    );
                    state.rebind_claims(&result.claims, result.place);
                }
                O::StoreStructuralField {
                    destination,
                    path,
                    field,
                    value,
                    ..
                } => {
                    // A local this activation established is activation-local
                    // storage; a store through a referent may reach survivor
                    // or provider storage (activation_storage.md, "Custody").
                    let has_state = !state.live.is_empty() || !state.loans.is_empty();
                    if has_state
                        && state.has_site(&Place::argument(value))
                        && (sorted_index_by_u64_id(&locals, destination.get(), |id| id.get())
                            .is_none()
                            || path.iter().any(|segment| matches!(segment, P::Referent)))
                    {
                        return Err(
                            "activation-bearing store needs proof of activation-local destination storage",
                        );
                    }
                    let field_seg = field
                        .map(|field_id| field_segment(types, &roots, *destination, path, field_id))
                        .transpose()?;
                    if has_state {
                        let mut path = path.clone();
                        if let Some(segment) = field_seg {
                            path.push(segment);
                        }
                        state.relocate(
                            &Place::argument(value),
                            &Place {
                                root: *destination,
                                path,
                            },
                        );
                    }
                }
                O::StructuralLeafCopy { source, .. } | O::StructuralCaseLeafCopy { source, .. } => {
                    let path = match &operation.kind {
                        O::StructuralLeafCopy { path, .. } => path.clone(),
                        O::StructuralCaseLeafCopy { path, .. } => {
                            let root =
                                sorted_index_by_u64_id(&roots, source.get(), |(id, _)| id.get())
                                    .map(|index| roots[index].1)
                                    .ok_or("activation copy has no typed source root")?;
                            crate::canonical_structural_storage_path(types.iter(), root, path)
                                .ok_or("activation copy has an invalid canonical source path")?
                        }
                        _ => return Err("activation copy lost its source path"),
                    };
                    let result = operation
                        .result
                        .structural()
                        .ok_or("activation loan copy lost its result")?;
                    state.copy_value(
                        &Place {
                            root: *source,
                            path,
                        },
                        &Place {
                            root: result.place,
                            path: Vec::new(),
                        },
                    )?;
                }
                O::TransformContent {
                    source, parents, ..
                } => {
                    if (!state.live.is_empty() || !state.loans.is_empty())
                        && std::iter::once(source).chain(parents).any(|argument| {
                            let from = Place::argument(argument);
                            state.live.iter().any(|live| live.place.under(&from))
                                || state.loans.iter().any(|loan| loan.place.under(&from))
                        })
                    {
                        return Err(
                            "activation-bearing content transformation exceeds this serial realization",
                        );
                    }
                }
                O::StructuralByteViewFieldStore {
                    destination,
                    path,
                    field,
                    source,
                    ..
                } => {
                    let field_seg = field
                        .map(|field_id| field_segment(types, &roots, *destination, path, field_id))
                        .transpose()?;
                    if !state.live.is_empty() || !state.loans.is_empty() {
                        let mut path = path.clone();
                        if let Some(segment) = field_seg {
                            path.push(segment);
                        }
                        let destination = Place {
                            root: *destination,
                            path,
                        };
                        let source = Place {
                            root: *source,
                            path: Vec::new(),
                        };
                        let parents = state.parents(&source);
                        let captured: Vec<_> = state
                            .sites(&source)
                            .into_iter()
                            .map(|site| Loan {
                                site,
                                place: destination.clone(),
                                origin: operation.id,
                                parents: parents.clone(),
                            })
                            .collect();
                        if state.formation_is_live(operation.id) {
                            return Err(
                                "serial activation replay cannot conflate live occurrences of one loan formation",
                            );
                        }
                        state.retire_carriers(&destination);
                        state.loans.extend(captured);
                    }
                }
                // Decomposition retires only the nominal wrapper.
                // Activation claims and captured loans stay at their
                // exact component paths until an ordinary transfer.
                O::DecomposeStructuralValue { subject } => {
                    if operation.result != terminal_psi::OperationResult::Unit
                        || subject.access != StructuralAccess::Owned
                        || subject.path.contains(&P::Referent)
                    {
                        return Err("activation decomposition has no exact owned subject");
                    }
                }
                O::MoveStructuralValue { source } => {
                    let result = operation
                        .result
                        .structural()
                        .ok_or("activation transport lost its result")?;
                    if !state.live.is_empty() || !state.loans.is_empty() {
                        state.relocate(
                            &Place::argument(source),
                            &Place {
                                root: result.place,
                                path: Vec::new(),
                            },
                        );
                        state.rebind_claims(&result.claims, result.place);
                    }
                }
                O::ByteSequenceSubslice { source, .. }
                | O::ElementViewSubslice { source, .. }
                | O::ElementViewFixedArray { source, .. }
                | O::EstablishReference { source, .. }
                | O::EstablishAccessReference { source, .. }
                | O::EstablishElementView { source, .. }
                | O::EstablishMutableElementView { source, .. } => {
                    if !state.live.is_empty() || !state.loans.is_empty() {
                        if state.formation_is_live(operation.id) {
                            return Err(
                                "serial activation replay cannot conflate live occurrences of one loan formation",
                            );
                        }
                        let source_place = Place::argument(source);
                        let sites = state.sites(&source_place);
                        if !sites.is_empty() {
                            let parents = state.parents(&source_place);
                            let result = operation
                                .result
                                .structural()
                                .ok_or("activation loan lost its descriptor")?;
                            for site in sites {
                                state.loans.push(Loan {
                                    site,
                                    place: Place {
                                        root: result.place,
                                        path: Vec::new(),
                                    },
                                    origin: operation.id,
                                    parents: parents.clone(),
                                });
                            }
                        }
                    }
                }
                O::ReleaseReference { source, path } if !state.loans.is_empty() => {
                    let place = Place {
                        root: *source,
                        path: path.clone(),
                    };
                    state.close_loans(&place)?;
                }
                O::CpuSupports { .. }
                | O::ActivateTaskRegister { .. }
                | O::PackedIntegerUnary { .. }
                | O::PackedIntegerBinary { .. }
                | O::PackedIntegerTernary { .. }
                | O::PackedFloatUnary { .. }
                | O::PackedFloatBinary { .. }
                | O::PackedFloatTernary { .. }
                | O::ReadTaskRegister { .. }
                | O::ReloadSegmentDescriptors { .. }
                | O::ReadSegmentSelector { .. }
                | O::ReadScalarApplication { .. }
                | O::EstablishNativeCodeLayout { .. }
                | O::MachineAddress { .. }
                | O::BorrowAt { .. }
                | O::UpgradeMutability { .. }
                | O::StorageAddress { .. }
                | O::StorageAlignment { .. }
                | O::FixedArrayLength { .. }
                | O::GlobalDescriptorTable { .. }
                | O::FxState { .. }
                | O::ReleaseReference { .. }
                | O::EstablishScalarArray { .. }
                | O::EstablishZeroedStructural { .. }
                | O::EstablishStructuralLocal { .. }
                | O::EstablishPrimitiveLocal { .. }
                | O::PrimitiveScalarRead { .. }
                | O::StructuralByteSequenceFieldLength { .. }
                | O::StructuralByteSequenceFieldByteStore { .. }
                | O::WriteOnlyPrimitiveStore { .. }
                | O::ByteSequenceStore { .. }
                | O::StructuralByteSequenceFieldStore { .. }
                | O::StructuralByteSequenceFieldRead { .. }
                | O::StructuralScalarFieldStore { .. }
                | O::EstablishScalarCase { .. }
                | O::StructuralCaseMembership { .. }
                | O::EstablishByteSequenceConcatenation { .. }
                | O::EstablishByteSequenceLiteral { .. }
                | O::ByteSequenceLength { .. }
                | O::ByteSequenceRead { .. }
                | O::ByteSequenceWrite { .. }
                | O::ByteSequencePredicate { .. }
                | O::ByteSequenceEqual { .. }
                | O::ElementViewLength { .. }
                | O::ElementViewRead { .. }
                | O::ElementViewWrite { .. }
                | O::EstablishTrivialAffineLocal { .. }
                | O::SelectMachine { .. }
                | O::CallMachine { .. }
                | O::Call { .. }
                | O::CallUnit { .. }
                | O::CallStructuralScalar { .. }
                | O::CallStructural { .. }
                | O::CallStructuralWithScalarArguments { .. }
                | O::BoundaryCall { .. }
                | O::PortWrite { .. }
                | O::RegisterAccess { .. }
                | O::IntegerConstant { .. }
                | O::BooleanConstant { .. }
                | O::IeeeFloatConstant { .. }
                | O::FloatResultPolicy { .. }
                | O::IeeeFloatCompare { .. }
                | O::ScalarRepresentationView { .. }
                | O::NearestIeeeFloatFusedMultiplyAdd { .. }
                | O::ScalarStructuralField { .. }
                | O::BooleanNot { .. }
                | O::BooleanEqual { .. }
                | O::IntegerEqual { .. }
                | O::IntegerLessThan { .. }
                | O::IntegerLessOrEqual { .. }
                | O::IntegerBitwiseNot { .. }
                | O::IntegerBitOp { .. }
                | O::IntegerWiden { .. }
                | O::IntegerExactCast { .. }
                | O::IntegerBitwiseAnd { .. }
                | O::IntegerBitwiseOr { .. }
                | O::IntegerBitwiseXor { .. }
                | O::WrappingIntegerShiftLeft { .. }
                | O::WrappingIntegerShiftRight { .. }
                | O::ExactIntegerShiftLeft { .. }
                | O::ExactIntegerShiftRight { .. }
                | O::ExactIntegerAdd { .. }
                | O::ExactIntegerSubtract { .. }
                | O::ExactIntegerMultiply { .. }
                | O::ExactIntegerDivide { .. }
                | O::ExactIntegerRemainder { .. }
                | O::WrappingIntegerDivide { .. }
                | O::WrappingIntegerRemainder { .. }
                | O::SaturatingIntegerDivide { .. }
                | O::SaturatingIntegerRemainder { .. }
                | O::WrappingIntegerAdd { .. }
                | O::SaturatingIntegerAdd { .. }
                | O::WrappingIntegerSubtract { .. }
                | O::SaturatingIntegerSubtract { .. }
                | O::WrappingIntegerMultiply { .. }
                | O::SaturatingIntegerMultiply { .. }
                | O::TrappingInteger { .. }
                | O::AtomicAccess { .. }
                | O::AtomicFence { .. }
                | O::ScalarSelect { .. }
                | O::ScalarClassify { .. }
                | O::ScalarDeclassify { .. }
                | O::ReclassifyStorage { .. } => {}
            }
            state.validate_paths(types, &roots, claim_types)?;
            if !claim_types.is_empty()
                && let Some(result) = operation.result.structural()
                && !matches!(
                    operation.kind,
                    O::EstablishActivationClaim { .. }
                        | O::SplitActivationClaim { .. }
                        | O::MergeActivationClaim { .. }
                        | O::EstablishRecord { .. }
                        | O::EstablishStructuralCase { .. }
                        | O::EstablishStructuralArray { .. }
                        | O::MoveStructuralValue { .. }
                        | O::MoveStructuralField { .. }
                        | O::EstablishStructuralLocal { .. }
                )
            {
                visiting.clear();
                if contains_claim(types, result.structural_type, claim_types, &mut visiting) {
                    return Err(
                        "activation-bearing result has no authenticated establishment or owned transport",
                    );
                }
            }
            if !state.live.is_empty() {
                let branch = crate::resource_bounds::ActivationClaimBranch::trunk();
                let demand = crate::resource_bounds::compose_claim_bounds(
                    state
                        .live
                        .iter()
                        .filter(|live| live.counts_demand)
                        .map(|live| crate::resource_bounds::ClaimBoundRow {
                            bound: Some(live.bound),
                            alignment: 1,
                            branch: &branch,
                        }),
                )
                .map_err(|_| "activation co-live bound leaves closed stack demand open")?;
                maximum = maximum.max(demand);
            }
        }
        if block.terminator.successor_edge_iter().next().is_none() && !state.live.is_empty() {
            return Err(
                "activation claims cannot escape or remain live when their activation unwinds",
            );
        }
        for (edge, target, arguments) in block.terminator.successor_edge_transfers() {
            let mut next = state.clone();
            match &block.terminator {
                Terminator::StructuralCase {
                    source,
                    path,
                    cases,
                } => {
                    let case = cases
                        .iter()
                        .find(|case| case.edge == edge)
                        .ok_or("activation case edge is absent")?;
                    if !next.live.is_empty() {
                        next.select(
                            &referenced_subject(
                                &establish_references,
                                total_operations,
                                Place {
                                    root: *source,
                                    path: path.clone(),
                                },
                            ),
                            case.case,
                            true,
                        );
                    }
                }
                Terminator::Conditional {
                    condition,
                    when_true,
                    ..
                } => {
                    if !next.live.is_empty()
                        && let Some(index) =
                            sorted_index_by_u64_id(&observations, condition.get(), |(value, _)| {
                                value.get()
                            })
                    {
                        let (place, case) = &observations[index].1;
                        next.select(place, *case, when_true.edge == edge);
                    }
                }
                Terminator::EliminateEmpty { .. }
                | Terminator::InvokeNoNormal { .. }
                | Terminator::ExternalCompletion { .. }
                | Terminator::Jump { .. }
                | Terminator::Return { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::ReturnStructural { .. }
                | Terminator::Crash { .. }
                | Terminator::PrivilegeExit { .. } => {}
            }
            let target_block =
                sorted_index_by_u64_id(&blocks_by_id, target.get(), |row| row.id.get())
                    .map(|block_index| blocks_by_id[block_index])
                    .ok_or("activation target block is absent")?;
            if !next.live.is_empty() || !next.loans.is_empty() {
                let before = next.clone();
                let mut captured = Vec::new();
                for (argument, parameter) in
                    arguments.iter().zip(&target_block.structural_parameters)
                {
                    let source = Place::argument(argument);
                    let destination = Place {
                        root: parameter.place,
                        path: Vec::new(),
                    };
                    captured.extend(
                        before
                            .loans
                            .iter()
                            .filter(|loan| loan.place.under(&source))
                            .map(|loan| Loan {
                                place: loan.place.relocated(&source, &destination),
                                ..loan.clone()
                            }),
                    );
                }
                for (argument, parameter) in
                    arguments.iter().zip(&target_block.structural_parameters)
                {
                    if parameter.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted
                    {
                        next.retire_carriers(&Place::argument(argument));
                    }
                }
                let actions = block
                    .terminator
                    .cleanup_rosters()
                    .find(|(candidate, _)| *candidate == edge)
                    .map_or(&[][..], |(_, actions)| actions);
                for action in actions {
                    use terminal_psi::TerminalAffineCleanupAction as C;
                    let retired = match action {
                        C::RetireHome(root) | C::DiscardRoot(root) => Place {
                            root: *root,
                            path: Vec::new(),
                        },
                        C::DiscardResidual(discard) => Place {
                            root: discard.place,
                            path: discard.path.clone(),
                        },
                        C::InvokeOwned(cleanup) => {
                            if machine_may_suspend(cleanup.cleanup_machine)
                                && next.live.iter().any(|live| live.pending.is_some())
                            {
                                return Err(
                                    "activation claim cannot remain live across a possible suspension in nominal cleanup",
                                );
                            }
                            let root = Place::argument(&cleanup.subject);
                            if next.has_site(&root) {
                                return Err(
                                    "activation-bearing nominal cleanup needs explicit claim and loan disposition",
                                );
                            }
                            root
                        }
                    };
                    next.retire_carriers(&retired);
                }
                for (argument, parameter) in
                    arguments.iter().zip(&target_block.structural_parameters)
                {
                    let source = Place::argument(argument);
                    let destination = Place {
                        root: parameter.place,
                        path: Vec::new(),
                    };
                    for (live_index, live) in before.live.iter().enumerate() {
                        if live.place.under(&source) {
                            next.live[live_index].place =
                                live.place.relocated(&source, &destination);
                        }
                        if let Some((subject, case)) = &live.pending
                            && subject.under(&source)
                        {
                            next.live[live_index].pending =
                                Some((subject.relocated(&source, &destination), *case));
                        }
                    }
                }
                next.loans.extend(captured);
                for live in &mut next.live {
                    if let Some(binding) = block_entry_claims.iter().find(|binding| {
                        binding.input == live.place.root && binding.path == live.place.path
                    }) {
                        live.claim = binding.claim;
                    }
                }
                sort_dedup_if_needed(&mut next.loans);
                next.validate_paths(types, &roots, claim_types)?;
            }
            work.push((target, next));
        }
    }
    let summary = if record_lifetimes {
        sort_dedup_if_needed(&mut established_sites);
        let mut live_at_block_entries = Vec::new();
        for (block_id, state) in &seen {
            for live in &state.live {
                live_at_block_entries.push((live.site, *block_id));
            }
        }
        sort_dedup_if_needed(&mut live_at_block_entries);
        MachineActivationFlow {
            peak_demand: maximum,
            established_sites,
            live_at_block_entries,
        }
    } else {
        MachineActivationFlow {
            peak_demand: maximum,
            ..MachineActivationFlow::default()
        }
    };
    Ok((maximum, summary))
}

#[cfg(test)]
#[path = "flow/batch_tests.rs"]
mod batch_tests;
