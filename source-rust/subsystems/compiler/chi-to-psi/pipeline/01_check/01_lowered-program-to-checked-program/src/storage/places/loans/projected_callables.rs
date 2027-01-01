// Extends borrowed-provider loan lifetimes across projected runtime callables
// (scalar `ScalarType::Callable` values) and flags local loans that would
// escape through a returned callable.

use super::site_effects::ActiveLoanIndex;
use super::*;
use semantic_vocabulary::{BlockId, CanonicalStructuralPathSegment, PlaceId, ScalarType, ValueId};
use terminal_psi::{
    Operation, OperationKind, RecordFieldValue, StructuralAccess, StructuralArgument,
    StructuralPathSegment, TerminalMachine, TerminalModule, Terminator,
};
use terminal_semantics::descriptor_lifetimes::{
    DescriptorLifetime, DescriptorLocation, DescriptorPathSegment, DescriptorPosition,
};

#[derive(Clone, PartialEq, Eq)]
struct SortedSet<T>(Vec<T>);

impl<T> Default for SortedSet<T> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<T: Ord> SortedSet<T> {
    fn insert(&mut self, value: T) -> bool {
        if let Some(last_value) = self.0.last() {
            match last_value.cmp(&value) {
                std::cmp::Ordering::Less => {
                    self.0.push(value);
                    return true;
                }
                std::cmp::Ordering::Equal => return false,
                std::cmp::Ordering::Greater => {}
            }
        }
        match self.0.binary_search(&value) {
            Ok(_) => false,
            Err(insert_position) => {
                self.0.insert(insert_position, value);
                true
            }
        }
    }

    /// Merges `other` into `self` in O(N + M), avoiding allocations when
    /// `other` is empty, a subset of `self`, a single item, or strictly
    /// greater than `self`'s tail.
    fn union_from(&mut self, other: &Self) -> bool
    where
        T: Copy,
    {
        let source_slice = other.0.as_slice();
        if source_slice.is_empty() {
            return false;
        }
        if self.0.is_empty() {
            self.0.extend_from_slice(source_slice);
            return true;
        }
        if source_slice.len() == 1 {
            return self.insert(source_slice[0]);
        }
        if let Some(&last_dst) = self.0.last()
            && last_dst < source_slice[0]
        {
            self.0.extend_from_slice(source_slice);
            return true;
        }
        let target_slice = self.0.as_slice();
        if target_slice == source_slice {
            return false;
        }

        // Scan in O(N + M) for the first element of `src` missing from `dst`.
        // Converged fixpoint edges hit `src_index == src.len()` with zero allocations.
        let mut destination_index = 0usize;
        let mut source_index = 0usize;
        while destination_index < target_slice.len() && source_index < source_slice.len() {
            match target_slice[destination_index].cmp(&source_slice[source_index]) {
                std::cmp::Ordering::Less => destination_index += 1,
                std::cmp::Ordering::Equal => {
                    destination_index += 1;
                    source_index += 1;
                }
                std::cmp::Ordering::Greater => break,
            }
        }
        if source_index == source_slice.len() {
            return false;
        }

        let mut merged =
            Vec::with_capacity(target_slice.len() + (source_slice.len() - source_index));
        merged.extend_from_slice(&target_slice[..destination_index]);
        merged.push(source_slice[source_index]);
        source_index += 1;

        while destination_index < target_slice.len() && source_index < source_slice.len() {
            match target_slice[destination_index].cmp(&source_slice[source_index]) {
                std::cmp::Ordering::Less => {
                    merged.push(target_slice[destination_index]);
                    destination_index += 1;
                }
                std::cmp::Ordering::Equal => {
                    merged.push(target_slice[destination_index]);
                    destination_index += 1;
                    source_index += 1;
                }
                std::cmp::Ordering::Greater => {
                    merged.push(source_slice[source_index]);
                    source_index += 1;
                }
            }
        }
        if destination_index < target_slice.len() {
            merged.extend_from_slice(&target_slice[destination_index..]);
        }
        if source_index < source_slice.len() {
            merged.extend_from_slice(&source_slice[source_index..]);
        }
        self.0 = merged;
        true
    }
}

impl<'a, T> IntoIterator for &'a SortedSet<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum CallableLoanOrigin {
    LocalLoan(usize),
    IncomingStructural(usize),
    IncomingScalar(usize),
}

#[derive(Default, Clone, PartialEq, Eq)]
struct ReturnedCallableBorrows {
    structural_params: SortedSet<usize>,
    scalar_params: SortedSet<usize>,
}

/// Flat table indexed by dense semantic IDs (`id.get() as usize`) with
/// O(dirty) clearing so pooled scratch tables avoid reallocating across machines.
struct DenseTable<T> {
    rows: Vec<Option<T>>,
    dirty_slots: Vec<usize>,
}

impl<T> DenseTable<T> {
    fn new() -> Self {
        Self {
            rows: Vec::new(),
            dirty_slots: Vec::new(),
        }
    }

    fn get(&self, raw_id: u64) -> Option<&T> {
        self.rows.get(raw_id as usize).and_then(Option::as_ref)
    }

    fn insert(&mut self, raw_id: u64, value: T) {
        let slot = raw_id as usize;
        if slot >= self.rows.len() {
            self.rows.resize_with(slot + 1, || None);
        }
        if self.rows[slot].is_none() {
            self.dirty_slots.push(slot);
        }
        self.rows[slot] = Some(value);
    }

    fn clear_dirty(&mut self) {
        for slot in self.dirty_slots.drain(..) {
            self.rows[slot] = None;
        }
    }

    fn entry_or_default(&mut self, raw_id: u64) -> &mut T
    where
        T: Default,
    {
        let slot = raw_id as usize;
        if slot >= self.rows.len() {
            self.rows.resize_with(slot + 1, || None);
        }
        if self.rows[slot].is_none() {
            self.dirty_slots.push(slot);
        }
        self.rows[slot].get_or_insert_with(T::default)
    }

    fn values(&self) -> impl Iterator<Item = &T> {
        self.rows.iter().filter_map(Option::as_ref)
    }
}

fn value_types(machine: &TerminalMachine) -> DenseTable<ScalarType> {
    let mut types = DenseTable::new();
    for param in &machine.parameters {
        types.insert(param.id.get(), param.scalar_type);
    }
    for block in &machine.blocks {
        for param in &block.parameters {
            types.insert(param.id.get(), param.scalar_type);
        }
        for operation in &block.operations {
            if let Some(scalar_result) = operation.result.scalar_ref() {
                types.insert(scalar_result.id.get(), scalar_result.scalar_type);
            }
        }
    }
    types
}

fn is_callable(types: &DenseTable<ScalarType>, id: ValueId) -> bool {
    matches!(types.get(id.get()), Some(ScalarType::Callable(_)))
}

fn canonical_path_matches(
    location: &DescriptorLocation,
    source: PlaceId,
    path: &[CanonicalStructuralPathSegment],
) -> bool {
    if location.root != source || location.path.len() > path.len() {
        return false;
    }
    location
        .path
        .iter()
        .zip(path.iter())
        .all(|(loc_seg, can_seg)| match (loc_seg, can_seg) {
            (DescriptorPathSegment::Referent, CanonicalStructuralPathSegment::Referent) => true,
            (
                DescriptorPathSegment::Field(location_field),
                CanonicalStructuralPathSegment::Field(canonical_field),
            ) => location_field == canonical_field,
            (
                DescriptorPathSegment::Case(location_case),
                CanonicalStructuralPathSegment::Case(canonical_case),
            ) => location_case == canonical_case,
            (
                DescriptorPathSegment::FixedIndex(location_index),
                CanonicalStructuralPathSegment::FixedIndex(canonical_index),
            ) => location_index == canonical_index,
            _ => false,
        })
}

fn structural_path_matches(
    location: &DescriptorLocation,
    source: PlaceId,
    path: &[StructuralPathSegment],
) -> bool {
    if location.root != source || location.path.len() > path.len() {
        return false;
    }
    location
        .path
        .iter()
        .zip(path.iter())
        .all(|(loc_seg, seg)| match (loc_seg, seg) {
            (DescriptorPathSegment::Referent, StructuralPathSegment::Referent) => true,
            (DescriptorPathSegment::Field(_), StructuralPathSegment::Field(_)) => true,
            (
                DescriptorPathSegment::Case(location_case),
                StructuralPathSegment::Case(segment_case),
            ) => location_case == segment_case,
            (
                DescriptorPathSegment::FixedIndex(location_index),
                StructuralPathSegment::FixedIndex(segment_index),
            ) => location_index == segment_index,
            (
                DescriptorPathSegment::AnyElement,
                StructuralPathSegment::RuntimeIndex { .. }
                | StructuralPathSegment::FixedIndex(_)
                | StructuralPathSegment::AllElements,
            ) => true,
            _ => false,
        })
}

fn active_loans_covering_canonical(
    formed: &[Formed],
    active_loans: &ActiveLoanIndex,
    at: DescriptorPosition,
    source: PlaceId,
    path: &[CanonicalStructuralPathSegment],
    output_sorted_set: &mut SortedSet<CallableLoanOrigin>,
) -> bool {
    let mut changed = false;
    for loan_index in active_loans.at(at) {
        let Some(life) = &formed[loan_index].lifetime else {
            continue;
        };
        let covers = life
            .authorized
            .get(&at)
            .into_iter()
            .flatten()
            .chain(life.surviving.get(&at).into_iter().flatten())
            .any(|loc| canonical_path_matches(loc, source, path));
        if covers && output_sorted_set.insert(CallableLoanOrigin::LocalLoan(loan_index)) {
            changed = true;
        }
    }
    changed
}

fn active_loans_covering_structural(
    formed: &[Formed],
    active_loans: &ActiveLoanIndex,
    at: DescriptorPosition,
    source: PlaceId,
    path: &[StructuralPathSegment],
    output_sorted_set: &mut SortedSet<CallableLoanOrigin>,
) -> bool {
    let mut changed = false;
    for loan_index in active_loans.at(at) {
        let Some(life) = &formed[loan_index].lifetime else {
            continue;
        };
        let covers = life
            .authorized
            .get(&at)
            .into_iter()
            .flatten()
            .chain(life.surviving.get(&at).into_iter().flatten())
            .any(|loc| structural_path_matches(loc, source, path));
        if covers && output_sorted_set.insert(CallableLoanOrigin::LocalLoan(loan_index)) {
            changed = true;
        }
    }
    changed
}

fn insert_set<T: Ord + Copy>(target_set: &mut SortedSet<T>, source_set: &SortedSet<T>) -> bool {
    target_set.union_from(source_set)
}

fn build_directed_edge_csr(
    node_count: usize,
    directed_edges: &mut Vec<(usize, usize)>,
) -> (Vec<usize>, Vec<usize>) {
    directed_edges.sort_unstable();
    directed_edges.dedup();
    let mut offsets = vec![0usize; node_count + 1];
    for &(source_node, _) in directed_edges.iter() {
        offsets[source_node + 1] += 1;
    }
    for node_index in 0..node_count {
        offsets[node_index + 1] += offsets[node_index];
    }
    let targets = directed_edges
        .iter()
        .map(|&(_, target_node)| target_node)
        .collect();
    (offsets, targets)
}

fn propagate_origin_graph_worklist(
    node_count: usize,
    origins: &mut [SortedSet<CallableLoanOrigin>],
    directed_edges: &mut Vec<(usize, usize)>,
    worklist: &mut Vec<usize>,
    in_worklist: &mut super::super::InlineBitset,
) {
    if node_count == 0 || directed_edges.is_empty() {
        return;
    }
    let (offsets, targets) = build_directed_edge_csr(node_count, directed_edges);
    worklist.clear();
    in_worklist.clear_dirty();
    for (node_index, origin_set) in origins.iter().enumerate().take(node_count) {
        if !origin_set.0.is_empty() {
            in_worklist.insert(node_index);
            worklist.push(node_index);
        }
    }
    while let Some(source_node) = worklist.pop() {
        in_worklist.remove(source_node);
        let edge_start = offsets[source_node];
        let edge_end = offsets[source_node + 1];
        for &target_node in &targets[edge_start..edge_end] {
            if source_node == target_node {
                continue;
            }
            let updated = if source_node < target_node {
                let (left, right) = origins.split_at_mut(target_node);
                insert_set(&mut right[0], &left[source_node])
            } else {
                let (left, right) = origins.split_at_mut(source_node);
                insert_set(&mut left[target_node], &right[0])
            };
            if updated && in_worklist.insert(target_node) {
                worklist.push(target_node);
            }
        }
    }
}

struct OriginFlowGraph {
    value_slots: DenseTable<usize>,
    place_slots: DenseTable<usize>,
    origins: Vec<SortedSet<CallableLoanOrigin>>,
    active_nodes: usize,
    edges: Vec<(usize, usize)>,
    worklist: Vec<usize>,
    in_worklist: super::super::InlineBitset,
}

impl OriginFlowGraph {
    fn new() -> Self {
        Self {
            value_slots: DenseTable::new(),
            place_slots: DenseTable::new(),
            origins: Vec::new(),
            active_nodes: 0,
            edges: Vec::new(),
            worklist: Vec::new(),
            in_worklist: super::super::InlineBitset::new(),
        }
    }

    fn reset(&mut self) {
        self.value_slots.clear_dirty();
        self.place_slots.clear_dirty();
        for set in &mut self.origins[..self.active_nodes] {
            set.0.clear();
        }
        self.active_nodes = 0;
        self.edges.clear();
    }

    fn alloc_node(&mut self) -> usize {
        let slot = self.active_nodes;
        self.active_nodes += 1;
        if slot == self.origins.len() {
            self.origins.push(SortedSet::default());
        }
        slot
    }

    fn value_slot(&mut self, value_id: ValueId) -> usize {
        if let Some(&slot) = self.value_slots.get(value_id.get()) {
            slot
        } else {
            let slot = self.alloc_node();
            self.value_slots.insert(value_id.get(), slot);
            slot
        }
    }

    fn place_slot(&mut self, place_id: PlaceId) -> usize {
        if let Some(&slot) = self.place_slots.get(place_id.get()) {
            slot
        } else {
            let slot = self.alloc_node();
            self.place_slots.insert(place_id.get(), slot);
            slot
        }
    }

    fn add_edge(&mut self, source_node: usize, target_node: usize) {
        if source_node != target_node {
            self.edges.push((source_node, target_node));
        }
    }

    fn add_value_to_value(&mut self, source: ValueId, target: ValueId) {
        let source_node = self.value_slot(source);
        let target_node = self.value_slot(target);
        self.add_edge(source_node, target_node);
    }

    fn add_value_to_place(&mut self, source: ValueId, target: PlaceId) {
        let source_node = self.value_slot(source);
        let target_node = self.place_slot(target);
        self.add_edge(source_node, target_node);
    }

    fn add_place_to_value(&mut self, source: PlaceId, target: ValueId) {
        let source_node = self.place_slot(source);
        let target_node = self.value_slot(target);
        self.add_edge(source_node, target_node);
    }

    fn add_place_to_place(&mut self, source: PlaceId, target: PlaceId) {
        let source_node = self.place_slot(source);
        let target_node = self.place_slot(target);
        self.add_edge(source_node, target_node);
    }

    fn seed_value(&mut self, value_id: ValueId, origin: CallableLoanOrigin) {
        let slot = self.value_slot(value_id);
        self.origins[slot].insert(origin);
    }

    fn seed_place(&mut self, place_id: PlaceId, origin: CallableLoanOrigin) {
        let slot = self.place_slot(place_id);
        self.origins[slot].insert(origin);
    }

    fn value_origin_set_mut(&mut self, value_id: ValueId) -> &mut SortedSet<CallableLoanOrigin> {
        let slot = self.value_slot(value_id);
        &mut self.origins[slot]
    }

    fn value_origins(&self, value_id: ValueId) -> Option<&SortedSet<CallableLoanOrigin>> {
        self.value_slots
            .get(value_id.get())
            .map(|&slot| &self.origins[slot])
    }

    fn place_origins(&self, place_id: PlaceId) -> Option<&SortedSet<CallableLoanOrigin>> {
        self.place_slots
            .get(place_id.get())
            .map(|&slot| &self.origins[slot])
    }

    fn propagate(&mut self) {
        propagate_origin_graph_worklist(
            self.active_nodes,
            &mut self.origins[..self.active_nodes],
            &mut self.edges,
            &mut self.worklist,
            &mut self.in_worklist,
        );
    }
}

/// Compute which incoming parameters each callable-returning machine in
/// `module` may borrow into its returned callable value.
fn compute_module_callable_summaries(
    module: &TerminalModule,
) -> DenseTable<ReturnedCallableBorrows> {
    let mut summaries = DenseTable::new();
    let callable_machines: Vec<&TerminalMachine> = module
        .machines
        .iter()
        .filter(|machine| {
            machine.result.scalar().is_some_and(|result_value| {
                matches!(result_value.scalar_type, ScalarType::Callable(_))
            })
        })
        .collect();
    let machine_count = callable_machines.len();
    if machine_count == 0 {
        return summaries;
    }

    let mut machine_position_by_id = DenseTable::new();
    for (machine_position, machine) in callable_machines.iter().enumerate() {
        machine_position_by_id.insert(machine.id.get(), machine_position);
    }
    let mut reverse_caller_edges: Vec<(usize, usize)> = Vec::new();
    for (caller_position, machine) in callable_machines.iter().enumerate() {
        for block in &machine.blocks {
            for operation in &block.operations {
                let returns_callable = operation.result.scalar_ref().is_some_and(|scalar_result| {
                    matches!(scalar_result.scalar_type, ScalarType::Callable(_))
                });
                if !returns_callable {
                    continue;
                }
                let callee_id = match &operation.kind {
                    OperationKind::Call { callee, .. }
                    | OperationKind::CallStructuralScalar { callee, .. }
                    | OperationKind::CallStructuralWithScalarArguments { callee, .. } => {
                        Some(*callee)
                    }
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
                    | OperationKind::SelectMachine { .. }
                    | OperationKind::CallMachine { .. }
                    | OperationKind::CallUnit { .. }
                    | OperationKind::CallStructural { .. }
                    | OperationKind::BoundaryCall { .. }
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
                    | OperationKind::AtomicFence { .. } => None,
                };
                if let Some(callee_id) = callee_id
                    && let Some(&callee_position) = machine_position_by_id.get(callee_id.get())
                {
                    reverse_caller_edges.push((callee_position, caller_position));
                }
            }
        }
    }
    let (reverse_offsets, reverse_callers) =
        build_directed_edge_csr(machine_count, &mut reverse_caller_edges);

    let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
        &module.types.structural_types,
    );
    let mut in_worklist = super::super::InlineBitset::all_ones(machine_count);
    let mut worklist: Vec<usize> = (0..machine_count).rev().collect();
    let mut scratch = CallableSummaryScratch::new();
    while let Some(machine_position) = worklist.pop() {
        in_worklist.remove(machine_position);
        let machine = callable_machines[machine_position];
        let next = summarize_callable_machine(&type_index, machine, &summaries, &mut scratch);
        let prev = summaries.entry_or_default(machine.id.get());
        if *prev != next {
            *prev = next;
            let caller_start = reverse_offsets[machine_position];
            let caller_end = reverse_offsets[machine_position + 1];
            for &caller_position in &reverse_callers[caller_start..caller_end] {
                if in_worklist.insert(caller_position) {
                    worklist.push(caller_position);
                }
            }
        }
    }
    summaries
}

struct CallableSummaryScratch {
    types: DenseTable<ScalarType>,
    block_map: DenseTable<usize>,
    graph: OriginFlowGraph,
}

impl CallableSummaryScratch {
    fn new() -> Self {
        Self {
            types: DenseTable::new(),
            block_map: DenseTable::new(),
            graph: OriginFlowGraph::new(),
        }
    }

    fn reset(&mut self) {
        self.types.clear_dirty();
        self.block_map.clear_dirty();
        self.graph.reset();
    }
}

fn fill_value_types(machine: &TerminalMachine, types: &mut DenseTable<ScalarType>) {
    for param in &machine.parameters {
        types.insert(param.id.get(), param.scalar_type);
    }
    for block in &machine.blocks {
        for param in &block.parameters {
            types.insert(param.id.get(), param.scalar_type);
        }
        for operation in &block.operations {
            if let Some(scalar_result) = operation.result.scalar_ref() {
                types.insert(scalar_result.id.get(), scalar_result.scalar_type);
            }
        }
    }
}

fn summarize_callable_machine(
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    summaries: &DenseTable<ReturnedCallableBorrows>,
    scratch: &mut CallableSummaryScratch,
) -> ReturnedCallableBorrows {
    scratch.reset();
    fill_value_types(machine, &mut scratch.types);
    let types = &scratch.types;
    let graph = &mut scratch.graph;

    for (param_index, parameter) in machine.parameters.iter().enumerate() {
        if matches!(parameter.scalar_type, ScalarType::Callable(_)) {
            graph.seed_value(
                parameter.id,
                CallableLoanOrigin::IncomingScalar(param_index),
            );
        }
    }
    for (param_index, parameter) in machine.structural_parameters.iter().enumerate() {
        let borrows = parameter.access != StructuralAccess::Owned
            || type_index.has_borrowed_storage(parameter.structural_type);
        if borrows {
            graph.seed_place(
                parameter.place,
                CallableLoanOrigin::IncomingStructural(param_index),
            );
        }
    }

    let block_map = &mut scratch.block_map;
    for (block_index, block) in machine.blocks.iter().enumerate() {
        block_map.insert(block.id.get(), block_index);
    }

    for block in &machine.blocks {
        for operation in &block.operations {
            let res_scalar = operation
                .result
                .scalar_ref()
                .map(|scalar_result| (scalar_result.id, scalar_result.scalar_type));
            let res_place = operation
                .result
                .structural()
                .map(|structural_result| structural_result.place);
            match &operation.kind {
                OperationKind::EstablishReference { source, .. }
                | OperationKind::EstablishAccessReference { source, .. }
                | OperationKind::UpgradeMutability { source }
                | OperationKind::EstablishElementView { source, .. }
                | OperationKind::EstablishMutableElementView { source, .. }
                | OperationKind::ElementViewSubslice { source, .. }
                | OperationKind::ElementViewFixedArray { source, .. }
                | OperationKind::ByteSequenceSubslice { source, .. }
                | OperationKind::MoveStructuralValue { source }
                | OperationKind::ReclassifyStorage { source }
                | OperationKind::DecomposeStructuralValue { subject: source } => {
                    if let Some(destination_place) = res_place {
                        graph.add_place_to_place(source.place, destination_place);
                    }
                }
                OperationKind::TransformContent {
                    source, parents, ..
                } => {
                    if let Some(destination_place) = res_place {
                        for argument in std::iter::once(source).chain(parents.iter()) {
                            graph.add_place_to_place(argument.place, destination_place);
                        }
                    }
                }
                OperationKind::MoveStructuralField { source, .. }
                | OperationKind::StructuralLeafCopy { source, .. }
                | OperationKind::StructuralCaseLeafCopy { source, .. } => {
                    if let Some(destination_place) = res_place {
                        graph.add_place_to_place(*source, destination_place);
                    }
                }
                OperationKind::StoreStructuralField {
                    destination, value, ..
                } => {
                    graph.add_place_to_place(value.place, *destination);
                }
                OperationKind::ScalarStructuralField { source, .. }
                | OperationKind::PrimitiveScalarRead { source, .. } => {
                    if let Some((res_id, ScalarType::Callable(_))) = res_scalar {
                        graph.add_place_to_value(*source, res_id);
                    }
                }
                OperationKind::ElementViewRead { source, .. } => {
                    if let Some((res_id, ScalarType::Callable(_))) = res_scalar {
                        graph.add_place_to_value(source.place, res_id);
                    }
                }
                OperationKind::EstablishPrimitiveLocal { value, .. } => {
                    if let Some(destination_place) = res_place {
                        graph.add_value_to_place(*value, destination_place);
                    }
                }
                OperationKind::EstablishRecord { fields }
                | OperationKind::EstablishStructuralCase { fields, .. } => {
                    if let Some(destination_place) = res_place {
                        for field in fields {
                            match &field.value {
                                RecordFieldValue::Uninitialized => {}
                                RecordFieldValue::Scalar { value, .. }
                                | RecordFieldValue::PendingScalar { value } => {
                                    graph.add_value_to_place(*value, destination_place);
                                }
                                RecordFieldValue::Structural(argument) => {
                                    graph.add_place_to_place(argument.place, destination_place);
                                }
                            }
                        }
                    }
                }
                OperationKind::EstablishScalarCase { fields, .. } => {
                    if let Some(destination_place) = res_place {
                        for field in fields {
                            graph.add_value_to_place(field.value, destination_place);
                        }
                    }
                }
                OperationKind::EstablishScalarArray { elements } => {
                    if let Some(destination_place) = res_place {
                        for element in elements {
                            graph.add_value_to_place(*element, destination_place);
                        }
                    }
                }
                OperationKind::EstablishStructuralArray { elements } => {
                    if let Some(destination_place) = res_place {
                        for element in elements {
                            graph.add_place_to_place(element.place, destination_place);
                        }
                    }
                }
                OperationKind::StructuralScalarFieldStore {
                    destination, value, ..
                }
                | OperationKind::WriteOnlyPrimitiveStore {
                    destination, value, ..
                } => {
                    graph.add_value_to_place(*value, *destination);
                }
                OperationKind::ElementViewWrite {
                    destination, value, ..
                } => {
                    graph.add_value_to_place(*value, destination.place);
                }
                OperationKind::Call {
                    callee, arguments, ..
                } => {
                    if let Some((res_id, ScalarType::Callable(_))) = res_scalar
                        && let Some(summary) = summaries.get(callee.get())
                    {
                        for &s_idx in &summary.scalar_params {
                            if let Some(argument) = arguments.get(s_idx) {
                                graph.add_value_to_value(*argument, res_id);
                            }
                        }
                    }
                }
                OperationKind::CallStructuralScalar {
                    callee,
                    arguments,
                    structural_arguments,
                    ..
                }
                | OperationKind::CallStructuralWithScalarArguments {
                    callee,
                    arguments,
                    structural_arguments,
                    ..
                } => {
                    if let Some((res_id, ScalarType::Callable(_))) = res_scalar {
                        if let Some(summary) = summaries.get(callee.get()) {
                            for &s_idx in &summary.scalar_params {
                                if let Some(argument) = arguments.get(s_idx) {
                                    graph.add_value_to_value(*argument, res_id);
                                }
                            }
                            for &st_idx in &summary.structural_params {
                                if let Some(argument) = structural_arguments.get(st_idx) {
                                    graph.add_place_to_value(argument.place, res_id);
                                }
                            }
                        }
                    } else if let Some(destination_place) = res_place {
                        // A call returning a borrowed record (e.g. `|provider|::get(p)`)
                        // propagates borrowed input origins to the returned place.
                        for argument in structural_arguments {
                            graph.add_place_to_place(argument.place, destination_place);
                        }
                    }
                }
                OperationKind::CallStructural {
                    structural_arguments,
                    ..
                } => {
                    if let Some(destination_place) = res_place {
                        for argument in structural_arguments {
                            graph.add_place_to_place(argument.place, destination_place);
                        }
                    }
                }
                OperationKind::BoundaryCall {
                    arguments,
                    structural_arguments,
                    ..
                }
                | OperationKind::CallMachine {
                    arguments,
                    structural_arguments,
                    ..
                } => {
                    if let Some((res_id, ScalarType::Callable(_))) = res_scalar {
                        for argument in arguments {
                            graph.add_value_to_value(*argument, res_id);
                        }
                        for argument in structural_arguments {
                            graph.add_place_to_value(argument.place, res_id);
                        }
                    } else if let Some(destination_place) = res_place {
                        for argument in structural_arguments {
                            graph.add_place_to_place(argument.place, destination_place);
                        }
                    }
                }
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
                | OperationKind::StorageAddress { .. }
                | OperationKind::StorageAlignment { .. }
                | OperationKind::FixedArrayLength { .. }
                | OperationKind::GlobalDescriptorTable { .. }
                | OperationKind::FxState { .. }
                | OperationKind::ReleaseReference { .. }
                | OperationKind::EstablishActivationClaim { .. }
                | OperationKind::ReleaseActivationClaim { .. }
                | OperationKind::SplitActivationClaim { .. }
                | OperationKind::MergeActivationClaim { .. }
                | OperationKind::EstablishZeroedStructural { .. }
                | OperationKind::EstablishStructuralLocal { .. }
                | OperationKind::StructuralByteSequenceFieldLength { .. }
                | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                | OperationKind::ByteSequenceStore { .. }
                | OperationKind::StructuralByteSequenceFieldStore { .. }
                | OperationKind::StructuralByteViewFieldStore { .. }
                | OperationKind::StructuralByteSequenceFieldRead { .. }
                | OperationKind::StructuralCaseMembership { .. }
                | OperationKind::EstablishByteSequenceConcatenation { .. }
                | OperationKind::EstablishByteSequenceLiteral { .. }
                | OperationKind::ByteSequenceLength { .. }
                | OperationKind::ByteSequenceRead { .. }
                | OperationKind::ByteSequenceWrite { .. }
                | OperationKind::ByteSequencePredicate { .. }
                | OperationKind::ByteSequenceEqual { .. }
                | OperationKind::ElementViewLength { .. }
                | OperationKind::EstablishTrivialAffineLocal { .. }
                | OperationKind::SelectMachine { .. }
                | OperationKind::CallUnit { .. }
                | OperationKind::PortWrite { .. }
                | OperationKind::RegisterAccess { .. }
                | OperationKind::IntegerConstant { .. }
                | OperationKind::BooleanConstant { .. }
                | OperationKind::IeeeFloatConstant { .. }
                | OperationKind::FloatResultPolicy { .. }
                | OperationKind::IeeeFloatCompare { .. }
                | OperationKind::ScalarRepresentationView { .. }
                | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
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
                | OperationKind::AtomicFence { .. } => {}
            }
        }

        collect_terminator_flow_edges(&block.terminator, machine, block_map, types, graph);
    }

    graph.propagate();

    let mut result = ReturnedCallableBorrows::default();
    for block in &machine.blocks {
        if let Terminator::Return { value, .. } = &block.terminator
            && let Some(origins) = graph.value_origins(*value)
        {
            for origin in origins {
                match *origin {
                    CallableLoanOrigin::IncomingStructural(parameter_index) => {
                        result.structural_params.insert(parameter_index);
                    }
                    CallableLoanOrigin::IncomingScalar(parameter_index) => {
                        result.scalar_params.insert(parameter_index);
                    }
                    CallableLoanOrigin::LocalLoan(_) => {}
                }
            }
        }
    }
    result
}

fn collect_terminator_flow_edges(
    terminator: &Terminator,
    machine: &TerminalMachine,
    block_map: &DenseTable<usize>,
    types: &DenseTable<ScalarType>,
    graph: &mut OriginFlowGraph,
) {
    let mut forward_edge =
        |target: BlockId, args: &[ValueId], struct_args: &[StructuralArgument]| {
            let Some(&target_idx) = block_map.get(target.get()) else {
                return;
            };
            let target_block = &machine.blocks[target_idx];
            for (formal, actual) in target_block.parameters.iter().zip(args.iter()) {
                if is_callable(types, *actual) {
                    graph.add_value_to_value(*actual, formal.id);
                }
            }
            for (formal, actual) in target_block
                .structural_parameters
                .iter()
                .zip(struct_args.iter())
            {
                graph.add_place_to_place(actual.place, formal.place);
            }
        };

    match terminator {
        Terminator::Jump {
            target,
            arguments,
            structural_arguments,
            ..
        } => forward_edge(*target, arguments, structural_arguments),
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => {
            forward_edge(
                when_true.target,
                &when_true.arguments,
                &when_true.structural_arguments,
            );
            forward_edge(
                when_false.target,
                &when_false.arguments,
                &when_false.structural_arguments,
            );
        }
        Terminator::StructuralCase { source, cases, .. } => {
            for edge in cases {
                let Some(&target_idx) = block_map.get(edge.target.get()) else {
                    continue;
                };
                let target_block = &machine.blocks[target_idx];
                for formal in &target_block.parameters {
                    if matches!(formal.scalar_type, ScalarType::Callable(_)) {
                        graph.add_place_to_value(*source, formal.id);
                    }
                }
                for (formal, actual) in target_block
                    .structural_parameters
                    .iter()
                    .zip(edge.structural_arguments.iter())
                {
                    graph.add_place_to_place(actual.place, formal.place);
                }
            }
        }
        Terminator::EliminateEmpty { .. }
        | Terminator::InvokeNoNormal { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::Return { .. }
        | Terminator::ReturnUnit { .. }
        | Terminator::ReturnStructural { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. } => {}
    }
}

fn operation_used_scalars_and_places(operation: &Operation) -> (Vec<ValueId>, Vec<PlaceId>) {
    let mut values = Vec::new();
    let mut places = Vec::new();
    match &operation.kind {
        OperationKind::CallMachine {
            callee,
            arguments,
            structural_arguments,
            ..
        } => {
            values.push(*callee);
            values.extend_from_slice(arguments);
            places.extend(structural_arguments.iter().map(|argument| argument.place));
        }
        OperationKind::Call { arguments, .. } => {
            values.extend_from_slice(arguments);
        }
        OperationKind::CallUnit {
            arguments,
            structural_arguments,
            ..
        }
        | OperationKind::CallStructuralScalar {
            arguments,
            structural_arguments,
            ..
        }
        | OperationKind::CallStructuralWithScalarArguments {
            arguments,
            structural_arguments,
            ..
        }
        | OperationKind::BoundaryCall {
            arguments,
            structural_arguments,
            ..
        } => {
            values.extend_from_slice(arguments);
            places.extend(structural_arguments.iter().map(|argument| argument.place));
        }
        OperationKind::CallStructural {
            structural_arguments,
            ..
        } => {
            places.extend(structural_arguments.iter().map(|argument| argument.place));
        }
        OperationKind::EstablishPrimitiveLocal { value, .. }
        | OperationKind::StructuralScalarFieldStore { value, .. }
        | OperationKind::WriteOnlyPrimitiveStore { value, .. }
        | OperationKind::ElementViewWrite { value, .. } => {
            values.push(*value);
        }
        OperationKind::EstablishRecord { fields }
        | OperationKind::EstablishStructuralCase { fields, .. } => {
            for field in fields {
                match &field.value {
                    RecordFieldValue::Uninitialized => {}
                    RecordFieldValue::Scalar { value, .. }
                    | RecordFieldValue::PendingScalar { value } => values.push(*value),
                    RecordFieldValue::Structural(arg) => places.push(arg.place),
                }
            }
        }
        OperationKind::EstablishScalarCase { fields, .. } => {
            values.extend(fields.iter().map(|field| field.value));
        }
        OperationKind::EstablishScalarArray { elements } => {
            values.extend_from_slice(elements);
        }
        OperationKind::EstablishStructuralArray { elements } => {
            places.extend(elements.iter().map(|element| element.place));
        }
        OperationKind::MoveStructuralValue { source }
        | OperationKind::ReclassifyStorage { source }
        | OperationKind::DecomposeStructuralValue { subject: source }
        | OperationKind::EstablishReference { source, .. }
        | OperationKind::EstablishAccessReference { source, .. }
        | OperationKind::UpgradeMutability { source }
        | OperationKind::EstablishElementView { source, .. }
        | OperationKind::EstablishMutableElementView { source, .. }
        | OperationKind::ElementViewSubslice { source, .. }
        | OperationKind::ElementViewFixedArray { source, .. }
        | OperationKind::ByteSequenceSubslice { source, .. }
        | OperationKind::ElementViewRead { source, .. } => {
            places.push(source.place);
        }
        OperationKind::TransformContent {
            source, parents, ..
        } => {
            places.push(source.place);
            places.extend(parents.iter().map(|parent| parent.place));
        }
        OperationKind::StoreStructuralField { value, .. } => {
            places.push(value.place);
        }
        OperationKind::MoveStructuralField { source, .. }
        | OperationKind::StructuralLeafCopy { source, .. }
        | OperationKind::StructuralCaseLeafCopy { source, .. }
        | OperationKind::ScalarStructuralField { source, .. }
        | OperationKind::PrimitiveScalarRead { source, .. } => {
            places.push(*source);
        }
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
        | OperationKind::StorageAddress { .. }
        | OperationKind::StorageAlignment { .. }
        | OperationKind::FixedArrayLength { .. }
        | OperationKind::GlobalDescriptorTable { .. }
        | OperationKind::FxState { .. }
        | OperationKind::ReleaseReference { .. }
        | OperationKind::EstablishActivationClaim { .. }
        | OperationKind::ReleaseActivationClaim { .. }
        | OperationKind::SplitActivationClaim { .. }
        | OperationKind::MergeActivationClaim { .. }
        | OperationKind::EstablishZeroedStructural { .. }
        | OperationKind::EstablishStructuralLocal { .. }
        | OperationKind::StructuralByteSequenceFieldLength { .. }
        | OperationKind::StructuralByteSequenceFieldByteStore { .. }
        | OperationKind::ByteSequenceStore { .. }
        | OperationKind::StructuralByteSequenceFieldStore { .. }
        | OperationKind::StructuralByteViewFieldStore { .. }
        | OperationKind::StructuralByteSequenceFieldRead { .. }
        | OperationKind::StructuralCaseMembership { .. }
        | OperationKind::EstablishByteSequenceConcatenation { .. }
        | OperationKind::EstablishByteSequenceLiteral { .. }
        | OperationKind::ByteSequenceLength { .. }
        | OperationKind::ByteSequenceRead { .. }
        | OperationKind::ByteSequenceWrite { .. }
        | OperationKind::ByteSequencePredicate { .. }
        | OperationKind::ByteSequenceEqual { .. }
        | OperationKind::ElementViewLength { .. }
        | OperationKind::EstablishTrivialAffineLocal { .. }
        | OperationKind::SelectMachine { .. }
        | OperationKind::PortWrite { .. }
        | OperationKind::RegisterAccess { .. }
        | OperationKind::IntegerConstant { .. }
        | OperationKind::BooleanConstant { .. }
        | OperationKind::IeeeFloatConstant { .. }
        | OperationKind::FloatResultPolicy { .. }
        | OperationKind::IeeeFloatCompare { .. }
        | OperationKind::ScalarRepresentationView { .. }
        | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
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
        | OperationKind::AtomicFence { .. } => {}
    }
    (values, places)
}

struct BackwardLivenessIndex {
    block_slot_by_id: DenseTable<usize>,
    block_ids: Vec<BlockId>,
    block_term_pos: Vec<u32>, // Terminator position (`block.operations.len()`) per dense block slot.
    block_flat_offsets: Vec<usize>, // Base offset into `visited_stamp` for each block's `[0..=term_pos]` slots.
    pred_offsets: Vec<usize>,       // CSR offsets into `pred_blocks` for CFG predecessor lookup.
    pred_blocks: Vec<usize>,
    visited_stamp: Vec<u32>, // Generation-stamped visited array; avoids clearing between loans until `u32::MAX` wraps.
    current_stamp: u32,
}

impl BackwardLivenessIndex {
    fn new(machine: &TerminalMachine) -> Self {
        let block_count = machine.blocks.len();
        let mut block_slot_by_id = DenseTable::new();
        let mut block_ids = Vec::with_capacity(block_count);
        let mut block_term_pos = Vec::with_capacity(block_count);
        let mut block_flat_offsets = Vec::with_capacity(block_count);
        let mut total_positions = 0usize;
        for (block_index, block) in machine.blocks.iter().enumerate() {
            block_slot_by_id.insert(block.id.get(), block_index);
            block_ids.push(block.id);
            let term_pos = block.operations.len() as u32;
            block_term_pos.push(term_pos);
            block_flat_offsets.push(total_positions);
            total_positions += (term_pos as usize) + 1;
        }
        let mut pred_edges: Vec<(usize, usize)> = Vec::new();
        for (source_index, block) in machine.blocks.iter().enumerate() {
            let mut add = |target: BlockId| {
                if let Some(&target_index) = block_slot_by_id.get(target.get()) {
                    pred_edges.push((target_index, source_index));
                }
            };
            match &block.terminator {
                Terminator::Jump { target, .. } => add(*target),
                Terminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    add(when_true.target);
                    add(when_false.target);
                }
                Terminator::StructuralCase { cases, .. } => {
                    for edge in cases {
                        add(edge.target);
                    }
                }
                Terminator::EliminateEmpty { .. }
                | Terminator::InvokeNoNormal { .. }
                | Terminator::ExternalCompletion { .. }
                | Terminator::Return { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::ReturnStructural { .. }
                | Terminator::Crash { .. }
                | Terminator::PrivilegeExit { .. } => {}
            }
        }
        let (pred_offsets, pred_blocks) = build_directed_edge_csr(block_count, &mut pred_edges);
        Self {
            block_slot_by_id,
            block_ids,
            block_term_pos,
            block_flat_offsets,
            pred_offsets,
            pred_blocks,
            visited_stamp: vec![0u32; total_positions],
            current_stamp: 0,
        }
    }

    /// Collect all positions strictly after `origin` on paths reaching any position
    /// in `uses` in O(P) using a flat-offset stamp array.
    fn backward_live_positions(
        &mut self,
        origin: DescriptorPosition,
        uses: &[DescriptorPosition],
    ) -> Vec<DescriptorPosition> {
        if self.current_stamp == u32::MAX {
            self.visited_stamp.fill(0);
            self.current_stamp = 1;
        } else {
            self.current_stamp += 1;
        }
        let stamp = self.current_stamp;

        if let Some(&origin_block) = self.block_slot_by_id.get(origin.0.get())
            && origin.1 <= self.block_term_pos[origin_block]
        {
            let flat_index = self.block_flat_offsets[origin_block] + (origin.1 as usize);
            self.visited_stamp[flat_index] = stamp;
        }

        let mut visited: Vec<DescriptorPosition> = Vec::new();
        let mut stack: Vec<(usize, u32)> = Vec::new();
        for &(use_block_id, use_pos) in uses {
            let Some(&block_index) = self.block_slot_by_id.get(use_block_id.get()) else {
                continue;
            };
            if use_pos > self.block_term_pos[block_index] {
                continue;
            }
            let flat_index = self.block_flat_offsets[block_index] + (use_pos as usize);
            if self.visited_stamp[flat_index] != stamp {
                self.visited_stamp[flat_index] = stamp;
                visited.push((use_block_id, use_pos));
                stack.push((block_index, use_pos));
            }
        }
        while let Some((block_index, operation_position)) = stack.pop() {
            if operation_position > 0 {
                let prev_pos = operation_position - 1;
                let flat_index = self.block_flat_offsets[block_index] + (prev_pos as usize);
                if self.visited_stamp[flat_index] != stamp {
                    self.visited_stamp[flat_index] = stamp;
                    visited.push((self.block_ids[block_index], prev_pos));
                    stack.push((block_index, prev_pos));
                }
            } else {
                let pred_start = self.pred_offsets[block_index];
                let pred_end = self.pred_offsets[block_index + 1];
                for &pred_block in &self.pred_blocks[pred_start..pred_end] {
                    let pred_term = self.block_term_pos[pred_block];
                    let flat_index = self.block_flat_offsets[pred_block] + (pred_term as usize);
                    if self.visited_stamp[flat_index] != stamp {
                        self.visited_stamp[flat_index] = stamp;
                        visited.push((self.block_ids[pred_block], pred_term));
                        stack.push((pred_block, pred_term));
                    }
                }
            }
        }
        visited
    }
}

impl<'a> super::super::Storage<'a> {
    /// Keep every borrowed-provider loan live until the last use of any
    /// runtime callable projected from it, and report any local loan that
    /// would escape past its owner through a returned callable.
    pub(super) fn retain_projected_callables(
        &self,
        module: &TerminalModule,
        formed: &mut [Formed],
        active_loans: &ActiveLoanIndex,
    ) -> Checked<Vec<Option<Construct>>> {
        let types = value_types(self.lowered);
        if !types
            .values()
            .any(|ty| matches!(ty, ScalarType::Callable(_)))
        {
            return Ok(Vec::new());
        }

        let summaries = compute_module_callable_summaries(module);
        let mut graph = OriginFlowGraph::new();

        for (parameter_index, parameter) in self.lowered.parameters.iter().enumerate() {
            if matches!(parameter.scalar_type, ScalarType::Callable(_)) {
                graph.seed_value(
                    parameter.id,
                    CallableLoanOrigin::IncomingScalar(parameter_index),
                );
            }
        }

        let mut block_map = DenseTable::new();
        for (block_index, block) in self.lowered.blocks.iter().enumerate() {
            block_map.insert(block.id.get(), block_index);
        }

        // Map (call_position, structural_argument_position) -> formed loan indices
        // in one flat sorted table, avoiding O(L^2) `Vec::insert` and per-key `Vec` allocations.
        let mut call_arg_loans: Vec<((DescriptorPosition, usize), usize)> = Vec::new();
        for (loan_index, loan) in formed.iter().enumerate() {
            if loan.invocation.is_some() {
                call_arg_loans.push(((loan.at, loan.position), loan_index));
            }
        }
        if call_arg_loans.len() > 1 && !call_arg_loans.is_sorted() {
            call_arg_loans.sort_unstable();
        }
        let call_arg_loan_slice = |key: (DescriptorPosition, usize)| {
            let start = call_arg_loans.partition_point(|&(existing, _)| existing < key);
            let len = call_arg_loans[start..]
                .iter()
                .take_while(|&&(existing, _)| existing == key)
                .count();
            &call_arg_loans[start..start + len]
        };

        for block in &self.lowered.blocks {
            for (op_idx, operation) in block.operations.iter().enumerate() {
                let at = (block.id, op_idx as u32);
                let res_scalar = operation
                    .result
                    .scalar_ref()
                    .map(|scalar_result| (scalar_result.id, scalar_result.scalar_type));
                let res_place = operation
                    .result
                    .structural()
                    .map(|structural_result| structural_result.place);
                match &operation.kind {
                    OperationKind::ScalarStructuralField { source, path, .. } => {
                        if let Some((res_id, ScalarType::Callable(_))) = res_scalar {
                            let origin_set = graph.value_origin_set_mut(res_id);
                            active_loans_covering_canonical(
                                formed,
                                active_loans,
                                at,
                                *source,
                                path,
                                origin_set,
                            );
                            graph.add_place_to_value(*source, res_id);
                        }
                    }
                    OperationKind::PrimitiveScalarRead { source, path } => {
                        if let Some((res_id, ScalarType::Callable(_))) = res_scalar {
                            let origin_set = graph.value_origin_set_mut(res_id);
                            active_loans_covering_structural(
                                formed,
                                active_loans,
                                at,
                                *source,
                                path,
                                origin_set,
                            );
                            graph.add_place_to_value(*source, res_id);
                        }
                    }
                    OperationKind::ElementViewRead { source, path, .. } => {
                        if let Some((res_id, ScalarType::Callable(_))) = res_scalar {
                            let origin_set = graph.value_origin_set_mut(res_id);
                            let mut full_path = source.path.clone();
                            full_path.extend_from_slice(path);
                            active_loans_covering_structural(
                                formed,
                                active_loans,
                                at,
                                source.place,
                                &full_path,
                                origin_set,
                            );
                            graph.add_place_to_value(source.place, res_id);
                        }
                    }
                    OperationKind::EstablishPrimitiveLocal { value, .. } => {
                        if let Some(destination_place) = res_place {
                            graph.add_value_to_place(*value, destination_place);
                        }
                    }
                    OperationKind::EstablishRecord { fields }
                    | OperationKind::EstablishStructuralCase { fields, .. } => {
                        if let Some(destination_place) = res_place {
                            for field in fields {
                                match &field.value {
                                    RecordFieldValue::Uninitialized => {}
                                    RecordFieldValue::Scalar { value, .. }
                                    | RecordFieldValue::PendingScalar { value } => {
                                        graph.add_value_to_place(*value, destination_place);
                                    }
                                    RecordFieldValue::Structural(arg) => {
                                        graph.add_place_to_place(arg.place, destination_place);
                                    }
                                }
                            }
                        }
                    }
                    OperationKind::EstablishScalarCase { fields, .. } => {
                        if let Some(destination_place) = res_place {
                            for field in fields {
                                graph.add_value_to_place(field.value, destination_place);
                            }
                        }
                    }
                    OperationKind::EstablishScalarArray { elements } => {
                        if let Some(destination_place) = res_place {
                            for element in elements {
                                graph.add_value_to_place(*element, destination_place);
                            }
                        }
                    }
                    OperationKind::EstablishStructuralArray { elements } => {
                        if let Some(destination_place) = res_place {
                            for element in elements {
                                graph.add_place_to_place(element.place, destination_place);
                            }
                        }
                    }
                    OperationKind::StructuralScalarFieldStore {
                        destination, value, ..
                    }
                    | OperationKind::WriteOnlyPrimitiveStore {
                        destination, value, ..
                    } => {
                        graph.add_value_to_place(*value, *destination);
                    }
                    OperationKind::ElementViewWrite {
                        destination, value, ..
                    } => {
                        graph.add_value_to_place(*value, destination.place);
                    }
                    OperationKind::MoveStructuralValue { source }
                    | OperationKind::ReclassifyStorage { source }
                    | OperationKind::DecomposeStructuralValue { subject: source }
                    | OperationKind::EstablishReference { source, .. }
                    | OperationKind::EstablishAccessReference { source, .. }
                    | OperationKind::UpgradeMutability { source }
                    | OperationKind::EstablishElementView { source, .. }
                    | OperationKind::EstablishMutableElementView { source, .. }
                    | OperationKind::ElementViewSubslice { source, .. }
                    | OperationKind::ElementViewFixedArray { source, .. }
                    | OperationKind::ByteSequenceSubslice { source, .. } => {
                        if let Some(destination_place) = res_place {
                            graph.add_place_to_place(source.place, destination_place);
                        }
                    }
                    OperationKind::TransformContent {
                        source, parents, ..
                    } => {
                        if let Some(destination_place) = res_place {
                            for arg in std::iter::once(source).chain(parents.iter()) {
                                graph.add_place_to_place(arg.place, destination_place);
                            }
                        }
                    }
                    OperationKind::MoveStructuralField { source, .. }
                    | OperationKind::StructuralLeafCopy { source, .. }
                    | OperationKind::StructuralCaseLeafCopy { source, .. } => {
                        if let Some(destination_place) = res_place {
                            graph.add_place_to_place(*source, destination_place);
                        }
                    }
                    OperationKind::StoreStructuralField {
                        destination, value, ..
                    } => {
                        graph.add_place_to_place(value.place, *destination);
                    }
                    OperationKind::Call {
                        callee, arguments, ..
                    } => {
                        if let Some((res_id, ScalarType::Callable(_))) = res_scalar
                            && let Some(summary) = summaries.get(callee.get())
                        {
                            for &s_idx in &summary.scalar_params {
                                if let Some(arg) = arguments.get(s_idx) {
                                    graph.add_value_to_value(*arg, res_id);
                                }
                            }
                        }
                    }
                    OperationKind::CallStructuralScalar {
                        callee,
                        arguments,
                        structural_arguments,
                        ..
                    }
                    | OperationKind::CallStructuralWithScalarArguments {
                        callee,
                        arguments,
                        structural_arguments,
                        ..
                    } => {
                        if let Some((res_id, ScalarType::Callable(_))) = res_scalar
                            && let Some(summary) = summaries.get(callee.get())
                        {
                            for &s_idx in &summary.scalar_params {
                                if let Some(arg) = arguments.get(s_idx) {
                                    graph.add_value_to_value(*arg, res_id);
                                }
                            }
                            for &st_idx in &summary.structural_params {
                                {
                                    let origin_set = graph.value_origin_set_mut(res_id);
                                    for &(_, loan_index) in call_arg_loan_slice((at, st_idx)) {
                                        origin_set
                                            .insert(CallableLoanOrigin::LocalLoan(loan_index));
                                    }
                                    if let Some(arg) = structural_arguments.get(st_idx) {
                                        active_loans_covering_structural(
                                            formed,
                                            active_loans,
                                            at,
                                            arg.place,
                                            &arg.path,
                                            origin_set,
                                        );
                                    }
                                }
                                if let Some(arg) = structural_arguments.get(st_idx) {
                                    graph.add_place_to_value(arg.place, res_id);
                                }
                            }
                        }
                    }
                    OperationKind::BoundaryCall {
                        arguments,
                        structural_arguments,
                        ..
                    }
                    | OperationKind::CallMachine {
                        arguments,
                        structural_arguments,
                        ..
                    } => {
                        if let Some((res_id, ScalarType::Callable(_))) = res_scalar {
                            for arg in arguments {
                                graph.add_value_to_value(*arg, res_id);
                            }
                            for (st_idx, arg) in structural_arguments.iter().enumerate() {
                                {
                                    let origin_set = graph.value_origin_set_mut(res_id);
                                    for &(_, loan_index) in call_arg_loan_slice((at, st_idx)) {
                                        origin_set
                                            .insert(CallableLoanOrigin::LocalLoan(loan_index));
                                    }
                                    active_loans_covering_structural(
                                        formed,
                                        active_loans,
                                        at,
                                        arg.place,
                                        &arg.path,
                                        origin_set,
                                    );
                                }
                                graph.add_place_to_value(arg.place, res_id);
                            }
                        }
                    }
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
                    | OperationKind::StorageAddress { .. }
                    | OperationKind::StorageAlignment { .. }
                    | OperationKind::FixedArrayLength { .. }
                    | OperationKind::GlobalDescriptorTable { .. }
                    | OperationKind::FxState { .. }
                    | OperationKind::ReleaseReference { .. }
                    | OperationKind::EstablishActivationClaim { .. }
                    | OperationKind::ReleaseActivationClaim { .. }
                    | OperationKind::SplitActivationClaim { .. }
                    | OperationKind::MergeActivationClaim { .. }
                    | OperationKind::EstablishZeroedStructural { .. }
                    | OperationKind::EstablishStructuralLocal { .. }
                    | OperationKind::StructuralByteSequenceFieldLength { .. }
                    | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                    | OperationKind::ByteSequenceStore { .. }
                    | OperationKind::StructuralByteSequenceFieldStore { .. }
                    | OperationKind::StructuralByteViewFieldStore { .. }
                    | OperationKind::StructuralByteSequenceFieldRead { .. }
                    | OperationKind::StructuralCaseMembership { .. }
                    | OperationKind::EstablishByteSequenceConcatenation { .. }
                    | OperationKind::EstablishByteSequenceLiteral { .. }
                    | OperationKind::ByteSequenceLength { .. }
                    | OperationKind::ByteSequenceRead { .. }
                    | OperationKind::ByteSequenceWrite { .. }
                    | OperationKind::ByteSequencePredicate { .. }
                    | OperationKind::ByteSequenceEqual { .. }
                    | OperationKind::ElementViewLength { .. }
                    | OperationKind::EstablishTrivialAffineLocal { .. }
                    | OperationKind::SelectMachine { .. }
                    | OperationKind::CallUnit { .. }
                    | OperationKind::CallStructural { .. }
                    | OperationKind::PortWrite { .. }
                    | OperationKind::RegisterAccess { .. }
                    | OperationKind::IntegerConstant { .. }
                    | OperationKind::BooleanConstant { .. }
                    | OperationKind::IeeeFloatConstant { .. }
                    | OperationKind::FloatResultPolicy { .. }
                    | OperationKind::IeeeFloatCompare { .. }
                    | OperationKind::ScalarRepresentationView { .. }
                    | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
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
                    | OperationKind::AtomicFence { .. } => {}
                }
            }

            collect_terminator_flow_edges(
                &block.terminator,
                self.lowered,
                &block_map,
                &types,
                &mut graph,
            );
        }

        graph.propagate();

        // Collect all uses of each local loan carried by a projected callable,
        // and record any attempt to return a callable borrowing local storage.
        let mut raw_loan_uses: Vec<(u32, DescriptorPosition)> = Vec::new();
        let mut escaped: Vec<Option<Construct>> = vec![None; formed.len()];
        for block in &self.lowered.blocks {
            for (op_idx, operation) in block.operations.iter().enumerate() {
                let at = (block.id, op_idx as u32);
                let (values, places) = operation_used_scalars_and_places(operation);
                for value in values {
                    if let Some(origins) = graph.value_origins(value) {
                        for origin in origins {
                            if let CallableLoanOrigin::LocalLoan(loan_index) = *origin {
                                raw_loan_uses.push((loan_index as u32, at));
                            }
                        }
                    }
                }
                for place in places {
                    if let Some(origins) = graph.place_origins(place) {
                        for origin in origins {
                            if let CallableLoanOrigin::LocalLoan(loan_index) = *origin {
                                raw_loan_uses.push((loan_index as u32, at));
                            }
                        }
                    }
                }
            }

            let term_at = (block.id, block.operations.len() as u32);
            match &block.terminator {
                Terminator::Return { edge, value, .. } => {
                    if let Some(origins) = graph.value_origins(*value) {
                        for origin in origins {
                            if let CallableLoanOrigin::LocalLoan(loan_index) = *origin {
                                if formed[loan_index].lender != Lender::Incoming {
                                    escaped[loan_index].get_or_insert(Construct::Edge(*edge));
                                }
                                raw_loan_uses.push((loan_index as u32, term_at));
                            }
                        }
                    }
                }
                Terminator::ReturnStructural { edge, source, .. } => {
                    if let Some(origins) = graph.place_origins(*source) {
                        for origin in origins {
                            if let CallableLoanOrigin::LocalLoan(loan_index) = *origin {
                                if formed[loan_index].lender != Lender::Incoming {
                                    escaped[loan_index].get_or_insert(Construct::Edge(*edge));
                                }
                                raw_loan_uses.push((loan_index as u32, term_at));
                            }
                        }
                    }
                }
                Terminator::InvokeNoNormal {
                    arguments,
                    structural_arguments,
                    ..
                }
                | Terminator::ExternalCompletion {
                    arguments,
                    structural_arguments,
                    ..
                }
                | Terminator::Jump {
                    arguments,
                    structural_arguments,
                    ..
                } => {
                    for value in arguments {
                        if let Some(origins) = graph.value_origins(*value) {
                            for origin in origins {
                                if let CallableLoanOrigin::LocalLoan(loan_index) = *origin {
                                    raw_loan_uses.push((loan_index as u32, term_at));
                                }
                            }
                        }
                    }
                    for arg in structural_arguments {
                        if let Some(origins) = graph.place_origins(arg.place) {
                            for origin in origins {
                                if let CallableLoanOrigin::LocalLoan(loan_index) = *origin {
                                    raw_loan_uses.push((loan_index as u32, term_at));
                                }
                            }
                        }
                    }
                }
                Terminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    for edge in [when_true, when_false] {
                        for value in &edge.arguments {
                            if let Some(origins) = graph.value_origins(*value) {
                                for origin in origins {
                                    if let CallableLoanOrigin::LocalLoan(loan_index) = *origin {
                                        raw_loan_uses.push((loan_index as u32, term_at));
                                    }
                                }
                            }
                        }
                        for arg in &edge.structural_arguments {
                            if let Some(origins) = graph.place_origins(arg.place) {
                                for origin in origins {
                                    if let CallableLoanOrigin::LocalLoan(loan_index) = *origin {
                                        raw_loan_uses.push((loan_index as u32, term_at));
                                    }
                                }
                            }
                        }
                    }
                }
                Terminator::StructuralCase { source, cases, .. } => {
                    if let Some(origins) = graph.place_origins(*source) {
                        for origin in origins {
                            if let CallableLoanOrigin::LocalLoan(loan_index) = *origin {
                                raw_loan_uses.push((loan_index as u32, term_at));
                            }
                        }
                    }
                    for edge in cases {
                        for arg in &edge.structural_arguments {
                            if let Some(origins) = graph.place_origins(arg.place) {
                                for origin in origins {
                                    if let CallableLoanOrigin::LocalLoan(loan_index) = *origin {
                                        raw_loan_uses.push((loan_index as u32, term_at));
                                    }
                                }
                            }
                        }
                    }
                }
                Terminator::EliminateEmpty { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::Crash { .. }
                | Terminator::PrivilegeExit { .. } => {}
            }
        }

        if raw_loan_uses.is_empty() {
            return Ok(escaped);
        }

        let loan_count = formed.len();
        let mut counts = vec![0u32; loan_count];
        for &(loan_index, _) in &raw_loan_uses {
            counts[loan_index as usize] += 1;
        }
        let mut offsets = Vec::with_capacity(loan_count + 1);
        offsets.push(0u32);
        let mut running = 0u32;
        for count in counts {
            running += count;
            offsets.push(running);
        }
        let mut cursors = offsets[..loan_count].to_vec();
        let mut uses = vec![raw_loan_uses[0].1; raw_loan_uses.len()];
        for (loan_index, use_position) in raw_loan_uses {
            let slot = loan_index as usize;
            let write_index = cursors[slot] as usize;
            uses[write_index] = use_position;
            cursors[slot] += 1;
        }

        let mut backward_index = BackwardLivenessIndex::new(self.lowered);
        for (loan_index, loan) in formed.iter_mut().enumerate() {
            let start = offsets[loan_index] as usize;
            let end = offsets[loan_index + 1] as usize;
            if start == end {
                continue;
            }
            let extra = backward_index.backward_live_positions(loan.at, &uses[start..end]);
            if extra.is_empty() {
                continue;
            }
            match &mut loan.lifetime {
                Some(life) => life.live.extend(extra),
                None => {
                    loan.lifetime = Some(DescriptorLifetime::retained_live_only(
                        extra.into_iter().collect(),
                    ));
                }
            }
        }

        Ok(escaped)
    }
}

#[cfg(test)]
mod tests {
    use super::{CallableLoanOrigin, SortedSet, insert_set, propagate_origin_graph_worklist};

    #[test]
    fn origin_graph_worklist_propagates_across_cycles_and_merges() {
        let mut origins = vec![SortedSet::default(); 5];
        origins[0].insert(CallableLoanOrigin::LocalLoan(0));
        origins[4].insert(CallableLoanOrigin::IncomingScalar(1));
        let mut edges = vec![(0, 1), (1, 2), (2, 1), (2, 3), (4, 3), (1, 2)];

        let mut worklist = Vec::new();
        let mut in_worklist = super::super::super::InlineBitset::new();
        propagate_origin_graph_worklist(
            5,
            &mut origins,
            &mut edges,
            &mut worklist,
            &mut in_worklist,
        );

        assert_eq!(origins[0].0, vec![CallableLoanOrigin::LocalLoan(0)]);
        assert_eq!(origins[1].0, vec![CallableLoanOrigin::LocalLoan(0)]);
        assert_eq!(origins[2].0, vec![CallableLoanOrigin::LocalLoan(0)]);
        assert_eq!(
            origins[3].0,
            vec![
                CallableLoanOrigin::LocalLoan(0),
                CallableLoanOrigin::IncomingScalar(1),
            ]
        );
        assert_eq!(origins[4].0, vec![CallableLoanOrigin::IncomingScalar(1)]);
    }

    #[test]
    fn sorted_set_union_handles_fast_paths_subsets_and_interleaved_merges() {
        let mut dst = SortedSet::<u32>::default();
        let empty = SortedSet::<u32>::default();
        assert!(!insert_set(&mut dst, &empty));
        assert!(dst.0.is_empty());

        let mut initial = SortedSet::default();
        for value in [2, 6, 10] {
            initial.insert(value);
        }
        assert!(insert_set(&mut dst, &initial));
        assert_eq!(dst.0, vec![2, 6, 10]);

        // Equal set and proper subset do not mutate or report change.
        assert!(!insert_set(&mut dst, &initial));
        let mut subset = SortedSet::default();
        subset.insert(2);
        subset.insert(10);
        assert!(!insert_set(&mut dst, &subset));

        // Disjoint tail append extends in place.
        let mut tail = SortedSet::default();
        tail.insert(20);
        tail.insert(30);
        assert!(insert_set(&mut dst, &tail));
        assert_eq!(dst.0, vec![2, 6, 10, 20, 30]);

        // Single-element fast path (present vs absent).
        let mut single_present = SortedSet::default();
        single_present.insert(6);
        assert!(!insert_set(&mut dst, &single_present));
        let mut single_new = SortedSet::default();
        single_new.insert(4);
        assert!(insert_set(&mut dst, &single_new));
        assert_eq!(dst.0, vec![2, 4, 6, 10, 20, 30]);

        // Interleaved merge with duplicates, prefix items, and suffix items.
        let mut interleaved = SortedSet::default();
        for value in [1, 4, 7, 10, 25, 40] {
            interleaved.insert(value);
        }
        assert!(insert_set(&mut dst, &interleaved));
        assert_eq!(dst.0, vec![1, 2, 4, 6, 7, 10, 20, 25, 30, 40]);
    }

    #[test]
    fn operation_used_scalars_and_places_tracks_view_subslice_fixed_array_and_content_transforms() {
        use super::*;
        use semantic_vocabulary::{ObligationId, OperationId};
        use terminal_psi::{OperationResult, StructuralAccess};

        let arg = |place_raw: u64| StructuralArgument {
            place: PlaceId::new(place_raw).unwrap(),
            access: StructuralAccess::SharedBorrow,
            path: Vec::new().into(),
        };
        let make_op = |kind| Operation {
            id: OperationId::new(1).unwrap(),
            result: OperationResult::Unit,
            kind,
            required_contract: None,
            static_reach_binding: None,
            suspension_crossing: None,
        };

        let subslice = make_op(OperationKind::ElementViewSubslice {
            source: arg(11),
            start: ValueId::new(1).unwrap(),
            end: ValueId::new(2).unwrap(),
            length: ValueId::new(3).unwrap(),
            obligation: ObligationId::new(1).unwrap(),
        });
        assert_eq!(
            operation_used_scalars_and_places(&subslice).1,
            vec![PlaceId::new(11).unwrap()]
        );

        let fixed = make_op(OperationKind::ElementViewFixedArray {
            source: arg(12),
            length: ValueId::new(1).unwrap(),
            extent: 4,
            obligation: ObligationId::new(1).unwrap(),
        });
        assert_eq!(
            operation_used_scalars_and_places(&fixed).1,
            vec![PlaceId::new(12).unwrap()]
        );

        let byte_subslice = make_op(OperationKind::ByteSequenceSubslice {
            source: arg(13),
            start: ValueId::new(1).unwrap(),
            end: ValueId::new(2).unwrap(),
            length: ValueId::new(3).unwrap(),
            obligation: ObligationId::new(1).unwrap(),
        });
        assert_eq!(
            operation_used_scalars_and_places(&byte_subslice).1,
            vec![PlaceId::new(13).unwrap()]
        );

        let transform = make_op(OperationKind::TransformContent {
            source: arg(14),
            parents: vec![arg(15), arg(16)],
            derivations: Vec::new(),
        });
        assert_eq!(
            operation_used_scalars_and_places(&transform).1,
            vec![
                PlaceId::new(14).unwrap(),
                PlaceId::new(15).unwrap(),
                PlaceId::new(16).unwrap(),
            ]
        );
    }
}
