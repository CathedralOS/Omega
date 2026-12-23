// Interprocedurally verifies that every caller-supplied backing for a borrowed scalar argument has an exact matching byte width.

use super::super::reference_input::{borrowed_scalar_source, root_type};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::structural_inputs::structural_reference_input::projected_scalar_codec;
use legalized_operations::{
    LegalizedOperationPlan, LegalizedScalarArgument, LegalizedScalarCall,
    LegalizedScalarInstructionKind as I, LegalizedScalarTerminator as T,
};
use semantic_vocabulary::{MachineId, StructuralPlaceKind};
use terminal_psi::{StructuralArgument, StructuralTypeShape};

pub(crate) struct ForeignScalarBackingsIndex<'program> {
    program: &'program LegalizedOperationPlan,
    incoming: Vec<(MachineId, usize, &'program LegalizedScalarCall)>, // Sorted by callee `MachineId` for binary search.
    unresolved_callable_ingress: bool, // True if any reachable indirect call has unresolved targets (forces fail-closed).
    callable_invocations:
        &'program terminal_semantics::callable_values::ReachableCallableInvocations,
}

pub(crate) struct ForeignScalarBackings<'program> {
    index: std::sync::Arc<ForeignScalarBackingsIndex<'program>>,
    geometries: &'program crate::instruction_selection::native_geometry::NativeGeometries<'program>,
}

impl<'program> std::ops::Deref for ForeignScalarBackings<'program> {
    type Target = ForeignScalarBackingsIndex<'program>;

    fn deref(&self) -> &Self::Target {
        &self.index
    }
}
struct Coordinate {
    function: usize,            // Index into `program.scalar_functions`.
    source: StructuralArgument, // Projected structural argument being traced in `function`.
    backing: bool, // True once this coordinate reaches a concrete width-matched backing.
}
impl<'program> ForeignScalarBackingsIndex<'program> {
    pub(crate) fn new(
        program: &'program LegalizedOperationPlan,
        callable_invocations: &'program terminal_semantics::callable_values::ReachableCallableInvocations,
    ) -> Result<std::sync::Arc<Self>, SelectedInstructionError> {
        let workers = worker_budget::current_workers();
        let function_count = program.scalar_functions.len();
        let context = if workers > 1 && function_count >= 128 {
            use worker_budget::prelude::*;
            let chunk_size = (function_count / (workers * 4)).max(32);
            let shards = program
                .scalar_functions
                .par_chunks(chunk_size)
                .enumerate()
                .map(|(chunk_index, functions)| {
                    let base = chunk_index * chunk_size;
                    let mut shard = Self {
                        program,
                        incoming: Vec::new(),
                        unresolved_callable_ingress: false,
                        callable_invocations,
                    };
                    for (offset, function) in functions.iter().enumerate() {
                        let position = base + offset;
                        for instruction in function.instructions() {
                            if let I::Call(call) = &instruction.kind {
                                shard.retain_call(
                                    position,
                                    target_vocabulary::CallSiteOwner::Operation(
                                        instruction.operation,
                                    ),
                                    call,
                                )?;
                            }
                        }
                        for block in &function.blocks {
                            if let T::InvokeNoNormal { psi_edge, call, .. } = &block.terminator {
                                shard.retain_call(
                                    position,
                                    target_vocabulary::CallSiteOwner::InvokeNoNormal(*psi_edge),
                                    call,
                                )?;
                            }
                            for (owner, call) in block.terminator.cleanup_calls() {
                                shard.retain_call(position, *owner, call)?;
                            }
                        }
                    }
                    Ok::<_, SelectedInstructionError>((
                        shard.incoming,
                        shard.unresolved_callable_ingress,
                    ))
                })
                .collect::<Result<Vec<_>, _>>()?;
            let total_incoming: usize = shards.iter().map(|(rows, _)| rows.len()).sum();
            let mut incoming = Vec::with_capacity(total_incoming);
            let mut unresolved_callable_ingress = false;
            for (mut rows, unresolved) in shards {
                incoming.append(&mut rows);
                unresolved_callable_ingress |= unresolved;
            }
            incoming.sort_by_key(|(callee, _, _)| *callee);
            Self {
                program,
                incoming,
                unresolved_callable_ingress,
                callable_invocations,
            }
        } else {
            let mut context = Self {
                program,
                incoming: Vec::new(),
                unresolved_callable_ingress: false,
                callable_invocations,
            };
            for (position, function) in program.scalar_functions.iter().enumerate() {
                for instruction in function.instructions() {
                    if let I::Call(call) = &instruction.kind {
                        context.retain_call(
                            position,
                            target_vocabulary::CallSiteOwner::Operation(instruction.operation),
                            call,
                        )?;
                    }
                }
                for block in &function.blocks {
                    if let T::InvokeNoNormal { psi_edge, call, .. } = &block.terminator {
                        context.retain_call(
                            position,
                            target_vocabulary::CallSiteOwner::InvokeNoNormal(*psi_edge),
                            call,
                        )?;
                    }
                    for (owner, call) in block.terminator.cleanup_calls() {
                        context.retain_call(position, *owner, call)?;
                    }
                }
            }
            context.incoming.sort_by_key(|(callee, _, _)| *callee);
            context
        };
        Ok(std::sync::Arc::new(context))
    }

    fn retain_call(
        &mut self,
        caller: usize,
        owner: target_vocabulary::CallSiteOwner,
        call: &'program LegalizedScalarCall,
    ) -> Result<(), SelectedInstructionError> {
        match call.target {
            target_vocabulary::NativeCallTarget::Machine(callee) => {
                self.incoming.push((callee, caller, call));
            }
            target_vocabulary::NativeCallTarget::Callable { callee, contract } => {
                use terminal_semantics::callable_values::{
                    CallableInvocationSite, CallableInvocationTarget,
                };
                let machine = self.program.scalar_functions[caller].machine;
                let site = match owner {
                    target_vocabulary::CallSiteOwner::Operation(operation) => {
                        CallableInvocationSite::Invocation(
                            semantic_vocabulary::InvocationSite::Operation(operation),
                        )
                    }
                    target_vocabulary::CallSiteOwner::InvokeNoNormal(edge) => {
                        CallableInvocationSite::Invocation(
                            semantic_vocabulary::InvocationSite::InvokeNoNormal(edge),
                        )
                    }
                    target_vocabulary::CallSiteOwner::ExternalCompletion(edge) => {
                        CallableInvocationSite::Invocation(
                            semantic_vocabulary::InvocationSite::ExternalCompletion(edge),
                        )
                    }
                    target_vocabulary::CallSiteOwner::CleanupAction {
                        edge,
                        action_ordinal,
                    } => CallableInvocationSite::CleanupAction {
                        edge,
                        action_ordinal,
                    },
                    target_vocabulary::CallSiteOwner::Installation { .. } => {
                        return Err(SelectedInstructionError::custody_because(
                            "installed operation cannot impersonate a callable source invocation",
                        ));
                    }
                };
                let Some(invocation) = self.callable_invocations.site(machine, site) else {
                    if self
                        .callable_invocations
                        .reached_machines
                        .binary_search(&machine)
                        .is_ok()
                    {
                        return Err(SelectedInstructionError::custody_because(
                            "callable backing query lost its reached source occurrence",
                        ));
                    }
                    return Ok(());
                };
                if invocation.invocation.target != CallableInvocationTarget::Value(callee, contract)
                {
                    return Err(SelectedInstructionError::custody_because(
                        "callable backing query changed its evaluated code operand or contract",
                    ));
                }
                if !invocation.targets_are_resolved() {
                    self.unresolved_callable_ingress = true;
                }
                for machine in &invocation.selected_machines {
                    self.incoming.push((*machine, caller, call));
                }
            }
        }
        Ok(())
    }
}

impl<'program> ForeignScalarBackings<'program> {
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn new(
        program: &'program LegalizedOperationPlan,
        geometries: &'program crate::instruction_selection::native_geometry::NativeGeometries<
            'program,
        >,
        callable_invocations: &'program terminal_semantics::callable_values::ReachableCallableInvocations,
    ) -> Result<Self, SelectedInstructionError> {
        let index = ForeignScalarBackingsIndex::new(program, callable_invocations)?;
        Ok(Self { index, geometries })
    }

    pub(crate) fn with_index(
        index: std::sync::Arc<ForeignScalarBackingsIndex<'program>>,
        geometries: &'program crate::instruction_selection::native_geometry::NativeGeometries<
            'program,
        >,
    ) -> Self {
        Self { index, geometries }
    }

    pub(crate) fn matches(
        &self,
        function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
        source: &StructuralArgument,
        width: u32,
    ) -> Result<bool, SelectedInstructionError> {
        let function = self
            .program
            .scalar_functions
            .iter()
            .position(|candidate| std::ptr::eq(candidate, &**function))
            .ok_or_else(|| {
                SelectedInstructionError::custody_because(
                    "foreign backing query lost its exact closed function",
                )
            })?;
        let mut coordinates = vec![Coordinate {
            function,
            source: source.clone(),
            backing: false,
        }];
        let mut coordinate_buckets = CoordinateBucketIndex::new(function, source.place);
        let mut reverse_edges: Vec<(usize, usize)> = Vec::new();
        let mut cursor = 0;
        while cursor < coordinates.len() {
            let function_index = coordinates[cursor].function;
            let function = &self.program.scalar_functions[function_index];
            let (declarations, inputs) = function.native_layout_inputs();
            let geometry = self.geometries.get(declarations, inputs).ok_or_else(|| {
                SelectedInstructionError::custody_because(
                    "foreign backing query lost its prepared native geometry",
                )
            })?;
            let function = &crate::instruction_selection::native_geometry::NativeInput::new(
                function, geometry,
            );
            let Some(origins) = super::super::storage_origin_input::scalar_storage_origins(
                function,
                &coordinates[cursor].source,
            )?
            else {
                return Ok(false);
            };
            let signature = function
                .structural
                .as_ref()
                .ok_or_else(SelectedInstructionError::custody)?;
            for origin in origins {
                let origin = match origin {
                    super::super::storage_origin_input::ScalarStorageOrigin::Width(actual) => {
                        if actual != width {
                            return Ok(false);
                        }
                        coordinates[cursor].backing = true;
                        continue;
                    }
                    super::super::storage_origin_input::ScalarStorageOrigin::Source(origin) => {
                        origin
                    }
                };
                let declaration = signature
                    .structural_place(origin.place)
                    .ok_or_else(SelectedInstructionError::custody)?;
                let pointer_ingress = borrowed_scalar_source(function, origin.place).is_some()
                    || origin
                        .path
                        .contains(&terminal_psi::StructuralPathSegment::Referent);
                if !pointer_ingress {
                    let root = root_type(function, origin.place)
                        .ok_or_else(SelectedInstructionError::custody)?;
                    let footprint = inline_footprint(function, root, &origin.path);
                    if let Some(actual) = footprint {
                        if actual != width {
                            return Ok(false);
                        }
                        coordinates[cursor].backing = true;
                        continue;
                    }
                }
                if let StructuralPlaceKind::Parameter { position } = declaration.kind {
                    if self.unresolved_callable_ingress || function.machine == self.program.entry {
                        return Ok(false);
                    }
                    let start = self
                        .incoming
                        .partition_point(|(callee, _, _)| *callee < function.machine);
                    let end = start
                        + self.incoming[start..]
                            .partition_point(|(callee, _, _)| *callee == function.machine);
                    let calls = &self.incoming[start..end];
                    if calls.is_empty() {
                        return Ok(false);
                    }
                    for (_, caller, call) in calls {
                        let actual = call
                            .arguments
                            .iter()
                            .filter_map(|argument| match argument {
                                LegalizedScalarArgument::Structural { semantic, .. } => {
                                    Some(semantic)
                                }
                                _ => None,
                            })
                            .nth(position as usize)
                            .ok_or_else(|| {
                                SelectedInstructionError::custody_because(
                                    "foreign backing ingress lost its actual structural argument",
                                )
                            })?;
                        let mut source = actual.clone();
                        source.path.extend_from_slice(&origin.path);
                        let existing =
                            coordinate_buckets.find_exact(&coordinates, *caller, &source);
                        let dependency = if let Some(existing) = existing {
                            existing
                        } else {
                            // Reject growing projection paths on the same `(caller, place)` so
                            // recursive field-nesting cannot expand the BFS indefinitely.
                            if coordinate_buckets.has_strict_prefix(&coordinates, *caller, &source)
                            {
                                return Ok(false);
                            }
                            let dependency = coordinates.len();
                            let source_place = source.place;
                            coordinates.push(Coordinate {
                                function: *caller,
                                source,
                                backing: false,
                            });
                            coordinate_buckets.record(
                                &coordinates,
                                dependency,
                                *caller,
                                source_place,
                            );
                            dependency
                        };
                        reverse_edges.push((dependency, cursor));
                    }
                } else {
                    return Ok(false);
                }
            }
            cursor += 1;
        }
        // Propagate grounding backwards from concrete width-matched leaves; every
        // explored coordinate must be grounded so ungrounded cycles fail closed.
        let mut grounded = vec![false; coordinates.len()];
        let mut worklist = Vec::with_capacity(coordinates.len());
        for (position, coordinate) in coordinates.iter().enumerate() {
            if coordinate.backing {
                grounded[position] = true;
                worklist.push(position);
            }
        }
        if !reverse_edges.is_empty() && !worklist.is_empty() {
            reverse_edges.sort_unstable_by_key(|&(dependency, _)| dependency);
            while let Some(dependency) = worklist.pop() {
                let start = reverse_edges.partition_point(|&(dep, _)| dep < dependency);
                for &(_, dependent) in reverse_edges[start..]
                    .iter()
                    .take_while(|&&(dep, _)| dep == dependency)
                {
                    if !grounded[dependent] {
                        grounded[dependent] = true;
                        worklist.push(dependent);
                    }
                }
            }
        }
        Ok(grounded.into_iter().all(|grounded| grounded))
    }
}

fn inline_footprint(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    root: semantic_vocabulary::StructuralTypeId,
    path: &[terminal_psi::StructuralPathSegment],
) -> Option<u32> {
    let signature = function.structural.as_ref()?;
    let codec = projected_scalar_codec(root, path, function.geometry());
    if let Some(codec) = codec {
        return Some(u32::from(codec.byte_size()));
    }
    if !path.is_empty() {
        return None;
    }
    let StructuralTypeShape::FixedArray { element, .. } = signature.structural_type(root)?.shape
    else {
        return None;
    };
    projected_scalar_codec(element, &[], function.geometry())
        .map(|codec| u32::from(codec.byte_size()))
}

const COORDINATE_BUCKET_INLINE_THRESHOLD: usize = 16;

fn coordinate_bucket_hash(function_index: usize, place: semantic_vocabulary::PlaceId) -> usize {
    let combined = (function_index as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)
        ^ place.get().wrapping_mul(0xBF58_476D_1CE4_E5B9);
    let mixed = combined.rotate_left(29).wrapping_mul(0x94D0_49BB_1331_11EB);
    (mixed ^ (mixed >> 32)) as usize
}

const EMPTY_SLOT: u32 = u32::MAX;

/// Groups explored BFS coordinates by `(function_index, place)` so exact and
/// prefix-cycle lookups scan only coordinates sharing the same caller and root
/// rather than the entire interprocedural queue.
struct CoordinateBucketIndex {
    buckets: Vec<((usize, semantic_vocabulary::PlaceId), u32)>, // `(key, head_coordinate_index)` entries.
    slots: Vec<u32>, // Open-addressed power-of-two hash table (`EMPTY_SLOT` when empty); empty while inline.
    next_in_bucket: Vec<u32>, // Intrusive singly-linked list per coordinate index (`EMPTY_SLOT` terminates).
}

impl CoordinateBucketIndex {
    fn new(function_index: usize, place: semantic_vocabulary::PlaceId) -> Self {
        let _ = (function_index, place);
        Self {
            buckets: Vec::new(),
            slots: Vec::new(),
            next_in_bucket: Vec::new(),
        }
    }

    fn record(
        &mut self,
        coordinates: &[Coordinate],
        coordinate_index: usize,
        function_index: usize,
        place: semantic_vocabulary::PlaceId,
    ) {
        if self.slots.is_empty() {
            if coordinates.len() <= COORDINATE_BUCKET_INLINE_THRESHOLD {
                return;
            }
            self.promote(coordinates);
            return;
        }
        self.next_in_bucket.resize(coordinates.len(), EMPTY_SLOT);
        self.link_entry(coordinate_index, function_index, place);
    }

    fn promote(&mut self, coordinates: &[Coordinate]) {
        let capacity = coordinates
            .len()
            .saturating_mul(2)
            .max(COORDINATE_BUCKET_INLINE_THRESHOLD * 2)
            .next_power_of_two();
        self.slots = vec![EMPTY_SLOT; capacity];
        self.buckets.clear();
        self.next_in_bucket = vec![EMPTY_SLOT; coordinates.len()];
        for (coordinate_index, coordinate) in coordinates.iter().enumerate() {
            self.link_entry(
                coordinate_index,
                coordinate.function,
                coordinate.source.place,
            );
        }
    }

    fn rehash_buckets(&mut self, new_capacity: usize) {
        let mask = new_capacity - 1;
        let mut slots: Vec<u32> = vec![EMPTY_SLOT; new_capacity];
        for (bucket_index, &((function_index, place), _)) in self.buckets.iter().enumerate() {
            let bucket_slot =
                u32::try_from(bucket_index).expect("coordinate bucket table exceeded u32 limit");
            assert!(
                bucket_slot != EMPTY_SLOT,
                "coordinate bucket table exceeded u32 limit"
            );
            let mut slot_position = coordinate_bucket_hash(function_index, place) & mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = bucket_slot;
        }
        self.slots = slots;
    }

    fn link_entry(
        &mut self,
        coordinate_index: usize,
        function_index: usize,
        place: semantic_vocabulary::PlaceId,
    ) {
        let coord_slot =
            u32::try_from(coordinate_index).expect("coordinate index exceeded u32 limit");
        assert!(
            coord_slot != EMPTY_SLOT,
            "coordinate index exceeded u32 limit"
        );
        let key = (function_index, place);
        let mask = self.slots.len() - 1;
        let mut slot_position = coordinate_bucket_hash(function_index, place) & mask;
        loop {
            let entry_slot = self.slots[slot_position];
            if entry_slot == EMPTY_SLOT {
                let bucket_index = self.buckets.len();
                let bucket_slot = u32::try_from(bucket_index)
                    .expect("coordinate bucket table exceeded u32 limit");
                assert!(
                    bucket_slot != EMPTY_SLOT,
                    "coordinate bucket table exceeded u32 limit"
                );
                self.buckets.push((key, coord_slot));
                self.next_in_bucket[coordinate_index] = EMPTY_SLOT;
                if self.buckets.len().saturating_mul(4) >= self.slots.len().saturating_mul(3) {
                    self.rehash_buckets(self.slots.len().saturating_mul(2));
                } else {
                    self.slots[slot_position] = bucket_slot;
                }
                return;
            }
            let bucket_index = entry_slot as usize;
            if self.buckets[bucket_index].0 == key {
                let previous_head = self.buckets[bucket_index].1;
                self.next_in_bucket[coordinate_index] = previous_head;
                self.buckets[bucket_index].1 = coord_slot;
                return;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn bucket_head(&self, function_index: usize, place: semantic_vocabulary::PlaceId) -> u32 {
        let key = (function_index, place);
        let mask = self.slots.len() - 1;
        let mut slot_position = coordinate_bucket_hash(function_index, place) & mask;
        loop {
            let entry_slot = self.slots[slot_position];
            if entry_slot == EMPTY_SLOT {
                return EMPTY_SLOT;
            }
            let bucket_index = entry_slot as usize;
            if self.buckets[bucket_index].0 == key {
                return self.buckets[bucket_index].1;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn find_exact(
        &self,
        coordinates: &[Coordinate],
        function_index: usize,
        source: &terminal_psi::StructuralArgument,
    ) -> Option<usize> {
        if self.slots.is_empty() {
            return coordinates.iter().position(|previous| {
                previous.function == function_index
                    && terminal_semantics::same_descriptor_coordinate(&previous.source, source)
            });
        }
        let mut best: Option<usize> = None;
        let mut current = self.bucket_head(function_index, source.place);
        while current != EMPTY_SLOT {
            let coordinate_index = current as usize;
            let previous = &coordinates[coordinate_index];
            if terminal_semantics::same_descriptor_coordinate(&previous.source, source) {
                best = Some(best.map_or(coordinate_index, |prev| prev.min(coordinate_index)));
            }
            current = self.next_in_bucket[coordinate_index];
        }
        best
    }

    fn has_strict_prefix(
        &self,
        coordinates: &[Coordinate],
        function_index: usize,
        source: &terminal_psi::StructuralArgument,
    ) -> bool {
        if self.slots.is_empty() {
            return coordinates.iter().any(|previous| {
                previous.function == function_index
                    && previous.source.place == source.place
                    && source.path.len() > previous.source.path.len()
                    && source.path.starts_with(&previous.source.path)
            });
        }
        let mut current = self.bucket_head(function_index, source.place);
        while current != EMPTY_SLOT {
            let coordinate_index = current as usize;
            let previous = &coordinates[coordinate_index];
            if source.path.len() > previous.source.path.len()
                && source.path.starts_with(&previous.source.path)
            {
                return true;
            }
            current = self.next_in_bucket[coordinate_index];
        }
        false
    }
}

#[cfg(test)]
mod coordinate_bucket_tests {
    use super::{Coordinate, CoordinateBucketIndex};

    fn arg(place_raw: u64, fields: &[u32]) -> terminal_psi::StructuralArgument {
        terminal_psi::StructuralArgument {
            place: semantic_vocabulary::PlaceId::new(place_raw).unwrap(),
            access: terminal_psi::StructuralAccess::Owned,
            path: fields
                .iter()
                .map(|&field| {
                    terminal_psi::StructuralPathSegment::Field(terminal_psi::TerminalIdentityIndex(
                        field,
                    ))
                })
                .collect(),
        }
    }

    #[test]
    fn coordinate_bucket_index_finds_exact_and_prefix_entries_after_promotion() {
        let mut coordinates = vec![Coordinate {
            function: 0,
            source: arg(1, &[0]),
            backing: false,
        }];
        let mut index = CoordinateBucketIndex::new(0, coordinates[0].source.place);
        for step in 1usize..=24 {
            let source = arg(step as u64 + 1, &[1]);
            let place = source.place;
            let idx = coordinates.len();
            coordinates.push(Coordinate {
                function: step % 4,
                source,
                backing: false,
            });
            index.record(&coordinates, idx, step % 4, place);
        }
        assert!(!index.slots.is_empty());
        assert_eq!(index.find_exact(&coordinates, 0, &arg(1, &[0])), Some(0));
        assert_eq!(index.find_exact(&coordinates, 1, &arg(2, &[1])), Some(1));
        assert_eq!(index.find_exact(&coordinates, 2, &arg(2, &[1])), None);
        assert!(index.has_strict_prefix(&coordinates, 0, &arg(1, &[0, 2])));
        assert!(!index.has_strict_prefix(&coordinates, 0, &arg(1, &[0])));
        assert!(!index.has_strict_prefix(&coordinates, 1, &arg(1, &[0, 2])));
    }
}
