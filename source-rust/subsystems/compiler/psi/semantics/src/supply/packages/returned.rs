// Support file for `packages`: recovers concrete referent types for hidden
// references returned inside a closed package by resolving reaching
// initializers across direct calls.
use super::*;
use crate::descriptor_lifetimes::{DescriptorLocation, DescriptorPathSegment, DescriptorPosition};
use crate::descriptor_results::{
    DescriptorAnalysis, DescriptorResultSlot, DescriptorStoredOrigin, projected_stored_sources_in,
};
use crate::module_analyses::DescriptorRowView;
use crate::references::reference_origins::descriptor_regions::descriptor_input_origin_path;

type Input = (usize, Vec<terminal_psi::ReferenceOriginProjection>);

// :InlineHashTable
// Small tables (<= 16 entries) scan a flat `Vec` linearly to avoid allocating
// a hash index for the common 1-4 entry case, then promote to a power-of-two
// open-addressed `slots` table (with `EMPTY_SLOT = u32::MAX`) once they cross
// `RETURNED_REFERENCES_INLINE_LIMIT`.
const RETURNED_REFERENCES_INLINE_LIMIT: usize = 16;
const EMPTY_SLOT: u32 = u32::MAX;

fn hash_field_segments(field: &[StructuralPathSegment]) -> u64 {
    use std::hash::BuildHasher as _;
    arena::BuildIndexHasher.hash_one(field)
}

fn hash_input_key(
    parameter: usize,
    origin_steps: &[terminal_psi::ReferenceOriginProjection],
) -> u64 {
    use std::hash::BuildHasher as _;
    arena::BuildIndexHasher.hash_one((parameter, origin_steps))
}

// :InlineHashTable
#[derive(Clone, Default)]
struct InputReferentTable {
    entries: Vec<(u64, Input, StructuralTypeId)>, // `(hash, input, ty)` so rehashes never recompute path hashes.
    slots: Option<std::sync::Arc<[u32]>>,
}

impl InputReferentTable {
    fn as_slice(&self) -> &[(u64, Input, StructuralTypeId)] {
        &self.entries
    }

    fn get(
        &self,
        parameter: usize,
        origin_steps: &[terminal_psi::ReferenceOriginProjection],
    ) -> Option<StructuralTypeId> {
        let hash = hash_input_key(parameter, origin_steps);
        let Some(slots) = &self.slots else {
            return self
                .entries
                .iter()
                .find(|(entry_hash, (entry_param, entry_steps), _)| {
                    *entry_hash == hash
                        && *entry_param == parameter
                        && entry_steps.as_slice() == origin_steps
                })
                .map(|&(_, _, ty)| ty);
        };
        let mask = slots.len() - 1;
        let mut slot_position = (hash as usize) & mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == EMPTY_SLOT {
                return None;
            }
            let entry_index = slot_value as usize;
            let (entry_hash, (entry_param, entry_steps), ty) = &self.entries[entry_index];
            if *entry_hash == hash
                && *entry_param == parameter
                && entry_steps.as_slice() == origin_steps
            {
                return Some(*ty);
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn insert(&mut self, input: Input, ty: StructuralTypeId) {
        let hash = hash_input_key(input.0, &input.1);
        if self.slots.is_none() {
            if let Some((_, _, existing_ty)) = self
                .entries
                .iter_mut()
                .find(|(entry_hash, entry_input, _)| *entry_hash == hash && *entry_input == input)
            {
                *existing_ty = ty;
                return;
            }
            self.entries.push((hash, input, ty));
            if self.entries.len() > RETURNED_REFERENCES_INLINE_LIMIT {
                self.rebuild_slots((RETURNED_REFERENCES_INLINE_LIMIT * 2).next_power_of_two() * 2);
            }
            return;
        }
        if let Some(slots) = &self.slots
            && (self.entries.len() + 1) * 10 > slots.len() * 7
        {
            self.rebuild_slots(slots.len() * 2);
        }
        let slots_arc = self.slots.as_mut().expect("promoted slots exist");
        let capacity = slots_arc.len();
        let mask = capacity - 1;
        let mut slot_position = (hash as usize) & mask;
        loop {
            let slot_value = slots_arc[slot_position];
            if slot_value == EMPTY_SLOT {
                let entry_index = self.entries.len();
                self.entries.push((hash, input, ty));
                if let Some(slots) = std::sync::Arc::get_mut(slots_arc) {
                    slots[slot_position] = entry_index as u32;
                } else {
                    self.rebuild_slots(capacity);
                }
                return;
            }
            let entry_index = slot_value as usize;
            let (entry_hash, entry_input, entry_ty) = &mut self.entries[entry_index];
            if *entry_hash == hash && *entry_input == input {
                *entry_ty = ty;
                return;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![EMPTY_SLOT; capacity];
        let mask = capacity - 1;
        for (entry_index, &(entry_hash, _, _)) in self.entries.iter().enumerate() {
            let mut slot_position = (entry_hash as usize) & mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = entry_index as u32;
        }
        self.slots = Some(std::sync::Arc::from(slots));
    }
}

/// A concrete referent belongs to the actual input that reached one field,
/// even when separate returns of the same package close over different types.
// :InlineHashTable
#[derive(Clone, Default)]
pub(crate) struct ReturnedReferences {
    entries: Vec<(u64, Vec<StructuralPathSegment>, InputReferentTable)>,
    slots: Option<std::sync::Arc<[u32]>>,
}

impl ReturnedReferences {
    pub(crate) fn referent(
        &self,
        field: &[StructuralPathSegment],
        parameter: usize,
        path: &[terminal_psi::ReferenceOriginProjection],
    ) -> Option<StructuralTypeId> {
        self.field_table(field)?.get(parameter, path)
    }

    fn field_table(&self, field: &[StructuralPathSegment]) -> Option<&InputReferentTable> {
        let hash = hash_field_segments(field);
        let Some(slots) = &self.slots else {
            return self
                .entries
                .iter()
                .find(|(entry_hash, entry_field, _)| {
                    *entry_hash == hash && entry_field.as_slice() == field
                })
                .map(|(_, _, table)| table);
        };
        let mask = slots.len() - 1;
        let mut slot_position = (hash as usize) & mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == EMPTY_SLOT {
                return None;
            }
            let (entry_hash, entry_field, table) = &self.entries[slot_value as usize];
            if *entry_hash == hash && entry_field.as_slice() == field {
                return Some(table);
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn get(&self, field: &[StructuralPathSegment]) -> Option<&[(u64, Input, StructuralTypeId)]> {
        self.field_table(field).map(InputReferentTable::as_slice)
    }

    fn insert(&mut self, field: Vec<StructuralPathSegment>, input: Input, ty: StructuralTypeId) {
        let hash = hash_field_segments(&field);
        if self.slots.is_none() {
            if let Some((_, _, table)) = self
                .entries
                .iter_mut()
                .find(|(entry_hash, entry_field, _)| *entry_hash == hash && *entry_field == field)
            {
                table.insert(input, ty);
                return;
            }
            let mut table = InputReferentTable::default();
            table.insert(input, ty);
            self.entries.push((hash, field, table));
            if self.entries.len() > RETURNED_REFERENCES_INLINE_LIMIT {
                self.rebuild_slots((RETURNED_REFERENCES_INLINE_LIMIT * 2).next_power_of_two() * 2);
            }
            return;
        }
        if let Some(slots) = &self.slots
            && (self.entries.len() + 1) * 10 > slots.len() * 7
        {
            self.rebuild_slots(slots.len() * 2);
        }
        let slots_arc = self.slots.as_mut().expect("promoted slots exist");
        let capacity = slots_arc.len();
        let mask = capacity - 1;
        let mut slot_position = (hash as usize) & mask;
        loop {
            let slot_value = slots_arc[slot_position];
            if slot_value == EMPTY_SLOT {
                let entry_index = self.entries.len();
                let mut table = InputReferentTable::default();
                table.insert(input, ty);
                self.entries.push((hash, field, table));
                if let Some(slots) = std::sync::Arc::get_mut(slots_arc) {
                    slots[slot_position] = entry_index as u32;
                } else {
                    self.rebuild_slots(capacity);
                }
                return;
            }
            let (entry_hash, entry_field, table) = &mut self.entries[slot_value as usize];
            if *entry_hash == hash && *entry_field == field {
                table.insert(input, ty);
                return;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![EMPTY_SLOT; capacity];
        let mask = capacity - 1;
        for (entry_index, (entry_hash, _, _)) in self.entries.iter().enumerate() {
            let mut slot_position = (*entry_hash as usize) & mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = entry_index as u32;
        }
        self.slots = Some(std::sync::Arc::from(slots));
    }
}

fn find_sorted_slot_by<T>(
    sorted: &[T],
    cmp: impl Fn(&T) -> std::cmp::Ordering,
) -> Result<usize, usize> {
    let Some(last) = sorted.last() else {
        return Err(0);
    };
    let last_index = sorted.len() - 1;
    match cmp(last) {
        std::cmp::Ordering::Less => return Err(sorted.len()),
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Greater => {}
    }
    match cmp(&sorted[0]) {
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Less => {}
    }
    if last_index <= 1 {
        return Err(1);
    }
    match sorted[1..last_index].binary_search_by(cmp) {
        Ok(entry_index) => Ok(1 + entry_index),
        Err(entry_index) => Err(1 + entry_index),
    }
}

pub(crate) fn returned_referents(
    module: &TerminalModule,
    id: MachineId,
    graph: DescriptorRowView<'_>,
    analysis: &mut DescriptorAnalysis<'_>,
    slots: &[DescriptorResultSlot],
) -> ReturnedReferences {
    let mut referents = ReturnedReferences::default();
    if module.execution.packages.schemas.is_empty() {
        return referents;
    }
    let Some(machine) = module.machine(id) else {
        return referents;
    };
    let Some(result) = machine.result.structural() else {
        return referents;
    };
    let types = &module.types.structural_types;
    let checked = std::cell::OnceCell::new();
    for slot in slots {
        let Some(path) = analysis
            .type_index()
            .descriptor_path(result.structural_type, &slot.path)
        else {
            continue;
        };
        if fields::hidden_reference_field_indexed(
            module,
            analysis.type_index(),
            result.structural_type,
            &path,
        )
        .is_none()
        {
            continue;
        }
        let Some(checked) = checked
            .get_or_init(|| check_package_sites(module).ok())
            .as_ref()
        else {
            break;
        };
        for origin in &slot.origins {
            let Ok(input) =
                descriptor_input_origin_path(types, &machine.structural_parameters, origin)
            else {
                continue;
            };
            let request = Lender {
                machine: id,
                field: path.clone(),
                input: input.clone(),
            };
            if let Some(ty) = lender_type(module, graph, analysis, checked, request) {
                referents.insert(path.clone(), input, ty);
            }
        }
    }
    referents
}

/// Each dependency is a returned field of a particular callee and the
/// formal lender whose actual argument reached the current return.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Lender {
    machine: MachineId,
    field: Vec<StructuralPathSegment>,
    input: Input,
}

// :InlineHashTable
#[derive(Default)]
struct LenderInterner {
    entries: Vec<(u64, Lender)>,
    slots: Option<std::sync::Arc<[u32]>>,
}

impl LenderInterner {
    fn key_hash(lender: &Lender) -> u64 {
        use std::hash::BuildHasher as _;
        arena::BuildIndexHasher.hash_one(lender)
    }

    fn place_slot(slots: &mut [u32], hash: u64, entry_index: usize) {
        let mask = slots.len() - 1;
        let mut slot_position = (hash as usize) & mask;
        while slots[slot_position] != EMPTY_SLOT {
            slot_position = (slot_position + 1) & mask;
        }
        slots[slot_position] = entry_index as u32;
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![EMPTY_SLOT; capacity];
        for (entry_index, &(hash, _)) in self.entries.iter().enumerate() {
            Self::place_slot(&mut slots, hash, entry_index);
        }
        self.slots = Some(std::sync::Arc::from(slots));
    }

    fn get(&self, entry_index: usize) -> Option<&Lender> {
        self.entries.get(entry_index).map(|(_, lender)| lender)
    }

    fn intern(&mut self, lender: Lender) -> usize {
        let hash = Self::key_hash(&lender);
        let Some(slots) = &self.slots else {
            if let Some((entry_index, _)) =
                self.entries
                    .iter()
                    .enumerate()
                    .find(|(_, (existing_hash, existing))| {
                        *existing_hash == hash && *existing == lender
                    })
            {
                return entry_index;
            }
            let entry_index = self.entries.len();
            self.entries.push((hash, lender));
            if self.entries.len() > RETURNED_REFERENCES_INLINE_LIMIT {
                self.rebuild_slots((RETURNED_REFERENCES_INLINE_LIMIT * 2).next_power_of_two() * 2);
            }
            return entry_index;
        };
        let mask = slots.len() - 1;
        let mut slot_position = (hash as usize) & mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == EMPTY_SLOT {
                break;
            }
            let entry_index = slot_value as usize;
            let (existing_hash, existing) = &self.entries[entry_index];
            if *existing_hash == hash && *existing == lender {
                return entry_index;
            }
            slot_position = (slot_position + 1) & mask;
        }
        let entry_index = self.entries.len();
        self.entries.push((hash, lender));
        if self.entries.len().saturating_mul(4) >= slots.len().saturating_mul(3) {
            let new_capacity = slots.len().saturating_mul(2);
            self.rebuild_slots(new_capacity);
        } else if let Some(slots) = &mut self.slots {
            std::sync::Arc::get_mut(slots).expect("LenderInterner slots uniquely owned")
                [slot_position] = entry_index as u32;
        }
        entry_index
    }
}

// :InlineHashTable
#[derive(Default)]
struct SeenReachingStates {
    entries: Vec<(u64, DescriptorPosition, DescriptorLocation)>,
    slots: Option<std::sync::Arc<[u32]>>,
}

impl SeenReachingStates {
    fn key_hash(position: DescriptorPosition, location: &DescriptorLocation) -> u64 {
        use std::hash::BuildHasher as _;
        arena::BuildIndexHasher.hash_one((position, location))
    }

    fn place_slot(slots: &mut [u32], hash: u64, entry_index: usize) {
        let mask = slots.len() - 1;
        let mut slot_position = (hash as usize) & mask;
        while slots[slot_position] != EMPTY_SLOT {
            slot_position = (slot_position + 1) & mask;
        }
        slots[slot_position] = entry_index as u32;
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![EMPTY_SLOT; capacity];
        for (entry_index, &(hash, _, _)) in self.entries.iter().enumerate() {
            Self::place_slot(&mut slots, hash, entry_index);
        }
        self.slots = Some(std::sync::Arc::from(slots));
    }

    fn insert(&mut self, position: DescriptorPosition, location: &DescriptorLocation) -> bool {
        let hash = Self::key_hash(position, location);
        let Some(slots) = &self.slots else {
            if self
                .entries
                .iter()
                .any(|(existing_hash, existing_pos, existing_loc)| {
                    *existing_hash == hash && *existing_pos == position && existing_loc == location
                })
            {
                return false;
            }
            self.entries.push((hash, position, location.clone()));
            if self.entries.len() > RETURNED_REFERENCES_INLINE_LIMIT {
                self.rebuild_slots((RETURNED_REFERENCES_INLINE_LIMIT * 2).next_power_of_two() * 2);
            }
            return true;
        };
        let mask = slots.len() - 1;
        let mut slot_position = (hash as usize) & mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == EMPTY_SLOT {
                break;
            }
            let entry_index = slot_value as usize;
            let (existing_hash, existing_pos, existing_loc) = &self.entries[entry_index];
            if *existing_hash == hash && *existing_pos == position && existing_loc == location {
                return false;
            }
            slot_position = (slot_position + 1) & mask;
        }
        let entry_index = self.entries.len();
        self.entries.push((hash, position, location.clone()));
        if self.entries.len().saturating_mul(4) >= slots.len().saturating_mul(3) {
            let new_capacity = slots.len().saturating_mul(2);
            self.rebuild_slots(new_capacity);
        } else if let Some(slots) = &mut self.slots {
            std::sync::Arc::get_mut(slots).expect("SeenReachingStates slots uniquely owned")
                [slot_position] = entry_index as u32;
        }
        true
    }
}

impl Lender {
    fn is_among(
        &self,
        module: &TerminalModule,
        machine: &TerminalMachine,
        origins: &[DescriptorStoredOrigin],
    ) -> bool {
        origins.iter().any(|origin| {
            descriptor_input_origin_path(
                &module.types.structural_types,
                &machine.structural_parameters,
                origin,
            )
            .is_ok_and(|input| input == self.input)
        })
    }

    /// Substitute each callee lender separately. A branch choosing Socket
    /// cannot establish File for a different input of the caller.
    fn forwarded_lenders(
        &self,
        module: &TerminalModule,
        analysis: &mut DescriptorAnalysis<'_>,
        position: DescriptorPosition,
        callee: MachineId,
        suffix: &[DescriptorPathSegment],
    ) -> Option<Vec<Self>> {
        let caller = module.machine(self.machine)?;
        let callee = module.machine(callee)?;
        let types = &module.types.structural_types;
        let field = analysis
            .type_index()
            .descriptor_path(callee.result.structural()?.structural_type, suffix)?;
        let mut lenders = Vec::new();
        for (formal, actuals) in analysis.forwarded_origins(caller.id, position, suffix)? {
            if self.is_among(module, caller, &actuals) {
                let input =
                    descriptor_input_origin_path(types, &callee.structural_parameters, &formal)
                        .ok()?;
                lenders.push(Self {
                    machine: callee.id,
                    field: field.clone(),
                    input,
                });
            }
        }
        (!lenders.is_empty()).then_some(lenders)
    }
}

// Solve the recursive lender-dependency graph via `graphs::reach::resolve` so
// cycles through direct calls converge, then accept only when every reaching
// path agrees on a single concrete referent type.
fn lender_type(
    module: &TerminalModule,
    graph: DescriptorRowView<'_>,
    analysis: &mut DescriptorAnalysis<'_>,
    checked: &CheckedPackageSites,
    root: Lender,
) -> Option<StructuralTypeId> {
    let types = &module.types.structural_types;
    let mut requests = LenderInterner::default();
    requests.intern(root);
    let mut rows = Vec::new();
    while let Some(request) = requests.get(rows.len()).cloned() {
        let machine = module.machine(request.machine)?;
        let result = machine.result.structural()?.structural_type;
        let initializers = {
            let type_index = analysis.type_index();
            let member =
                fields::hidden_reference_field_indexed(module, type_index, result, &request.field)?;
            field_initializers(module, type_index, machine, checked, &member)
        };
        let row = graph.find(machine.id)?;
        let mut fixed = Vec::new();
        let mut dependencies = Vec::new();
        for (at, returned) in row.returns.as_ref()? {
            let location = analysis.type_index().descriptor_location(
                returned.root,
                result,
                &request.field,
                None,
            )?;
            let inputs = analysis.returned_origins(machine.id, *at, &location)?;
            if !request.is_among(module, machine, &inputs) {
                continue;
            }
            match reaching_source(
                types,
                machine.id,
                graph,
                analysis,
                &initializers,
                *at,
                location,
            )? {
                Source::Initializer(ty) => fixed.push(ty),
                Source::Call(position, suffix) => {
                    let callee = row.direct_call(position)?.callee()?;
                    for child in
                        request.forwarded_lenders(module, analysis, position, callee, &suffix)?
                    {
                        let index = requests.intern(child);
                        dependencies.push(Some(index));
                    }
                }
                Source::Transfer(..) => return None,
            }
        }
        if fixed.is_empty() && dependencies.is_empty() {
            return None;
        }
        rows.push(graphs::reach::ReachRow {
            fixed,
            dependencies,
        });
    }
    let resolved = graphs::reach::resolve(rows).ok()?;
    let [ty] = resolved.first()?.as_slice() else {
        return None;
    };
    Some(*ty)
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Source {
    Initializer(StructuralTypeId),
    Transfer(DescriptorPosition, DescriptorLocation),
    Call(DescriptorPosition, Vec<DescriptorPathSegment>),
}

type Initializers = Vec<(DescriptorPosition, (DescriptorLocation, StructuralTypeId))>;

fn field_initializers(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    checked: &CheckedPackageSites,
    member: &fields::HiddenReferenceField<'_>,
) -> Initializers {
    let mut writes = Initializers::new();
    let Ok(declaration) = fields(module, member.record) else {
        return writes;
    };
    let Some(field) = declaration.iter().find(|field| field.id == member.field) else {
        return writes;
    };
    let mut path = vec![StructuralPathSegment::Field(field.identity)];
    path.extend_from_slice(member.path);
    for block in &machine.blocks {
        for (index, operation) in block.operations.iter().enumerate() {
            let Some(concrete) = checked
                .field_type(machine.id, operation.id, member.field)
                .and_then(StructuralFieldType::as_structural)
            else {
                continue;
            };
            let Some(result) = operation.result.structural() else {
                continue;
            };
            if result.structural_type != member.record
                || !matches!(operation.kind, OperationKind::EstablishRecord { .. })
            {
                continue;
            }
            let Some(reference) = crate::inline_descriptor_type(type_index, concrete, member.path)
            else {
                continue;
            };
            if let StructuralTypeShape::Reference { referent, access } = reference.shape
                && access == member.access
                && let Some(stored) =
                    type_index.descriptor_location(result.place, member.record, &path, None)
                && let Ok(index) = u32::try_from(index)
            {
                writes.push(((block.id, index), (stored, referent)));
            }
        }
    }
    if writes.len() > 1 && !writes.is_sorted_by_key(|(position, _)| *position) {
        writes.sort_unstable_by_key(|(position, _)| *position);
    }
    writes
}

/// Follow the actual value into this caller slot, then substitute the checked
/// return field's formal lenders with the arguments of that particular call.
pub(super) fn local_result_homes(
    module: &TerminalModule,
    caller: &TerminalMachine,
    graph: DescriptorRowView<'_>,
    analysis: &mut DescriptorAnalysis<'_>,
    at: DescriptorPosition,
    slot: &DescriptorLocation,
) -> Option<Vec<(semantic_vocabulary::PlaceId, Vec<StructuralPathSegment>)>> {
    let types = &module.types.structural_types;
    let empty_initializers = Initializers::new();
    let Source::Call(position, suffix) = reaching_source(
        types,
        caller.id,
        graph,
        analysis,
        &empty_initializers,
        at,
        slot.clone(),
    )?
    else {
        return None;
    };
    let operation = caller
        .block(&position.0)?
        .operations
        .get(usize::try_from(position.1).ok()?)?;
    let invocation = operation.declared_invocation()?;
    let terminal_psi::TargetMachineCallable::Machine(callee) = invocation.callee else {
        return None;
    };
    let result = operation.result.structural()?;
    let field = analysis
        .type_index()
        .descriptor_path(result.structural_type, &suffix)?;
    let contents = analysis.result_contents(module, callee)?;
    let lenders = contents.package_referents.get(&field)?;
    let mut actual_homes = Vec::new();
    for (_, (parameter, input), referent) in lenders {
        let argument = invocation.structural_arguments.get(*parameter)?;
        let mut path = argument.path.clone();
        for projection in input {
            let terminal_psi::ReferenceOriginProjection::Exact(segment) = projection else {
                return None;
            };
            path.push(segment.clone());
        }
        if path.iter().any(|segment| segment.runtime_index().is_some()) {
            return None;
        }
        let argument_slot = analysis.type_index().descriptor_location(
            argument.place,
            caller.structural_place_type(argument.place)?,
            &path,
            None,
        )?;
        for origin in analysis
            .captured_storage_family(caller.id, position, &argument_slot)
            .ok()?
        {
            let crate::descriptor_results::DescriptorCallOrigin::Argument { source, projection } =
                origin
            else {
                return None;
            };
            let path = projection.captured_storage_path()?;
            if path.iter().any(|segment| segment.runtime_index().is_some()) {
                return None;
            }
            let ty = caller.structural_place_type(source)?;
            if crate::runtime_structural_path_tip(analysis.type_index(), ty, &path)?.id != *referent
            {
                return None;
            }
            actual_homes.push((source, path));
        }
    }
    if actual_homes.len() > 1 {
        if !actual_homes.is_sorted() {
            actual_homes.sort_unstable();
        }
        actual_homes.dedup();
    }
    let homes = analysis.local_reference_homes(caller.id, at, slot)?;
    homes
        .iter()
        .all(|home| find_sorted_slot_by(&actual_homes, |existing| existing.cmp(home)).is_ok())
        .then_some(homes)
}

fn reaching_source(
    types: &[terminal_psi::StructuralTypeDeclaration],
    machine: MachineId,
    graph: DescriptorRowView<'_>,
    analysis: &mut DescriptorAnalysis<'_>,
    initializers: &Initializers,
    mut at: DescriptorPosition,
    mut location: DescriptorLocation,
) -> Option<Source> {
    let row = graph.find(machine)?;
    let mut visited = SeenReachingStates::default();
    while visited.insert(at, &location) {
        let sources = projected_stored_sources_in(
            types,
            graph,
            analysis,
            machine,
            at,
            &location,
            |position| {
                let Some(step) = row.flow.get(&position) else {
                    return Vec::new();
                };
                if let Ok(initializer_index) =
                    find_sorted_slot_by(initializers, |(candidate_position, _)| {
                        candidate_position.cmp(&position)
                    })
                {
                    let (stored, referent) = &initializers[initializer_index].1;
                    return vec![(stored.clone(), Source::Initializer(*referent))];
                }
                if let Some(call) = row.direct_call(position)
                    && let Some(destination) = &call.result
                {
                    return vec![(destination.clone(), Source::Call(position, Vec::new()))];
                }
                step.value_transfers
                    .iter()
                    .map(|(from, to)| (to.clone(), Source::Transfer(position, from.clone())))
                    .collect()
            },
            |source, suffix| match source {
                Source::Initializer(_) => suffix.is_empty().then_some(source),
                Source::Call(position, _) => Some(Source::Call(position, suffix.to_vec())),
                Source::Transfer(position, mut input) => {
                    input.path.extend_from_slice(suffix);
                    Some(Source::Transfer(position, input))
                }
            },
        )?;
        let [source] = sources.as_slice() else {
            return None;
        };
        match source {
            Source::Initializer(_) | Source::Call(..) => return Some(source.clone()),
            Source::Transfer(position, input) => {
                at = *position;
                location = input.clone();
            }
        }
    }
    None
}

#[cfg(test)]
mod returned_references_tests {
    use super::ReturnedReferences;
    use semantic_vocabulary::StructuralTypeId;
    use terminal_psi::{ReferenceOriginProjection, StructuralPathSegment};

    #[test]
    fn returned_references_promotes_and_updates_in_place() {
        let mut table = ReturnedReferences::default();
        for step in (1..=24u64).rev() {
            let field = vec![StructuralPathSegment::FixedIndex(step)];
            let origin = vec![ReferenceOriginProjection::Exact(
                StructuralPathSegment::FixedIndex(step * 3),
            )];
            table.insert(
                field,
                ((step % 4) as usize, origin),
                StructuralTypeId::new(step + 100).unwrap(),
            );
        }
        assert!(table.slots.is_some());
        let shared_field = vec![StructuralPathSegment::FixedIndex(9)];
        for extra in 1..=24u64 {
            let origin = vec![ReferenceOriginProjection::Exact(
                StructuralPathSegment::FixedIndex(extra * 5),
            )];
            table.insert(
                shared_field.clone(),
                (1, origin),
                StructuralTypeId::new(extra + 200).unwrap(),
            );
        }
        let query_origin = [ReferenceOriginProjection::Exact(
            StructuralPathSegment::FixedIndex(27),
        )];
        assert_eq!(
            table.referent(&shared_field, 1, &query_origin),
            Some(StructuralTypeId::new(109).unwrap())
        );
        table.insert(
            shared_field.clone(),
            (1, query_origin.to_vec()),
            StructuralTypeId::new(999).unwrap(),
        );
        assert_eq!(
            table.referent(&shared_field, 1, &query_origin),
            Some(StructuralTypeId::new(999).unwrap())
        );
        assert_eq!(table.get(&shared_field).map(<[_]>::len), Some(25));
        assert!(table.field_table(&shared_field).unwrap().slots.is_some());
        assert_eq!(table.referent(&shared_field, 2, &query_origin), None);
    }

    #[test]
    fn lender_interner_and_seen_reaching_states_promote_past_inline_threshold() {
        use super::{DescriptorLocation, Lender, LenderInterner, SeenReachingStates};
        use semantic_vocabulary::{BlockId, MachineId, PlaceId};

        let mut interner = LenderInterner::default();
        let make_lender = |step: u64| Lender {
            machine: MachineId::new(step).unwrap(),
            field: vec![StructuralPathSegment::FixedIndex(step)],
            input: ((step % 3) as usize, Vec::new()),
        };
        for step in (1u64..=16u64).rev() {
            let idx = interner.intern(make_lender(step));
            assert_eq!(interner.intern(make_lender(step)), idx);
        }
        assert!(interner.slots.is_none());
        for step in (17u64..=36u64).rev() {
            let idx = interner.intern(make_lender(step));
            assert_eq!(interner.intern(make_lender(step)), idx);
        }
        assert!(interner.slots.is_some());
        assert_eq!(interner.entries.len(), 36);
        for step in 1u64..=36u64 {
            let idx = interner.intern(make_lender(step));
            assert!(interner.get(idx) == Some(&make_lender(step)));
        }

        let mut seen = SeenReachingStates::default();
        let block = BlockId::new(1).unwrap();
        for step in (1u64..=36u64).rev() {
            let loc = DescriptorLocation {
                root: PlaceId::new(step).unwrap(),
                path: Vec::new(),
            };
            assert!(seen.insert((block, step as u32), &loc));
            assert!(!seen.insert((block, step as u32), &loc));
        }
        assert!(seen.slots.is_some());
        assert_eq!(seen.entries.len(), 36);
    }
}
