//! A closed package can return a reference borrowed from a concrete input.
//! Recover its referent from the initialized field that reaches the return.
use super::*;
use crate::descriptor_lifetimes::{DescriptorLocation, DescriptorPathSegment, DescriptorPosition};
use crate::descriptor_results::{
    DescriptorAnalysis, DescriptorResultSlot, DescriptorStoredOrigin, projected_stored_sources_in,
};
use crate::module_analyses::DescriptorRowView;
use crate::references::reference_origins::descriptor_regions::descriptor_input_origin_path;

type Input = (usize, Vec<terminal_psi::ReferenceOriginProjection>);

const RETURNED_REFERENCES_INLINE_LIMIT: usize = 16;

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

#[derive(Clone, Default)]
struct InputReferentTable {
    entries: Vec<(Input, StructuralTypeId)>,
    hashes: Vec<u64>,
    slots: Option<Box<[Option<usize>]>>,
}

impl InputReferentTable {
    fn as_slice(&self) -> &[(Input, StructuralTypeId)] {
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
                .zip(&self.hashes)
                .find(|(((entry_param, entry_steps), _), entry_hash)| {
                    **entry_hash == hash
                        && *entry_param == parameter
                        && entry_steps.as_slice() == origin_steps
                })
                .map(|(&(_, ty), _)| ty);
        };
        let mask = slots.len() - 1;
        let mut slot_position = (hash as usize) & mask;
        loop {
            let entry_index = slots[slot_position]?;
            if self.hashes[entry_index] == hash {
                let ((entry_param, entry_steps), ty) = &self.entries[entry_index];
                if *entry_param == parameter && entry_steps.as_slice() == origin_steps {
                    return Some(*ty);
                }
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn insert(&mut self, input: Input, ty: StructuralTypeId) {
        let hash = hash_input_key(input.0, &input.1);
        if self.slots.is_none() {
            if let Some(((_, existing_ty), _)) =
                self.entries
                    .iter_mut()
                    .zip(&self.hashes)
                    .find(|((entry_input, _), entry_hash)| {
                        **entry_hash == hash && *entry_input == input
                    })
            {
                *existing_ty = ty;
                return;
            }
            self.entries.push((input, ty));
            self.hashes.push(hash);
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
        let slots = self.slots.as_mut().expect("promoted slots exist");
        let mask = slots.len() - 1;
        let mut slot_position = (hash as usize) & mask;
        loop {
            match slots[slot_position] {
                Some(entry_index) => {
                    if self.hashes[entry_index] == hash && self.entries[entry_index].0 == input {
                        self.entries[entry_index].1 = ty;
                        return;
                    }
                    slot_position = (slot_position + 1) & mask;
                }
                None => {
                    let entry_index = self.entries.len();
                    self.entries.push((input, ty));
                    self.hashes.push(hash);
                    slots[slot_position] = Some(entry_index);
                    return;
                }
            }
        }
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![None; capacity].into_boxed_slice();
        let mask = capacity - 1;
        for (entry_index, &entry_hash) in self.hashes.iter().enumerate() {
            let mut slot_position = (entry_hash as usize) & mask;
            while slots[slot_position].is_some() {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = Some(entry_index);
        }
        self.slots = Some(slots);
    }
}

/// A concrete referent belongs to the actual input that reached one field,
/// even when separate returns of the same package close over different types.
#[derive(Clone, Default)]
pub(crate) struct ReturnedReferences {
    entries: Vec<(u64, Vec<StructuralPathSegment>, InputReferentTable)>,
    slots: Option<Box<[Option<usize>]>>,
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
            let entry_index = slots[slot_position]?;
            let (entry_hash, entry_field, table) = &self.entries[entry_index];
            if *entry_hash == hash && entry_field.as_slice() == field {
                return Some(table);
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn get(&self, field: &[StructuralPathSegment]) -> Option<&[(Input, StructuralTypeId)]> {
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
        let slots = self.slots.as_mut().expect("promoted slots exist");
        let mask = slots.len() - 1;
        let mut slot_position = (hash as usize) & mask;
        loop {
            match slots[slot_position] {
                Some(entry_index) => {
                    let (entry_hash, entry_field, table) = &mut self.entries[entry_index];
                    if *entry_hash == hash && *entry_field == field {
                        table.insert(input, ty);
                        return;
                    }
                    slot_position = (slot_position + 1) & mask;
                }
                None => {
                    let entry_index = self.entries.len();
                    let mut table = InputReferentTable::default();
                    table.insert(input, ty);
                    self.entries.push((hash, field, table));
                    slots[slot_position] = Some(entry_index);
                    return;
                }
            }
        }
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![None; capacity].into_boxed_slice();
        let mask = capacity - 1;
        for (entry_index, (entry_hash, _, _)) in self.entries.iter().enumerate() {
            let mut slot_position = (*entry_hash as usize) & mask;
            while slots[slot_position].is_some() {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = Some(entry_index);
        }
        self.slots = Some(slots);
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
        Ok(idx) => Ok(1 + idx),
        Err(idx) => Err(1 + idx),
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
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Lender {
    machine: MachineId,
    field: Vec<StructuralPathSegment>,
    input: Input,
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

fn lender_type(
    module: &TerminalModule,
    graph: DescriptorRowView<'_>,
    analysis: &mut DescriptorAnalysis<'_>,
    checked: &CheckedPackageSites,
    root: Lender,
) -> Option<StructuralTypeId> {
    let types = &module.types.structural_types;
    let mut requests = vec![root.clone()];
    let mut positions = vec![(root, 0usize)];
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
                        let index = match find_sorted_slot_by(&positions, |(existing, _)| {
                            existing.cmp(&child)
                        }) {
                            Ok(pos) => positions[pos].1,
                            Err(pos) => {
                                let idx = requests.len();
                                requests.push(child.clone());
                                if pos == positions.len() {
                                    positions.push((child, idx));
                                } else {
                                    positions.insert(pos, (child, idx));
                                }
                                idx
                            }
                        };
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
        for (index, op) in block.operations.iter().enumerate() {
            let Some(concrete) = checked
                .field_type(machine.id, op.id, member.field)
                .and_then(StructuralFieldType::as_structural)
            else {
                continue;
            };
            let Some(result) = op.result.structural() else {
                continue;
            };
            if result.structural_type != member.record
                || !matches!(op.kind, OperationKind::EstablishRecord { .. })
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
    if writes.len() > 1 && !writes.is_sorted_by_key(|(pos, _)| *pos) {
        writes.sort_unstable_by_key(|(pos, _)| *pos);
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
    for ((parameter, input), referent) in lenders {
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
    let mut visited: Vec<(DescriptorPosition, DescriptorLocation)> = Vec::new();
    while let Err(pos) = find_sorted_slot_by(&visited, |(p, loc)| {
        p.cmp(&at).then_with(|| loc.cmp(&location))
    }) {
        if pos == visited.len() {
            visited.push((at, location.clone()));
        } else {
            visited.insert(pos, (at, location.clone()));
        }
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
                if let Ok(idx) = find_sorted_slot_by(initializers, |(p, _)| p.cmp(&position)) {
                    let (stored, referent) = &initializers[idx].1;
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
}
