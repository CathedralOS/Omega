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

/// A concrete referent belongs to the actual input that reached one field,
/// even when separate returns of the same package close over different types.
#[derive(Clone, Default)]
pub(crate) struct ReturnedReferences(
    Vec<(Vec<StructuralPathSegment>, Vec<(Input, StructuralTypeId)>)>,
);

impl ReturnedReferences {
    pub(crate) fn referent(
        &self,
        field: &[StructuralPathSegment],
        parameter: usize,
        path: &[terminal_psi::ReferenceOriginProjection],
    ) -> Option<StructuralTypeId> {
        let entries = self.get(field)?;
        let cmp = |((p, pth), _): &(Input, StructuralTypeId)| {
            p.cmp(&parameter).then_with(|| pth.as_slice().cmp(path))
        };
        let first = entries.first()?;
        match cmp(first) {
            std::cmp::Ordering::Greater => return None,
            std::cmp::Ordering::Equal => return Some(first.1),
            std::cmp::Ordering::Less => {}
        }
        let last_index = entries.len() - 1;
        let last = &entries[last_index];
        match cmp(last) {
            std::cmp::Ordering::Less => return None,
            std::cmp::Ordering::Equal => return Some(last.1),
            std::cmp::Ordering::Greater => {}
        }
        if last_index <= 1 {
            return None;
        }
        let idx = entries[1..last_index].binary_search_by(cmp).ok()?;
        Some(entries[1 + idx].1)
    }

    fn get(&self, field: &[StructuralPathSegment]) -> Option<&[(Input, StructuralTypeId)]> {
        let first = self.0.first()?;
        match field.cmp(first.0.as_slice()) {
            std::cmp::Ordering::Less => return None,
            std::cmp::Ordering::Equal => return Some(&first.1),
            std::cmp::Ordering::Greater => {}
        }
        let last_index = self.0.len() - 1;
        let last = &self.0[last_index];
        match field.cmp(last.0.as_slice()) {
            std::cmp::Ordering::Greater => return None,
            std::cmp::Ordering::Equal => return Some(&last.1),
            std::cmp::Ordering::Less => {}
        }
        if last_index <= 1 {
            return None;
        }
        let idx = self.0[1..last_index]
            .binary_search_by(|(existing, _)| existing.as_slice().cmp(field))
            .ok()?;
        Some(&self.0[1 + idx].1)
    }

    fn insert(&mut self, field: Vec<StructuralPathSegment>, input: Input, ty: StructuralTypeId) {
        let field_pos = find_sorted_slot_by(&self.0, |(existing, _)| existing.cmp(&field));
        let entries = match field_pos {
            Ok(idx) => &mut self.0[idx].1,
            Err(idx) if idx == self.0.len() => {
                self.0.push((field, Vec::new()));
                &mut self.0[idx].1
            }
            Err(idx) => {
                self.0.insert(idx, (field, Vec::new()));
                &mut self.0[idx].1
            }
        };
        match find_sorted_slot_by(entries, |(existing, _)| existing.cmp(&input)) {
            Ok(idx) => entries[idx].1 = ty,
            Err(idx) if idx == entries.len() => entries.push((input, ty)),
            Err(idx) => entries.insert(idx, (input, ty)),
        }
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
