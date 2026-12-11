//! Preserve the public signature's lifetime membership before region erasure.
//! These groups describe all possible inputs, not the implementation's chosen
//! return. They establish neither backing nor a loan. Collection membership
//! uses the existing AllElements family path, never an unchecked source index.

use super::{Program, Region};
use crate::body::{BorrowedReferent, Signature, StorageShape, ValueType};
use semantic_vocabulary::{MachineId, StructuralTypeId};
use terminal_psi::{
    BoundaryLifetimeDependency, BoundaryReferenceDestination, BoundaryReferenceOutput,
    DeclaredResultLifetime, StructuralAccess, StructuralParameterDeclaration,
    StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape,
};

type Checked<T> = Result<T, &'static str>;

type Member = (Region, Vec<StructuralPathSegment>, StructuralAccess);
type Input = (Region, BoundaryLifetimeDependency);
type Substitution = [(
    crate::source_state::type_identity::LifetimeParameterIdentity,
    Region,
)];

impl Program<'_> {
    /// `None` preserves an unresolved frontier. In particular it is never a
    /// complete empty result contract for an opaque or rigid result type.
    pub(crate) fn declared_result_lifetimes(
        &self,
        machine: MachineId,
        signature: &Signature,
        types: &[StructuralTypeDeclaration],
    ) -> Checked<Option<Vec<DeclaredResultLifetime>>> {
        self.declared_result_lifetimes_with_mode(machine, signature, types, false)
    }

    /// A bodyless rigid requirement may return a sum combining a
    /// `BorrowingOpaque` case with a borrowed view or reference case (for
    /// example `ActivationPreparation`). The opaque case's hidden debt is
    /// tracked conservatively through `UnknownContents` against all incoming
    /// borrows, while sibling borrowed leaves still need their declared
    /// lifetime groups. A pure-opaque result with no borrowed leaves stays
    /// `None` rather than publishing an empty frontier.
    pub(crate) fn requirement_result_lifetimes(
        &self,
        machine: MachineId,
        signature: &Signature,
        types: &[StructuralTypeDeclaration],
    ) -> Checked<Option<Vec<DeclaredResultLifetime>>> {
        self.declared_result_lifetimes_with_mode(machine, signature, types, true)
    }

    fn declared_result_lifetimes_with_mode(
        &self,
        machine: MachineId,
        signature: &Signature,
        types: &[StructuralTypeDeclaration],
        allow_borrowing_opaque_result: bool,
    ) -> Checked<Option<Vec<DeclaredResultLifetime>>> {
        let Some(result) = signature.result else {
            return Ok(Some(Vec::new()));
        };
        let mut reader = Frontier {
            program: self,
            machine,
            types,
            active: Vec::new(),
            allow_borrowing_opaque: allow_borrowing_opaque_result,
            allow_rigid_non_reference: allow_borrowing_opaque_result,
            saw_borrowing_opaque: false,
        };
        let mut results = Vec::new();
        if !reader.value(result, &[], &mut Vec::new(), &mut results)? {
            return Ok(None);
        }
        if results.is_empty() {
            return Ok((!reader.saw_borrowing_opaque).then(Vec::new));
        }
        reader.allow_borrowing_opaque = false;
        let Some(inputs) = reader.inputs(signature)? else {
            return Ok(None);
        };
        let mut by_path: Vec<(Vec<StructuralPathSegment>, Vec<BoundaryLifetimeDependency>)> =
            Vec::new();
        for (region, path, _) in results {
            let key = region_key(region);
            let start = inputs.partition_point(|(known, _)| region_key(*known) < key);
            let end =
                start + inputs[start..].partition_point(|(known, _)| region_key(*known) <= key);
            let sources = inputs[start..end].iter().map(|(_, source)| source.clone());
            if let Some((_, existing)) = by_path.iter_mut().find(|(known, _)| *known == path) {
                existing.extend(sources);
            } else {
                by_path.push((path, sources.collect()));
            }
        }
        let mut groups: Vec<DeclaredResultLifetime> = Vec::new();
        for (path, mut sources) in by_path {
            if sources.len() > 1 {
                sources.sort_unstable();
                sources.dedup();
            }
            if let Some(group) = groups.iter_mut().find(|group| group.inputs == sources) {
                group.results.push(path);
            } else {
                groups.push(DeclaredResultLifetime {
                    inputs: sources,
                    results: vec![path],
                });
            }
        }
        for group in &mut groups {
            if group.results.len() > 1 {
                group.results.sort_unstable();
                group.results.dedup();
            }
        }
        if groups.len() > 1 {
            groups.sort_unstable();
        }
        Ok(Some(groups))
    }

    pub(crate) fn declared_reference_outputs(
        &self,
        machine: MachineId,
        signature: &Signature,
        types: &[StructuralTypeDeclaration],
        parameters: &[StructuralParameterDeclaration],
    ) -> Checked<Vec<BoundaryReferenceOutput>> {
        use terminal_semantics::descriptor_lifetimes::descriptor_path;
        use terminal_semantics::descriptor_results::DescriptorSlotKind;

        let mut outputs = Vec::new();
        for parameter in parameters {
            for kind in [DescriptorSlotKind::References, DescriptorSlotKind::Views] {
                let slots = kind
                    .writable_slots(
                        types,
                        parameter.place,
                        parameter.structural_type,
                        parameter.access,
                    )
                    .ok_or("boundary parameter has an unresolved writable descriptor frontier")?;
                for slot in slots {
                    let path = descriptor_path(types, parameter.structural_type, &slot.path)
                        .filter(|path| {
                            path.iter().all(|segment| {
                                matches!(
                                    segment,
                                    StructuralPathSegment::Field(_)
                                        | StructuralPathSegment::Case(_)
                                        | StructuralPathSegment::FixedIndex(_)
                                )
                            })
                        })
                        .ok_or("writable descriptor output has no exact storage path")?;
                    outputs.push((parameter.position, path));
                }
            }
        }
        if outputs.is_empty() {
            return Ok(Vec::new());
        }
        let mut reader = Frontier {
            program: self,
            machine,
            types,
            active: Vec::new(),
            allow_borrowing_opaque: false,
            allow_rigid_non_reference: false,
            saw_borrowing_opaque: false,
        };
        let inputs = reader
            .inputs(signature)?
            .ok_or("boundary output has an unresolved declared lifetime frontier")?;
        let mut stored = inputs
            .iter()
            .filter_map(|(region, input)| match input {
                BoundaryLifetimeDependency::Stored {
                    argument_index,
                    path,
                    ..
                } => Some(((*argument_index, path.as_slice()), *region)),
                _ => None,
            })
            .collect::<Vec<_>>();
        stored.sort_unstable_by_key(|(destination, _)| *destination);
        let mut declared = Vec::with_capacity(outputs.len());
        for (position, path) in outputs {
            let family = declared_storage_path(&path);
            let destination = (position, family.as_ref());
            let first = stored.partition_point(|(key, _)| *key < destination);
            let last = first + stored[first..].partition_point(|(key, _)| *key <= destination);
            let [(_, region)] = &stored[first..last] else {
                return Err("writable descriptor has no unique declared lifetime");
            };
            let formal = parameters
                .get(position as usize)
                .filter(|formal| formal.position == position)
                .ok_or("writable descriptor has no exact formal")?;
            let access =
                terminal_semantics::references::boundary_descriptor_access(types, formal, &path)
                    .ok_or("writable descriptor has no declared access")?;
            let key = region_key(*region);
            let start = inputs.partition_point(|(other, _)| region_key(*other) < key);
            let end =
                start + inputs[start..].partition_point(|(other, _)| region_key(*other) <= key);
            let dependencies =
                boundary_output_dependencies(types, parameters, &inputs[start..end])?;
            if dependencies.is_empty() {
                return Err("writable descriptor has no readable lifetime anchor");
            }
            declared.push(BoundaryReferenceOutput {
                destination: BoundaryReferenceDestination::Parameter(position),
                path,
                access,
                dependencies,
            });
        }
        if declared.len() > 1 {
            declared.sort_unstable();
        }
        Ok(declared)
    }
}

fn declared_storage_path(
    path: &[StructuralPathSegment],
) -> std::borrow::Cow<'_, [StructuralPathSegment]> {
    if !path
        .iter()
        .any(|segment| matches!(segment, StructuralPathSegment::FixedIndex(_)))
    {
        return std::borrow::Cow::Borrowed(path);
    }
    std::borrow::Cow::Owned(
        path.iter()
            .map(|segment| match segment {
                StructuralPathSegment::FixedIndex(_) => StructuralPathSegment::AllElements,
                segment => segment.clone(),
            })
            .collect(),
    )
}

fn boundary_output_dependencies(
    types: &[StructuralTypeDeclaration],
    parameters: &[StructuralParameterDeclaration],
    inputs: &[Input],
) -> Checked<Vec<BoundaryLifetimeDependency>> {
    use terminal_semantics::descriptor_lifetimes::descriptor_path;
    use terminal_semantics::references::boundary_lifetime_slots;

    let mut dependencies = Vec::new();
    for (_, input) in inputs {
        let BoundaryLifetimeDependency::Stored {
            argument_index,
            path,
            ..
        } = input
        else {
            dependencies.push(input.clone());
            continue;
        };
        let parameter = parameters
            .get(*argument_index as usize)
            .filter(|parameter| parameter.position == *argument_index)
            .ok_or("boundary output lifetime anchor has no exact formal")?;
        if parameter.access == StructuralAccess::WriteOnlyBorrow {
            continue;
        }
        for slot in boundary_lifetime_slots(types, parameter, path)? {
            let path = descriptor_path(types, parameter.structural_type, &slot.path)
                .ok_or("boundary output lifetime anchor has no exact descriptor path")?;
            let access =
                terminal_semantics::references::boundary_descriptor_access(types, parameter, &path)
                    .ok_or("boundary output lifetime anchor has no readable descriptor")?;
            dependencies.push(BoundaryLifetimeDependency::Stored {
                argument_index: *argument_index,
                path,
                access,
            });
        }
    }
    if dependencies.len() > 1 {
        dependencies.sort_unstable();
        dependencies.dedup();
    }
    Ok(dependencies)
}

fn region_key(region: Region) -> (u8, u64, u32, u32, usize) {
    match region {
        Region::Parameter(parameter) => (
            0,
            0,
            parameter.declaration.arena_index(),
            parameter.declaration.generation(),
            parameter.ordinal,
        ),
        Region::Fixed(index) => (1, 0, index, 0, 0),
        Region::Variable(index) => (2, 0, index, 0, 0),
        Region::Storage {
            machine,
            root: super::OwnedStorageRoot::Binding(root),
        } => (3, machine.get(), root.arena_index(), root.generation(), 0),
        Region::Storage {
            machine,
            root: super::OwnedStorageRoot::Temporary(occurrence),
        } => (
            4,
            machine.get(),
            occurrence.arena_index(),
            occurrence.generation(),
            0,
        ),
    }
}

struct Frontier<'program, 'typed> {
    program: &'program Program<'typed>,
    machine: MachineId,
    types: &'program [StructuralTypeDeclaration],
    active: Vec<StructuralTypeId>,
    allow_borrowing_opaque: bool,
    allow_rigid_non_reference: bool,
    saw_borrowing_opaque: bool,
}

impl Frontier<'_, '_> {
    fn inputs(&mut self, signature: &Signature) -> Checked<Option<Vec<Input>>> {
        let mut inputs = Vec::new();
        let mut lane = 0_u32;
        let mut path = Vec::new();
        let mut stored = Vec::new();
        for (position, parameter) in signature.parameters.iter().enumerate() {
            if !signature.is_place(position) {
                continue;
            }
            let mut slice_handled = false;
            if let Some(borrowed) = signature.borrowed(position) {
                let access = match borrowed.access {
                    language_core::ReferenceAccess::Shared => StructuralAccess::SharedBorrow,
                    language_core::ReferenceAccess::Mutable => StructuralAccess::MutableBorrow,
                    language_core::ReferenceAccess::WriteOnly => StructuralAccess::WriteOnlyBorrow,
                };
                match borrowed.referent {
                    BorrowedReferent::Value => {
                        let [region] = self.program.region_tuple(borrowed.regions) else {
                            return Err("borrowed formal has no single declared outer region");
                        };
                        let Some(region) = self.region(*region, &[])? else {
                            return Ok(None);
                        };
                        inputs.push((
                            region,
                            BoundaryLifetimeDependency::Referent {
                                argument_index: lane,
                                access,
                            },
                        ));
                    }
                    BorrowedReferent::Slice => {
                        let ValueType::Record(record, _, regions) = *parameter else {
                            return Err("borrowed slice formal lost its descriptor carrier");
                        };
                        let source = self
                            .program
                            .data_type(self.machine, record)
                            .map_err(|_| "borrowed slice formal has no prepared source type")?;
                        match &source.shape {
                            StorageShape::ByteSequence(
                                terminal_psi::ByteSequenceCarrier::BorrowedView { access: None }
                                | terminal_psi::ByteSequenceCarrier::BoundedView {
                                    access: None, ..
                                },
                            ) => {
                                let raw = self.program.region_tuple(regions);
                                let Some((&first, rest)) = raw.split_first() else {
                                    return Err(
                                        "borrowed slice formal has no declared outer region",
                                    );
                                };
                                let Some(outer) = self.region(first, &[])? else {
                                    return Ok(None);
                                };
                                if !rest.is_empty() {
                                    for &region in rest {
                                        if self.region(region, &[])?.is_none() {
                                            return Ok(None);
                                        }
                                    }
                                    return Ok(None);
                                }
                                inputs.push((
                                    outer,
                                    BoundaryLifetimeDependency::Referent {
                                        argument_index: lane,
                                        access,
                                    },
                                ));
                                slice_handled = true;
                            }
                            StorageShape::ElementView {
                                element,
                                access: None,
                                ..
                            } => {
                                let tuple = self
                                    .program
                                    .region_tuple(regions)
                                    .iter()
                                    .map(|region| self.region(*region, &[]))
                                    .collect::<Checked<Option<Vec<_>>>>()?;
                                let Some(tuple) = tuple else {
                                    return Ok(None);
                                };
                                let Some((outer, nested)) = tuple.split_first() else {
                                    return Err(
                                        "borrowed slice formal has no declared outer region",
                                    );
                                };
                                inputs.push((
                                    *outer,
                                    BoundaryLifetimeDependency::Referent {
                                        argument_index: lane,
                                        access,
                                    },
                                ));
                                stored.clear();
                                path.clear();
                                path.push(StructuralPathSegment::AllElements);
                                if !self.record(*element, nested, &[], &mut path, &mut stored)? {
                                    return Ok(None);
                                }
                                inputs.extend(stored.drain(..).map(|(region, path, access)| {
                                    (
                                        region,
                                        BoundaryLifetimeDependency::Stored {
                                            argument_index: lane,
                                            path,
                                            access,
                                        },
                                    )
                                }));
                                slice_handled = true;
                            }
                            StorageShape::ByteSequence(
                                terminal_psi::ByteSequenceCarrier::BorrowedView { access: Some(_) }
                                | terminal_psi::ByteSequenceCarrier::BoundedView {
                                    access: Some(_),
                                    ..
                                },
                            )
                            | StorageShape::ElementView {
                                access: Some(_), ..
                            } => {}
                            _ => return Ok(None),
                        }
                    }
                }
            }
            if !slice_handled {
                stored.clear();
                path.clear();
                if !self.value(*parameter, &[], &mut path, &mut stored)? {
                    return Ok(None);
                }
                inputs.extend(stored.drain(..).map(|(region, path, access)| {
                    (
                        region,
                        BoundaryLifetimeDependency::Stored {
                            argument_index: lane,
                            path,
                            access,
                        },
                    )
                }));
            }
            lane = lane
                .checked_add(1)
                .ok_or("reference input ordinal overflows")?;
        }
        // Sort once by source identity, then merge each result with its full
        // input set. There is no input × output expansion in the product.
        if inputs.len() > 1 {
            inputs.sort_unstable_by_key(|(region, _)| region_key(*region));
        }
        Ok(Some(inputs))
    }

    fn region(&self, mut region: Region, substitution: &Substitution) -> Checked<Option<Region>> {
        for _ in 0..=substitution.len() {
            region = self.program.resolved(region);
            let Region::Parameter(parameter) = region else {
                return Ok((!matches!(region, Region::Variable(_))).then_some(region));
            };
            let next = substitution
                .iter()
                .rev()
                .find(|(known, _)| *known == parameter)
                .map(|(_, value)| *value);
            match next {
                Some(next) if next != region => region = next,
                _ => return Ok(Some(region)),
            }
        }
        Err("declared reference regions contain a substitution cycle")
    }

    fn value(
        &mut self,
        value: ValueType,
        substitution: &Substitution,
        path: &mut Vec<StructuralPathSegment>,
        members: &mut Vec<Member>,
    ) -> Checked<bool> {
        match value {
            ValueType::Scalar(..) => Ok(true),
            ValueType::Rigid(_) => Ok(self.allow_rigid_non_reference),
            ValueType::Record(record, _, regions) => {
                let raw = self.program.region_tuple(regions);
                match raw {
                    [] => self.record(record, &[], substitution, path, members),
                    [only] => {
                        let Some(resolved) = self.region(*only, substitution)? else {
                            return Ok(false);
                        };
                        self.record(record, &[resolved], substitution, path, members)
                    }
                    _ => {
                        let tuple = raw
                            .iter()
                            .map(|region| self.region(*region, substitution))
                            .collect::<Checked<Option<Vec<_>>>>()?;
                        let Some(tuple) = tuple else {
                            return Ok(false);
                        };
                        self.record(record, &tuple, substitution, path, members)
                    }
                }
            }
        }
    }

    fn record(
        &mut self,
        record: StructuralTypeId,
        regions: &[Region],
        substitution: &Substitution,
        path: &mut Vec<StructuralPathSegment>,
        members: &mut Vec<Member>,
    ) -> Checked<bool> {
        if self.active.contains(&record) {
            return Ok(false);
        }
        let source = self
            .program
            .data_type(self.machine, record)
            .map_err(|_| "declared reference frontier has no prepared source type")?;
        let canonical = self
            .types
            .get((record.get() as usize).saturating_sub(1))
            .filter(|row| row.id == record)
            .or_else(|| self.types.iter().find(|row| row.id == record))
            .ok_or("declared reference frontier lost its canonical type")?;
        match &source.shape {
            StorageShape::TypeParameter(_) => return Ok(self.allow_rigid_non_reference),
            StorageShape::Reference { access, referent } => {
                let Some(region) = regions.first() else {
                    return Err("reference result has no declared outer region");
                };
                members.push((*region, path.clone(), *access));
                // An outer reference does not erase lifetimes carried inside
                // its referent. Retain that frontier too; a consumer unable to
                // account for these crossings must refuse the complete result.
                if regions.len() > 1 {
                    path.push(StructuralPathSegment::Referent);
                    let known =
                        self.record(*referent, &regions[1..], substitution, path, members)?;
                    path.pop();
                    return Ok(known);
                }
                return Ok(true);
            }
            StorageShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BorrowedView { access }
                | terminal_psi::ByteSequenceCarrier::BoundedView { access, .. },
            ) => {
                let (Some(region), Some(access)) = (regions.first(), access) else {
                    return Ok(false);
                };
                members.push((*region, path.clone(), *access));
                return Ok(true);
            }
            StorageShape::Opaque => return Ok(regions.is_empty()),
            // A lifetime on an opaque value bounds hidden contents. There is
            // no field here that a caller may dereference. The origin of the
            // debt must come from its producer, never from an empty frontier.
            StorageShape::BorrowingOpaque { lifetime_count } => {
                let declaration = self
                    .program
                    .source_declaration(self.machine, record)
                    .map_err(|_| "opaque occurrence has no source declaration")?;
                if self.program.own_regions(declaration).len() != lifetime_count.get() as usize {
                    return Err("opaque declaration has a different number of lifetime parameters");
                }
                // The public opaque shape counts the declaration's own binders.
                // Its occurrence also keeps regions supplied inside type arguments.
                let own = self
                    .program
                    .record_region_parameters(self.machine, record)
                    .map_err(|_| "opaque occurrence lost its supplied regions")?;
                super::record_lifetime_bindings(&own, regions)?;
                self.saw_borrowing_opaque = true;
                if self.allow_rigid_non_reference && !self.allow_borrowing_opaque {
                    for region in regions {
                        members.push((
                            *region,
                            path.clone(),
                            terminal_psi::StructuralAccess::MutableBorrow,
                        ));
                    }
                    return Ok(true);
                }
                return Ok(self.allow_borrowing_opaque);
            }
            StorageShape::AtomicCell(..)
            | StorageShape::PrimitiveScalar { .. }
            | StorageShape::ByteSequence(_) => return Ok(true),
            StorageShape::FixedArray { .. }
            | StorageShape::ElementView { .. }
            | StorageShape::Record(_)
            | StorageShape::Sum(_) => {}
        }
        self.active.push(record);
        let declaration = self
            .program
            .source_declaration(self.machine, record)
            .map_err(|_| "declared reference frontier has no source declaration")?;
        let bound: std::borrow::Cow<'_, Substitution> = if declaration.is_valid() {
            let own = self
                .program
                .record_region_parameters(self.machine, record)
                .map_err(|_| "declared reference frontier lost its record source")?;
            let extra = self
                .program
                .record_field_lifetime_bindings(record, &own, regions)?;
            if extra.is_empty() {
                std::borrow::Cow::Borrowed(substitution)
            } else {
                let mut merged = Vec::with_capacity(substitution.len() + extra.len());
                merged.extend_from_slice(substitution);
                merged.extend(extra);
                std::borrow::Cow::Owned(merged)
            }
        } else {
            std::borrow::Cow::Borrowed(substitution)
        };
        let members_before = members.len();
        let known = match &source.shape {
            StorageShape::FixedArray {
                element, length, ..
            } => {
                if length.literal() == Some(0) {
                    true
                } else {
                    path.push(StructuralPathSegment::AllElements);
                    let known = self.record(*element, regions, bound.as_ref(), path, members)?;
                    path.pop();
                    known
                }
            }
            StorageShape::ElementView {
                element, access, ..
            } => {
                let mut elements = regions;
                if let Some(access) = access {
                    let Some((region, nested)) = regions.split_first() else {
                        return Err("borrowed sequence has no declared outer region");
                    };
                    members.push((*region, path.clone(), *access));
                    elements = nested;
                }
                path.push(StructuralPathSegment::AllElements);
                let known = self.record(*element, elements, bound.as_ref(), path, members)?;
                path.pop();
                known
            }
            StorageShape::Record(fields) => {
                let StructuralTypeShape::Record {
                    fields: declared, ..
                } = &canonical.shape
                else {
                    return Err("reference frontier changed its record shape");
                };
                self.fields(fields, declared, bound.as_ref(), path, members)?
            }
            StorageShape::Sum(cases) => {
                let StructuralTypeShape::Sum { cases: declared } = &canonical.shape else {
                    return Err("reference frontier changed its sum shape");
                };
                if cases.len() != declared.len() {
                    return Err("reference frontier changed its case roster");
                }
                let mut known = true;
                for (source, canonical) in cases.iter().zip(declared) {
                    if source.id != canonical.id {
                        return Err("reference frontier changed a case identity");
                    }
                    path.push(StructuralPathSegment::Case(canonical.id));
                    known &= self.fields(
                        &source.fields,
                        &canonical.fields,
                        bound.as_ref(),
                        path,
                        members,
                    )?;
                    path.pop();
                }
                known
            }
            _ => unreachable!("leaf shapes returned above"),
        };
        if known && canonical.has_erased_lifetimes && declaration.is_valid() {
            let own_declared_count = self.program.own_regions(declaration).len();
            for &region in regions.iter().take(own_declared_count) {
                let already_carried = members[members_before..]
                    .iter()
                    .any(|(carried, _, _)| *carried == region);
                if !already_carried {
                    members.push((region, path.clone(), StructuralAccess::SharedBorrow));
                }
            }
        }
        self.active.pop();
        Ok(known)
    }

    fn fields(
        &mut self,
        source: &[crate::body::RecordField],
        canonical: &[terminal_psi::StructuralFieldDeclaration],
        substitution: &Substitution,
        path: &mut Vec<StructuralPathSegment>,
        members: &mut Vec<Member>,
    ) -> Checked<bool> {
        let mut known = true;
        if source.len() == canonical.len() {
            for (source, canonical) in source.iter().zip(canonical) {
                if canonical.relevance.is_erased() {
                    continue;
                }
                path.push(StructuralPathSegment::Field(canonical.identity));
                known &= self.value(source.value_type, substitution, path, members)?;
                path.pop();
            }
        } else {
            let relevant_count = canonical
                .iter()
                .filter(|field| !field.relevance.is_erased())
                .count();
            if source.len() != relevant_count {
                return Err("reference frontier changed its field roster");
            }
            for (source, canonical) in source.iter().zip(
                canonical
                    .iter()
                    .filter(|field| !field.relevance.is_erased()),
            ) {
                if source.id != canonical.id {
                    return Err("reference frontier changed its field roster");
                }
                path.push(StructuralPathSegment::Field(canonical.identity));
                known &= self.value(source.value_type, substitution, path, members)?;
                path.pop();
            }
        }
        Ok(known)
    }
}
