// Bounds the writable storage footprint of direct calls that borrow local
// package records and data-only numeric views, shared by both Terminal and
// pre-Terminal callable-value projections (`callable_values` submodule).

use super::*;
use crate::descriptor_lifetimes::StructuralTypeIndex;
use crate::descriptor_results::DescriptorContentsQuery;
use crate::{SharedMutation, shared_mutation_indexed};
use semantic_vocabulary::CanonicalStructuralPathSegment as FieldPath;
use terminal_psi::{StructuralPathSegment as Step, StructuralTypeShape};

/// A data-only lender can vary in value or layout without containing
/// another address. A reference, a native address, a view, or unknown
/// storage would need its own account.
pub(super) fn numeric_storage_indexed(
    types: &StructuralTypeIndex<'_>,
    id: StructuralTypeId,
) -> bool {
    fn plain(scalar: ScalarType) -> bool {
        match scalar {
            ScalarType::BooleanBits(_) | ScalarType::IeeeFloat(_) => true,
            ScalarType::Integer(integer) => !integer.is_address(),
            ScalarType::UnsizedBoolean | ScalarType::Callable(_) => false,
        }
    }
    match types.find(id).map(|ty| &ty.shape) {
        Some(StructuralTypeShape::PrimitiveScalar(scalar)) => plain(*scalar),
        Some(StructuralTypeShape::Record { fields, .. }) => fields.iter().all(|field| {
            field.relevance.is_erased() || field.field_type.scalar_type().is_some_and(plain)
        }),
        _ => false,
    }
}

#[cfg(test)]
pub(super) fn numeric_storage(types: &[StructuralTypeDeclaration], id: StructuralTypeId) -> bool {
    numeric_storage_indexed(&StructuralTypeIndex::new(types), id)
}

pub(super) fn closed_callback(envelope: &terminal_psi::TerminalCallableEnvelope) -> bool {
    envelope.service_reach.is_empty()
        && envelope.invocations.is_empty()
        && !envelope.suspends
        && !envelope.blocks
}

pub(super) fn parameter_place_set(flow: &DescriptorMachine) -> arena::IdSet<PlaceId> {
    let mut set = arena::IdSet::new();
    for row in &flow.places {
        if matches!(row.definition, DescriptorDefinition::Parameter { .. }) {
            set.insert(row.place);
        }
    }
    set
}

pub(super) struct BorrowedCallFrame<'a> {
    pub types: &'a StructuralTypeIndex<'a>,
    pub catalog: &'a TerminalCallableCatalog,
    pub flow: &'a DescriptorMachine,
    pub parameter_places: &'a arena::IdSet<PlaceId>, // Parameters of `flow`; excluded as local-only view backings.
    pub at: DescriptorPosition, // Call site where reference homes and storage origins are cut.
}

// Whole records only need a borrowed field step. Projected arguments
// share one scratch path for the duration of the call.
fn package_field_path<'path>(
    prefix: &[Step],
    field: &'path Step,
    scratch: &'path mut Vec<Step>,
) -> &'path [Step] {
    if prefix.is_empty() {
        return std::slice::from_ref(field);
    }
    scratch.clear();
    scratch.reserve(prefix.len() + 1);
    scratch.extend_from_slice(prefix);
    scratch.push(field.clone());
    scratch
}

#[test]
fn package_field_paths_keep_only_the_current_projection() {
    use terminal_psi::TerminalIdentityIndex;

    let first = Step::Field(TerminalIdentityIndex(1));
    let second = Step::Field(TerminalIdentityIndex(2));
    let mut scratch = Vec::new();
    let whole = package_field_path(&[], &first, &mut scratch);
    assert!(std::ptr::eq(whole, std::slice::from_ref(&first)));
    assert_eq!(scratch.capacity(), 0);
    let nested = [Step::FixedIndex(3), first.clone()];
    assert_eq!(
        package_field_path(&nested, &second, &mut scratch),
        &[Step::FixedIndex(3), first.clone(), second.clone()]
    );
    let capacity = scratch.capacity();
    assert_eq!(
        package_field_path(&nested[..1], &first, &mut scratch),
        &[Step::FixedIndex(3), first.clone()]
    );
    assert_eq!(scratch.capacity(), capacity);
}

impl BorrowedCallFrame<'_> {
    fn is_parameter(&self, place: PlaceId) -> bool {
        self.parameter_places.contains(place)
    }

    /// Cover every possible backing of the live output view. A fixed array of
    /// data-only elements cannot lead the callee to another writable location.
    fn append_view_backings(
        &self,
        references: &mut DescriptorAnalysis<'_>,
        view: &DescriptorLocation,
        view_type: StructuralTypeId,
        regions: &mut Vec<DescriptorLocation>,
    ) -> Option<()> {
        let types = self.types;
        let homes = references.local_reference_homes(self.flow.id, self.at, view)?;
        // Include the view itself, which the caller adds after its backings.
        regions.reserve(homes.len() + 1);
        for (source, path) in homes {
            if self.is_parameter(source)
                || !path
                    .iter()
                    .all(|step| matches!(step, Step::Field(_) | Step::FixedIndex(_)))
            {
                return None;
            }
            let root = *self.flow.place_types.get(&source)?;
            let array = crate::runtime_structural_path_tip(types, root, &path)?;
            let StructuralTypeShape::FixedArray { element, .. } = array.shape else {
                return None;
            };
            if !numeric_storage_indexed(types, element)
                || crate::storage::collection_backing::collection_backing_indexed(
                    types, view_type, element,
                )
                .is_none()
            {
                return None;
            }
            regions.push(types.descriptor_location(source, root, &path, None)?);
        }
        Some(())
    }

    pub(super) fn argument_writes(
        &self,
        callee: MachineId,
        arguments: &[terminal_psi::StructuralArgument],
        references: &mut DescriptorAnalysis<'_>,
        is_package: impl Fn(StructuralTypeId) -> bool,
        mut field_homes: impl FnMut(
            &mut DescriptorAnalysis<'_>,
            PlaceId,
            &[Step],
            StructuralTypeId,
            semantic_vocabulary::StructuralFieldId,
        ) -> Option<Vec<(PlaceId, Vec<Step>)>>,
    ) -> Option<Vec<Option<DescriptorContentsQuery>>> {
        let envelope = self.catalog.machine_envelope(callee)?;
        if !envelope.service_reach.is_empty()
            || envelope
                .invocations
                .iter()
                .any(|permission| permission.service().is_some())
            || envelope.suspends
            || envelope.blocks
            || arguments.is_empty()
        {
            return None;
        }
        let types = self.types;
        let mut regions = Vec::new();
        let mut field_path = Vec::new();
        let mut borrows_package = false;
        for actual in arguments {
            let writes_self = match actual.access {
                StructuralAccess::MutableBorrow => true,
                StructuralAccess::SharedBorrow | StructuralAccess::Owned => false,
                StructuralAccess::WriteOnlyBorrow => return None,
            };
            let root = *self.flow.place_types.get(&actual.place)?;
            let record = crate::runtime_structural_path_tip(types, root, &actual.path)?;
            let is_view = record.shape.is_view_descriptor();
            if is_view {
                if !writes_self || !actual.path.is_empty() || self.is_parameter(actual.place) {
                    return None;
                }
            } else if !is_package(record.id) {
                return None;
            }
            let local = types.descriptor_location(actual.place, root, &actual.path, None)?;
            let homes = references.storage_origins(self.flow.id, self.at, &local)?;
            if homes.as_slice() != std::slice::from_ref(&local) {
                return None;
            }
            if is_view {
                self.append_view_backings(references, &local, record.id, &mut regions)?;
                regions.push(local);
                continue;
            }
            borrows_package = true;
            if writes_self {
                regions.push(local);
            }
            let StructuralTypeShape::Record { fields, .. } = &record.shape else {
                return None;
            };
            for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
                if let Some(scalar) = field.field_type.scalar_type() {
                    match scalar {
                        ScalarType::UnsizedBoolean => return None,
                        ScalarType::Integer(integer) if integer.is_address() => return None,
                        ScalarType::Callable(id) => {
                            let callback = &self.catalog.contract(id)?.envelope;
                            if !closed_callback(callback) {
                                return None;
                            }
                        }
                        ScalarType::BooleanBits(_)
                        | ScalarType::Integer(_)
                        | ScalarType::IeeeFloat(_) => {}
                    }
                    continue;
                }
                if shared_mutation_indexed(types, record.id, &[FieldPath::Field(field.id)])
                    != SharedMutation::Unbounded
                {
                    // An unexamined structural field can contain a raw address.
                    if !numeric_storage_indexed(types, field.field_type.as_structural()?) {
                        return None;
                    }
                    continue;
                }
                let field_step = Step::Field(field.identity);
                let path = package_field_path(&actual.path, &field_step, &mut field_path);
                if let Some(public) = crate::inline_descriptor_type(types, root, path)
                    && matches!(
                        public.shape,
                        StructuralTypeShape::Reference {
                            access: StructuralAccess::SharedBorrow,
                            ..
                        }
                    )
                {
                    let slot = types.descriptor_location(actual.place, root, path, None)?;
                    for (source, home_path) in
                        references.local_reference_homes(self.flow.id, self.at, &slot)?
                    {
                        if home_path.iter().any(|step| step.runtime_index().is_some()) {
                            return None;
                        }
                        let home_root = *self.flow.place_types.get(&source)?;
                        let concrete =
                            crate::runtime_structural_path_tip(types, home_root, &home_path)?;
                        if !numeric_storage_indexed(types, concrete.id)
                            || shared_mutation_indexed(types, concrete.id, &[])
                                != SharedMutation::None
                        {
                            return None;
                        }
                    }
                    continue;
                }
                for (source, path) in
                    field_homes(references, actual.place, path, record.id, field.id)?
                {
                    // A runtime index needs the selector's original evaluation point.
                    if path.iter().any(|step| step.runtime_index().is_some()) {
                        return None;
                    }
                    let root = *self.flow.place_types.get(&source)?;
                    let concrete = crate::runtime_structural_path_tip(types, root, &path)?;
                    if !numeric_storage_indexed(types, concrete.id) {
                        return None;
                    }
                    regions.push(types.descriptor_location(source, root, &path, None)?);
                }
            }
        }
        if !borrows_package {
            return None;
        }
        if regions.len() > 1 && regions.windows(2).any(|pair| pair[0] >= pair[1]) {
            regions.sort_unstable();
            regions.dedup();
        }
        Some(
            regions
                .into_iter()
                .map(|region| Some(DescriptorContentsQuery::from_location(&region)))
                .collect(),
        )
    }
}

/// A reference supplied by a concrete, type-checked package initializer.
pub struct PackageReferenceInitializer<'a> {
    pub at: DescriptorPosition, // Construction site where `input` was captured into `record.field`.
    pub record: StructuralTypeId,
    pub field: semantic_vocabulary::StructuralFieldId,
    pub reference: StructuralTypeId,
    pub input: &'a terminal_psi::StructuralArgument,
}

impl BorrowedCallFrame<'_> {
    fn checked_field_homes(
        &self,
        references: &mut DescriptorAnalysis<'_>,
        initializers: &[PackageReferenceInitializer<'_>],
        storage: (PlaceId, &[Step]),
        member: (StructuralTypeId, semantic_vocabulary::StructuralFieldId),
    ) -> Option<Vec<(PlaceId, Vec<Step>)>> {
        let (place, path) = storage;
        let root = *self.flow.place_types.get(&place)?;
        let public = crate::inline_descriptor_type(self.types, root, path)?;
        if !matches!(
            public.shape,
            StructuralTypeShape::Reference {
                access: StructuralAccess::MutableBorrow,
                ..
            }
        ) {
            return None;
        }
        let first_match = initializers
            .iter()
            .position(|init| (init.record, init.field) == member)?;
        let slot = self.types.descriptor_location(place, root, path, None)?;
        let homes = references.local_reference_homes(self.flow.id, self.at, &slot)?;
        let mut pending: Vec<_> = homes.iter().collect();
        if pending.len() > 1 && pending.windows(2).any(|pair| pair[0] >= pair[1]) {
            pending.sort_unstable();
            pending.dedup();
        }
        for init in initializers[first_match..]
            .iter()
            .filter(|init| (init.record, init.field) == member)
        {
            let input = self.types.descriptor_location(
                init.input.place,
                *self.flow.place_types.get(&init.input.place)?,
                &init.input.path,
                None,
            )?;
            if references.match_reference_initializer(
                self.flow.id,
                init.at,
                &input,
                init.reference,
                &mut pending,
            )? {
                return Some(homes);
            }
        }
        None
    }
}

impl CallableValueProgram<'_> {
    /// Reconstruct each call's writable locations from the current operations.
    /// A rewritten or unknown constructor leaves the conservative frame intact.
    pub fn refine_local_package_arguments(
        &mut self,
        initializers: &[(MachineId, Vec<PackageReferenceInitializer<'_>>)],
    ) {
        if initializers.is_empty() {
            return;
        }
        let types = self.structural_types;
        let type_index = StructuralTypeIndex::new(types);
        let mut changes = Vec::new();
        let mut references =
            DescriptorAnalysis::with_reference_slots_indexed(types, &type_index, &self.graph);
        for (machine, fields) in initializers {
            if fields.is_empty() {
                continue;
            }
            let Ok(ordinal) = self.graph.binary_search_by_key(machine, |flow| flow.id) else {
                continue;
            };
            let flow = &self.graph[ordinal];
            let Ok(body) = self.bodies.binary_search_by_key(machine, |row| row.0) else {
                continue;
            };
            let body = &self.bodies[body].1;
            let mut package_records: Option<arena::IdSet<StructuralTypeId>> = None;
            let mut parameter_places: Option<arena::IdSet<PlaceId>> = None;
            for (&at, writes) in &flow.payload_invalidations {
                if !writes.iter().any(Option::is_none)
                    || flow.unresolved_contents_writes.contains(&at)
                {
                    continue;
                }
                let Ok(call) = body.primary_invocation(at) else {
                    continue;
                };
                let CallableInvocationTarget::Machine(callee) = call.target else {
                    continue;
                };
                if !call.scalar_arguments.is_empty()
                    || call.structural_arguments.len() != call.structural_actual_types.len()
                {
                    continue;
                }
                let arguments: Option<Vec<_>> = call
                    .structural_arguments
                    .iter()
                    .zip(&call.structural_actual_types)
                    .map(|(loc, (_, access))| {
                        Some(terminal_psi::StructuralArgument {
                            place: loc.root,
                            path: type_index
                                .descriptor_path(*flow.place_types.get(&loc.root)?, &loc.path)?
                                .into(),
                            access: *access,
                        })
                    })
                    .collect();
                let Some(arguments) = arguments else { continue };
                let package_records = package_records.get_or_insert_with(|| {
                    let mut set = arena::IdSet::new();
                    for init in fields {
                        set.insert(init.record);
                    }
                    set
                });
                let parameter_places =
                    parameter_places.get_or_insert_with(|| parameter_place_set(flow));
                let frame = BorrowedCallFrame {
                    types: &type_index,
                    catalog: self.catalog,
                    flow,
                    parameter_places,
                    at,
                };
                if let Some(writes) = frame.argument_writes(
                    callee,
                    &arguments,
                    &mut references,
                    |ty| package_records.contains(ty),
                    |refs, place, path, record, field| {
                        frame.checked_field_homes(refs, fields, (place, path), (record, field))
                    },
                ) {
                    changes.push((ordinal, at, writes));
                }
            }
        }
        for (ordinal, at, writes) in changes {
            self.graph[ordinal].payload_invalidations.insert(at, writes);
        }
    }
}
