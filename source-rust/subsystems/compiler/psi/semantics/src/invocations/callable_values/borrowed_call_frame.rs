//! Bound the writes of a direct call by the local package records and numeric
//! storage actually lent to it. The two program representations each supply
//! their checked record initializers to the same write calculation.
use super::*;
use crate::descriptor_lifetimes::{descriptor_location, descriptor_path};
use crate::descriptor_results::DescriptorContentsQuery;
use crate::{SharedMutation, shared_mutation};
use semantic_vocabulary::CanonicalStructuralPathSegment as FieldPath;
use terminal_psi::{StructuralPathSegment as Step, StructuralTypeShape};

/// A data-only lender can vary in value or layout without containing
/// another address. A reference, a native address, a view, or unknown
/// storage would need its own account.
pub(super) fn numeric_storage(types: &[StructuralTypeDeclaration], id: StructuralTypeId) -> bool {
    fn plain(scalar: ScalarType) -> bool {
        match scalar {
            ScalarType::Boolean | ScalarType::IeeeFloat(_) => true,
            ScalarType::Integer(integer) => !integer.is_address(),
            ScalarType::Callable(_) => false,
        }
    }
    match terminal_psi::find_structural_type(types, id).map(|ty| &ty.shape) {
        Some(StructuralTypeShape::PrimitiveScalar(scalar)) => plain(*scalar),
        Some(StructuralTypeShape::Record { fields, .. }) => fields.iter().all(|field| {
            field.relevance.is_erased() || field.field_type.scalar_type().is_some_and(plain)
        }),
        _ => false,
    }
}

pub(super) fn closed_callback(envelope: &terminal_psi::TerminalCallableEnvelope) -> bool {
    envelope.service_reach.is_empty()
        && envelope.invocations.is_empty()
        && !envelope.suspends
        && !envelope.blocks
}

pub(super) struct BorrowedCallFrame<'a> {
    pub types: &'a [StructuralTypeDeclaration],
    pub catalog: &'a TerminalCallableCatalog,
    pub flow: &'a DescriptorMachine,
    pub at: DescriptorPosition,
}

impl BorrowedCallFrame<'_> {
    fn is_parameter(&self, place: PlaceId) -> bool {
        self.flow.places.iter().any(|row| {
            row.place == place && matches!(row.definition, DescriptorDefinition::Parameter { .. })
        })
    }
    /// Cover every possible backing of the live output view. A fixed array of
    /// data-only elements cannot lead the callee to another writable location.
    fn local_view_backings(
        &self,
        references: &mut DescriptorAnalysis<'_>,
        view: &DescriptorLocation,
        view_type: StructuralTypeId,
    ) -> Option<Vec<DescriptorLocation>> {
        let types = self.types;
        let mut regions = Vec::new();
        for (source, path) in references.local_reference_homes(self.flow.id, self.at, view)? {
            if self.is_parameter(source)
                || !path
                    .iter()
                    .all(|step| matches!(step, Step::Field(_) | Step::FixedIndex(_)))
            {
                return None;
            }
            let root = *self.flow.place_types.get(&source)?;
            let array = crate::runtime_structural_path_tip(types.iter(), root, &path)?;
            let StructuralTypeShape::FixedArray { element, .. } = array.shape else {
                return None;
            };
            if !numeric_storage(types, element)
                || crate::collection_backing(types.iter(), view_type, element).is_none()
            {
                return None;
            }
            regions.push(descriptor_location(types, source, root, &path, None)?);
        }
        Some(regions)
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
        let mut borrows_package = false;
        for actual in arguments {
            let writes_self = match actual.access {
                StructuralAccess::MutableBorrow => true,
                StructuralAccess::SharedBorrow | StructuralAccess::Owned => false,
                StructuralAccess::WriteOnlyBorrow => return None,
            };
            let root = *self.flow.place_types.get(&actual.place)?;
            let record = crate::runtime_structural_path_tip(types.iter(), root, &actual.path)?;
            let local = descriptor_location(types, actual.place, root, &actual.path, None)?;
            let homes = references.storage_origins(self.flow.id, self.at, &local)?;
            if homes.as_slice() != std::slice::from_ref(&local) {
                return None;
            }
            if record.shape.is_view_descriptor() {
                if !writes_self || !actual.path.is_empty() || self.is_parameter(actual.place) {
                    return None;
                }
                regions.extend(self.local_view_backings(references, &local, record.id)?);
                regions.push(local);
                continue;
            }
            if !is_package(record.id) {
                return None;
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
                        ScalarType::Integer(integer) if integer.is_address() => return None,
                        ScalarType::Callable(id) => {
                            let callback = &self.catalog.contract(id)?.envelope;
                            if !closed_callback(callback) {
                                return None;
                            }
                        }
                        _ => {}
                    }
                    continue;
                }
                if shared_mutation(types.iter(), record.id, &[FieldPath::Field(field.id)])
                    != SharedMutation::Unbounded
                {
                    // An unexamined structural field can contain a raw address.
                    if !numeric_storage(types, field.field_type.as_structural()?) {
                        return None;
                    }
                    continue;
                }
                let mut path = actual.path.clone();
                path.push(Step::Field(field.identity));
                if let Some(public) = crate::inline_descriptor_type(types.iter(), root, &path)
                    && matches!(
                        public.shape,
                        StructuralTypeShape::Reference {
                            access: StructuralAccess::SharedBorrow,
                            ..
                        }
                    )
                {
                    let slot = descriptor_location(types, actual.place, root, &path, None)?;
                    for (source, home_path) in
                        references.local_reference_homes(self.flow.id, self.at, &slot)?
                    {
                        if home_path.iter().any(|step| step.runtime_index().is_some()) {
                            return None;
                        }
                        let home_root = *self.flow.place_types.get(&source)?;
                        let concrete = crate::runtime_structural_path_tip(
                            types.iter(),
                            home_root,
                            &home_path,
                        )?;
                        if !numeric_storage(types, concrete.id)
                            || shared_mutation(types.iter(), concrete.id, &[])
                                != SharedMutation::None
                        {
                            return None;
                        }
                    }
                    continue;
                }
                for (source, path) in
                    field_homes(references, actual.place, &path, record.id, field.id)?
                {
                    // A runtime index needs the selector's original evaluation point.
                    if path.iter().any(|step| step.runtime_index().is_some()) {
                        return None;
                    }
                    let root = *self.flow.place_types.get(&source)?;
                    let concrete = crate::runtime_structural_path_tip(types.iter(), root, &path)?;
                    if !numeric_storage(types, concrete.id) {
                        return None;
                    }
                    regions.push(descriptor_location(types, source, root, &path, None)?);
                }
            }
        }
        if !borrows_package {
            return None;
        }
        regions.sort_unstable();
        regions.dedup();
        Some(
            regions
                .iter()
                .map(|region| Some(DescriptorContentsQuery::from_location(region)))
                .collect(),
        )
    }
}

/// A reference supplied by a concrete, type-checked package initializer.
pub struct PackageReferenceInitializer<'a> {
    pub at: DescriptorPosition,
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
        let public = crate::inline_descriptor_type(self.types.iter(), root, path)?;
        if !matches!(
            public.shape,
            StructuralTypeShape::Reference {
                access: StructuralAccess::MutableBorrow,
                ..
            }
        ) {
            return None;
        }
        let slot = descriptor_location(self.types, place, root, path, None)?;
        let homes = references.local_reference_homes(self.flow.id, self.at, &slot)?;
        let mut pending: std::collections::BTreeSet<_> = homes.iter().collect();
        for init in initializers
            .iter()
            .filter(|init| (init.record, init.field) == member)
        {
            let input = descriptor_location(
                self.types,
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
        let types = self.structural_types;
        let mut changes = Vec::new();
        let mut references = DescriptorAnalysis::with_reference_slots(types, &self.graph);
        for (ordinal, flow) in self.graph.iter().enumerate() {
            let Ok(i) = initializers.binary_search_by_key(&flow.id, |row| row.0) else {
                continue;
            };
            let fields = &initializers[i].1;
            let Ok(body) = self.bodies.binary_search_by_key(&flow.id, |row| row.0) else {
                continue;
            };
            let body = &self.bodies[body].1;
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
                let args: Option<Vec<_>> = call
                    .structural_arguments
                    .iter()
                    .zip(&call.structural_actual_types)
                    .map(|(loc, (_, access))| {
                        Some(terminal_psi::StructuralArgument {
                            place: loc.root,
                            path: descriptor_path(
                                types,
                                *flow.place_types.get(&loc.root)?,
                                &loc.path,
                            )?,
                            access: *access,
                        })
                    })
                    .collect();
                let Some(args) = args else { continue };
                let frame = BorrowedCallFrame {
                    types,
                    catalog: self.catalog,
                    flow,
                    at,
                };
                if let Some(writes) = frame.argument_writes(
                    callee,
                    &args,
                    &mut references,
                    |ty| fields.iter().any(|init| init.record == ty),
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
