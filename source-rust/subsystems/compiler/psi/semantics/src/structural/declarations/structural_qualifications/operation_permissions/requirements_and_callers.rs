// Permission requirement queries, caller resolution, routing, and rule enforcement.

use super::*;

impl<'m, 'g> Permissions<'_, 'm, 'g> {
    pub(super) fn requirements(
        &mut self,
        machine: MachineId,
        position: DescriptorPosition,
        query: &DescriptorContentsQuery,
        include_contents: bool,
        requirements: &mut Vec<PolicyRequirement>,
    ) -> Judged<()> {
        let body = self.machine(machine)?;
        let contract = terminal_payload_contract(body, query.root).ok_or_else(|| {
            failure(
                machine,
                "the compiler cannot identify the access rules on this value",
            )
        })?;
        query
            .validate_indexed(self.analysis.type_index(), contract.carrier)
            .ok_or_else(|| {
                failure(
                    machine,
                    "this operation does not select a part of its declared value",
                )
            })?;
        // Reserving a home declares what a later store must deliver; it
        // does not install that value's rules on empty storage. Exempt
        // only a positively proved, untouched empty producer. A moved-out
        // hole or an unknown write cannot recreate that initial state.
        let descriptor = self.descriptor(machine)?;
        let producer = sorted_index_by_u64_id(&descriptor.places, query.root.get(), |place| {
            place.place.get()
        })
        .and_then(|index| descriptor.places[index].producer);
        if let Some(producer) = producer {
            let empty = self
                .block(machine, producer.0)?
                .operations
                .get(producer.1 as usize)
                .is_some_and(|operation| {
                    matches!(operation.kind, OperationKind::EstablishStructuralLocal {})
                });
            if empty
                && require_unchanged_produced_payload_in(
                    &self.module.types.structural_types,
                    self.graph,
                    &mut self.analysis,
                    machine,
                    producer,
                    position,
                    &crate::descriptor_lifetimes::DescriptorLocation::whole(query.root),
                )
                .is_ok()
            {
                return Ok(());
            }
        }
        let selected =
            contents_membership_path(self.analysis.type_index(), contract.carrier, &query.steps)
                .ok_or_else(|| {
                    failure(
                        machine,
                        "the compiler cannot match this access to its declared field",
                    )
                })?;
        let (extra_whole, extra_projected) = extra_place_qualifications(body, query.root);
        self.policy_requirements(
            machine,
            &selected,
            &contract.qualifications,
            contract
                .projected_qualifications
                .iter()
                .chain(extra_projected.iter()),
            include_contents,
            requirements,
        )?;
        if !extra_whole.is_empty() {
            self.policy_requirements(
                machine,
                &selected,
                &extra_whole,
                std::iter::empty(),
                include_contents,
                requirements,
            )?;
        }
        self.scalar_policy_requirements(
            contract.carrier,
            &selected,
            include_contents,
            requirements,
        );
        Ok(())
    }

    pub(super) fn push_scalar_set(
        &self,
        set: semantic_vocabulary::ScalarQualificationSetId,
        requirements: &mut Vec<PolicyRequirement>,
    ) {
        push_scalar_set(self.module, set, requirements);
    }

    pub(super) fn scalar_policy_requirements(
        &self,
        carrier: StructuralTypeId,
        selected: &[StructuralPathSegment],
        include_contents: bool,
        requirements: &mut Vec<PolicyRequirement>,
    ) {
        if !self.any_scalar_rules {
            return;
        }
        let types = self.analysis.type_index();
        let (base_carrier, tail) = match selected
            .iter()
            .rposition(|segment| matches!(segment, StructuralPathSegment::AllElements))
        {
            Some(index) => {
                let Some(resolved) =
                    crate::qualification_path_carrier(types, carrier, &selected[..=index])
                else {
                    return;
                };
                (resolved, &selected[index + 1..])
            }
            None => (carrier, selected),
        };
        if let Some(field) = crate::runtime_structural_field(types, base_carrier, tail) {
            self.push_scalar_set(
                crate::scalar_qualifications::field_qualifications(self.module, field.id),
                requirements,
            );
        } else if let Some(tip) = crate::runtime_structural_path_tip(types, base_carrier, tail) {
            match &tip.shape {
                StructuralTypeShape::PrimitiveScalar(_) | StructuralTypeShape::AtomicCell(_) => {
                    self.push_scalar_set(
                        crate::scalar_qualifications::primitive_qualifications(self.module, tip.id),
                        requirements,
                    );
                }
                _ if include_contents => {
                    collect_governed_scalar_requirements(self.module, types, tip.id, requirements);
                }
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::TypeParameter => {}
            }
        }
        if requirements.len() > 1 {
            requirements.sort();
            requirements.dedup();
        }
    }

    pub(super) fn policy_requirements<'input>(
        &self,
        machine: MachineId,
        selected: &[StructuralPathSegment],
        whole: &[StructuralDomainId],
        projected: impl Iterator<Item = &'input StructuralPathQualification>,
        include_contents: bool,
        requirements: &mut Vec<PolicyRequirement>,
    ) -> Judged<()> {
        let mut add = |id, prefix: &[StructuralPathSegment]| -> Judged<()> {
            let row = domain(self.module, id)
                .ok_or_else(|| failure(machine, "memory access names an absent domain"))?;
            let relative = if prefix.len() <= selected.len()
                && (StructuralPathQualification::selected_suffix(prefix, &selected[..prefix.len()])
                    .is_some()
                    || StructuralPathQualification::selected_suffix(
                        &selected[..prefix.len()],
                        prefix,
                    )
                    .is_some())
            {
                selected[prefix.len()..].to_vec()
            } else if include_contents
                && selected.len() < prefix.len()
                && (StructuralPathQualification::selected_suffix(prefix, selected).is_some()
                    || StructuralPathQualification::selected_suffix(
                        selected,
                        &prefix[..selected.len()],
                    )
                    .is_some())
            {
                // Observing a whole value also observes its governed parts.
                Vec::new()
            } else {
                return Ok(());
            };
            let mut push_policy_domain = |member: &StructuralDomainDeclaration| -> Judged<()> {
                if member.access_policy.is_none() {
                    return Ok(());
                }
                if relative
                    .iter()
                    .any(|segment| matches!(segment, StructuralPathSegment::Referent))
                {
                    return Err(failure(
                        machine,
                        "access through a reference stored inside this value has not been checked yet",
                    ));
                }
                requirements.push(PolicyRequirement::Structural(
                    member.id,
                    relative.clone(),
                    include_contents,
                ));
                Ok(())
            };
            if row.has_no_required_memberships() {
                push_policy_domain(row)?;
            } else if let Some(closure) =
                row.required_domain_closure(&self.module.types.structural_domains)
            {
                for member in closure {
                    push_policy_domain(member)?;
                }
            } else if row.required_memberships.is_some() {
                return Err(failure(
                    machine,
                    "memory access domain has incomplete required memberships",
                ));
            } else {
                push_policy_domain(row)?;
            }
            Ok(())
        };
        for id in whole {
            add(*id, &[])?;
        }
        for row in projected {
            add(row.domain, &row.path)?;
        }
        if requirements.len() > 1 {
            requirements.sort();
            requirements.dedup();
        }
        Ok(())
    }
    // A shared slice formed here from an opaque native address has no
    // lending activation. Check reads against the typed formation. A
    // parameter, captured backing or upgraded loan still needs its lender.
    pub(super) fn local_native_slice(
        &self,
        machine: MachineId,
        source: &DescriptorSourceOrigin,
    ) -> bool {
        let DescriptorSourceOrigin::Backing(DescriptorCallOrigin::NativeAddress {
            machine: owner,
            opaque: true,
            parameters,
            place,
            carrier,
            projection,
            ..
        }) = source
        else {
            return false;
        };
        if *owner != machine
            || !parameters.is_empty()
            || projection.upgraded_mutability
            || projection.is_native_enclosing_storage()
            || !self
                .descriptor(machine)
                .is_ok_and(|body| body.place_types.get(place) == Some(carrier))
        {
            return false;
        }
        let types = self.analysis.type_index();
        types.find(*carrier).is_some_and(|ty| {
            ty.shape.native_slice_access() == Some(terminal_psi::StructuralAccess::SharedBorrow)
                && match ty.shape {
                    StructuralTypeShape::ElementView { element, .. } => {
                        boundary_accesses::inline_data(types, element)
                            && crate::shared_mutation_indexed(types, element, &[])
                                == crate::SharedMutation::None
                    }
                    StructuralTypeShape::ByteSequence(_) => true,
                    _ => false,
                }
        })
    }

    pub(super) fn backing_requirements(
        &mut self,
        subject: &Subject,
        include_contents: bool,
        requirements: &mut Vec<PolicyRequirement>,
    ) -> Judged<PlaceId> {
        let candidate = self
            .unrestricted
            .parameters
            .get(subject)
            .and_then(|(_, carrier)| {
                let (root, contents, projection) = match &subject.source {
                    DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                        source,
                        projection,
                    }) => (*source, None, projection),
                    DescriptorSourceOrigin::IncomingContents { query, projection } => {
                        (query.root, Some(query.steps.as_slice()), projection)
                    }
                    DescriptorSourceOrigin::IncomingSlot(_)
                    | DescriptorSourceOrigin::Backing(_)
                    | DescriptorSourceOrigin::OwnerBacking(_)
                    | DescriptorSourceOrigin::Provider(_) => return None,
                };
                Some((carrier, root, contents, projection))
            });
        if let Some((carrier, root, contents, projection)) = candidate {
            let binding_hash = {
                use std::hash::Hasher;
                let mut hasher = arena::BuildIndexHasher.build_hasher();
                carrier.hash(&mut hasher);
                contents.hash(&mut hasher);
                projection.hash(&mut hasher);
                include_contents.hash(&mut hasher);
                hasher.finish()
            };
            if self
                .unrestricted_bindings
                .get_by(binding_hash, |known| {
                    known.carrier == carrier
                        && known.include_contents == include_contents
                        && known.contents.as_deref() == contents
                        && known.projection == *projection
                })
                .is_some()
            {
                return Ok(root);
            }
            let mut used_position = false;
            let query = self.bind_query(subject.machine, &subject.source, &mut used_position)?;
            self.requirements(
                subject.machine,
                subject.position,
                &query,
                include_contents,
                requirements,
            )?;
            if !used_position && requirements.is_empty() {
                self.unrestricted_bindings.insert(
                    UnrestrictedBinding {
                        carrier,
                        contents: contents.map(<[_]>::to_vec),
                        projection: projection.clone(),
                        include_contents,
                    },
                    (),
                );
            }
            return Ok(query.root);
        }
        let mut used_position = false;
        let query = self.bind_query(subject.machine, &subject.source, &mut used_position)?;
        self.requirements(
            subject.machine,
            subject.position,
            &query,
            include_contents,
            requirements,
        )?;
        Ok(query.root)
    }

    pub(super) fn query(
        &self,
        machine: MachineId,
        origin: &DescriptorSourceOrigin,
    ) -> Judged<DescriptorContentsQuery> {
        self.bind_query(machine, origin, &mut false)
    }

    pub(super) fn bind_query(
        &self,
        machine: MachineId,
        origin: &DescriptorSourceOrigin,
        used_position: &mut bool,
    ) -> Judged<DescriptorContentsQuery> {
        let storage;
        let (query, projection) = match origin {
            DescriptorSourceOrigin::IncomingSlot(location) => {
                return Ok(DescriptorContentsQuery::from_location(location));
            }
            DescriptorSourceOrigin::IncomingContents { query, projection } => (query, projection),
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::NativeAddress {
                place,
                projection,
                ..
            }) if self.local_native_slice(machine, origin) => {
                storage = DescriptorContentsQuery {
                    root: *place,
                    steps: Vec::new(),
                };
                (&storage, projection)
            }
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                source,
                projection,
            }) => {
                storage = DescriptorContentsQuery {
                    root: *source,
                    steps: Vec::new(),
                };
                (&storage, projection)
            }
            _ => {
                return Err(failure(
                    machine,
                    "memory access backing or invocation scope is unresolved",
                ));
            }
        };
        let record = self.descriptor(machine)?;
        let root = *record
            .place_types
            .get(&query.root)
            .ok_or_else(|| failure(machine, "memory access backing has no declared carrier"))?;
        query
            .access_bound(
                self.analysis.type_index(),
                root,
                projection,
                matches!(origin, DescriptorSourceOrigin::IncomingContents { .. }),
                |at| {
                    *used_position = true;
                    record.flow.contains_key(&at)
                },
            )
            .ok_or_else(|| failure(machine, "memory access backing path is unresolved"))
    }

    pub(super) fn public_input(
        &self,
        public: PublicRequirement,
        callee: MachineId,
        query: &DescriptorContentsQuery,
    ) -> Judged<PublicInput> {
        let body = self.machine(callee)?;
        let ordinal = body
            .structural_parameters
            .iter()
            .position(|formal| formal.place == query.root)
            .ok_or_else(|| failure(callee, "the accessed input has no realization formal"))?;
        let realized = &body.structural_parameters[ordinal];
        let formal = public
            .formals(self.module)
            .and_then(|formals| formals.get(ordinal))
            .filter(|formal| {
                formal.position == realized.position
                    && formal.structural_type == realized.structural_type
                    && formal.access == realized.access
                    && formal.multiplicity == realized.multiplicity
            })
            .ok_or_else(|| {
                failure(
                    callee,
                    "the public input does not match the accessed realization formal",
                )
            })?;
        let selected = contents_membership_path(
            self.analysis.type_index(),
            formal.structural_type,
            &query.steps,
        )
        .ok_or_else(|| failure(callee, "the public input has no exact accessed field"))?;
        Ok(PublicInput {
            contract: public,
            ordinal,
            selected,
        })
    }

    pub(super) fn callers(&mut self, subject: &Subject) -> Judged<SubjectCallers> {
        self.callers_with_root(subject, None)
    }

    pub(super) fn is_extent_access_view_boundary(
        &self,
        boundary_id: semantic_vocabulary::BoundaryMachineId,
    ) -> Option<terminal_psi::StructuralAccess> {
        let boundary = self.module.boundary_machine(boundary_id)?;
        let declaration = boundary.declaration.as_ref()?;
        if declaration.execution != terminal_psi::CheckedBoundaryExecution::AccessView {
            return None;
        }
        let param0 = boundary.structural_parameters.first()?;
        let value_type = self.analysis.type_index().find(param0.structural_type)?;
        let ident = self.module.identities.text(value_type.declaration_identity);
        (matches!(ident, Some("toolchain::BackedRange"))
            || crate::references::resident_references::backing_range_region_field(
                self.module,
                param0.structural_type,
            )
            .is_some())
        .then_some(param0.access)
    }

    pub(super) fn borrowed_provider_access(
        &self,
        id: semantic_vocabulary::BoundaryMachineId,
    ) -> Option<terminal_psi::StructuralAccess> {
        use language_core::sealed_intrinsics::{CoreEachOperation, CoreResidentOperation};
        let execution = self
            .module
            .boundary_machine(id)?
            .declaration
            .as_ref()?
            .execution;
        match execution {
            terminal_psi::CheckedBoundaryExecution::CoreResident(operation) => match operation {
                CoreResidentOperation::BorrowShared
                | CoreResidentOperation::PinnedAsRef
                | CoreResidentOperation::BorrowSlice => {
                    Some(terminal_psi::StructuralAccess::SharedBorrow)
                }
                CoreResidentOperation::BorrowMut
                | CoreResidentOperation::BorrowPinnedMut
                | CoreResidentOperation::BorrowSliceMut => {
                    Some(terminal_psi::StructuralAccess::MutableBorrow)
                }
                CoreResidentOperation::Initialize
                | CoreResidentOperation::InitializePinned
                | CoreResidentOperation::MoveOut
                | CoreResidentOperation::DestroyTake
                | CoreResidentOperation::StackBackingOpen
                | CoreResidentOperation::StackBackingClose
                | CoreResidentOperation::AdoptZeroed
                | CoreResidentOperation::ZeroInitialize
                | CoreResidentOperation::RetirePlain
                | CoreResidentOperation::Relocate => None,
            },
            terminal_psi::CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. } => {
                Some(terminal_psi::StructuralAccess::MutableBorrow)
            }
            terminal_psi::CheckedBoundaryExecution::CoreEach(operation) => match operation {
                CoreEachOperation::BorrowOne | CoreEachOperation::SparseBorrowOne => {
                    Some(terminal_psi::StructuralAccess::SharedBorrow)
                }
                CoreEachOperation::BorrowOneMut | CoreEachOperation::SparseBorrowOneMut => {
                    Some(terminal_psi::StructuralAccess::MutableBorrow)
                }
                CoreEachOperation::EmptyQuantity
                | CoreEachOperation::RetireEmptyQuantity
                | CoreEachOperation::FromOneQuantity
                | CoreEachOperation::IntoOneQuantity
                | CoreEachOperation::SplitQuantity
                | CoreEachOperation::MergeQuantity
                | CoreEachOperation::Empty
                | CoreEachOperation::RetireEmpty
                | CoreEachOperation::FromOne
                | CoreEachOperation::IntoOne
                | CoreEachOperation::Split
                | CoreEachOperation::Merge
                | CoreEachOperation::ShiftLeft
                | CoreEachOperation::ShiftRight
                | CoreEachOperation::SparseEmpty
                | CoreEachOperation::SparseRetireEmpty
                | CoreEachOperation::SparseFromOne
                | CoreEachOperation::SparseFromRange
                | CoreEachOperation::SparseIntoRange
                | CoreEachOperation::SparseMerge
                | CoreEachOperation::SparseSplitOne => None,
            },
            terminal_psi::CheckedBoundaryExecution::AccessView => {
                self.is_extent_access_view_boundary(id)
            }
            terminal_psi::CheckedBoundaryExecution::Provider
            | terminal_psi::CheckedBoundaryExecution::NumericPrimitive
            | terminal_psi::CheckedBoundaryExecution::LayoutTargetFacts
            | terminal_psi::CheckedBoundaryExecution::OwnedActivation(_)
            | terminal_psi::CheckedBoundaryExecution::HostedPrimitive { .. }
            | terminal_psi::CheckedBoundaryExecution::StaticInterruptInstall
            | terminal_psi::CheckedBoundaryExecution::StaticInterruptContext
            | terminal_psi::CheckedBoundaryExecution::StaticInterruptBeginCompletion
            | terminal_psi::CheckedBoundaryExecution::StaticInterruptFinishCompletion
            | terminal_psi::CheckedBoundaryExecution::StaticInterruptArrivalFrame
            | terminal_psi::CheckedBoundaryExecution::AlphaConsoleReadByte
            | terminal_psi::CheckedBoundaryExecution::AlphaConsoleWriteByte => None,
        }
    }

    pub(super) fn resolve_callers(
        &mut self,
        subject: &Subject,
        checked_root: Option<PlaceId>,
    ) -> Judged<SubjectCallers> {
        // Literal storage has no lending activation. Its declaration can be in
        // another machine, so its place cannot be looked up in this frame.
        if matches!(
            subject.source,
            DescriptorSourceOrigin::Backing(
                DescriptorCallOrigin::Literal { .. } | DescriptorCallOrigin::Empty
            )
        ) || matches!(
            &subject.source,
            DescriptorSourceOrigin::Provider(provider)
                if self.borrowed_provider_access(provider.boundary).is_some()
        ) {
            return Ok(SubjectCallers::default());
        }
        let current = self.descriptor(subject.machine)?;
        // A returning step releases the storage packed into its incoming owner.
        // The owner identifies which caller to follow. Argument substitution
        // below keeps the backing selection until it reaches that preparation.
        let root = match &subject.source {
            DescriptorSourceOrigin::OwnerBacking(held) => {
                held.owner_query()
                    .ok_or_else(|| {
                        failure(
                            subject.machine,
                            "the step has no identifiable incoming owner",
                        )
                    })?
                    .root
            }
            // Rule routes can arrive without a preceding access check.
            source => match checked_root {
                Some(root) => root,
                None => self.query(subject.machine, source)?.root,
            },
        };
        if !matches!(
            current.place_definition(root),
            Some(DescriptorDefinition::Parameter { .. })
        ) {
            return Ok(SubjectCallers::default());
        }
        let range = equal_range_bounds_by_key(&self.incoming, &subject.machine, |row| row.0);
        if range.is_empty()
            && let Some(boundary) = self.uncalled_routed_boundary(subject)?
        {
            let query = self.query(subject.machine, &subject.source)?;
            let public_input = self.public_input(
                PublicRequirement::Boundary(boundary),
                subject.machine,
                &query,
            )?;
            return Ok(SubjectCallers {
                subjects: vec![Subject {
                    machine: subject.machine,
                    position: subject.position,
                    source: subject.source.clone(),
                    active_principal: subject.active_principal,
                    public_input: Some(public_input),
                }],
                has_empty_actuals: false,
            });
        }
        let mut result = SubjectCallers::default();
        for index in range {
            let (_, caller, position, owner, ref invocation) = self.ctx.incoming[index];
            let (actuals, active_principal, public_input) = match invocation {
                IncomingAccess::Direct(public, arguments) => {
                    let public_input = public
                        .as_ref()
                        .map_err(Clone::clone)?
                        .map(|contract| {
                            let query = self.query(subject.machine, &subject.source)?;
                            self.public_input(contract, subject.machine, &query)
                        })
                        .transpose()?;
                    (
                        if public_input.is_some() {
                            match arguments {
                                Some(owned) => self.analysis.substitute_input_source(
                                    caller,
                                    position,
                                    subject.machine,
                                    owned.as_borrowed(),
                                    &subject.source,
                                ),
                                None => None,
                            }
                        } else {
                            self.analysis.substitute_call_source_at(
                                caller,
                                position,
                                owner,
                                &subject.source,
                            )
                        },
                        subject.active_principal,
                        public_input,
                    )
                }
                IncomingAccess::Prepared(inputs) => (
                    self.analysis.substitute_input_source(
                        caller,
                        position,
                        subject.machine,
                        inputs.as_borrowed(),
                        &subject.source,
                    ),
                    false,
                    None,
                ),
            };
            let actuals = actuals.ok_or_else(|| {
                failure(
                    caller,
                    "the compiler cannot trace every argument to the storage supplied to this helper",
                )
            })?;
            let mut non_empty = actuals.into_iter().filter(|source| {
                !matches!(
                    source,
                    DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Empty)
                )
            });
            let mut had_non_empty = false;
            for source in &mut non_empty {
                had_non_empty = true;
                result.subjects.push(Subject {
                    machine: caller,
                    position,
                    source,
                    active_principal,
                    public_input: public_input.clone(),
                });
            }
            if !had_non_empty {
                result.has_empty_actuals = true;
            }
        }
        Ok(result)
    }
    pub(super) fn uncalled_routed_boundary(
        &self,
        subject: &Subject,
    ) -> Judged<Option<semantic_vocabulary::BoundaryMachineId>> {
        if sorted_index_by_u64_id(&self.incoming, subject.machine.get(), |row| row.0.get())
            .is_some()
        {
            return Ok(None);
        }
        self.routed_boundary(subject)
    }
    pub(super) fn routed_boundary(
        &self,
        subject: &Subject,
    ) -> Judged<Option<semantic_vocabulary::BoundaryMachineId>> {
        if subject.public_input.is_some()
            || self.module.entry == Some(TargetMachineCallable::Machine(subject.machine))
            || matches!(subject.source, DescriptorSourceOrigin::OwnerBacking(_))
            || matches!(
                subject.source,
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Literal { .. })
            )
        {
            return Ok(None);
        }
        let exported = self
            .module
            .interfaces
            .provider_exports
            .iter()
            .any(|export| {
                export
                    .members
                    .iter()
                    .any(|member| member.machine == subject.machine)
            });
        let boundary = if !exported
            && let Some(&(boundary, _)) = self
                .routed_providers
                .iter()
                .find(|&&(_, body)| body == subject.machine)
        {
            boundary
        } else if let Some(&(boundary, _)) = self
            .review_members
            .iter()
            .find(|&&(_, body)| body == subject.machine)
            && !self
                .module
                .interfaces
                .provider_exports
                .iter()
                .any(|export| {
                    export.members.iter().any(|member| {
                        member.machine == subject.machine && member.boundary != boundary
                    })
                })
        {
            boundary
        } else {
            return Ok(None);
        };
        let current = self.descriptor(subject.machine)?;
        let root = self.query(subject.machine, &subject.source)?.root;
        if !matches!(
            current.place_definition(root),
            Some(DescriptorDefinition::Parameter { .. })
        ) {
            return Ok(None);
        }
        Ok(Some(boundary))
    }
    pub(super) fn is_entry(&self, subject: &Subject) -> Judged<bool> {
        if self.module.entry.is_none()
            && sorted_index_by_u64_id(&self.private_helpers, subject.machine.get(), |id| id.get())
                .is_none()
        {
            return Ok(self.routed_boundary(subject)?.is_none());
        }
        if self.module.entry == Some(TargetMachineCallable::Machine(subject.machine)) {
            return Ok(true);
        }
        let current = self.machine(subject.machine)?;
        Ok(current.declaration.as_ref().is_some_and(|declaration| {
            self.module
                .interfaces
                .callback_applications
                .iter()
                .any(|application| {
                    declaration.same_identity_as(
                        &self.module.identities,
                        &application.body,
                        &self.module.identities,
                    )
                })
        }))
    }
    pub(super) fn caller_matches(&self, subject: &Subject, caller: &Caller) -> Judged<bool> {
        let (description, route) = caller;
        let (owner, callable) = match route {
            StructuralEstablishmentRoute::ExactMachine { .. } => {
                return caller_matches_machine(self.module, subject.machine, caller);
            }
            StructuralEstablishmentRoute::BoundaryRequirement {
                declaration,
                requirement_identity,
            } => {
                let Some(input) = &subject.public_input else {
                    return Ok(false);
                };
                if let PublicRequirement::SourceWitness {
                    entry,
                    declaration: issued,
                    callable,
                } = input.contract
                {
                    if entry != subject.machine
                        || issued != declaration.identity()
                        || callable != *requirement_identity
                        || !description.0
                        || self.module.identities.text(callable).map(str::as_bytes)
                            != Some(description.1[1].as_slice())
                    {
                        return Ok(false);
                    }
                    // A generated witness lends only its own formal. A value
                    // independently acquired by the implementation has no
                    // lineage back to that formal.
                    if matches!(
                        subject.source,
                        DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Literal { .. })
                    ) {
                        return Ok(false);
                    }
                    let root = self.query(subject.machine, &subject.source)?.root;
                    return Ok(boundary_accesses::witness_supplies_root(
                        self.machine(entry)?,
                        input.ordinal,
                        root,
                    ));
                }
                let PublicRequirement::Boundary(id) = input.contract else {
                    return Ok(false);
                };
                let Some(header) = self.module.boundary_machine(id) else {
                    return Err(failure(
                        subject.machine,
                        "the selected boundary requirement is absent",
                    ));
                };
                let Some(checked) = &header.declaration else {
                    return Ok(false);
                };
                if header.identity != *requirement_identity || &checked.source.state != declaration
                {
                    return Ok(false);
                }
                return self.requirement_caller(
                    subject,
                    description,
                    declaration,
                    *requirement_identity,
                    checked.source.semantic_declaration,
                );
            }
            StructuralEstablishmentRoute::CheckedRequirement {
                declaration,
                requirement_identity,
            } => (declaration, *requirement_identity),
        };
        // Only this invocation through the selected public requirement lends
        // its authority. A direct call to the same implementation cannot.
        let Some(input) = &subject.public_input else {
            return Ok(false);
        };
        let PublicRequirement::Checked(id) = input.contract else {
            return Ok(false);
        };
        let public = self.module.declaration_contract(id).ok_or_else(|| {
            failure(
                subject.machine,
                "the selected caller lost its public contract",
            )
        })?;
        let dispatch = public
            .selected_application
            .as_ref()
            .ok_or_else(|| failure(subject.machine, "the selected caller lost its application"))?;
        let declaration = public.declaration.as_ref().ok_or_else(|| {
            failure(
                subject.machine,
                "the selected caller lost its checked declaration",
            )
        })?;
        let (entry, semantic) = match &declaration.specialization {
            Some(applied) => (
                &applied.template_entry,
                applied.template_semantic_declaration,
            ),
            None => (&declaration.state, declaration.semantic_declaration),
        };
        if entry != owner
            || (callable != dispatch.public_requirement_identity
                && callable != dispatch.requirement_identity)
        {
            return Ok(false);
        }
        self.requirement_caller(subject, description, owner, callable, semantic)
    }

    pub(super) fn requirement_caller(
        &self,
        subject: &Subject,
        description: &schema_reflection::CallableDescription,
        owner: &terminal_psi::NominalDeclarationIdentity,
        callable: terminal_psi::TerminalIdentityIndex,
        semantic: terminal_psi::TerminalIdentityIndex,
    ) -> Judged<bool> {
        let identities = &self.module.identities;
        if !description.0
            || identities.text(semantic).map(str::as_bytes) != Some(description.1[0].as_slice())
            || identities.text(callable).map(str::as_bytes) != Some(description.1[1].as_slice())
        {
            return Err(failure(
                subject.machine,
                "the public caller description does not name its selected requirement",
            ));
        }
        let exact = identities.text(owner.identity()).ok_or_else(|| {
            failure(
                subject.machine,
                "the selected requirement has no source identity",
            )
        })?;
        let mut nominal = MachineCallerDescription {
            remaining: exact.len().saturating_mul(3),
            ..Default::default()
        };
        visit_type_identity_package_owners(exact, &mut nominal).map_err(|_| {
            failure(
                subject.machine,
                "the selected requirement has an invalid source identity",
            )
        })?;
        let [source] = nominal.machine.as_slice() else {
            return Err(failure(
                subject.machine,
                "the selected requirement has no unique source owner",
            ));
        };
        Ok(match source.0 {
            OwnerForm::Package => source.1.is_some(),
            OwnerForm::ToolchainSource => {
                source.1
                    == Some(source_provenance::toolchain_source_revision_digest(
                        &description.1[2],
                    ))
            }
            _ => false,
        })
    }
    // Check one rule independently. Only two facts travel through each
    // actual subject context: this occurrence was reached, and a live
    // function on that lineage is explicitly permitted by this rule.
    // Merging principal lists would enumerate exponentially many call
    // strings; checking each conjunct this way does not retain them.
    pub(super) fn route(
        &mut self,
        subject: Subject,
        mut granted: bool,
        mut encountered: bool,
        rule: &mut RuleJudgment<'_>,
    ) -> Judged<bool> {
        encountered |= subject == *rule.target;
        if !granted && subject.active_principal {
            let mut unavailable = None;
            for caller in rule.allowed {
                match self.caller_matches(&subject, caller) {
                    Ok(true) => {
                        granted = true;
                        break;
                    }
                    Ok(false) => {}
                    Err(error) => unavailable = Some(error),
                }
            }
            if !granted && let Some(error) = unavailable {
                return Err(error);
            }
        }
        let key = (subject.clone(), granted, encountered);
        if let Some(result) = rule.answers.get(&key) {
            return result.clone().unwrap_or_else(|| {
                Err(failure(
                    subject.machine,
                    "recursive memory access has no completed permission judgment",
                ))
            });
        }
        rule.answers.insert(key.clone(), None);
        let result = (|| {
            let callers = self.callers(&subject)?;
            let entry = self.is_entry(&subject)?
                || (callers.subjects.is_empty() && !callers.has_empty_actuals);
            if entry && encountered && !granted {
                // The unauthorized instruction or terminator owns this refusal.
                // An outer caller ending the search is not that site.
                let at = rule.original;
                let block = self.block(at.machine, at.position.0)?;
                let violation =
                    if let Some(operation) = block.operations.get(at.position.1 as usize) {
                        QualificationViolation::Operation {
                            machine: at.machine,
                            operation: operation.id,
                        }
                    } else if at.position.1 as usize == block.operations.len() {
                        QualificationViolation::Block {
                            machine: at.machine,
                            block: at.position.0,
                        }
                    } else {
                        return Err(failure(
                            at.machine,
                            "memory access has no original operation",
                        ));
                    };
                return Err(StructuralQualificationError {
                    machine: Some(at.machine),
                    detail: rule.denial,
                    violation: Some(violation),
                });
            }
            let mut found = (entry || callers.has_empty_actuals) && encountered;
            for caller in callers.subjects {
                found |= self.route(caller, granted, encountered, rule)?;
            }
            Ok(found)
        })();
        rule.answers.insert(key, Some(result.clone()));
        result
    }
    pub(super) fn rules(
        &mut self,
        original: &Subject,
        subject: &Subject,
        operation: AccessOperation,
        requirements: Vec<PolicyRequirement>,
    ) -> Judged<()> {
        let module = self.module;
        let (read, write) = operation.reads_and_writes();
        let intact_transfer = operation == AccessOperation::Take
            && self
                .block(original.machine, original.position.0)?
                .operations
                .get(original.position.1 as usize)
                .is_some_and(|instruction| {
                    matches!(
                        &instruction.kind,
                        OperationKind::MoveStructuralValue { .. }
                            | OperationKind::StoreStructuralField { .. }
                            | OperationKind::EstablishRecord { .. }
                            | OperationKind::EstablishStructuralCase { .. }
                            | OperationKind::EstablishStructuralArray { .. }
                    ) || matches!(
                        &instruction.kind,
                        OperationKind::MoveStructuralField { path, field, .. }
                            if !path.contains(&StructuralPathSegment::Referent)
                                || crate::structural_window_selects_child(path, *field)
                    ) || matches!(
                        &instruction.kind,
                        terminal_psi::call_structural_argument_variants!(_arguments)
                    )
                });
        for requirement in requirements {
            let (plan, selected, include_contents, is_access_view) = match requirement {
                PolicyRequirement::Structural(id, selected, include_contents) => {
                    // The transferred value carries its own domains, including those on
                    // nested members. Removing it from a governed parent still takes a
                    // strict subpath of that parent's subject and needs its permission.
                    if intact_transfer && selected.is_empty() {
                        continue;
                    }
                    let declaration = domain(module, id).ok_or_else(|| {
                        failure(subject.machine, "memory access domain disappeared")
                    })?;
                    let Some(plan) = &declaration.access_policy else {
                        continue;
                    };
                    let is_access_view =
                        module
                            .structural_type(declaration.carrier)
                            .is_some_and(|row| {
                                matches!(
                                    row.shape,
                                    terminal_psi::StructuralTypeShape::Record {
                                        storage: terminal_psi::StructuralRecordStorage::AccessView(
                                            _
                                        ),
                                        ..
                                    }
                                )
                            });
                    (plan, selected, include_contents, is_access_view)
                }
                PolicyRequirement::Scalar(id) => {
                    if intact_transfer {
                        continue;
                    }
                    let declaration = crate::scalar_qualifications::scalar_domain(module, id)
                        .ok_or_else(|| {
                            failure(subject.machine, "memory access domain disappeared")
                        })?;
                    let Some(plan) = &declaration.access_policy else {
                        continue;
                    };
                    (plan, Vec::new(), true, false)
                }
            };
            let mut enforce = |path: &[StructuralPathSegment], allowed: &[Caller], denied| {
                if (path.len() > selected.len() && !include_contents)
                    || (StructuralPathQualification::selected_suffix(path, &selected).is_none()
                        && StructuralPathQualification::selected_suffix(&selected, path).is_none())
                {
                    return Ok(());
                }
                let mut judgment = RuleJudgment {
                    target: subject,
                    allowed,
                    original,
                    denial: denied,
                    answers: FlatMap::default(),
                };
                if self.route(original.clone(), false, false, &mut judgment)? {
                    Ok(())
                } else {
                    Err(failure(
                        subject.machine,
                        "the compiler cannot match this access to the value supplied by its caller",
                    ))
                }
            };
            if plan.reach.services().len() != 0 && !is_access_view {
                enforce(
                    &[],
                    &[],
                    "this memory access requires boundary reach not supplied by ordinary storage",
                )?;
            }
            // Enforce field observation rules (Inaccessible, Stable, External, Atomic)
            // and BindingPrivate exposure. An erased field has no runtime storage path.
            for ((_, path), demand) in &plan.observations {
                let Some(path) = path else {
                    continue;
                };
                match demand {
                    None => enforce(path, &[], "this field is inaccessible")?,
                    Some((
                        access_vocabulary::ObservationDemand::Stable {
                            read: allow_read,
                            take: allow_take,
                            write: allow_write,
                            swap: allow_swap,
                        },
                        exposure,
                    )) => {
                        if *exposure == access_vocabulary::AccessExposure::BindingPrivate
                            && !is_access_view
                        {
                            enforce(
                                path,
                                &[],
                                "binding-private field access requires its policy's access view",
                            )?;
                        }
                        match operation {
                            AccessOperation::Read if !*allow_read => {
                                enforce(path, &[], "this field observation does not permit reads")?;
                            }
                            AccessOperation::Write if !*allow_write => {
                                enforce(
                                    path,
                                    &[],
                                    "this field observation does not permit writes",
                                )?;
                            }
                            AccessOperation::Take if !*allow_take => {
                                enforce(path, &[], "this field observation does not permit takes")?;
                            }
                            AccessOperation::Swap if !*allow_swap => {
                                enforce(path, &[], "this field observation does not permit swaps")?;
                            }
                            AccessOperation::CompoundMutation if !(*allow_read && *allow_write) => {
                                enforce(
                                    path,
                                    &[],
                                    "this field observation does not permit compound mutations",
                                )?;
                            }
                            AccessOperation::Atomic(_) => {
                                enforce(
                                    path,
                                    &[],
                                    "atomic access requires an atomic observation rule",
                                )?;
                            }
                            AccessOperation::Read
                            | AccessOperation::Take
                            | AccessOperation::Write
                            | AccessOperation::CompoundMutation
                            | AccessOperation::Swap => {}
                        }
                    }
                    Some((
                        access_vocabulary::ObservationDemand::External {
                            read: external_read,
                            write: allow_write,
                        },
                        _,
                    )) => {
                        if !is_access_view {
                            enforce(
                                path,
                                &[],
                                "external field observation requires an access view, not ordinary storage access",
                            )?;
                        } else {
                            match operation {
                                AccessOperation::Read
                                    if *external_read != access_vocabulary::ExternalRead::Read =>
                                {
                                    enforce(
                                        path,
                                        &[],
                                        "this external field observation does not permit reads",
                                    )?;
                                }
                                AccessOperation::Take
                                    if *external_read != access_vocabulary::ExternalRead::Take =>
                                {
                                    enforce(
                                        path,
                                        &[],
                                        "this external field observation does not permit takes",
                                    )?;
                                }
                                AccessOperation::Write if !*allow_write => {
                                    enforce(
                                        path,
                                        &[],
                                        "this external field observation does not permit writes",
                                    )?;
                                }
                                AccessOperation::Swap
                                | AccessOperation::CompoundMutation
                                | AccessOperation::Atomic(_) => {
                                    enforce(
                                        path,
                                        &[],
                                        "this external field observation does not permit this operation",
                                    )?;
                                }
                                AccessOperation::Read
                                | AccessOperation::Take
                                | AccessOperation::Write => {}
                            }
                        }
                    }
                    Some((access_vocabulary::ObservationDemand::Atomic(atomic_ops), exposure)) => {
                        if *exposure == access_vocabulary::AccessExposure::BindingPrivate
                            && !is_access_view
                        {
                            enforce(
                                path,
                                &[],
                                "binding-private field access requires its policy's access view",
                            )?;
                        }
                        match operation {
                            AccessOperation::Atomic(atomic_op) => {
                                if !atomic_permissions_permit(*atomic_ops, atomic_op) {
                                    enforce(
                                        path,
                                        &[],
                                        "this atomic field observation does not permit this atomic operation",
                                    )?;
                                }
                            }
                            _ => {
                                enforce(
                                    path,
                                    &[],
                                    "ordinary non-atomic access cannot touch an atomic-observed field",
                                )?;
                            }
                        }
                    }
                }
            }
            for (needed, rules, denied) in [
                (
                    read,
                    &plan.readers,
                    "this function is not allowed to read this value",
                ),
                (
                    write,
                    &plan.writers,
                    "this function is not allowed to write this value",
                ),
            ] {
                if needed {
                    for ((_, path), allowed) in rules {
                        let path = path.as_deref().ok_or_else(|| {
                            failure(
                                subject.machine,
                                "these access rules name a field without supported runtime storage",
                            )
                        })?;
                        enforce(path, allowed, denied)?;
                    }
                }
            }
        }
        Ok(())
    }
    pub(super) fn is_whole_walk_contents_steps(steps: &[DescriptorContentsStep]) -> bool {
        use crate::descriptor_lifetimes::DescriptorPathSegment;
        steps.iter().all(|step| match step {
            DescriptorContentsStep::Address(segment) => match segment {
                DescriptorPathSegment::Field(_)
                | DescriptorPathSegment::FixedIndex(_)
                | DescriptorPathSegment::FixedRange { .. }
                | DescriptorPathSegment::RuntimeIndex { .. }
                | DescriptorPathSegment::Case(_)
                | DescriptorPathSegment::AnyElement
                | DescriptorPathSegment::Extent => true,
                DescriptorPathSegment::Referent
                | DescriptorPathSegment::RepresentationView { .. }
                | DescriptorPathSegment::UnknownContents => false,
            },
            DescriptorContentsStep::Element { .. } => true,
        })
    }

    pub(super) fn is_inline_only_contents_steps(steps: &[DescriptorContentsStep]) -> bool {
        use crate::descriptor_lifetimes::DescriptorPathSegment;
        steps.iter().all(|step| match step {
            DescriptorContentsStep::Address(segment) => match segment {
                DescriptorPathSegment::Field(_)
                | DescriptorPathSegment::FixedIndex(_)
                | DescriptorPathSegment::FixedRange { .. }
                | DescriptorPathSegment::RuntimeIndex { .. }
                | DescriptorPathSegment::Case(_)
                | DescriptorPathSegment::AnyElement
                | DescriptorPathSegment::Extent => true,
                DescriptorPathSegment::Referent
                | DescriptorPathSegment::RepresentationView { .. }
                | DescriptorPathSegment::UnknownContents => false,
            },
            DescriptorContentsStep::Element { .. } => false,
        })
    }

    pub(super) fn is_inline_only_projection(projection: &Projection) -> bool {
        projection.captured_at.is_none()
            && !projection.upgraded_mutability
            && !projection.is_native_enclosing_storage()
            && !projection
                .path
                .iter()
                .any(|segment| matches!(segment, StructuralPathSegment::Referent))
    }
}

fn extra_place_qualifications(
    body: &TerminalMachine,
    root: PlaceId,
) -> (Vec<StructuralDomainId>, &[StructuralPathQualification]) {
    if let Some(parameter) = body
        .structural_parameters
        .iter()
        .find(|parameter| parameter.place == root)
    {
        return (Vec::new(), &parameter.additional_input_qualifications);
    }
    for block in &body.blocks {
        if let Some(parameter) = block
            .structural_parameters
            .iter()
            .find(|parameter| parameter.place == root)
        {
            return (Vec::new(), &parameter.additional_input_qualifications);
        }
        for operation in &block.operations {
            if let Some(result) = operation
                .result
                .structural()
                .filter(|result| result.place == root)
            {
                let established = result
                    .qualification_establishments
                    .iter()
                    .map(|establishment| establishment.domain)
                    .collect();
                return (established, &result.additional_input_qualifications);
            }
        }
    }
    (Vec::new(), &[])
}
