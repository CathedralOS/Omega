// Computes per-operation default restoration requirements and unauthorized routed-domain
// replacements across direct storage and captured borrowed backings.

use super::*;

impl<'a> DefaultRequirements<'a> {
    /// Reconstruct each operation's required clauses from its declared type
    /// and exact backing. The producer and checker use the same stable order.
    pub fn operation(
        &self,
        module: &TerminalModule,
        operation: &Operation,
        before: crate::descriptor_lifetimes::DescriptorPosition,
        references: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
    ) -> Judged<Vec<DefaultRequirement>> {
        let mut result = self.declared_operation(operation)?;
        self.changed_storage(module, operation, before, references, &mut |changed| {
            match changed {
                Changed::Containing {
                    root,
                    path,
                    changes_member,
                } => self.append_unique(&mut result, self.owners(root, &path, changes_member)?),
                Changed::Replaced {
                    displayed_root,
                    displayed_path,
                    root,
                    path,
                    call_argument,
                } => {
                    // Moving a whole value into vacant storage brings its checked
                    // qualifications with it. A distinct lender or enclosing value
                    // may still have obligations hidden by the displayed destination.
                    let delivers_to_backing = matches!(
                        &operation.kind,
                        OperationKind::StoreStructuralField {
                            disposition: terminal_psi::StructuralStoreDisposition::Vacant,
                            field: None,
                            value,
                            ..
                        } if value.access == terminal_psi::StructuralAccess::Owned
                    ) && root == displayed_root
                        && path == displayed_path;
                    if !delivers_to_backing {
                        let delivered = self.delivered_domains(
                            module,
                            operation,
                            displayed_root,
                            displayed_path,
                            call_argument,
                        );
                        self.append_lost_with_delivered(&mut result, &delivered, root, &path)?;
                        self.append_lost_element_domains(
                            &mut result,
                            displayed_root,
                            displayed_path,
                            root,
                            &path,
                        )?;
                    }
                }
            }
            Ok(())
        })?;
        Ok(result)
    }

    pub(super) fn delivered_domains(
        &self,
        module: &TerminalModule,
        operation: &Operation,
        displayed_root: PlaceId,
        displayed_path: &[StructuralPathSegment],
        call_argument: Option<usize>,
    ) -> Vec<StructuralDomainId> {
        // A reference shows its referent's domains one step beneath itself, so
        // both count as displayed. When an exclusive call argument passes a
        // weaker view, a domain proved restored by the callee's checked
        // `ensures` contract (`membership_ensures`) is discharged at handback.
        let mut shown = self.declared.at(displayed_root, displayed_path).whole;
        if self
            .declared
            .row(displayed_root)
            .is_some_and(|row| !row.2.projected.is_empty())
        {
            let mut referent = Vec::with_capacity(displayed_path.len() + 1);
            referent.extend_from_slice(displayed_path);
            referent.push(StructuralPathSegment::Referent);
            shown.extend(self.declared.at(displayed_root, &referent).whole);
        }
        if let Some(argument_index) = call_argument {
            shown.extend(call_restored_domains(module, operation, argument_index));
        }
        shown
    }

    /// Find a whole-value replacement or exclusive mutable loan whose displayed
    /// type and checked callee postconditions drop a routed domain declared on
    /// the actual backing storage, when this machine is not an authorized
    /// issuer for that domain (`wiki/spec/language/domains.md#mutable-views`).
    ///
    /// Partial field mutations (`Changed::Containing`) keep the same issued
    /// value and are governed separately by the domain's field writer policy
    /// (`operation_permissions`).
    pub(super) fn unauthorized_routed_replacement(
        &self,
        module: &TerminalModule,
        routed_domains: &RoutedDomains<'_>,
        operation: &Operation,
        before: crate::descriptor_lifetimes::DescriptorPosition,
        references: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
    ) -> Judged<Option<StructuralDomainId>> {
        if !operation_writes_default_storage(&operation.kind) {
            return Ok(None);
        }
        let mut unauthorized = None;
        self.changed_storage(module, operation, before, references, &mut |changed| {
            if unauthorized.is_some() {
                return Ok(());
            }
            let Changed::Replaced {
                displayed_root,
                displayed_path,
                root,
                path,
                call_argument,
            } = changed
            else {
                return Ok(());
            };
            let delivers_to_backing = matches!(
                &operation.kind,
                OperationKind::StoreStructuralField {
                    disposition: terminal_psi::StructuralStoreDisposition::Vacant,
                    field: None,
                    value,
                    ..
                } if value.access == terminal_psi::StructuralAccess::Owned
            ) && root == displayed_root
                && path == displayed_path;
            if delivers_to_backing {
                return Ok(());
            }
            let backing = self.declared.at(root, &path);
            if routed_domains.any_routed(&backing.whole, &[]) {
                let delivered = self.delivered_domains(
                    module,
                    operation,
                    displayed_root,
                    displayed_path,
                    call_argument,
                );
                if let Some(denied) = self.unauthorized_routed_domain(
                    module,
                    routed_domains,
                    &backing.whole,
                    &delivered,
                ) {
                    unauthorized = Some(denied);
                    return Ok(());
                }
            }
            if routed_domains.any_routed(&[], &backing.projected) {
                let disp_base_len = displayed_path.len();
                let mut disp_sub = displayed_path.to_vec();
                let mut ref_sub = Vec::with_capacity(disp_base_len + 1);
                ref_sub.extend_from_slice(displayed_path);
                ref_sub.push(StructuralPathSegment::Referent);
                let ref_base_len = ref_sub.len();
                for row in &backing.projected {
                    if !routed_domains.is_routed(row.domain) {
                        continue;
                    }
                    disp_sub.truncate(disp_base_len);
                    disp_sub.extend_from_slice(&row.path);
                    let mut delivered = self.declared.at(displayed_root, &disp_sub).whole;
                    ref_sub.truncate(ref_base_len);
                    ref_sub.extend_from_slice(&row.path);
                    delivered.extend(self.declared.at(displayed_root, &ref_sub).whole);
                    if let Some(argument_index) = call_argument {
                        delivered.extend(call_restored_domains_at(
                            module,
                            operation,
                            argument_index,
                            &row.path,
                        ));
                    }
                    if let Some(denied) = self.unauthorized_routed_domain(
                        module,
                        routed_domains,
                        &[row.domain],
                        &delivered,
                    ) {
                        unauthorized = Some(denied);
                        return Ok(());
                    }
                }
            }
            Ok(())
        })?;
        Ok(unauthorized)
    }

    /// The first routed domain that `required` asks for, that `delivered` does
    /// not supply, and that this machine may not establish.
    fn unauthorized_routed_domain(
        &self,
        module: &TerminalModule,
        routed_domains: &RoutedDomains<'_>,
        required: &[StructuralDomainId],
        delivered: &[StructuralDomainId],
    ) -> Option<StructuralDomainId> {
        let routed_requirements = required.iter().filter(|id| routed_domains.is_routed(**id));
        for &owner in routed_requirements {
            for &id in routed_domains.closure(owner) {
                let Some(routes) = routed_domains.establishment_routes(id) else {
                    continue;
                };
                if delivered
                    .iter()
                    .any(|&given| given == id || routed_domains.closure(given).contains(&id))
                {
                    continue;
                }
                let authorized = self
                    .machine
                    .declaration
                    .as_ref()
                    .is_some_and(|declaration| {
                        routes.iter().any(|route| {
                            issuer_route_authorizes(module, self.machine, declaration, route)
                        })
                    });
                if !authorized {
                    return Some(id);
                }
            }
        }
        None
    }

    /// Visit the existing storage `operation` changes, resolved through each
    /// captured address to the lender that actually holds it.
    pub(super) fn changed_storage(
        &self,
        module: &TerminalModule,
        operation: &Operation,
        before: crate::descriptor_lifetimes::DescriptorPosition,
        references: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
        visit: &mut (impl FnMut(Changed<'_>) -> Judged<()> + ?Sized),
    ) -> Judged<()> {
        use terminal_psi::StructuralStorageUse;
        // A plain view can still lend storage whose owner has a domain. Keep
        // that owner's requirements after resolving the captured address.
        check_storage_uses(&operation.kind, |used, effect| {
            if !writes_default_storage(effect) {
                return Ok(());
            }
            let (root, path, payload, selects_field) = match used {
                StructuralStorageUse::Projection(projection) => (
                    projection.root,
                    projection.path.to_vec(),
                    false,
                    projection.field.is_some(),
                ),
                StructuralStorageUse::Place(root) => (root, Vec::new(), true, false),
                StructuralStorageUse::Element { descriptor, path } => {
                    let selected = if descriptor.field.is_some() {
                        let ty = self.carrier(descriptor.root, &[])?;
                        let index = references.type_index();
                        let location = index
                            .descriptor_location(
                                descriptor.root,
                                ty,
                                descriptor.path,
                                descriptor.field,
                            )
                            .ok_or_else(|| {
                                self.error("an element write lost its declared descriptor field")
                            })?;
                        index.descriptor_path(ty, &location.path).ok_or_else(|| {
                            self.error("an element write lost its descriptor storage path")
                        })?
                    } else {
                        descriptor.path.to_vec()
                    };
                    for (root, mut selected) in self.backings(
                        module,
                        descriptor.root,
                        &selected,
                        true,
                        WindowWrite::Store(path),
                        before,
                        references,
                        visit,
                    )? {
                        selected.extend_from_slice(path);
                        if path.is_empty() {
                            let mut disp_elem = descriptor.path.to_vec();
                            disp_elem.push(StructuralPathSegment::AllElements);
                            visit(Changed::Replaced {
                                displayed_root: descriptor.root,
                                displayed_path: &disp_elem,
                                root,
                                path: selected.clone(),
                                call_argument: None,
                            })?;
                        }
                        let changes_member = selected.pop().is_some();
                        visit(Changed::Containing {
                            changes_member,
                            root,
                            path: selected,
                        })?;
                    }
                    return Ok(());
                }
                _ => {
                    return Err(self.error("a default write has no supported storage projection"));
                }
            };
            let replaces_whole = matches!(
                operation.kind,
                OperationKind::WriteOnlyPrimitiveStore { .. }
                    | OperationKind::StoreStructuralField { field: None, .. }
                    | OperationKind::StructuralByteViewFieldStore { field: None, .. }
                    | OperationKind::AtomicAccess { .. }
            );
            for (owner, mut selected) in self.backings(
                module,
                root,
                &path,
                payload,
                WindowWrite::Store(&[]),
                before,
                references,
                visit,
            )? {
                let stripped_view = matches!(
                    selected.last(),
                    Some(StructuralPathSegment::RepresentationView { .. })
                );
                while matches!(
                    selected.last(),
                    Some(StructuralPathSegment::RepresentationView { .. })
                ) {
                    selected.pop();
                }
                if replaces_whole {
                    // A plain byte of a byte view, stored through its captured
                    // element, has no clause of its own; its owners keep theirs.
                    if !self.plain_view_byte(owner, &selected)
                        && (!stripped_view || self.carrier(owner, &selected).is_ok())
                    {
                        visit(Changed::Replaced {
                            displayed_root: root,
                            displayed_path: &path,
                            root: owner,
                            path: selected.clone(),
                            call_argument: None,
                        })?;
                    }
                    if selected.pop().is_none() {
                        continue;
                    }
                }
                visit(Changed::Containing {
                    changes_member: replaces_whole || (selects_field && !stripped_view),
                    root: owner,
                    path: selected,
                })?;
            }
            Ok(())
        })?;
        for (argument_index, argument) in operation.kind.structural_arguments().iter().enumerate() {
            if !matches!(
                argument.access,
                terminal_psi::StructuralAccess::MutableBorrow
                    | terminal_psi::StructuralAccess::WriteOnlyBorrow
            ) {
                continue;
            }
            for (root, mut path) in self.backings(
                module,
                argument.place,
                &argument.path,
                true,
                WindowWrite::ExclusiveCall(self.carrier(argument.place, &argument.path)?),
                before,
                references,
                visit,
            )? {
                let stripped_view = matches!(
                    path.last(),
                    Some(StructuralPathSegment::RepresentationView { .. })
                );
                while matches!(
                    path.last(),
                    Some(StructuralPathSegment::RepresentationView { .. })
                ) {
                    path.pop();
                }
                // A plain byte of a byte view has no clause to lose while it
                // is lent. Its view and that view's owners keep theirs below.
                if !self.plain_view_byte(root, &path)
                    && (!stripped_view || self.carrier(root, &path).is_ok())
                {
                    // The callee maintains its displayed domains. Each possible
                    // lender still owes its own hidden and enclosing rules.
                    visit(Changed::Replaced {
                        displayed_root: argument.place,
                        displayed_path: &argument.path,
                        root,
                        path: path.clone(),
                        call_argument: Some(argument_index),
                    })?;
                }
                if path.pop().is_some() {
                    visit(Changed::Containing {
                        root,
                        path,
                        changes_member: true,
                    })?;
                }
            }
        }
        Ok(())
    }

    #[cfg(test)]
    pub(super) fn append_lost(
        &self,
        result: &mut Vec<DefaultRequirement>,
        displayed_root: PlaceId,
        displayed_path: &[StructuralPathSegment],
        root: PlaceId,
        path: &[StructuralPathSegment],
    ) -> Judged<()> {
        let displayed = self.declared.at(displayed_root, displayed_path);
        self.append_lost_with_delivered(result, &displayed.whole, root, path)
    }

    pub(super) fn append_lost_with_delivered(
        &self,
        result: &mut Vec<DefaultRequirement>,
        delivered: &[StructuralDomainId],
        root: PlaceId,
        path: &[StructuralPathSegment],
    ) -> Judged<()> {
        let carrier = self.carrier(root, path)?;
        let _ = self.declaration(carrier)?;
        let Some((_, _, memberships)) = self.declared.row(root) else {
            return Ok(());
        };
        if memberships.is_empty() {
            return Ok(());
        }
        let mut named = Vec::new();
        if path.is_empty() {
            for &id in &memberships.whole {
                named.extend(self.domain_clauses(
                    id,
                    carrier,
                    path,
                    DefaultDemand::Restoration,
                    delivered,
                )?);
            }
        } else if !memberships.projected.is_empty() {
            for id in memberships.whole_at(path) {
                named.extend(self.domain_clauses(
                    id,
                    carrier,
                    path,
                    DefaultDemand::Restoration,
                    delivered,
                )?);
            }
        }
        if named.is_empty() {
            return Ok(());
        }
        if named.len() > 1 && !named.windows(2).all(|pair| pair[0] < pair[1]) {
            if !named.is_sorted() {
                named.sort_unstable();
            }
            named.dedup();
        }
        let lost = named
            .into_iter()
            .filter(|domain| !delivered.contains(domain))
            .map(|domain| DefaultRequirement {
                root,
                path: path.to_vec(),
                carrier,
                origin: DefaultClause::Domain(domain),
            })
            .collect();
        self.append_unique(result, lost);
        Ok(())
    }

    /// When an exclusive call passes a slice whose element domains were
    /// weakened (`as [-D]`), any predicate-bearing element domain declared on
    /// the lent collection's `[AllElements]` path must still be restored.
    /// For a fixed-length array we owe each element slot's restoration
    /// obligation (so a callee postcondition or later lender writes can repair
    /// it); for a dynamic-length slice, an unproved element predicate rejects.
    pub(super) fn append_lost_element_domains(
        &self,
        result: &mut Vec<DefaultRequirement>,
        displayed_root: PlaceId,
        displayed_path: &[StructuralPathSegment],
        root: PlaceId,
        path: &[StructuralPathSegment],
    ) -> Judged<()> {
        let carrier = self.carrier(root, path)?;
        let shape = &self.declaration(carrier)?.shape;
        let Some((element, fixed_len)) = (match *shape {
            StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
            } => Some((element, Some(length))),
            StructuralTypeShape::FixedArray { element, .. }
            | StructuralTypeShape::ElementView { element, .. } => Some((element, None)),
            _ => None,
        }) else {
            return Ok(());
        };
        if !self
            .declared
            .row(root)
            .is_some_and(|row| !(row.2.projected.is_empty()))
        {
            return Ok(());
        }
        let mut backing_elem_path = path.to_vec();
        backing_elem_path.push(StructuralPathSegment::AllElements);
        let backing_elem = self.declared.at(root, &backing_elem_path).whole;
        if backing_elem.is_empty() {
            return Ok(());
        }
        let mut disp_elem_path = displayed_path.to_vec();
        if disp_elem_path.last() != Some(&StructuralPathSegment::AllElements) {
            disp_elem_path.push(StructuralPathSegment::AllElements);
        }
        let delivered_elem = self.declared.at(displayed_root, &disp_elem_path).whole;
        let mut has_unproved_predicate = false;
        for id in &backing_elem {
            for domain_id in self.domain_clauses(
                *id,
                element,
                &backing_elem_path,
                DefaultDemand::Restoration,
                &delivered_elem,
            )? {
                let row = super::sorted_index_by_u64_id(self.domains, domain_id.get(), |row| {
                    row.id.get()
                })
                .map(|pos| &self.domains[pos]);
                if row.is_some_and(|row| {
                    row.byte_predicate.is_some()
                        || row
                            .predicate
                            .as_ref()
                            .is_some_and(|p| p.proposition != Proposition::Truth)
                }) {
                    has_unproved_predicate = true;
                }
            }
        }
        if !has_unproved_predicate {
            return Ok(());
        }
        if let Some(length) = fixed_len {
            for index in 0..length {
                let mut index_path = path.to_vec();
                index_path.push(StructuralPathSegment::FixedIndex(index));
                self.append_lost_with_delivered(result, &delivered_elem, root, &index_path)?;
            }
            Ok(())
        } else {
            Err(self.error(
                "mutable slice element cast leaves an element domain predicate unproved at handback",
            ))
        }
    }

    pub(super) fn append_unique(
        &self,
        result: &mut Vec<DefaultRequirement>,
        added: Vec<DefaultRequirement>,
    ) {
        for required in added {
            if !result.contains(&required) {
                result.push(required);
            }
        }
    }

    pub(super) fn backings(
        &self,
        module: &TerminalModule,
        root: PlaceId,
        path: &[StructuralPathSegment],
        payload: bool,
        write: WindowWrite<'_>,
        before: crate::descriptor_lifetimes::DescriptorPosition,
        references: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
        visit: &mut (impl FnMut(Changed<'_>) -> Judged<()> + ?Sized),
    ) -> Judged<Vec<(PlaceId, Vec<StructuralPathSegment>)>> {
        use crate::descriptor_results::DescriptorCallOrigin;
        let value_type = self
            .declared
            .row(root)
            .map(|row| row.1)
            .ok_or_else(|| self.error("a default write has no declared source"))?;
        let borrowed_arrival = self.declared.is_borrowed_block_parameter(root);
        if !path.contains(&StructuralPathSegment::Referent)
            && !borrowed_arrival
            && !(payload && self.is_descriptor(self.carrier(root, path)?))
        {
            self.check_window_element_domains(root, path)?;
            return Ok(vec![(root, path.to_vec())]);
        }
        // A provider-owned referent has displayed defaults but no enclosing
        // guest object. A mutable lender tied to an exclusive input is not
        // enough to establish this distinction.
        let provider_descriptor = if let Some(crossing) = path
            .iter()
            .position(|step| *step == StructuralPathSegment::Referent)
        {
            path[crossing + 1..]
                .iter()
                .all(|step| matches!(step, StructuralPathSegment::Field(_)))
                .then(|| {
                    references.type_index().descriptor_location(
                        root,
                        value_type,
                        &path[..crossing],
                        None,
                    )
                })
                .flatten()
        } else if borrowed_arrival
            && path
                .iter()
                .all(|step| matches!(step, StructuralPathSegment::Field(_)))
        {
            Some(crate::descriptor_lifetimes::DescriptorLocation::whole(root))
        } else {
            None
        };
        if let Some(descriptor) = provider_descriptor
            && references
                .symbolic_source_origins(self.machine.id, before, &descriptor)
                .is_some_and(|origins| {
                    !origins.is_empty()
                        && origins.iter().all(|origin| {
                            matches!(
                                origin,
                                crate::descriptor_results::DescriptorSourceOrigin::Provider(_)
                            )
                        })
                })
            && matches!(
                crate::borrowed_loan_source(
                    module,
                    self.machine,
                    references,
                    before,
                    &descriptor,
                    std::iter::empty(),
                )
                .map_err(|detail| self.error(detail))?,
                crate::BorrowedLoanSource::Provider
            )
        {
            return Ok(Vec::new());
        }
        let split = path
            .iter()
            .position(|step| {
                matches!(
                    step,
                    StructuralPathSegment::RuntimeIndex { .. }
                        | StructuralPathSegment::FixedRange { .. }
                )
            })
            .unwrap_or(path.len());
        let (prefix, suffix) = path.split_at(split);
        if suffix.contains(&StructuralPathSegment::Referent) {
            return Err(self.error("default restoration crosses an unresolved indexed reference"));
        }
        let location = references
            .type_index()
            .descriptor_location(root, value_type, prefix, None)
            .ok_or_else(|| self.error("default restoration has no exact descriptor location"))?;
        let captured = if payload
            && !prefix.contains(&StructuralPathSegment::Referent)
            && self.is_descriptor(self.carrier(root, prefix)?)
        {
            references
                .descriptor_backing_storage_family(self.machine.id, before, &location)
                .map_err(|detail| self.error(detail))?
        } else {
            references
                .observed_storage_family(self.machine, before, &location)
                .map_err(|detail| self.error(detail))?
                .ok_or_else(|| self.error("captured storage family is empty"))?
        };
        let mut backings = Vec::new();
        for origin in captured {
            if matches!(
                origin,
                DescriptorCallOrigin::NativeAddress { .. }
                    | DescriptorCallOrigin::AccessFormation { .. }
            ) {
                // The displayed native or placed-access referent supplies its
                // own type's restoration obligations. There is no known
                // enclosing owner with separate structural defaults.
                backings.push((root, path.to_vec()));
                continue;
            }
            let DescriptorCallOrigin::Argument { source, projection } = origin else {
                return Err(self.error("default restoration has no exact captured lender"));
            };
            let (root, mut selected) = if let Some(path) = projection.captured_storage_path() {
                (source, path)
            } else {
                if self.has_no_window_defaults(source, &projection, suffix, write)? {
                    continue;
                }
                if let Some((_, root_type, _)) = self.declared.row(source)
                    && let Some(window) = projection.captured_array_window(
                        self.type_lookup(),
                        *root_type,
                        |(block, index)| {
                            self.machine
                                .block(&block)
                                .is_some_and(|block| (index as usize) < block.operations.len())
                        },
                    )
                    && window.byte_recast
                {
                    // Writing through the view changes part of the captured array.
                    // Its enclosing value must still satisfy its declared invariants.
                    let mut fields = window.selection().to_vec();
                    fields.extend_from_slice(suffix);
                    if let WindowWrite::Store(path) = write {
                        fields.extend_from_slice(path);
                    }
                    if crate::projection_stays_in_inline_storage(
                        self.type_lookup(),
                        window.presentation,
                        &fields,
                    ) {
                        let array = window.backing();
                        if !self.declared.at(source, array).projected.is_empty() {
                            return Err(self.error("a write through a byte window must restore its backing element's declared domain"));
                        }
                        visit(Changed::Containing {
                            root: source,
                            path: array.to_vec(),
                            changes_member: true,
                        })?;
                        continue;
                    }
                }
                if let Some((window_path, window_depth)) = projection.captured_window_carrier_path()
                    && window_depth == window_path.len()
                    && suffix.is_empty()
                {
                    (source, window_path)
                } else {
                    let unique = references
                        .location(self.machine.id, before, &location)
                        .ok_or_else(|| {
                            self.error("default restoration has no unique incoming lender")
                        })?;
                    let value_type =
                        self.declared
                            .row(unique.root)
                            .map(|row| row.1)
                            .ok_or_else(|| {
                                self.error("default restoration lost its incoming carrier")
                            })?;
                    let path = references
                        .type_index()
                        .descriptor_path(value_type, &unique.path)
                        .ok_or_else(|| {
                            self.error("default restoration lost its incoming storage path")
                        })?;
                    (unique.root, path)
                }
            };
            selected.extend_from_slice(suffix);
            self.check_window_element_domains(root, &selected)?;
            if !self.plain_view_byte(root, &selected) {
                self.carrier(root, &selected)?;
            }
            backings.push((root, selected));
        }
        Ok(backings)
    }

    /// A write through a different presentation need not preserve a qualification
    /// declared on a backing element, even when every bit pattern fits its type.
    pub(super) fn check_window_element_domains(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
    ) -> Judged<()> {
        let Some((_, _, memberships)) = self.declared.row(root) else {
            return Ok(());
        };
        if memberships.projected.is_empty() {
            return Ok(());
        }
        for (position, step) in path.iter().enumerate() {
            if matches!(step, StructuralPathSegment::FixedRange { .. })
                && memberships
                    .beneath(&path[..position])
                    .projected
                    .iter()
                    .any(|row| {
                        crate::structural_paths_may_overlap(
                            std::slice::from_ref(step),
                            row.path.iter(),
                        )
                    })
            {
                return Err(self.error("a write through a fixed range must restore its backing element's declared domain"));
            }
        }
        Ok(())
    }

    /// A window can lose its exact offset while retaining all its types.
    /// Find whether this write owes a clause at an unidentifiable offset.
    /// A call can rely on the callee restoring the same typed element.
    /// Hidden memberships and enclosing type invariants still need their owner.
    pub(super) fn has_no_window_defaults(
        &self,
        source: PlaceId,
        projection: &crate::borrowed_storage::Projection,
        suffix: &[StructuralPathSegment],
        write: WindowWrite<'_>,
    ) -> Judged<bool> {
        let Some((_, root_type, memberships)) = self.declared.row(source) else {
            return Ok(false);
        };
        let element_path = match write {
            WindowWrite::Store(path) => path,
            WindowWrite::ExclusiveCall(_) => &[],
        };
        if !memberships.is_empty()
            || suffix.contains(&StructuralPathSegment::Referent)
            || element_path.contains(&StructuralPathSegment::Referent)
        {
            return Ok(false);
        }
        if projection.is_within_region_enclosing_storage() {
            let row = self.declaration(*root_type)?;
            let has_defaults = self.type_has_defaults(*root_type)?
                || matches!(
                    row.shape,
                    StructuralTypeShape::ElementView { element, .. }
                        if self.type_has_defaults(element)?
                );
            return Ok(!has_defaults);
        }
        let Some((mut path, window_depth)) = projection.captured_window_carrier_path() else {
            return Ok(false);
        };
        path.extend_from_slice(suffix);
        path.extend_from_slice(element_path);
        for step in &mut path {
            if matches!(
                step,
                StructuralPathSegment::RuntimeIndex { .. } | StructuralPathSegment::FixedIndex(_)
            ) {
                *step = StructuralPathSegment::AllElements;
            }
        }
        // A representation view can change an element's nominal identity.
        // Only declared subobjects carry their own type invariant into the call.
        let handback = match write {
            WindowWrite::ExclusiveCall(displayed)
                if path.iter().all(|step| {
                    matches!(
                        step,
                        StructuralPathSegment::AllElements
                            | StructuralPathSegment::Case(_)
                            | StructuralPathSegment::Field(_)
                    )
                }) =>
            {
                Some(displayed)
            }
            _ => None,
        };
        let mut empty_inventory = true;
        let mut enclosing_clause = false;
        for length in 0..=path.len() {
            let prefix = &path[..length];
            if matches!(prefix.last(), Some(StructuralPathSegment::Case(_))) {
                continue;
            }
            // A byte of a byte view, such as one element of
            // `@mutable row[a..b] as @mutable [u8; N]`, is a plain `u8`
            // with no defaults or clauses of its own.
            if prefix == [StructuralPathSegment::AllElements]
                && matches!(
                    self.declaration(*root_type)?.shape,
                    StructuralTypeShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                    )
                )
            {
                continue;
            }
            let Some(carrier) =
                crate::qualification_path_carrier(self.type_lookup(), *root_type, prefix)
            else {
                return Ok(false);
            };
            let row = self.declaration(carrier)?;
            if length == path.len()
                && !enclosing_clause
                && let Some(displayed) = handback
            {
                // A checked callee restores the type of a whole value lent to it.
                // The caller still owes the direct clauses of its strict owners.
                if length > window_depth && displayed == carrier {
                    return Ok(true);
                }
                // A subview can hand back all its elements without establishing
                // an invariant on the original, potentially longer collection.
                if length == window_depth
                    && row.requires.is_empty()
                    && let StructuralTypeShape::ElementView {
                        element: expected, ..
                    } = self.declaration(displayed)?.shape
                    && matches!(
                        row.shape,
                        StructuralTypeShape::ElementView { element, .. }
                            | StructuralTypeShape::FixedArray { element, .. } if element == expected
                    )
                {
                    return Ok(true);
                }
            }
            enclosing_clause |= !row.requires.is_empty();
            if self.type_has_defaults(carrier)?
                || matches!(row.shape, StructuralTypeShape::ElementView { element, .. } if self.type_has_defaults(element)?)
            {
                empty_inventory = false;
            }
        }
        Ok(empty_inventory)
    }

    pub(super) fn declared_operation(
        &self,
        operation: &Operation,
    ) -> Judged<Vec<DefaultRequirement>> {
        let mut result = Vec::new();
        match &operation.kind {
            OperationKind::EstablishRecord { .. }
            | OperationKind::EstablishScalarCase { .. }
            | OperationKind::EstablishStructuralCase { .. } => {
                let produced = operation
                    .result
                    .structural()
                    .ok_or_else(|| self.error("a construction produces no storage"))?;
                return self.at(
                    produced.place,
                    &[],
                    produced.structural_type,
                    DefaultDemand::Restoration,
                );
            }
            OperationKind::EstablishZeroedStructural {} => {
                let produced = operation
                    .result
                    .structural()
                    .ok_or_else(|| self.error("a zero establishment produces no storage"))?;
                if !zero_defaults_supported(self.types, produced.structural_type) {
                    return Err(self.error("zero storage has no supported default inventory"));
                }
                self.walk(
                    produced.place,
                    &mut Vec::new(),
                    produced.structural_type,
                    DefaultDemand::Restoration,
                    &mut Vec::new(),
                    &mut result,
                )?;
                return Ok(result);
            }
            OperationKind::EstablishReference {
                storage: Some(_), ..
            } => {
                let produced = operation
                    .result
                    .structural()
                    .ok_or_else(|| self.error("a storage view produces no reference"))?;
                if let StructuralTypeShape::Reference {
                    referent,
                    access:
                        terminal_psi::StructuralAccess::MutableBorrow
                        | terminal_psi::StructuralAccess::WriteOnlyBorrow,
                } = self.declaration(produced.structural_type)?.shape
                {
                    return self.at(
                        produced.place,
                        &[StructuralPathSegment::Referent],
                        referent,
                        DefaultDemand::Restoration,
                    );
                }
            }
            // The remaining operations owe only the defaults of displayed containers.
            OperationKind::EstablishReference { storage: None, .. }
            | OperationKind::CpuSupports { .. }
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
            | OperationKind::ReleaseReference { .. }
            | OperationKind::EstablishScalarArray { .. }
            | OperationKind::EstablishActivationClaim { .. }
            | OperationKind::ReleaseActivationClaim { .. }
            | OperationKind::SplitActivationClaim { .. }
            | OperationKind::MergeActivationClaim { .. }
            | OperationKind::EstablishStructuralArray { .. }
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
            | OperationKind::SelectMachine { .. }
            | OperationKind::CallMachine { .. }
            | OperationKind::Call { .. }
            | OperationKind::CallUnit { .. }
            | OperationKind::CallStructuralScalar { .. }
            | OperationKind::CallStructural { .. }
            | OperationKind::CallStructuralWithScalarArguments { .. }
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
            | OperationKind::BooleanStructuralField { .. }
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
            | OperationKind::AtomicFence { .. } => {}
        }
        for (root, path) in self.displayed_containers(operation) {
            result.extend(self.owners(root, &path, true)?);
        }
        Ok(result)
    }

    /// The displayed values that contain what a store or an exclusive loan
    /// changes: each is named by its path, and every prefix of that path is
    /// a containing value too. A store that replaces a whole value starts at
    /// that value's parent.
    pub(super) fn displayed_containers(
        &self,
        operation: &Operation,
    ) -> Vec<(PlaceId, Vec<StructuralPathSegment>)> {
        let (root, mut path, strict) = match &operation.kind {
            OperationKind::StructuralScalarFieldStore {
                destination, path, ..
            }
            | OperationKind::StructuralByteViewFieldStore {
                destination,
                path,
                field: Some(_),
                ..
            }
            | OperationKind::StoreStructuralField {
                destination,
                path,
                field: Some(_),
                ..
            } => (*destination, path.clone(), false),
            OperationKind::WriteOnlyPrimitiveStore {
                destination, path, ..
            }
            | OperationKind::StoreStructuralField {
                destination,
                path,
                field: None,
                ..
            } => (*destination, path.clone(), true),
            kind => {
                // A callee may change an exclusively lent subplace. The
                // formal's own domains are restored at handback; each strict
                // containing owner owes its defaults at this call instead.
                return kind
                    .structural_arguments()
                    .iter()
                    .filter(|argument| {
                        matches!(
                            argument.access,
                            terminal_psi::StructuralAccess::MutableBorrow
                                | terminal_psi::StructuralAccess::WriteOnlyBorrow
                        )
                    })
                    .filter_map(|argument| {
                        let mut path = argument.path.clone();
                        while matches!(
                            path.last(),
                            Some(StructuralPathSegment::RepresentationView { .. })
                        ) {
                            path.pop();
                        }
                        path.pop().map(|_| (argument.place, path.into_vec()))
                    })
                    .collect();
            }
        };
        if strict {
            while matches!(
                path.last(),
                Some(StructuralPathSegment::RepresentationView { .. })
            ) {
                path.pop();
            }
            if path.pop().is_none() {
                return Vec::new();
            }
        }
        vec![(root, path)]
    }

    pub(super) fn owners(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        changes_member: bool,
    ) -> Judged<Vec<DefaultRequirement>> {
        let mut result = Vec::new();
        for length in (0..=path.len()).rev() {
            let prefix = &path[..length];
            if matches!(
                prefix.last(),
                Some(StructuralPathSegment::Case(_) | StructuralPathSegment::FixedRange { .. })
            ) {
                continue;
            }
            let carrier = self.carrier(root, prefix)?;
            let relative = &path[length..];
            // A field store changes the displayed record. Once changed_storage
            // strips that view, the scalar at the end of the backing path
            // owes restoration of its own defaults without selecting a member.
            let changes_child = changes_member || !relative.is_empty();
            let crosses_leaf = match self.declaration(carrier)?.shape {
                StructuralTypeShape::PrimitiveScalar(_) => changes_child,
                StructuralTypeShape::AtomicCell(_) => true,
                _ => false,
            };
            if crosses_leaf
                && !matches!(
                    relative.first(),
                    Some(StructuralPathSegment::RepresentationView { .. })
                )
            {
                return Err(self.error("a default store owner crosses a scalar leaf"));
            }
            let demand = if changes_child
                && !relative.iter().any(|step| {
                    matches!(
                        step,
                        StructuralPathSegment::Referent
                            | StructuralPathSegment::RepresentationView { .. }
                    )
                }) {
                DefaultDemand::PartialWrite
            } else {
                DefaultDemand::Restoration
            };
            result.extend(self.at(root, prefix, carrier, demand)?);
        }
        Ok(result)
    }

    /// Restate one clause over the common `self` coordinate. Domain declarations
    /// are used only as goals, never as evidence that a mutable value satisfies
    /// its own default.
    pub fn clause(&self, required: &DefaultRequirement) -> Judged<Proposition> {
        required
            .clause_with_index(self.types, self.type_index, self.domains)
            .map_err(|detail| self.error(detail))
    }
}
