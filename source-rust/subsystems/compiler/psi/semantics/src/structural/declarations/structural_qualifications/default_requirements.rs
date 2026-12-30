// Builds `DefaultRequirements` inventories, walks structural types for snapshot and restoration
// clauses, and resolves read backings through references.

use super::*;

struct DefaultWalkScratch<'a> {
    path: &'a mut Vec<StructuralPathSegment>,
    active: &'a mut Vec<StructuralTypeId>,
    result: &'a mut Vec<DefaultRequirement>,
}

/// Routed domains that `operation`'s callee contract proves restored on its
/// `argument_index`-th structural parameter at normal handback.
pub(super) fn call_restored_domains(
    module: &TerminalModule,
    operation: &Operation,
    argument_index: usize,
) -> Vec<StructuralDomainId> {
    call_restored_domains_at(module, operation, argument_index, &[])
}

/// Domains that `operation`'s callee contract proves restored at `expected_path`
/// beneath its `argument_index`-th exclusively borrowed structural parameter at
/// normal handback.
pub(super) fn call_restored_domains_at(
    module: &TerminalModule,
    operation: &Operation,
    argument_index: usize,
    expected_path: &[StructuralPathSegment],
) -> Vec<StructuralDomainId> {
    let (parameters, ensures) = if let Some(call) = operation.declared_invocation() {
        match call.callee {
            terminal_psi::TargetMachineCallable::Machine(callee) => {
                let Some(header) =
                    module.invocation_machine_contract(callee, call.required_contract)
                else {
                    return Vec::new();
                };
                (
                    header.structural_parameters.as_slice(),
                    header.membership_ensures.as_slice(),
                )
            }
            terminal_psi::TargetMachineCallable::Boundary(callee) => {
                let Some(boundary) = module.boundary_machine(callee) else {
                    return Vec::new();
                };
                (
                    boundary.structural_parameters.as_slice(),
                    boundary.membership_ensures.as_slice(),
                )
            }
        }
    } else if let Some(call) = operation.kind.callable_invocation() {
        let Some(contract) = module.execution.callables.contract(call.contract) else {
            return Vec::new();
        };
        (
            contract.proof.structural_parameters.as_slice(),
            contract.proof.membership_ensures.as_slice(),
        )
    } else {
        return Vec::new();
    };
    if ensures.is_empty() {
        return Vec::new();
    }
    let Some(formal) = parameters.get(argument_index) else {
        return Vec::new();
    };
    if !matches!(
        formal.access,
        terminal_psi::StructuralAccess::MutableBorrow
            | terminal_psi::StructuralAccess::WriteOnlyBorrow
    ) {
        return Vec::new();
    }
    ensures
        .iter()
        .filter_map(|row| match row {
            terminal_psi::RuntimeDomainMembership::Structural {
                root,
                path,
                version: semantic_vocabulary::ContentPlaceVersion::Current,
                domain,
            } if *root == formal.place => {
                if expected_path.is_empty() {
                    return path.is_empty().then_some(*domain);
                }
                let descriptor_segments = path
                    .iter()
                    .map(|step| match *step {
                        semantic_vocabulary::CanonicalStructuralPathSegment::Field(id) => {
                            crate::descriptor_lifetimes::DescriptorPathSegment::Field(id)
                        }
                        semantic_vocabulary::CanonicalStructuralPathSegment::FixedIndex(index) => {
                            crate::descriptor_lifetimes::DescriptorPathSegment::FixedIndex(index)
                        }
                        semantic_vocabulary::CanonicalStructuralPathSegment::Case(id) => {
                            crate::descriptor_lifetimes::DescriptorPathSegment::Case(id)
                        }
                        semantic_vocabulary::CanonicalStructuralPathSegment::Referent => {
                            crate::descriptor_lifetimes::DescriptorPathSegment::Referent
                        }
                    })
                    .collect::<Vec<_>>();
                let resolved = crate::descriptor_lifetimes::descriptor_path(
                    &module.types.structural_types,
                    formal.structural_type,
                    &descriptor_segments,
                )?;
                (resolved.as_slice() == expected_path).then_some(*domain)
            }
            _ => None,
        })
        .collect()
}

impl<'a> DefaultRequirements<'a> {
    pub fn new(
        types: &'a [StructuralTypeDeclaration],
        domains: &'a [StructuralDomainDeclaration],
        machine: &'a TerminalMachine,
    ) -> Judged<Self> {
        let computed =
            compute_type_defaults(types).map_err(|detail| StructuralQualificationError {
                violation: None,
                machine: Some(machine.id),
                detail,
            })?;
        Ok(Self {
            types,
            type_index: None,
            domains,
            machine,
            declared: Declared::new(machine)?,
            type_defaults: std::borrow::Cow::Owned(computed),
        })
    }

    pub fn with_prepared_defaults(
        types: &'a [StructuralTypeDeclaration],
        domains: &'a [StructuralDomainDeclaration],
        machine: &'a TerminalMachine,
        prepared: &'a PreparedTypeDefaults,
    ) -> Judged<Self> {
        if prepared.as_slice().len() != types.len() {
            return Self::new(types, domains, machine);
        }
        Ok(Self {
            types,
            type_index: None,
            domains,
            machine,
            declared: Declared::new(machine)?,
            type_defaults: std::borrow::Cow::Borrowed(prepared.as_slice()),
        })
    }

    pub fn with_type_index(
        type_index: &'a crate::descriptor_lifetimes::StructuralTypeIndex<'a>,
        domains: &'a [StructuralDomainDeclaration],
        machine: &'a TerminalMachine,
    ) -> Judged<Self> {
        let declared = Declared::new(machine)?;
        Self::with_type_index_and_declared(type_index, domains, machine, declared)
    }

    pub(super) fn with_type_index_and_declared(
        type_index: &'a crate::descriptor_lifetimes::StructuralTypeIndex<'a>,
        domains: &'a [StructuralDomainDeclaration],
        machine: &'a TerminalMachine,
        declared: Declared<'a>,
    ) -> Judged<Self> {
        let type_defaults =
            type_index
                .type_defaults()
                .map_err(|detail| StructuralQualificationError {
                    violation: None,
                    machine: Some(machine.id),
                    detail,
                })?;
        Ok(Self {
            types: type_index.types(),
            type_index: Some(type_index),
            domains,
            machine,
            declared,
            type_defaults: std::borrow::Cow::Borrowed(type_defaults),
        })
    }

    pub(super) fn type_lookup(&self) -> TypeLookup<'a> {
        match self.type_index {
            Some(index) => TypeLookup::Indexed(index),
            None => TypeLookup::Slice(self.types),
        }
    }

    pub(super) fn is_descriptor(&self, id: StructuralTypeId) -> bool {
        match self.type_index {
            Some(index) => index.is_descriptor(id),
            None => crate::descriptor_results::is_descriptor(self.types.iter(), id),
        }
    }

    fn type_position(&self, id: StructuralTypeId) -> Option<usize> {
        match self.type_index {
            Some(index) => index.position(id),
            None => self.types.binary_search_by_key(&id, |row| row.id).ok(),
        }
    }

    pub(super) fn error(&self, detail: &'static str) -> StructuralQualificationError {
        StructuralQualificationError {
            violation: None,
            machine: Some(self.machine.id),
            detail,
        }
    }

    pub(super) fn carrier(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
    ) -> Judged<StructuralTypeId> {
        let value_type = self
            .declared
            .row(root)
            .map(|row| row.1)
            .ok_or_else(|| self.error("a default requirement has no actual storage root"))?;
        crate::runtime_structural_path_tip(self.type_lookup(), value_type, path)
            .map(|row| row.id)
            .ok_or_else(|| self.error("a default requirement has no structural carrier"))
    }

    /// Whether `path` from `root` ends at one byte of a byte view that
    /// declares no membership for its elements, such as `bytes[0]` for
    /// `bytes: @mutable [u8]`.
    ///
    /// Such a byte is a plain `u8`. It has no type row, so `carrier` has
    /// nothing to return for it, and it owes no clause of its own: no type
    /// `requires` and no domain. A byte whose view declares an element
    /// membership is not plain and still reaches `carrier`'s refusal.
    pub(super) fn plain_view_byte(&self, root: PlaceId, path: &[StructuralPathSegment]) -> bool {
        let Some((_, ty, memberships)) = self.declared.row(root) else {
            return false;
        };
        if !matches!(
            crate::runtime_read_projection_tip(self.type_lookup(), *ty, path),
            Some(crate::Position::ByteElement)
        ) {
            return false;
        }
        if memberships.is_empty() {
            return true;
        }
        if !memberships.beneath(path).is_empty() {
            return false;
        }
        let mut every_element = path.to_vec();
        for step in &mut every_element {
            if matches!(
                step,
                StructuralPathSegment::RuntimeIndex { .. } | StructuralPathSegment::FixedIndex(_)
            ) {
                *step = StructuralPathSegment::AllElements;
            }
        }
        memberships.beneath(&every_element).is_empty()
    }

    pub(super) fn declaration(
        &self,
        id: StructuralTypeId,
    ) -> Judged<&'a StructuralTypeDeclaration> {
        self.type_position(id)
            .map(|position| &self.types[position])
            .ok_or_else(|| self.error("a default requirement names an absent carrier"))
    }

    pub(super) fn at(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        carrier: StructuralTypeId,
        demand: DefaultDemand,
    ) -> Judged<Vec<DefaultRequirement>> {
        self.at_except(root, path, carrier, demand, &[])
    }

    /// The default clauses at one place, leaving out the named domains in
    /// `delivered`: a whole stored value carries those memberships itself,
    /// so they owe no clause and need no storage predicate theory.
    pub(super) fn at_except(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        carrier: StructuralTypeId,
        demand: DefaultDemand,
        delivered: &[StructuralDomainId],
    ) -> Judged<Vec<DefaultRequirement>> {
        let mut result = Vec::new();
        for position in 0..self.declaration(carrier)?.requires.len() {
            result.push(DefaultRequirement {
                root,
                path: path.to_vec(),
                carrier,
                origin: DefaultClause::Type(position),
            });
        }
        let mut named = Vec::new();
        if let Some((_, _, memberships)) = self.declared.row(root)
            && !memberships.is_empty()
        {
            if path.is_empty() {
                for &id in &memberships.whole {
                    named.extend(self.domain_clauses(id, carrier, path, demand, delivered)?);
                }
            } else if !memberships.projected.is_empty() {
                for id in memberships.whole_at(path) {
                    named.extend(self.domain_clauses(id, carrier, path, demand, delivered)?);
                }
            }
        }
        if named.len() > 1 && !named.windows(2).all(|pair| pair[0] < pair[1]) {
            if !named.is_sorted() {
                named.sort_unstable();
            }
            named.dedup();
        }
        result.extend(named.into_iter().map(|id| DefaultRequirement {
            root,
            path: path.to_vec(),
            carrier,
            origin: DefaultClause::Domain(id),
        }));
        Ok(result)
    }

    /// Predicate clauses owed by storage with a declared domain at this path.
    pub(super) fn domain_clauses(
        &self,
        id: StructuralDomainId,
        carrier: StructuralTypeId,
        path: &[StructuralPathSegment],
        demand: DefaultDemand,
        delivered: &[StructuralDomainId],
    ) -> Judged<Vec<StructuralDomainId>> {
        let mut named = Vec::new();
        let row = self
            .domains
            .binary_search_by_key(&id, |row| row.id)
            .ok()
            .map(|position| &self.domains[position])
            .ok_or_else(|| self.error("a default requirement names an absent domain"))?;
        if row.carrier != carrier {
            return Err(self.error("a named default requirement has a different carrier"));
        }
        let closure = row
            .required_domain_closure(self.domains)
            .ok_or_else(|| self.error("a named default has incomplete membership requirements"))?;
        for domain in closure {
            if delivered.contains(&domain.id) {
                continue;
            }
            // Replacing a value owes its content. Changing part of a live value
            // preserves a projection that reads no storage, even while its
            // predicate clauses still need to be proved.
            if !domain.complete_predicate_theory
                || domain
                    .content_projection
                    .as_ref()
                    .is_some_and(|projection| match demand {
                        DefaultDemand::Snapshot => false,
                        DefaultDemand::Restoration => true,
                        DefaultDemand::PartialWrite => {
                            !crate::domain_preservation::content_observes_no_storage(
                                &projection.expression,
                            )
                        }
                    })
            {
                return Err(self.error("a named default has no complete storage predicate theory"));
            }
            if domain.predicate.is_some() || domain.byte_predicate.is_some() {
                if path
                    .iter()
                    .any(|step| matches!(step, StructuralPathSegment::Referent))
                {
                    // A marker domain has no storage predicate to restore.
                    // Its issuer still controls partial writes through the loan.
                    if domain.byte_predicate.is_none()
                        && domain
                            .predicate
                            .as_ref()
                            .is_some_and(|predicate| predicate.proposition == Proposition::Truth)
                    {
                        continue;
                    }
                    // Snapshot inventory covers inline lender defaults, never a
                    // reference display. Restoration on a partial write through
                    // a qualified mutable reference still owes the displayed
                    // domain's predicate.
                    if matches!(demand, DefaultDemand::Snapshot) {
                        return Err(
                            self.error("a reference display is not a lender's declared default")
                        );
                    }
                }
                named.push(domain.id);
            }
        }
        Ok(named)
    }

    /// The complete declared defaults at one actual storage occurrence.
    /// These select obligations; callers must still check that the occurrence
    /// is initialized and outside every outstanding restoration window.
    pub fn storage(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
    ) -> Judged<Vec<DefaultRequirement>> {
        self.at(
            root,
            path,
            self.carrier(root, path)?,
            DefaultDemand::Restoration,
        )
    }

    /// The default clauses at one exact storage place for snapshot naming.
    /// Returns both type `requires` and declared domain predicates at `(root, path)`.
    pub fn snapshot_at(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        carrier: StructuralTypeId,
    ) -> Judged<Vec<DefaultRequirement>> {
        self.at(root, path, carrier, DefaultDemand::Snapshot)
    }

    /// Declared roots and concrete projected qualification paths that carry
    /// default clauses directly, validating every declared inline qualification's
    /// predicate theory without expanding fixed arrays.
    pub fn declared_snapshot_seeds(
        &self,
    ) -> Judged<Vec<(PlaceId, Vec<StructuralPathSegment>, StructuralTypeId)>> {
        let demand = DefaultDemand::Snapshot;
        let mut seeds = Vec::new();
        for (place, ty, memberships) in &self.declared.declared {
            if self
                .machine
                .result
                .structural()
                .is_some_and(|result| result.place == *place)
            {
                continue;
            }
            if !self.declaration(*ty)?.requires.is_empty() || !memberships.whole.is_empty() {
                seeds.push((*place, Vec::new(), *ty));
            }
            for qualified in &memberships.projected {
                // Reference displays are independent storage, not inline lender defaults.
                if qualified
                    .path
                    .iter()
                    .any(|step| matches!(step, StructuralPathSegment::Referent))
                {
                    continue;
                }
                let leaf =
                    crate::qualification_path_carrier(self.type_lookup(), *ty, &qualified.path)
                        .ok_or_else(|| {
                            self.error("a default inventory names an absent element path")
                        })?;
                let _ =
                    self.domain_clauses(qualified.domain, leaf, &qualified.path, demand, &[])?;
                if !qualified
                    .path
                    .iter()
                    .any(|step| matches!(step, StructuralPathSegment::AllElements))
                {
                    seeds.push((*place, qualified.path.to_vec(), leaf));
                }
            }
        }
        Ok(seeds)
    }

    /// Name the held storage visible to the machine. At each fixed array the
    /// caller can select the observed indices, or request the full extent.
    /// Explicit projected qualifications and restoration have independent demands.
    pub fn declared(
        &self,
        observed_indices: impl Fn(PlaceId, &[StructuralPathSegment], u64) -> Option<Vec<u64>>,
    ) -> Judged<Vec<DefaultRequirement>> {
        let mut path = Vec::new();
        let mut active = Vec::new();
        let mut result = Vec::new();
        for (place, ty, _) in &self.declared.declared {
            if self
                .machine
                .result
                .structural()
                .is_some_and(|result| result.place == *place)
            {
                continue;
            }
            path.clear();
            active.clear();
            let mut scratch = DefaultWalkScratch {
                path: &mut path,
                active: &mut active,
                result: &mut result,
            };
            self.walk_with(
                *place,
                *ty,
                DefaultDemand::Snapshot,
                &observed_indices,
                &mut scratch,
            )?;
        }
        Ok(result)
    }

    pub(super) fn type_has_defaults(&self, carrier: StructuralTypeId) -> Judged<bool> {
        self.type_position(carrier)
            .map(|position| self.type_defaults[position])
            .ok_or_else(|| self.error("a default inventory names an absent carrier"))
    }

    /// Whether any declared place in this machine carries a structural domain
    /// or reaches a type with default restoration requirements (including
    /// through `Reference` referents, `ElementView` elements, and
    /// `RepresentationView` segments), or the machine builds zero-initialized
    /// structural storage. When `false`, every operation in this machine has
    /// an empty `DefaultRequirement` list.
    pub fn machine_has_any_defaults(&self) -> Judged<bool> {
        for &(_, ty, ref memberships) in &self.declared.declared {
            if !memberships.is_empty() || self.type_has_defaults(ty)? {
                return Ok(true);
            }
        }
        if self
            .machine
            .operations()
            .any(|operation| matches!(operation.kind, OperationKind::EstablishZeroedStructural {}))
        {
            return Ok(true);
        }
        if !self.type_defaults.iter().any(|&has_defaults| has_defaults) {
            return Ok(false);
        }
        // `type_has_defaults` intentionally skips `Reference` and `ElementView`
        // targets because they are not inline descendants of a lender, yet
        // `EstablishReference { storage: Some(_) }`, writes through borrowed
        // references/element views, and `RepresentationView` projections can
        // still owe default clauses on their target types.
        let mut seen = vec![false; self.types.len()];
        let mut pending = Vec::new();
        let enqueue =
            |target: StructuralTypeId, seen: &mut [bool], pending: &mut Vec<StructuralTypeId>| {
                if let Some(position) = self.type_position(target)
                    && !std::mem::replace(&mut seen[position], true)
                {
                    pending.push(target);
                }
            };
        for &(_, ty, _) in &self.declared.declared {
            enqueue(ty, &mut seen, &mut pending);
        }
        for operation in self.machine.operations() {
            operation.kind.visit_storage_uses_with_arguments(
                |_| true,
                |used, _| {
                    let segments: &[StructuralPathSegment] = match used {
                        terminal_psi::StructuralStorageUse::Projection(projection) => {
                            projection.path
                        }
                        terminal_psi::StructuralStorageUse::Element { descriptor, path } => {
                            for segment in descriptor.path {
                                if let StructuralPathSegment::RepresentationView {
                                    structural_type,
                                    ..
                                } = *segment
                                {
                                    enqueue(structural_type, &mut seen, &mut pending);
                                }
                            }
                            path
                        }
                        terminal_psi::StructuralStorageUse::Type(target) => {
                            enqueue(target, &mut seen, &mut pending);
                            return;
                        }
                        terminal_psi::StructuralStorageUse::Place(_)
                        | terminal_psi::StructuralStorageUse::Canonical { .. }
                        | terminal_psi::StructuralStorageUse::ObservedField { .. } => return,
                    };
                    for segment in segments {
                        if let StructuralPathSegment::RepresentationView {
                            structural_type, ..
                        } = *segment
                        {
                            enqueue(structural_type, &mut seen, &mut pending);
                        }
                    }
                },
            );
            for argument in operation.kind.structural_arguments() {
                for segment in &argument.path {
                    if let StructuralPathSegment::RepresentationView {
                        structural_type, ..
                    } = *segment
                    {
                        enqueue(structural_type, &mut seen, &mut pending);
                    }
                }
            }
        }
        while let Some(ty) = pending.pop() {
            if self.type_has_defaults(ty)? {
                return Ok(true);
            }
            let declaration = self.declaration(ty)?;
            match &declaration.shape {
                StructuralTypeShape::Reference { referent, .. } => {
                    enqueue(*referent, &mut seen, &mut pending);
                }
                StructuralTypeShape::ElementView { element, .. }
                | StructuralTypeShape::FixedArray { element, .. } => {
                    enqueue(*element, &mut seen, &mut pending);
                }
                StructuralTypeShape::Record { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. } => {
                    for (_, field) in declaration.shape.fields_with_case() {
                        if let terminal_psi::StructuralFieldType::Structural(nested) =
                            field.field_type
                        {
                            enqueue(nested, &mut seen, &mut pending);
                        }
                    }
                }
                StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::TypeParameter => {}
            }
        }
        Ok(false)
    }

    /// Whether `(root, path)` has any declared whole or projected domain membership.
    #[inline]
    pub fn has_declared_memberships(&self, root: PlaceId, path: &[StructuralPathSegment]) -> bool {
        self.declared.row(root).is_some_and(|(_, _, memberships)| {
            !memberships.is_empty()
                && (path.is_empty() && !memberships.whole.is_empty()
                    || !memberships.projected.is_empty())
        })
    }

    /// The declared domain IDs at `(root, path)` validated under snapshot
    /// demand, without allocating `DefaultRequirement` rows or cloning `path`.
    pub fn snapshot_domains_at(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        carrier: StructuralTypeId,
    ) -> Judged<Vec<StructuralDomainId>> {
        let demand = DefaultDemand::Snapshot;
        let mut named = Vec::new();
        if let Some((_, _, memberships)) = self.declared.row(root)
            && !memberships.is_empty()
        {
            if path.is_empty() {
                for &id in &memberships.whole {
                    named.extend(self.domain_clauses(id, carrier, path, demand, &[])?);
                }
            } else if !memberships.projected.is_empty() {
                for id in memberships.whole_at(path) {
                    named.extend(self.domain_clauses(id, carrier, path, demand, &[])?);
                }
            }
        }
        if named.len() > 1 && !named.windows(2).all(|pair| pair[0] < pair[1]) {
            if !named.is_sorted() {
                named.sort_unstable();
            }
            named.dedup();
        }
        Ok(named)
    }

    /// Whether `root` has any declared whole or projected domain membership at any path.
    #[inline]
    pub fn root_has_declared_memberships(&self, root: PlaceId) -> bool {
        self.declared
            .row(root)
            .is_some_and(|(_, _, memberships)| !memberships.is_empty())
    }

    /// Whether `root` has any declared projected membership containing `AllElements`.
    #[inline]
    pub fn root_has_wildcard_memberships(&self, root: PlaceId) -> bool {
        self.declared.has_wildcard_membership(root)
    }

    pub(super) fn projected_beneath(&self, root: PlaceId, path: &[StructuralPathSegment]) -> bool {
        self.declared.row(root).is_some_and(|row| {
            row.2.projected.iter().any(|qualified| {
                StructuralPathQualification::selected_suffix(&qualified.path, path).is_some()
            })
        })
    }

    /// Reports whether every `Case` step in `suffix` selects that sum's
    /// zero-initialized first case.
    fn zero_active_suffix(
        &self,
        root: StructuralTypeId,
        suffix: &[StructuralPathSegment],
    ) -> Judged<bool> {
        for (index, step) in suffix.iter().enumerate() {
            let StructuralPathSegment::Case(case_id) = step else {
                continue;
            };
            let carrier =
                crate::qualification_path_carrier(self.type_lookup(), root, &suffix[..index])
                    .ok_or_else(|| {
                        self.error("a default inventory names an absent element path")
                    })?;
            let shape = &self.declaration(carrier)?.shape;
            if shape.sum_cases().is_none() {
                return Err(self.error("a default inventory names a case on a non-sum carrier"));
            }
            if shape.zero_case().map(|(case, _)| case.id) != Some(*case_id) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn walk(
        &self,
        root: PlaceId,
        path: &mut Vec<StructuralPathSegment>,
        carrier: StructuralTypeId,
        demand: DefaultDemand,
        active: &mut Vec<StructuralTypeId>,
        result: &mut Vec<DefaultRequirement>,
    ) -> Judged<()> {
        let mut scratch = DefaultWalkScratch {
            path,
            active,
            result,
        };
        self.walk_with(root, carrier, demand, &|_, _, _| None, &mut scratch)
    }

    fn walk_with(
        &self,
        root: PlaceId,
        carrier: StructuralTypeId,
        demand: DefaultDemand,
        observed: &impl Fn(PlaceId, &[StructuralPathSegment], u64) -> Option<Vec<u64>>,
        scratch: &mut DefaultWalkScratch<'_>,
    ) -> Judged<()> {
        if scratch.active.contains(&carrier) {
            return Err(self.error("recursive inline storage has no finite default inventory"));
        }
        scratch.active.push(carrier);
        let zero = matches!(demand, DefaultDemand::Restoration);
        scratch
            .result
            .extend(self.at(root, scratch.path, carrier, demand)?);
        match &self.declaration(carrier)?.shape {
            StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
            } => {
                let element_has_defaults = self.type_has_defaults(*element)?;
                let mut selected = Vec::new();
                let mut all = element_has_defaults;
                if let Some(row) = self.declared.row(root) {
                    for qualified in &row.2.projected {
                        let Some(suffix) = StructuralPathQualification::selected_suffix(
                            &qualified.path,
                            scratch.path,
                        ) else {
                            continue;
                        };
                        match suffix.first() {
                            Some(StructuralPathSegment::FixedIndex(index)) if *index < *length => {
                                selected.push(*index);
                            }
                            Some(StructuralPathSegment::AllElements) => {
                                // A marker adds no storage predicate, regardless of array length.
                                let leaf = crate::qualification_path_carrier(
                                    self.type_lookup(),
                                    *element,
                                    &suffix[1..],
                                )
                                .ok_or_else(|| {
                                    self.error("a default inventory names an absent element path")
                                })?;
                                // Only the selected zero case contributes a payload qualification.
                                if zero && !self.zero_active_suffix(*element, &suffix[1..])? {
                                    continue;
                                }
                                all |= !self
                                    .domain_clauses(
                                        qualified.domain,
                                        leaf,
                                        &qualified.path,
                                        demand,
                                        &[],
                                    )?
                                    .is_empty();
                            }
                            None => {}
                            _ => {
                                return Err(self.error(
                                    "a default inventory has no concrete array qualification path",
                                ));
                            }
                        }
                    }
                }
                // A wildcard applies its predicate to every element. Only observed
                // coordinates need snapshot identities. Explicit index qualifications
                // above and the independent restoration obligations remain exact.
                if all
                    && matches!(demand, DefaultDemand::Snapshot)
                    && let Some(indices) = observed(root, scratch.path, *length)
                {
                    selected.extend(indices.into_iter().filter(|index| index < length));
                    all = false;
                }
                if selected.len() > 1 && !selected.windows(2).all(|pair| pair[0] < pair[1]) {
                    if !selected.is_sorted() {
                        selected.sort_unstable();
                    }
                    selected.dedup();
                }
                let mut visit = |index| {
                    scratch.path.push(StructuralPathSegment::FixedIndex(index));
                    let before = scratch.result.len();
                    let walked = self.walk_with(root, *element, demand, observed, scratch);
                    scratch.path.pop();
                    walked.map(|()| scratch.result.len() != before)
                };
                if all && zero {
                    // An indexed qualification may distinguish its element. Every
                    // other element starts with the same type, zero case, and
                    // wildcard qualifications. If its active fields owe no clauses,
                    // walking the rest cannot add an obligation.
                    let prefix = selected
                        .iter()
                        .enumerate()
                        .take_while(|(position, index)| **index == *position as u64)
                        .count();
                    let representative = prefix as u64;
                    for &index in &selected[..prefix] {
                        visit(index)?;
                    }
                    if representative < *length {
                        if visit(representative)? {
                            for index in representative + 1..*length {
                                visit(index)?;
                            }
                        } else {
                            for &index in &selected[prefix..] {
                                visit(index)?;
                            }
                        }
                    }
                } else if all {
                    for index in 0..*length {
                        visit(index)?;
                    }
                } else {
                    for index in selected {
                        visit(index)?;
                    }
                }
            }
            // A symbolic zero has no individual element coordinates. The
            // zero vocabulary check permits only ungated primitive elements,
            // so there is no nested default clause to inventory here.
            StructuralTypeShape::FixedArray {
                length:
                    terminal_psi::ArrayExtent::Parameter { .. }
                    | terminal_psi::ArrayExtent::Application(_),
                ..
            } if zero => {}
            StructuralTypeShape::Record { fields, .. } => {
                self.fields(root, fields, demand, observed, scratch)?;
            }
            shape @ (StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }) => {
                let (common, cases) = shape.sum_members().expect("matched sum shape");
                self.fields(root, common, demand, observed, scratch)?;
                let cases = if zero {
                    let (selected, _) = shape
                        .zero_case()
                        .ok_or_else(|| self.error("zero storage selects no declared case"))?;
                    std::slice::from_ref(selected)
                } else {
                    cases
                };
                for case in cases {
                    scratch.path.push(StructuralPathSegment::Case(case.id));
                    self.fields(root, &case.fields, demand, observed, scratch)?;
                    scratch.path.pop();
                }
            }
            // References are independent storage, not inline descendants.
            // Their display never contributes the lender's default clauses.
            StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. } => {}
            _ if !zero => {}
            _ => return Err(self.error("zero storage has no supported default inventory")),
        }
        scratch.active.pop();
        Ok(())
    }

    fn fields(
        &self,
        root: PlaceId,
        fields: &[terminal_psi::StructuralFieldDeclaration],
        demand: DefaultDemand,
        observed: &impl Fn(PlaceId, &[StructuralPathSegment], u64) -> Option<Vec<u64>>,
        scratch: &mut DefaultWalkScratch<'_>,
    ) -> Judged<()> {
        for field in fields {
            if let terminal_psi::StructuralFieldType::Structural(nested) = field.field_type {
                scratch
                    .path
                    .push(StructuralPathSegment::Field(field.identity));
                if self.type_has_defaults(nested)? || self.projected_beneath(root, scratch.path) {
                    self.walk_with(root, nested, demand, observed, scratch)?;
                }
                scratch.path.pop();
            }
        }
        Ok(())
    }

    /// Plain storage needs no descriptor graph. Prepare one only when this
    /// machine can write through borrowed storage or a borrowed successor.
    pub fn needs_borrowed_storage(&self) -> bool {
        let writes = self
            .machine
            .operations()
            .any(|operation| operation_writes_default_storage(&operation.kind));
        writes
            && (self.machine.blocks.iter().any(|block| {
                block
                    .structural_parameters
                    .iter()
                    .any(|parameter| parameter.access != terminal_psi::StructuralAccess::Owned)
            }) || self
                .declared
                .declared
                .iter()
                .any(|(_, ty, _)| self.type_has_borrowed_storage(*ty)))
    }

    /// A call result or a descriptor copied through a reference can carry a
    /// scalar read back to storage under a different root.
    pub fn has_borrowed_read_source(&self) -> bool {
        self.machine.operations().any(|operation| {
            (operation.kind.declared_invocation().is_some()
                || operation.kind.callable_invocation().is_some()
                || matches!(&operation.kind, OperationKind::StructuralLeafCopy { path, .. }
                    if path.contains(&StructuralPathSegment::Referent)))
                && operation
                    .result
                    .structural()
                    .is_some_and(|result| self.type_has_borrowed_storage(result.structural_type))
        })
    }

    pub(super) fn type_has_borrowed_storage(&self, type_id: StructuralTypeId) -> bool {
        if let Some(index) = self.type_index {
            return index.has_borrowed_storage(type_id);
        }
        terminal_psi::structural_type_has_borrowed_storage_by(
            |id| {
                self.types
                    .binary_search_by_key(&id, |row| row.id)
                    .ok()
                    .map(|position| &self.types[position])
            },
            type_id,
        )
    }

    /// Resolve concrete guest backing locations for a read path that crosses a
    /// reference descriptor. Returns empty when no concrete guest path applies
    /// (such as a provider referent, window, or native address).
    pub fn resolved_read_backings(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        before: crate::descriptor_lifetimes::DescriptorPosition,
        references: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
    ) -> Vec<(PlaceId, Vec<StructuralPathSegment>)> {
        use crate::descriptor_results::DescriptorCallOrigin;
        let Some(last_ref) = path
            .iter()
            .rposition(|step| *step == StructuralPathSegment::Referent)
        else {
            return Vec::new();
        };
        let Some((_, ty, _)) = self.declared.row(root) else {
            return Vec::new();
        };
        let (prefix, suffix) = path.split_at(last_ref + 1);
        if prefix.iter().any(|step| {
            matches!(
                step,
                StructuralPathSegment::RuntimeIndex { .. }
                    | StructuralPathSegment::FixedRange { .. }
            )
        }) {
            return Vec::new();
        }
        let Some(location) = references
            .type_index()
            .descriptor_location(root, *ty, prefix, None)
        else {
            return Vec::new();
        };
        let Ok(Some(captured)) =
            references.observed_storage_family(self.machine, before, &location)
        else {
            return Vec::new();
        };
        let mut backings = Vec::new();
        for origin in captured {
            let DescriptorCallOrigin::Argument { source, projection } = origin else {
                continue;
            };
            if projection.is_native_enclosing_storage()
                || projection.is_within_region_enclosing_storage()
            {
                continue;
            }
            // Naming a scalar snapshot can follow an exact referent crossing.
            // This gives the checker a place to query for the read; its reaching
            // storage analysis still decides which version, if any, is known.
            let Ok(mut selected) = projection.captured_address_path() else {
                continue;
            };
            selected.extend_from_slice(suffix);
            backings.push((source, selected));
        }
        backings
    }
}

impl crate::descriptor_lifetimes::StructuralTypeIndex<'_> {
    pub(crate) fn defaults_through_references(&self) -> Box<[bool]> {
        use terminal_psi::{StructuralFieldType, StructuralTypeShape};
        let types = self.types();
        let Ok(inline) = self.type_defaults() else {
            return vec![true; types.len()].into_boxed_slice();
        };
        let mut reaches = inline.to_vec();
        let mut edges = Vec::new();
        for (parent, declaration) in types.iter().enumerate() {
            let mut connect = |child| {
                if let Some(slot) = self.unique_position(child) {
                    edges.push((slot as u32, parent as u32))
                } else {
                    reaches[parent] = true;
                }
            };
            if let StructuralTypeShape::Reference {
                referent: child, ..
            }
            | StructuralTypeShape::FixedArray { element: child, .. }
            | StructuralTypeShape::ElementView { element: child, .. } = declaration.shape
            {
                connect(child);
            }
            for (_, field) in declaration.shape.fields_with_case() {
                if let StructuralFieldType::Structural(child) = field.field_type {
                    connect(child);
                }
            }
        }
        if crate::dependents::mark_dependents(&edges, &mut reaches).is_err() {
            reaches.fill(true);
        }
        reaches.into_boxed_slice()
    }
}
