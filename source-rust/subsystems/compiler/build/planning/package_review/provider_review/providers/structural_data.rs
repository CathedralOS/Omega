//! Reconcile a structural boundary value with its reviewed data declaration.
//! That declaration carries ownership and the domains written on its fields.
#[cfg(feature = "legacy-typed-trees")]
use arena::IdSet;
use semantic_vocabulary::{PackageKeyIdentity, StructuralTypeId};
#[cfg(feature = "legacy-typed-trees")]
use source_compiler::publication::AcceptedTerminalSource;
#[cfg(feature = "legacy-typed-trees")]
use source_compiler::representations::source_state::data::DataDefinition;
#[cfg(feature = "legacy-typed-trees")]
use source_compiler::representations::source_state::types::{
    DomainConstraintSubject, TypeConstraintNode, TypeReferenceHandle, TypeReferenceNode,
};
#[cfg(feature = "legacy-typed-trees")]
use terminal_psi::{
    BoundaryStructuralResultDeclaration, StructuralPathQualification, StructuralPathSegment,
};
use terminal_psi::{StructuralMultiplicity, StructuralTypeShape};

#[cfg(feature = "legacy-typed-trees")]
pub(super) fn declared_data(
    accepted: &AcceptedTerminalSource,
    root: StructuralTypeId,
    reference: TypeReferenceHandle,
) -> Option<&DataDefinition> {
    let records = accepted.source_records();
    let owner = &records[lookup_sorted_by_key(records, &root, |row| row.record).ok()?];
    let source = accepted.source();
    let data = source.closed_data_definition(reference)?;
    if data.symbol != owner.declaration
        || owner.application.as_ref().is_some_and(|application| {
            if application.type_identity(source) == source.normalized_type_identity(reference) {
                return false;
            }
            // A lifetime-only application shares the declaration's storage across
            // its regions. Both source occurrences must name that exact carrier.
            if data.lifetime_parameters.is_empty() || data.generic_instance.is_some() {
                return true;
            }
            let retained = application
                .scope
                .declared_carrier_identity(source, application.reference);
            let declared =
                source_compiler::representations::source_state::SourceTypeScope::default()
                    .declared_carrier_identity(source, reference);
            retained.is_none() || retained != declared
        })
    {
        return None;
    }
    Some(data)
}

/// Source-free summary of a nominal data declaration used by
/// [`multiplicity_retained_from_summary`] without touching `TypedTrees`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(feature = "legacy-typed-trees"), allow(dead_code))]
pub(super) struct SourceFreeStructuralDataSummary {
    pub is_public: bool,
    pub owner_package: Option<PackageKeyIdentity>,
    pub supply_mode: language_core::DataSupplyMode,
    pub multiplicity: language_core::Multiplicity,
}

/// Check that a published structural type retains its declared non-unrestricted
/// multiplicity directly from `TerminalModule` + source-free summary metadata
/// without touching legacy `TypedTrees`.
#[cfg_attr(not(feature = "legacy-typed-trees"), allow(dead_code))]
pub(super) fn multiplicity_retained_from_summary(
    module: &terminal_psi::TerminalModule,
    structural_type: StructuralTypeId,
    multiplicity: StructuralMultiplicity,
    authored_reference_access: Option<language_core::ReferenceAccess>,
    data: Option<&SourceFreeStructuralDataSummary>,
    private_owner: Option<PackageKeyIdentity>,
) -> bool {
    if multiplicity == StructuralMultiplicity::Unrestricted {
        return true;
    }
    if let Some(declaration) = module.structural_type(structural_type)
        && let StructuralTypeShape::Reference { access, .. } = declaration.shape
    {
        let Some(authored) = authored_reference_access else {
            return false;
        };
        return reference_result_multiplicity_matches(
            authored,
            access,
            declaration.multiplicity,
            multiplicity,
        );
    }
    let Some(data) = data else {
        return false;
    };
    let readable =
        data.is_public || (private_owner.is_some() && data.owner_package == private_owner);
    readable
        && matches!(
            data.supply_mode,
            language_core::DataSupplyMode::CheckedShape
                | language_core::DataSupplyMode::BoundaryOpaque
        )
        && module
            .structural_type(structural_type)
            .is_some_and(|declaration| declaration.multiplicity == multiplicity)
        && matches!(
            (data.multiplicity, multiplicity),
            (
                language_core::Multiplicity::Affine,
                StructuralMultiplicity::Affine
            ) | (
                language_core::Multiplicity::Linear,
                StructuralMultiplicity::Linear
            )
        )
}

#[cfg(feature = "legacy-typed-trees")]
pub(super) fn multiplicity_retained(
    accepted: &AcceptedTerminalSource,
    structural_type: StructuralTypeId,
    multiplicity: StructuralMultiplicity,
    reference: TypeReferenceHandle,
    private_owner: Option<PackageKeyIdentity>,
) -> bool {
    if multiplicity == StructuralMultiplicity::Unrestricted {
        return true;
    }
    let table = accepted.source();
    if !table.contains_type_reference(reference) {
        return false;
    }
    let reference = table.unconstrained_type_reference(reference);
    let authored_reference_access = match table.type_reference(reference) {
        TypeReferenceNode::Reference { access, .. } => Some(*access),
        _ => None,
    };
    let data = declared_data(accepted, structural_type, reference).map(|data| {
        SourceFreeStructuralDataSummary {
            is_public: data.is_public,
            owner_package: accepted
                .source()
                .symbols
                .symbol_package_identity(data.symbol),
            supply_mode: data.supply_mode,
            multiplicity: data.properties.multiplicity,
        }
    });
    multiplicity_retained_from_summary(
        accepted.module(),
        structural_type,
        multiplicity,
        authored_reference_access,
        data.as_ref(),
        private_owner,
    )
}

#[cfg_attr(not(feature = "legacy-typed-trees"), allow(dead_code))]
fn reference_result_multiplicity_matches(
    declared_access: language_core::ReferenceAccess,
    actual_access: terminal_psi::StructuralAccess,
    declaration_multiplicity: StructuralMultiplicity,
    result_multiplicity: StructuralMultiplicity,
) -> bool {
    let expected_access = match declared_access {
        language_core::ReferenceAccess::Shared => terminal_psi::StructuralAccess::SharedBorrow,
        language_core::ReferenceAccess::Mutable => terminal_psi::StructuralAccess::MutableBorrow,
        language_core::ReferenceAccess::WriteOnly => {
            terminal_psi::StructuralAccess::WriteOnlyBorrow
        }
    };
    actual_access == expected_access
        && declaration_multiplicity == result_multiplicity
        && match actual_access {
            terminal_psi::StructuralAccess::MutableBorrow
            | terminal_psi::StructuralAccess::WriteOnlyBorrow => {
                result_multiplicity == StructuralMultiplicity::Affine
            }
            terminal_psi::StructuralAccess::SharedBorrow => {
                result_multiplicity == StructuralMultiplicity::Unrestricted
            }
            _ => false,
        }
}

#[cfg(feature = "legacy-typed-trees")]
pub(super) fn result_multiplicity_retained(
    accepted: &AcceptedTerminalSource,
    result: &BoundaryStructuralResultDeclaration,
    reference: TypeReferenceHandle,
    private_owner: Option<PackageKeyIdentity>,
) -> bool {
    if let Some(declaration) = accepted.module().structural_type(result.structural_type)
        && let StructuralTypeShape::Reference { access, .. } = declaration.shape
    {
        let table = accepted.source();
        if !table.contains_type_reference(reference) {
            return false;
        }
        let TypeReferenceNode::Reference {
            access: declared_access,
            ..
        } = table.type_reference(table.unconstrained_type_reference(reference))
        else {
            return false;
        };
        return reference_result_multiplicity_matches(
            *declared_access,
            access,
            declaration.multiplicity,
            result.multiplicity,
        );
    }
    multiplicity_retained(
        accepted,
        result.structural_type,
        result.multiplicity,
        reference,
        private_owner,
    )
}

/// Expands source-declared domains through transparent aliases and inherited
/// refinement parents so they match the ancestor-closed sets Terminal Psi
/// publishes on structural results and fields, checking visibility on every
/// domain along the chain.
#[cfg(feature = "legacy-typed-trees")]
fn expand_declared_domains(
    source: &source_compiler::representations::source_state::TypedTrees,
    roots: impl IntoIterator<Item = (symbols::SymbolHandle, semantic_vocabulary::SemanticDomainId)>,
    private_owner: Option<PackageKeyIdentity>,
    declared: &mut Vec<(u32, u32, u32)>,
) -> bool {
    let mut pending: Vec<_> = roots.into_iter().collect();
    let mut visited: Vec<(u32, u32, u32)> = Vec::new();
    while let Some((symbol, identity)) = pending.pop() {
        let coordinate = (symbol.arena_index(), symbol.generation(), identity.0);
        match lookup_sorted_tail_first(&visited, &coordinate) {
            Ok(_) => continue,
            Err(slot) if slot == visited.len() => visited.push(coordinate),
            Err(slot) => visited.insert(slot, coordinate),
        }
        let Some(definition) = source.domain_definition(symbol) else {
            return false;
        };
        if !definition.is_public
            && (private_owner.is_none()
                || source.symbols.symbol_package_identity(symbol) != private_owner)
        {
            return false;
        }
        if definition.alias.is_some() {
            let Ok(members) =
                source_compiler::representations::source_state::domain::expanded_alias_members(
                    source, symbol,
                )
            else {
                return false;
            };
            pending.extend(
                members
                    .into_iter()
                    .map(|(leaf, identity)| (leaf.symbol, identity)),
            );
            continue;
        }
        let Some(member) = source.domain_definition_for_instance(symbol, identity) else {
            return false;
        };
        declared.push(coordinate);
        pending.extend(
            source_compiler::representations::source_state::domain::inherited_domain_applications(
                source, member,
            ),
        );
    }
    if declared.len() > 1 {
        declared.sort_unstable();
        declared.dedup();
    }
    true
}

#[cfg(feature = "legacy-typed-trees")]
pub(super) fn result_domains_retained(
    accepted: &AcceptedTerminalSource,
    result: &BoundaryStructuralResultDeclaration,
    reference: TypeReferenceHandle,
    private_owner: Option<PackageKeyIdentity>,
) -> bool {
    if result.qualifications.is_empty() {
        return true;
    }
    if !reference.is_valid() {
        return false;
    }
    let source = accepted.source();
    let table = source;
    let mut current = reference;
    if let TypeReferenceNode::Reference { referee, .. } = table.type_reference(current)
        && accepted
            .module()
            .structural_type(result.structural_type)
            .is_some_and(|decl| {
                matches!(
                    decl.shape,
                    terminal_psi::StructuralTypeShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                            | terminal_psi::ByteSequenceCarrier::BoundedView { .. }
                    )
                )
            })
    {
        current = *referee;
    }
    let mut roots = Vec::new();
    while let TypeReferenceNode::Constrained {
        base_type,
        constraints,
    } = table.type_reference(current)
    {
        for constraint in table.type_reference_constraints(*constraints) {
            if let TypeConstraintNode::Domain(domain) = constraint
                && domain.subject == DomainConstraintSubject::Declared
            {
                roots.push((domain.symbol, domain.semantic_id));
            }
        }
        current = *base_type;
    }
    if roots.is_empty() {
        return false;
    }
    let mut declared = Vec::new();
    if !expand_declared_domains(source, roots, private_owner, &mut declared) {
        return false;
    }
    let origins = &accepted.closure().elaboration().domain_sources;
    let mut published = Vec::with_capacity(result.qualifications.len());
    for &id in &result.qualifications {
        let Some(origin) = accepted
            .module()
            .structural_domain(id)
            .and_then(|decl| origins.get(decl.semantic_domain))
        else {
            return false;
        };
        published.push(origin.application.coordinates());
    }
    if published.len() > 1 {
        published.sort_unstable();
        if published.windows(2).any(|pair| pair[0] == pair[1]) {
            return false;
        }
    }
    declared == published
}

#[cfg(feature = "legacy-typed-trees")]
pub(super) fn field_domains_retained(
    accepted: &AcceptedTerminalSource,
    root: StructuralTypeId,
    published: &[StructuralPathQualification],
    reference: TypeReferenceHandle,
    private_owner: Option<PackageKeyIdentity>,
) -> bool {
    let table = accepted.source();
    let mut root = root;
    let mut path = Vec::new();
    let peeled_reference = if table.contains_type_reference(reference) {
        let mut current = table.unconstrained_type_reference(reference);
        if let TypeReferenceNode::Reference {
            referee, access, ..
        } = table.type_reference(current)
        {
            if let Some(StructuralTypeShape::Reference {
                referent,
                access: published,
            }) = accepted
                .module()
                .structural_type(root)
                .map(|row| &row.shape)
            {
                if super::reference_outputs::structural_access(*access) != *published {
                    return false;
                }
                path.push(StructuralPathSegment::Referent);
                root = *referent;
            }
            current = table.unconstrained_type_reference(*referee);
        }
        Some(current)
    } else {
        None
    };
    let root_shape = accepted
        .module()
        .structural_type(root)
        .map(|declaration| &declaration.shape);
    let reference_root = match (root_shape, reference.is_valid()) {
        (Some(StructuralTypeShape::Reference { referent, .. }), true) => {
            match table.type_reference(table.unconstrained_type_reference(reference)) {
                TypeReferenceNode::Reference { referee, .. } => Some((*referent, *referee)),
                _ => None,
            }
        }
        _ => None,
    };
    let array_root =
        peeled_reference.and_then(
            |current| match (root_shape?, table.type_reference(current)) {
                (
                    StructuralTypeShape::FixedArray { element, .. },
                    TypeReferenceNode::FixedArray { element_type, .. },
                )
                | (
                    StructuralTypeShape::ElementView { element, .. },
                    TypeReferenceNode::Slice { element_type },
                ) => Some((*element, *element_type)),
                _ => None,
            },
        );
    if !published.is_empty() && array_root.is_none() {
        let Some(current) = peeled_reference else {
            return false;
        };
        let checked_root = reference_root.map_or(root, |(referent, _)| referent);
        let referent_is_array = matches!(
            accepted
                .module()
                .structural_type(checked_root)
                .map(|decl| &decl.shape),
            Some(StructuralTypeShape::FixedArray { .. } | StructuralTypeShape::ElementView { .. })
        );
        if !referent_is_array && declared_data(accepted, checked_root, current).is_none() {
            return false;
        }
    }
    let origins = &accepted.closure().elaboration().domain_sources;
    let mut pending = Vec::with_capacity(published.len());
    for row in published {
        let Some(origin) = accepted
            .module()
            .structural_domain(row.domain)
            .and_then(|decl| origins.get(decl.semantic_domain))
        else {
            return false;
        };
        pending.push((row.path.clone(), origin.application.coordinates()));
    }
    pending.sort();
    if pending.windows(2).any(|pair| pair[0] == pair[1]) {
        return false;
    }
    let remaining = pending.len();
    let consumed = vec![false; remaining];
    let mut fields = FieldDomains {
        accepted,
        private_owner,
        pending,
        consumed,
        remaining,
        path,
        active: IdSet::new(),
        empty: IdSet::new(),
    };
    let checked = if let Some((referent, referee)) = reference_root {
        fields.path.push(StructuralPathSegment::Referent);
        fields.check_field(referent, referee, &[])
    } else if let Some((element, element_type)) = array_root {
        fields.path.push(StructuralPathSegment::AllElements);
        fields.check_field(element, element_type, &[])
    } else {
        fields.check_record(root)
    };
    checked.is_some() && fields.remaining == 0
}

#[cfg(feature = "legacy-typed-trees")]
struct FieldDomains<'a> {
    accepted: &'a AcceptedTerminalSource,
    private_owner: Option<PackageKeyIdentity>,
    pending: Vec<(Vec<StructuralPathSegment>, (u32, u32, u32))>,
    consumed: Vec<bool>,
    remaining: usize,
    path: Vec<StructuralPathSegment>,
    active: IdSet<StructuralTypeId>,
    empty: IdSet<StructuralTypeId>,
}

#[cfg(feature = "legacy-typed-trees")]
impl FieldDomains<'_> {
    fn consume_pending(&mut self, coordinate: (u32, u32, u32)) -> Option<()> {
        let index = lookup_sorted_by(&self.pending, |(p, c)| {
            p.as_slice()
                .cmp(self.path.as_slice())
                .then_with(|| c.cmp(&coordinate))
        })
        .ok()?;
        if self.consumed[index] {
            return None;
        }
        self.consumed[index] = true;
        self.remaining -= 1;
        Some(())
    }
    fn check_record(&mut self, record: StructuralTypeId) -> Option<()> {
        if self.empty.contains(record) {
            return Some(());
        }
        let program = self.accepted;
        let source = program.source();
        let records = program.source_records();
        let Ok(index) = lookup_sorted_by_key(records, &record, |row| row.record) else {
            return Some(());
        };
        let owner = &records[index];
        let Some(data) = source.unique_data_definition_by_symbol(owner.declaration) else {
            return Some(());
        };
        if !data.is_public && !self.can_read_private(data.symbol) {
            return Some(());
        }
        // An opaque boundary type exposes no authored source fields; its
        // internal carrier storage carries no projected field qualifications.
        if data.supply_mode == language_core::DataSupplyMode::BoundaryOpaque {
            return Some(());
        }
        if !self.active.insert(record) {
            return None;
        }
        let remaining = self.pending.len();
        let substitutions = owner
            .application
            .as_ref()
            .map_or(&[][..], |application| application.substitutions.as_slice());
        let module = program.module();
        let declaration = module.structural_type(record)?;
        for (case, field) in declaration.shape.fields_with_case() {
            let child = match field.field_type {
                terminal_psi::StructuralFieldType::Structural(child) => Some(child),
                terminal_psi::StructuralFieldType::ByteSequence(_)
                | terminal_psi::StructuralFieldType::PredicateByteSequence { .. } => None,
                _ => continue,
            };
            let coordinate = owner.fields.iter().find(|row| row.field == field.id)?;
            // A quotient of copyable data is stored as its representative,
            // in one field the declaration has no member for: its type is
            // the carrier the declaration names.
            let authored = match &data.quotient {
                Some(quotient) if coordinate.declaration == data.symbol => quotient.carrier,
                _ => {
                    source
                        .data_member_fields(source.data_members(data))
                        .find(|row| row.symbol == coordinate.declaration)?
                        .type_reference
                }
            };
            let depth = self.path.len();
            if let Some(case) = case {
                self.path.push(StructuralPathSegment::Case(case.id));
            }
            self.path.push(StructuralPathSegment::Field(field.identity));
            match child {
                Some(child) => self.check_field(child, authored, substitutions)?,
                None => self.check_byte_sequence_field(authored, substitutions)?,
            }
            self.path.truncate(depth);
        }
        self.active.remove(record);
        if self.pending.len() == remaining {
            self.empty.insert(record);
        }
        Some(())
    }

    fn can_read_private(&self, symbol: symbols::SymbolHandle) -> bool {
        self.private_owner.is_some()
            && self
                .accepted
                .source()
                .symbols
                .symbol_package_identity(symbol)
                == self.private_owner
    }

    fn check_field(
        &mut self,
        mut storage: StructuralTypeId,
        mut reference: TypeReferenceHandle,
        substitutions: &[(symbols::SymbolHandle, TypeReferenceHandle)],
    ) -> Option<()> {
        let source = self.accepted.source();
        let table = source;
        let module = self.accepted.module();
        let mut memberships = Vec::new();
        let mut depth = 0usize;
        loop {
            match table.type_reference(reference) {
                TypeReferenceNode::Named { symbol, .. }
                    if depth < 16 && substitutions.iter().any(|(param, _)| *param == *symbol) =>
                {
                    let (_, replacement) =
                        substitutions.iter().find(|(param, _)| *param == *symbol)?;
                    reference = *replacement;
                    depth += 1;
                }
                TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                } => {
                    for constraint in table.type_reference_constraints(*constraints) {
                        if let TypeConstraintNode::Domain(domain) = constraint
                            && domain.subject == DomainConstraintSubject::Declared
                        {
                            memberships.push(domain);
                        }
                    }
                    reference = *base_type;
                }
                TypeReferenceNode::Reference { referee, .. } => {
                    match module.structural_type(storage)?.shape {
                        StructuralTypeShape::Reference { referent, .. } => {
                            self.path.push(StructuralPathSegment::Referent);
                            storage = referent;
                        }
                        // A borrowed slice carries its backing and length as one value.
                        StructuralTypeShape::ElementView { .. }
                        | StructuralTypeShape::ByteSequence(_)
                            if matches!(
                                table.type_reference(table.unconstrained_type_reference(*referee)),
                                TypeReferenceNode::Slice { .. }
                            ) => {}
                        _ => return None,
                    }
                    reference = *referee;
                }
                _ => break,
            }
        }
        let shape = &module.structural_type(storage)?.shape;
        if matches!(shape, StructuralTypeShape::PrimitiveScalar(_))
            && !terminal_semantics::scalar_qualifications::primitive_qualifications(module, storage)
                .is_empty()
        {
            // Scalar predicates are accounted for with the primitive storage.
            return Some(());
        }
        let mut expanded = Vec::new();
        if !expand_declared_domains(
            source,
            memberships
                .into_iter()
                .map(|domain| (domain.symbol, domain.semantic_id)),
            self.private_owner,
            &mut expanded,
        ) {
            return None;
        }
        for coordinate in expanded {
            self.consume_pending(coordinate)?;
        }
        if matches!(shape, StructuralTypeShape::PrimitiveScalar(_)) {
            return Some(());
        }
        match (shape, table.type_reference(reference)) {
            (
                StructuralTypeShape::FixedArray { element, .. },
                TypeReferenceNode::FixedArray { element_type, .. },
            )
            | (
                StructuralTypeShape::ElementView { element, .. },
                TypeReferenceNode::Slice { element_type },
            ) => {
                self.path.push(StructuralPathSegment::AllElements);
                self.check_field(*element, *element_type, substitutions)
            }
            _ => self.check_record(storage),
        }
    }

    fn check_byte_sequence_field(
        &mut self,
        mut reference: TypeReferenceHandle,
        substitutions: &[(symbols::SymbolHandle, TypeReferenceHandle)],
    ) -> Option<()> {
        let source = self.accepted.source();
        let table = source;
        let mut memberships = Vec::new();
        let mut depth = 0usize;
        loop {
            match table.type_reference(reference) {
                TypeReferenceNode::Named { symbol, .. }
                    if depth < 16 && substitutions.iter().any(|(param, _)| *param == *symbol) =>
                {
                    let (_, replacement) =
                        substitutions.iter().find(|(param, _)| *param == *symbol)?;
                    reference = *replacement;
                    depth += 1;
                }
                TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                } => {
                    for constraint in table.type_reference_constraints(*constraints) {
                        if let TypeConstraintNode::Domain(domain) = constraint
                            && domain.subject == DomainConstraintSubject::Declared
                        {
                            memberships.push(domain);
                        }
                    }
                    reference = *base_type;
                }
                TypeReferenceNode::Reference { referee, .. }
                    if matches!(
                        table.type_reference(table.unconstrained_type_reference(*referee)),
                        TypeReferenceNode::Slice { .. }
                    ) =>
                {
                    reference = *referee;
                }
                _ => break,
            }
        }
        let mut expanded = Vec::new();
        if !expand_declared_domains(
            source,
            memberships
                .into_iter()
                .map(|domain| (domain.symbol, domain.semantic_id)),
            self.private_owner,
            &mut expanded,
        ) {
            return None;
        }
        for coordinate in expanded {
            self.consume_pending(coordinate)?;
        }
        Some(())
    }
}

#[cfg(feature = "legacy-typed-trees")]
fn lookup_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Result<usize, usize> {
    let Some(first) = slice.first() else {
        return Err(0);
    };
    match compare(first) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Ok(last_index),
        std::cmp::Ordering::Less => Err(slice.len()),
        std::cmp::Ordering::Greater => {
            if last_index == 1 {
                Err(1)
            } else {
                match slice[1..last_index].binary_search_by(compare) {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
}

#[cfg(feature = "legacy-typed-trees")]
fn lookup_sorted_by_key<T, K: Ord>(
    slice: &[T],
    target: &K,
    mut key: impl FnMut(&T) -> K,
) -> Result<usize, usize> {
    lookup_sorted_by(slice, |entry| key(entry).cmp(target))
}

#[cfg(feature = "legacy-typed-trees")]
fn lookup_sorted_tail_first<T: Ord>(slice: &[T], target: &T) -> Result<usize, usize> {
    let Some(last) = slice.last() else {
        return Err(0);
    };
    let last_index = slice.len() - 1;
    match last.cmp(target) {
        std::cmp::Ordering::Less => return Err(slice.len()),
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 0 {
        return Err(0);
    }
    match slice[0].cmp(target) {
        std::cmp::Ordering::Greater => Err(0),
        std::cmp::Ordering::Equal => Ok(0),
        std::cmp::Ordering::Less => {
            if last_index == 1 {
                Err(1)
            } else {
                match slice[1..last_index].binary_search(target) {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::reference_result_multiplicity_matches;
    use language_core::ReferenceAccess;
    use terminal_psi::{StructuralAccess, StructuralMultiplicity};

    #[test]
    fn reference_result_multiplicity_matches_declared_access_only() {
        assert!(reference_result_multiplicity_matches(
            ReferenceAccess::Mutable,
            StructuralAccess::MutableBorrow,
            StructuralMultiplicity::Affine,
            StructuralMultiplicity::Affine,
        ));
        assert!(reference_result_multiplicity_matches(
            ReferenceAccess::Shared,
            StructuralAccess::SharedBorrow,
            StructuralMultiplicity::Unrestricted,
            StructuralMultiplicity::Unrestricted,
        ));
        assert!(!reference_result_multiplicity_matches(
            ReferenceAccess::Mutable,
            StructuralAccess::MutableBorrow,
            StructuralMultiplicity::Unrestricted,
            StructuralMultiplicity::Unrestricted,
        ));
        assert!(!reference_result_multiplicity_matches(
            ReferenceAccess::Shared,
            StructuralAccess::MutableBorrow,
            StructuralMultiplicity::Affine,
            StructuralMultiplicity::Affine,
        ));
        assert!(!reference_result_multiplicity_matches(
            ReferenceAccess::Mutable,
            StructuralAccess::MutableBorrow,
            StructuralMultiplicity::Affine,
            StructuralMultiplicity::Linear,
        ));
    }

    #[test]
    fn multiplicity_retained_from_summary_enforces_visibility_supply_and_multiplicity_without_typed_trees()
     {
        use super::{
            PackageKeyIdentity, SourceFreeStructuralDataSummary, StructuralMultiplicity,
            StructuralTypeId, StructuralTypeShape, multiplicity_retained_from_summary,
        };

        let mut module = terminal_psi::TerminalModule::declarations();
        let affine_id = StructuralTypeId::new(1).unwrap();
        module
            .types
            .structural_types
            .push(terminal_psi::StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                quotient_carrier: None,
                owns_linear_claim: false,
                no_code_affine_cleanup: false,
                multiplicity: StructuralMultiplicity::Affine,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                id: affine_id,
                identity: terminal_psi::TerminalIdentityIndex(1),
                shape: StructuralTypeShape::Opaque,
            });
        let owner = PackageKeyIdentity::from_digest([7; 32]).unwrap();
        let other = PackageKeyIdentity::from_digest([8; 32]).unwrap();

        let public_affine = SourceFreeStructuralDataSummary {
            is_public: true,
            owner_package: Some(owner),
            supply_mode: language_core::DataSupplyMode::CheckedShape,
            multiplicity: language_core::Multiplicity::Affine,
        };
        assert!(multiplicity_retained_from_summary(
            &module,
            affine_id,
            StructuralMultiplicity::Affine,
            None,
            Some(&public_affine),
            None,
        ));

        // Private data requires matching private_owner.
        let private_affine = SourceFreeStructuralDataSummary {
            is_public: false,
            ..public_affine
        };
        assert!(multiplicity_retained_from_summary(
            &module,
            affine_id,
            StructuralMultiplicity::Affine,
            None,
            Some(&private_affine),
            Some(owner),
        ));
        assert!(!multiplicity_retained_from_summary(
            &module,
            affine_id,
            StructuralMultiplicity::Affine,
            None,
            Some(&private_affine),
            Some(other),
        ));
        assert!(!multiplicity_retained_from_summary(
            &module,
            affine_id,
            StructuralMultiplicity::Affine,
            None,
            Some(&private_affine),
            None,
        ));

        // Mismatched multiplicity fails closed.
        assert!(!multiplicity_retained_from_summary(
            &module,
            affine_id,
            StructuralMultiplicity::Linear,
            None,
            Some(&public_affine),
            None,
        ));
    }
}
