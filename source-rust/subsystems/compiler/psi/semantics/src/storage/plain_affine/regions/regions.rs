// Qualification protection, canonical inline affine projections, and store
// target classification over `RegionPool` / `RegionHandle`.
//
// Scope boundary: this module owns canonical inline region paths, nominal
// decomposition protection, and store classification. Flat POD region tries and
// join frontiers live in `region_arena.rs`; CFG fixpoint iteration and edge
// cleanup live in `walk/`; scalar index proofs live in `index_relations.rs`;
// placed and resident extent accessors live in `placed.rs` and `resident.rs`.

use super::*;

pub(super) fn owned_qualification_region<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    root: semantic_vocabulary::StructuralTypeId,
    path: &[terminal_psi::StructuralPathSegment],
) -> Option<Option<Vec<Segment>>> {
    if let Some(at) = path
        .iter()
        .position(|step| *step == terminal_psi::StructuralPathSegment::Referent)
        && let Some((_, descriptor)) =
            crate::canonical_static_projection(types.clone(), root, &path[..at])
        && matches!(
            descriptor.shape,
            terminal_psi::StructuralTypeShape::Reference { .. }
        )
    {
        return None;
    }
    Some(crate::canonical_inline_region(types, root, path))
}

impl Decomposition {
    /// Keep the whole restriction when a projection cannot be resolved to an
    /// inline storage region (for example, membership of every array element).
    pub(super) fn protect(&mut self, path: Option<Vec<Segment>>) {
        let Some(path) = path.filter(|path| !path.is_empty()) else {
            *self = Self::QualifiedRoot;
            return;
        };
        match self {
            Self::Plain => {
                *self = Self::QualifiedFields(std::sync::Arc::new(vec![path]));
            }
            Self::QualifiedFields(paths) => {
                if let Err(insert_index) = paths.binary_search(&path) {
                    std::sync::Arc::make_mut(paths).insert(insert_index, path);
                }
            }
            Self::QualifiedRoot => {}
        }
    }

    pub(super) fn requires_conservation_at(&self, path: &[Segment]) -> bool {
        match self {
            Self::Plain => false,
            Self::QualifiedFields(fields) => fields.iter().any(|field| path.starts_with(field)),
            Self::QualifiedRoot => true,
        }
    }
}

impl Root {
    /// Moving one field leaves the other record or active payload fields with
    /// their own dispositions. A claim on the wrapper still needs its owner.
    pub(super) fn can_dispose_remaining_fields(
        &self,
        declaration: &StructuralTypeDeclaration,
    ) -> bool {
        self.multiplicity != terminal_psi::StructuralMultiplicity::Linear
            && !declaration.owns_linear_claim
            && declaration.nominal_cleanup.is_none()
            && matches!(
                declaration.shape,
                StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
            )
    }
}

impl FrontierPass<'_> {
    pub(super) fn settled(self) -> bool {
        !matches!(self, Self::FindJoins)
    }
}

impl<'a> Components<'a> {
    pub(super) fn fields(
        &self,
    ) -> impl DoubleEndedIterator<
        Item = (
            Option<semantic_vocabulary::StructuralCaseId>,
            &'a terminal_psi::StructuralFieldDeclaration,
        ),
    > + '_ {
        self.common.iter().map(|field| (None, field)).chain(
            self.case
                .into_iter()
                .flat_map(|case| case.fields.iter().map(move |field| (Some(case.id), field))),
        )
    }
}

impl WindowBacking {
    pub(super) fn targets(&self) -> &[BackingPath] {
        match self {
            Self::Exact(target) => std::slice::from_ref(target),
            Self::Resident(_) => &[],
            Self::Alternatives(targets) => targets,
        }
    }
    /// The one storage a window names, when it names exactly one.
    pub(super) fn exact(self) -> Option<BackingPath> {
        match self {
            Self::Exact(target) => Some(target),
            Self::Resident(_) | Self::Alternatives(_) => None,
        }
    }
}

pub(super) fn affine_path_tip<'a>(
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'a>,
    mut root: StructuralTypeId,
    path: &[AffineSegment],
) -> Option<&'a StructuralTypeDeclaration> {
    let mut case_fields: Option<&[terminal_psi::StructuralFieldDeclaration]> = None;
    for segment in path {
        let declaration = types.find(root)?;
        match segment {
            AffineSegment::Static(Segment::Referent) | AffineSegment::Window { .. } => return None,
            AffineSegment::Static(Segment::Case(case_id)) => {
                if case_fields.is_some() {
                    return None;
                }
                let cases = declaration.shape.sum_cases()?;
                let case = terminal_psi::find_structural_case(cases, *case_id)?;
                case_fields = Some(case.fields.as_slice());
            }
            AffineSegment::Static(Segment::Field(field_id)) => {
                let fields = match case_fields.take() {
                    Some(fields) => fields,
                    None => match &declaration.shape {
                        terminal_psi::record_or_mixed_shape_pattern!(fields) => fields.as_slice(),
                        _ => return None,
                    },
                };
                let mut matching = fields.iter().filter(|field| field.id == *field_id);
                let field = matching.next()?;
                if matching.next().is_some() || field.relevance.is_erased() {
                    return None;
                }
                root = match &field.field_type {
                    terminal_psi::StructuralFieldType::Structural(child) => *child,
                    leaf if leaf.byte_sequence_carrier().is_some()
                        || (leaf.atomic_cell_type().is_some()
                            && field.inline_carrier.is_some()) =>
                    {
                        let carrier = types.find(field.inline_carrier?)?;
                        crate::inline_carrier_declaration(std::iter::once(carrier), field)?.id
                    }
                    _ => return None,
                };
            }
            AffineSegment::Static(Segment::FixedIndex(_)) | AffineSegment::RuntimeIndex(_) => {
                if case_fields.is_some() {
                    return None;
                }
                // An authenticated view selector may already have resolved
                // to a constant by the time we classify the receiving region.
                let (StructuralTypeShape::FixedArray { element, .. }
                | StructuralTypeShape::ElementView {
                    element,
                    access: None | Some(terminal_psi::StructuralAccess::MutableBorrow),
                }) = declaration.shape
                else {
                    return None;
                };
                root = element;
            }
        }
    }
    if case_fields.is_some() {
        return None;
    }
    types.find(root)
}

pub(super) fn canonical_affine_inline_region(
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<Vec<AffineSegment>> {
    if !path
        .iter()
        .any(|segment| matches!(segment, StructuralPathSegment::RuntimeIndex { .. }))
    {
        return crate::canonical_inline_region(types, root, path)
            .map(|canonical| static_path(&canonical));
    }
    enum Position {
        Declared(StructuralTypeId),
        Terminal,
    }
    let mut position = Position::Declared(root);
    let mut payload_fields: Option<&[terminal_psi::StructuralFieldDeclaration]> = None;
    let mut canonical = Vec::with_capacity(path.len());
    for segment in path {
        let Position::Declared(current) = position else {
            return None;
        };
        let declaration = types.find(current)?;
        if let StructuralPathSegment::Case(case_id) = segment {
            if payload_fields.is_some() {
                return None;
            }
            let cases = declaration.shape.sum_cases()?;
            let case = terminal_psi::find_structural_case(cases, *case_id)?;
            payload_fields = Some(case.fields.as_slice());
            canonical.push(AffineSegment::Static(Segment::Case(*case_id)));
            continue;
        }
        if payload_fields.is_some() && !matches!(segment, StructuralPathSegment::Field(_)) {
            return None;
        }
        position = match (segment, &declaration.shape) {
            (StructuralPathSegment::Field(identity), shape) => {
                let fields = match payload_fields.take() {
                    Some(fields) => fields,
                    None => match shape {
                        terminal_psi::record_or_mixed_shape_pattern!(fields) => fields.as_slice(),
                        _ => return None,
                    },
                };
                let field = terminal_psi::live_field(fields, *identity)?;
                canonical.push(AffineSegment::Static(Segment::Field(field.id)));
                match &field.field_type {
                    terminal_psi::StructuralFieldType::Structural(child) => {
                        Position::Declared(*child)
                    }
                    leaf if leaf.atomic_cell_type().is_some() && field.inline_carrier.is_some() => {
                        let carrier = types.find(field.inline_carrier?)?;
                        Position::Declared(
                            crate::inline_carrier_declaration(std::iter::once(carrier), field)?.id,
                        )
                    }
                    leaf if leaf.byte_sequence_carrier().is_some() => {
                        match leaf.byte_sequence_carrier().expect("checked above") {
                            terminal_psi::ByteSequenceCarrier::BoundedOwned { .. } => {
                                let carrier = types.find(field.inline_carrier?)?;
                                Position::Declared(
                                    crate::inline_carrier_declaration(
                                        std::iter::once(carrier),
                                        field,
                                    )?
                                    .id,
                                )
                            }
                            _ => Position::Terminal,
                        }
                    }
                    _ => Position::Terminal,
                }
            }
            (
                StructuralPathSegment::FixedIndex(index),
                StructuralTypeShape::FixedArray { element, length },
            ) if !length.literal().is_some_and(|length| !(*index < length)) => {
                canonical.push(AffineSegment::Static(Segment::FixedIndex(*index)));
                Position::Declared(*element)
            }
            (
                StructuralPathSegment::RuntimeIndex { index, .. },
                StructuralTypeShape::FixedArray { element, .. },
            ) => {
                canonical.push(AffineSegment::RuntimeIndex(*index));
                Position::Declared(*element)
            }
            (
                StructuralPathSegment::FixedIndex(index),
                StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BoundedOwned { capacity },
                ),
            ) if index < capacity => {
                canonical.push(AffineSegment::Static(Segment::FixedIndex(*index)));
                Position::Terminal
            }
            _ => return None,
        };
    }
    if payload_fields.is_some() {
        return None;
    }
    Some(canonical)
}

pub(super) fn vacant_region_with(
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root_type: StructuralTypeId,
    pool: &RegionPool,
    region: RegionHandle,
    path: &[AffineSegment],
    rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
) -> Result<bool, Error> {
    let Some(selected) = pool.selected_with(region, path, rel) else {
        return Ok(false);
    };
    // A partially rebuilt missing ancestor needs its remaining missing
    // complement modeled explicitly; it cannot be collapsed to a hole.
    if pool.mode(selected) == Mode::Components
        || (!pool.base(selected) && pool.has_children(selected))
    {
        return Ok(false);
    }
    if pool.is_empty_vacant(selected) {
        return Ok(true);
    }
    let selected_type = affine_path_tip(types, root_type, path)
        .ok_or(Error::malformed("vacancy has no typed receiving region"))?
        .id;
    let mut missing = Vec::new();
    let mut static_path = Vec::new();
    if pool
        .try_visit_vacancies(selected, &mut Vec::new(), &mut |path| {
            if !to_static_path_into(path, &mut static_path) {
                return Ok(std::ops::ControlFlow::Break(()));
            }
            let storage =
                crate::canonical_structural_storage_path(types, selected_type, &static_path)
                    .ok_or(Error::malformed("vacancy has an untyped missing child"))?;
            missing.push(storage);
            Ok(std::ops::ControlFlow::Continue(()))
        })?
        .is_break()
    {
        return Ok(false);
    }
    if missing.len() > 1 && missing.windows(2).any(|pair| pair[0] >= pair[1]) {
        missing.sort_unstable();
        missing.dedup();
    }
    Ok(crate::structural_region_is_vacant(
        types.types(),
        selected_type,
        &missing,
        &[],
        &|_, _| false,
    ))
}

pub(super) fn classify_store(
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root_type: StructuralTypeId,
    pool: &RegionPool,
    region: RegionHandle,
    path: &[AffineSegment],
    rel: &mut impl FnMut(IndexSelector, IndexSelector) -> IndexRelation,
) -> Result<StoreTarget, Error> {
    if pool.available_with(region, path, rel) {
        return Ok(StoreTarget::Occupied);
    }
    if vacant_region_with(types, root_type, pool, region, path, rel)? {
        return Ok(StoreTarget::Vacant);
    }
    if pool.has_ambiguous_index_store(region, path, rel) {
        return Ok(StoreTarget::AmbiguousIndex);
    }
    Ok(StoreTarget::Partial)
}

#[cfg(test)]
mod target_sum_region_tests {
    use super::super::Decomposition;
    use super::Root;
    use semantic_vocabulary::StructuralTypeId;
    use terminal_psi::{
        LayoutApplicationId, StructuralMultiplicity, StructuralSumStorage,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
    };

    #[test]
    fn can_dispose_remaining_fields_accepts_affine_target_sum_and_rejects_linear() {
        let mut declaration = StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: StructuralTypeId::new(1).unwrap(),
            identity: TerminalIdentityIndex(1),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Affine,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::TargetSum {
                storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                fields: Vec::new(),
                cases: Vec::new(),
            },
            scalar_restriction: None,
            requires: Vec::new(),
        };
        let make_root = |multiplicity| Root {
            lexical_cleanup: false,
            structural_type: declaration.id,
            owned: true,
            affine: multiplicity != StructuralMultiplicity::Unrestricted,
            multiplicity,
            whole_restoration: super::WholeRestorationContract::PLAIN,
            decomposition: Decomposition::Plain,
            parameter: false,
            exclusive: false,
            last_unavailable: None,
        };
        assert!(
            make_root(StructuralMultiplicity::Affine).can_dispose_remaining_fields(&declaration)
        );
        assert!(
            !make_root(StructuralMultiplicity::Linear).can_dispose_remaining_fields(&declaration)
        );
        declaration.owns_linear_claim = true;
        assert!(
            !make_root(StructuralMultiplicity::Affine).can_dispose_remaining_fields(&declaration)
        );
    }
}
