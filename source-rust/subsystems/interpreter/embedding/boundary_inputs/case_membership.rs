// Sum-type discriminator lookup (`CaseSelections`), active storage-path walking,
// and filtering of projected qualifications and claims to currently active cases.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{
    StructuralFieldNamespace, StructuralRuntimePlace, TerminalStructuralValue,
    structural_storage_path,
};
use crate::engine::custody::resolve_structural_path_type;
use crate::engine::execution::TerminalExecution;
use crate::storage::flat_ordered_map::{FlatOrderedMap, cmp_runtime_place};
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, PlaceId, StructuralCaseId, StructuralTypeId,
};
use terminal_psi::{
    StructuralAccess, StructuralFieldDeclaration, StructuralPathSegment, StructuralTypeDeclaration,
    StructuralTypeShape, field_by_identity,
};

#[derive(Debug, Clone, Copy)]
pub(crate) struct StructuralCaseContents {
    pub(crate) structural_type: StructuralTypeId, // Must match the sum declaration at this home; mismatches reject as malformed.
    pub(crate) case: StructuralCaseId,
}

/// A written tag selects its case. An untouched zeroed element selects the first declared case.
pub(crate) trait CaseSelections {
    fn selected(
        &self,
        types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
        home: &StructuralRuntimePlace,
    ) -> Option<StructuralCaseContents>;

    fn selected_by(
        &self,
        types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
        opaque_identity: u64,
        path: &[StructuralPathSegment],
    ) -> Option<StructuralCaseContents> {
        self.selected(
            types,
            &StructuralRuntimePlace {
                opaque_identity,
                path: path.to_vec(),
            },
        )
    }
}

impl CaseSelections for FlatOrderedMap<StructuralRuntimePlace, StructuralCaseContents> {
    fn selected(
        &self,
        _types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
        home: &StructuralRuntimePlace,
    ) -> Option<StructuralCaseContents> {
        self.get(home).copied()
    }

    fn selected_by(
        &self,
        _types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
        opaque_identity: u64,
        path: &[StructuralPathSegment],
    ) -> Option<StructuralCaseContents> {
        self.get_by(|existing| cmp_runtime_place(existing, opaque_identity, path))
            .copied()
    }
}

// Reading the tag needs only the storage key. Projecting the value would
// also select its qualifications and copy the path into a second owner.
fn case_home(root: &TerminalStructuralValue, suffix_length: usize) -> StructuralRuntimePlace {
    let mut path = Vec::with_capacity(root.path.len() + suffix_length);
    path.extend_from_slice(&root.path);
    StructuralRuntimePlace {
        opaque_identity: root.opaque_identity,
        path,
    }
}

pub(crate) fn stored_case_at_projection(
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    root: &TerminalStructuralValue,
    cases: &impl CaseSelections,
    path: &[StructuralPathSegment],
) -> Option<StructuralCaseId> {
    let selected_type = resolve_structural_path_type(types, root.structural_type, path).ok()?;
    let suffix = structural_storage_path(path);
    let contents = if suffix.is_empty() {
        cases.selected_by(types, root.opaque_identity, &root.path)?
    } else if root.path.is_empty() {
        cases.selected_by(types, root.opaque_identity, suffix)?
    } else {
        let mut home = case_home(root, suffix.len());
        home.path.extend_from_slice(suffix);
        cases.selected(types, &home)?
    };
    let declared_cases = types.get(&selected_type)?.shape.sum_cases()?;
    (contents.structural_type == selected_type
        && terminal_psi::find_structural_case(declared_cases, contents.case).is_some())
    .then_some(contents.case)
}

impl TerminalExecution<'_> {
    pub(crate) fn case_at(&self, home: &StructuralRuntimePlace) -> Option<StructuralCaseContents> {
        self.array_initialization
            .cases(&self.structural_cases)
            .selected(&self.structural_types(), home)
    }

    pub(crate) fn require_case(
        &self,
        home: &StructuralRuntimePlace,
    ) -> Result<StructuralCaseContents, TerminalInterpretError> {
        self.case_at(home).ok_or_else(malformed)
    }

    pub(crate) fn active_field_declarations(
        &self,
        parent_type: StructuralTypeId,
        parent: &StructuralRuntimePlace,
        case: Option<StructuralCaseId>,
    ) -> Result<(&[StructuralFieldDeclaration], StructuralFieldNamespace), TerminalInterpretError>
    {
        let declaration = self.structural_declaration(parent_type)?;
        if let Some(case) = case {
            let cases = declaration.shape.sum_cases().ok_or(malformed())?;
            let contents = self.require_case(parent)?;
            if contents.structural_type != parent_type || contents.case != case {
                return Err(malformed());
            }
            let selected = terminal_psi::find_structural_case(cases, case).ok_or(malformed())?;
            Ok((&selected.fields, StructuralFieldNamespace::CasePayload))
        } else {
            Ok((
                declaration.shape.direct_fields().ok_or(malformed())?,
                StructuralFieldNamespace::Member,
            ))
        }
    }

    pub(crate) fn active_structural_claims(
        &self,
        source: PlaceId,
        catalogue: &[terminal_psi::StructuralResultClaimBinding],
    ) -> Result<Vec<terminal_psi::StructuralResultClaimBinding>, TerminalInterpretError> {
        if catalogue.is_empty() {
            return Ok(Vec::new());
        }
        let root =
            crate::engine::custody::verified_structural_place(&self.structural_values, source)?;
        self.active_claims_in_value(root, catalogue)
    }

    pub(crate) fn active_claims_in_value(
        &self,
        root: &TerminalStructuralValue,
        catalogue: &[terminal_psi::StructuralResultClaimBinding],
    ) -> Result<Vec<terminal_psi::StructuralResultClaimBinding>, TerminalInterpretError> {
        if catalogue.is_empty() {
            return Ok(Vec::new());
        }
        let structural_types = self.structural_types();
        let active_cases = self.array_initialization.cases(&self.structural_cases);
        catalogue
            .iter()
            .filter_map(|binding| {
                match case_projection_in_value_is_active(
                    &structural_types,
                    root,
                    &active_cases,
                    &binding.path,
                ) {
                    Ok(true) => Some(Ok(binding.clone())),
                    Ok(false) => None,
                    Err(error) => Some(Err(error)),
                }
            })
            .collect()
    }

    /// Reference backing can remain live without a guest-owned place. Its
    /// validated typed view supplies storage metadata, never guest ownership
    /// or native pointer authority. Walk only bindings reached by live roots.
    pub(crate) fn live_reference_storage_owner(
        &self,
        target: &StructuralRuntimePlace,
    ) -> Result<Option<&TerminalStructuralValue>, TerminalInterpretError> {
        let structural_types = self.structural_types();
        let active_cases = self.array_initialization.cases(&self.structural_cases);
        let mut pending = self
            .live_structural_values()
            .chain(
                self.borrowed_entry_storage
                    .iter()
                    .map(|(_, _, value)| value),
            )
            .collect::<Vec<_>>();
        let mut visited: crate::SortedIdSet<(StructuralRuntimePlace, StructuralTypeId)> =
            crate::SortedIdSet::new();
        let mut traversed: crate::SortedIdSet<(StructuralRuntimePlace, StructuralTypeId)> =
            crate::SortedIdSet::new();
        let mut selected: Option<&TerminalStructuralValue> = None;
        let mut actual = None;
        while let Some(owner) = pending.pop() {
            let root = StructuralRuntimePlace::from(owner);
            if !visited.insert((root.clone(), owner.structural_type)) {
                continue;
            }
            for (carrier, reference) in
                crate::storage::structural_storage::cells(&self.reference_referents, &root)
            {
                let mut path = carrier
                    .path
                    .strip_prefix(owner.path.as_slice())
                    .ok_or(malformed())?
                    .to_vec();
                // Retained rows can belong to an inactive case. The
                // current typed projection, not a cached row, owns reachability.
                if !case_projection_in_value_is_active(
                    &structural_types,
                    owner,
                    &active_cases,
                    &path,
                )? {
                    continue;
                }
                let carrier_type = self.actual_storage_type(owner, carrier)?;
                let (_, access) = self.reference_contract(carrier_type)?;
                if !matches!(
                    access,
                    StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
                ) {
                    continue;
                }
                path.push(StructuralPathSegment::Referent);
                let Some(projection) = self.resolve_reference_storage_projection(
                    owner,
                    &path,
                    StructuralAccess::SharedBorrow,
                )?
                else {
                    continue;
                };
                if !traversed.insert((carrier.clone(), carrier_type)) {
                    continue;
                }
                let candidate = &reference.view;
                if candidate.opaque_identity == target.opaque_identity
                    && target.path.starts_with(&candidate.path)
                {
                    if reference.placed.is_some()
                        || reference.byte_region.is_some()
                        || reference.aggregate_view.is_some()
                        || reference
                            .primitive_loan
                            .as_ref()
                            .is_some_and(|loan| loan.storage.encoding.is_some())
                        || projection.value.opaque_identity != candidate.opaque_identity
                        || projection.value.path != candidate.path
                        || projection.value.structural_type != candidate.structural_type
                    {
                        return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                            "reference storage owner needs its exact whole backing geometry",
                        ));
                    }
                    let value_type = self.actual_storage_type(candidate, target)?;
                    if actual.is_some_and(|previous| previous != value_type) {
                        return Err(malformed());
                    }
                    actual = Some(value_type);
                    if !selected.is_some_and(|previous| candidate.path.len() >= previous.path.len())
                    {
                        selected = Some(candidate);
                    }
                }
                pending.push(candidate);
            }
        }
        Ok(selected)
    }

    pub(crate) fn actual_storage_type_from_owner(
        &self,
        target: &StructuralRuntimePlace,
    ) -> Result<StructuralTypeId, TerminalInterpretError> {
        let mut actual = None;
        if let Some(owner) = self.activation_storage.owners.get(target) {
            return Ok(owner.structural_type);
        }
        for owner in self
            .live_structural_values()
            .chain(
                self.borrowed_entry_storage
                    .iter()
                    .map(|(_, _, value)| value),
            )
            .chain(
                self.element_view_values
                    .values()
                    .flat_map(crate::storage::element_views::ElementView::immutable_elements),
            )
            .chain(self.call_stack.values().flat_map(|frame| {
                frame
                    .element_view_values
                    .values()
                    .flat_map(crate::storage::element_views::ElementView::immutable_elements)
            }))
        {
            if owner.opaque_identity != target.opaque_identity
                || !target.path.starts_with(&owner.path)
            {
                continue;
            }
            let candidate = self.actual_storage_type(owner, target)?;
            if actual.is_some_and(|previous| previous != candidate) {
                return Err(malformed());
            }
            actual = Some(candidate);
        }
        if let Some(actual) = actual {
            return Ok(actual);
        }
        let owner = self
            .live_reference_storage_owner(target)?
            .ok_or(malformed())?;
        self.actual_storage_type(owner, target)
    }

    pub(crate) fn actual_storage_type(
        &self,
        root: &TerminalStructuralValue,
        target: &StructuralRuntimePlace,
    ) -> Result<StructuralTypeId, TerminalInterpretError> {
        self.walk_actual_storage_path(root, target, |_| {})
    }

    pub(crate) fn actual_storage_projection(
        &self,
        root: &TerminalStructuralValue,
        target: &StructuralRuntimePlace,
    ) -> Result<(StructuralTypeId, Vec<CanonicalStructuralPathSegment>), TerminalInterpretError>
    {
        let mut path = Vec::with_capacity(target.path.len().saturating_sub(root.path.len()));
        let selected = self.walk_actual_storage_path(root, target, |segment| path.push(segment))?;
        Ok((selected, path))
    }

    fn walk_actual_storage_path(
        &self,
        root: &TerminalStructuralValue,
        target: &StructuralRuntimePlace,
        mut emit: impl FnMut(CanonicalStructuralPathSegment),
    ) -> Result<StructuralTypeId, TerminalInterpretError> {
        if target.opaque_identity != root.opaque_identity || !target.path.starts_with(&root.path) {
            return Err(malformed());
        }
        let mut structural_type = root.structural_type;
        let mut parent = StructuralRuntimePlace::from(root);
        let mut selected_case = None;
        for segment in &target.path[root.path.len()..] {
            let declaration = self.structural_declaration(structural_type)?;
            match segment {
                StructuralPathSegment::Case(case) => {
                    if selected_case.is_some() {
                        return Err(malformed());
                    }
                    let cases = declaration.shape.sum_cases().ok_or(malformed())?;
                    let actual = self.require_case(&parent)?;
                    if actual.structural_type != structural_type || actual.case != *case {
                        return Err(malformed());
                    }
                    selected_case =
                        Some(terminal_psi::find_structural_case(cases, *case).ok_or(malformed())?);
                    emit(CanonicalStructuralPathSegment::Case(*case));
                }
                StructuralPathSegment::Field(identity) => {
                    let fields = match selected_case.take() {
                        Some(case) => case.fields.as_slice(),
                        None => declaration.shape.direct_fields().ok_or(malformed())?,
                    };
                    let field = field_by_identity(fields, *identity).ok_or(malformed())?;
                    let Some(child) = field.field_type.as_structural() else {
                        return Err(malformed());
                    };
                    emit(CanonicalStructuralPathSegment::Field(field.id));
                    structural_type = child;
                }
                StructuralPathSegment::FixedIndex(index) => {
                    if selected_case.is_some() {
                        return Err(malformed());
                    }
                    let StructuralTypeShape::FixedArray {
                        element,
                        length: terminal_psi::ArrayExtent::Literal(length),
                    } = declaration.shape
                    else {
                        return Err(malformed());
                    };
                    if *index >= length {
                        return Err(malformed());
                    }
                    emit(CanonicalStructuralPathSegment::FixedIndex(*index));
                    structural_type = element;
                }
                StructuralPathSegment::AllElements
                | StructuralPathSegment::FixedRange { .. }
                | StructuralPathSegment::RuntimeIndex { .. }
                | StructuralPathSegment::RepresentationView { .. }
                | StructuralPathSegment::Referent => return Err(malformed()),
            }
            parent.path.push(segment.clone());
        }
        if selected_case.is_some() {
            return Err(malformed());
        }
        Ok(structural_type)
    }

    pub(crate) fn validate_operation_case(
        &self,
        root: PlaceId,
        prefix: &[StructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<(), TerminalInterpretError> {
        let carrier = self.resolve_case_guard_carrier(root, prefix)?;
        self.active_field_declarations(
            carrier.structural_type,
            &StructuralRuntimePlace::from(&carrier),
            Some(case),
        )?;
        Ok(())
    }

    pub(crate) fn case_payload_projection(
        &self,
        source: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<(TerminalStructuralValue, Vec<StructuralPathSegment>), TerminalInterpretError> {
        let mut projection = Vec::with_capacity(path.len());
        let mut leaf =
            crate::engine::custody::verified_structural_place(&self.structural_values, source)
                .cloned()?;
        let mut case_fields = None;
        let mut saw_case = false;
        for segment in path {
            let declaration = self.structural_declaration(leaf.structural_type)?;
            match segment {
                CanonicalStructuralPathSegment::Referent => {
                    if case_fields.is_some() {
                        return Err(malformed());
                    }
                    projection.push(StructuralPathSegment::Referent);
                    leaf = self.resolve_live_projection(
                        source,
                        &projection,
                        StructuralAccess::SharedBorrow,
                    )?;
                }
                CanonicalStructuralPathSegment::Case(case) => {
                    if case_fields.is_some() {
                        return Err(malformed());
                    }
                    let cases = declaration.shape.sum_cases().ok_or(malformed())?;
                    let contents = self
                        .case_at(&StructuralRuntimePlace::from(&leaf))
                        .ok_or(malformed())?;
                    if contents.structural_type != leaf.structural_type || contents.case != *case {
                        return Err(malformed());
                    }
                    case_fields = Some((
                        *case,
                        cases
                            .iter()
                            .find(|candidate| candidate.id == *case)
                            .ok_or(malformed())?
                            .fields
                            .as_slice(),
                    ));
                    projection.push(StructuralPathSegment::Case(*case));
                    saw_case = true;
                }
                CanonicalStructuralPathSegment::Field(field) => {
                    let fields = match case_fields.take() {
                        Some((case, fields)) => {
                            leaf.path.push(StructuralPathSegment::Case(case));
                            fields
                        }
                        None => match &declaration.shape {
                            terminal_psi::record_or_mixed_shape_pattern!(fields) => fields,
                            terminal_psi::StructuralTypeShape::Opaque
                            | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
                            | terminal_psi::StructuralTypeShape::Reference { .. }
                            | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
                            | terminal_psi::StructuralTypeShape::ByteSequence(_)
                            | terminal_psi::StructuralTypeShape::ElementView { .. }
                            | terminal_psi::StructuralTypeShape::FixedArray { .. }
                            | terminal_psi::StructuralTypeShape::Sum { .. }
                            | terminal_psi::StructuralTypeShape::AtomicCell(_)
                            | terminal_psi::StructuralTypeShape::TypeParameter => {
                                return Err(malformed());
                            }
                        },
                    };
                    let field = fields
                        .iter()
                        .find(|candidate| {
                            candidate.id == *field && !candidate.relevance.is_erased()
                        })
                        .ok_or(malformed())?;
                    let Some(child) = field.field_type.as_structural() else {
                        return Err(malformed());
                    };
                    leaf.path.push(StructuralPathSegment::Field(field.identity));
                    projection.push(StructuralPathSegment::Field(field.identity));
                    leaf.structural_type = child;
                }
                CanonicalStructuralPathSegment::FixedIndex(index) => {
                    let StructuralTypeShape::FixedArray {
                        element,
                        length: terminal_psi::ArrayExtent::Literal(length),
                    } = declaration.shape
                    else {
                        return Err(malformed());
                    };
                    if case_fields.is_some() || *index >= length {
                        return Err(malformed());
                    }
                    leaf.path.push(StructuralPathSegment::FixedIndex(*index));
                    projection.push(StructuralPathSegment::FixedIndex(*index));
                    leaf.structural_type = element;
                }
            }
        }
        if !saw_case || case_fields.is_some() {
            return Err(malformed());
        }
        Ok((leaf, projection))
    }

    pub(crate) fn observe_structural_case(
        &self,
        source: PlaceId,
        path: &[StructuralPathSegment],
    ) -> Result<StructuralCaseId, TerminalInterpretError> {
        if !self.structural_values.contains_key(&source) {
            return Err(TerminalInterpretError::VerifiedStructuralPlaceMissing(
                source,
            ));
        }
        let selected =
            self.resolve_live_projection(source, path, StructuralAccess::SharedBorrow)?;
        let contents = self
            .case_at(&StructuralRuntimePlace::from(&selected))
            .ok_or(TerminalInterpretError::VerifiedStructuralPlaceMissing(
                source,
            ))?;
        if contents.structural_type != selected.structural_type {
            return Err(malformed());
        }
        Ok(contents.case)
    }
}

pub(crate) fn validate_case_projection(
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    values: &impl crate::engine::custody::StructuralHomes,
    cases: &impl CaseSelections,
    source: PlaceId,
    path: &[StructuralPathSegment],
) -> Result<(), TerminalInterpretError> {
    if case_projection_is_active(types, values, cases, source, path)? {
        Ok(())
    } else {
        Err(malformed())
    }
}

pub(crate) fn case_projection_is_active(
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    values: &impl crate::engine::custody::StructuralHomes,
    cases: &impl CaseSelections,
    source: PlaceId,
    path: &[StructuralPathSegment],
) -> Result<bool, TerminalInterpretError> {
    if !path
        .iter()
        .any(|segment| matches!(segment, StructuralPathSegment::Case(_)))
    {
        return Ok(true);
    }
    let root = values.require_home(source)?;
    case_projection_in_value_is_active(types, root, cases, path)
}

pub(crate) fn case_projection_in_value_is_active(
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    root: &TerminalStructuralValue,
    cases: &impl CaseSelections,
    path: &[StructuralPathSegment],
) -> Result<bool, TerminalInterpretError> {
    // Only case segments need a lookup. Their storage prefixes grow in
    // path order, so append each segment once and keep the same home.
    let Some(last_case) = path
        .iter()
        .rposition(|segment| matches!(segment, StructuralPathSegment::Case(_)))
    else {
        return Ok(true);
    };
    let mut home = case_home(root, last_case);
    check_case_projection(
        types,
        root.structural_type,
        &path[..=last_case],
        |prefix, selected_type| {
            let suffix = structural_storage_path(prefix);
            let copied = home.path.len() - root.path.len();
            home.path.extend_from_slice(&suffix[copied..]);
            Ok(cases
                .selected(types, &home)
                .filter(|contents| contents.structural_type == selected_type)
                .map(|contents| contents.case))
        },
    )
}

pub(crate) fn active_projected_qualifications(
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    root: &TerminalStructuralValue,
    cases: &impl CaseSelections,
    rows: Vec<terminal_psi::StructuralPathQualification>,
) -> Result<Vec<terminal_psi::StructuralPathQualification>, TerminalInterpretError> {
    filter_projected_qualifications(rows, |path| {
        case_projection_in_value_is_active(types, root, cases, path)
    })
}

pub(crate) fn filter_projected_qualifications(
    mut rows: Vec<terminal_psi::StructuralPathQualification>,
    is_active: impl Fn(&[StructuralPathSegment]) -> Result<bool, TerminalInterpretError>,
) -> Result<Vec<terminal_psi::StructuralPathQualification>, TerminalInterpretError> {
    // Keep the active prefix in encounter order. A swap moves the path
    // with its row and leaves only discarded rows behind the prefix.
    let mut kept = 0;
    for index in 0..rows.len() {
        if is_active(&rows[index].path)? {
            if kept != index {
                rows.swap(kept, index);
            }
            kept += 1;
        }
    }
    rows.truncate(kept);
    Ok(rows)
}

pub(crate) fn case_projection_with_membership_is_active(
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    membership: &impl Fn(&[StructuralPathSegment]) -> Option<StructuralCaseId>,
) -> Result<bool, TerminalInterpretError> {
    case_projection_with_checked_membership_is_active(types, structural_type, path, &|prefix| {
        Ok(membership(prefix))
    })
}

/// Resolve each conditional discriminator through its checked captured storage.
/// A failed crossing remains an error; absence is never an inactive payload.
pub(crate) fn case_projection_with_checked_membership_is_active(
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    membership: &impl Fn(
        &[StructuralPathSegment],
    ) -> Result<Option<StructuralCaseId>, TerminalInterpretError>,
) -> Result<bool, TerminalInterpretError> {
    check_case_projection(types, structural_type, path, |prefix, _| membership(prefix))
}

fn check_case_projection(
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    mut membership: impl FnMut(
        &[StructuralPathSegment],
        StructuralTypeId,
    ) -> Result<Option<StructuralCaseId>, TerminalInterpretError>,
) -> Result<bool, TerminalInterpretError> {
    for (position, segment) in path.iter().enumerate() {
        let StructuralPathSegment::Case(case) = segment else {
            continue;
        };
        let prefix = &path[..position];
        let selected_type = resolve_structural_path_type(types, structural_type, prefix)?;
        let stored = membership(prefix, selected_type)?.ok_or(malformed())?;
        let declaration = types.declaration(&selected_type)?;
        let Some(declared_cases) = declaration.shape.sum_cases() else {
            return Err(malformed());
        };
        if terminal_psi::find_structural_case(declared_cases, stored).is_none() {
            return Err(malformed());
        }
        if stored != *case {
            return Ok(false);
        }
    }
    Ok(true)
}

#[test]
fn reference_qualifications_keep_active_paths_in_order_and_reject_missing_cases() {
    use semantic_vocabulary::StructuralDomainId;
    use terminal_psi::{
        StructuralCaseDeclaration, StructuralMultiplicity, StructuralPathQualification,
        TerminalIdentityIndex,
    };

    let case = |n| StructuralCaseId::new(n).unwrap();
    let declaration = StructuralTypeDeclaration {
        id: StructuralTypeId::new(1).unwrap(),
        identity: TerminalIdentityIndex(1),
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: false,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        shape: StructuralTypeShape::Sum {
            cases: [case(1), case(2)]
                .map(|id| StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id,
                    identity: TerminalIdentityIndex(id.get() as u32),
                    fields: Vec::new(),
                })
                .into(),
        },
    };
    let root = TerminalStructuralValue {
        structural_type: declaration.id,
        opaque_identity: 7,
        path: vec![StructuralPathSegment::FixedIndex(3)],
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
    };
    let declarations = [declaration];
    let types = crate::embedding::program::ProgramDeclarations::new(&declarations);
    let cases = FlatOrderedMap::from([(
        StructuralRuntimePlace::from(&root),
        StructuralCaseContents {
            structural_type: root.structural_type,
            case: case(2),
        },
    )]);
    let row = |selected, domain| StructuralPathQualification {
        path: [StructuralPathSegment::Case(case(selected))].into(),
        domain: StructuralDomainId::new(domain).unwrap(),
    };
    let filter = |rows| active_projected_qualifications(&types, &root, &cases, rows).unwrap();
    assert!(filter(Vec::new()).is_empty());
    assert!(filter(vec![row(1, 1)]).is_empty());
    assert_eq!(
        filter(vec![row(1, 1), row(2, 2), row(1, 3), row(2, 4)]),
        [row(2, 2), row(2, 4)]
    );
    assert!(matches!(
        active_projected_qualifications(&types, &root, &FlatOrderedMap::new(), vec![row(1, 1)]),
        Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
    ));
}
