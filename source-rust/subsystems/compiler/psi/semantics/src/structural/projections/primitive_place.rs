// Support module for `structural`: walks runtime and static storage paths to
// classify primitive scalar leaves, inline carriers, storage selections, and
// runtime index bound goals.

use crate::exactly_one::exactly_one;
use crate::structural::static_path::canonical_structural_path_tip;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, IntegerSign, IntegerType, ObligationId, Proposition,
    ScalarType, StructuralTypeId,
};
use terminal_psi::{
    ByteSequenceCarrier, StructuralAccess, StructuralFieldDeclaration, StructuralFieldType,
    StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape,
};

/// Classifies the scalar type of a memory operand, including a separately
/// stored field selector. Does not grant access rights or bounds proof.
pub(crate) fn primitive_operation_projection_type<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    projection: terminal_psi::OperationProjection<'_>,
) -> Option<ScalarType> {
    let Some(field) = projection.field else {
        return primitive_projection_type(declarations, root, projection.path);
    };
    let field =
        crate::projected_field_declaration(declarations.clone(), root, projection.path, field)?;
    let mut path = Vec::with_capacity(projection.path.len() + 1);
    path.extend_from_slice(projection.path);
    path.push(StructuralPathSegment::Field(field.identity));
    primitive_projection_type(declarations, root, &path)
}

/// Returns true if a primitive scalar store preserves container ownership.
/// Stores across a reference never consume the container's owned value or
/// content claims; path validity and write permission are checked separately.
pub fn primitive_store_preserves_custody(
    multiplicity: terminal_psi::StructuralMultiplicity,
    has_claims: bool,
    path: &[StructuralPathSegment],
) -> bool {
    use terminal_psi::StructuralMultiplicity;
    path.contains(&StructuralPathSegment::Referent)
        || (!has_claims
            && (multiplicity == StructuralMultiplicity::Unrestricted
                || (multiplicity == StructuralMultiplicity::Affine && !path.is_empty())))
}

pub fn primitive_projection_type<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<ScalarType> {
    if path
        .iter()
        .any(|segment| matches!(segment, StructuralPathSegment::Case(_)))
    {
        return None;
    }
    walk_primitive_projection(declarations, root, path, plain_scalar_field, |_| {})?
        .primitive_scalar()
}

pub fn primitive_projection_declaration<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<StructuralTypeId> {
    match walk_primitive_projection(declarations.clone(), root, path, plain_scalar_field, |_| {})? {
        ProjectionTip::Declared(declaration) => {
            return matches!(declaration.shape, StructuralTypeShape::PrimitiveScalar(_))
                .then_some(declaration.id);
        }
        ProjectionTip::ScalarField(_) => {
            return runtime_structural_path_tip(declarations, root, path)
                .filter(|declaration| {
                    matches!(declaration.shape, StructuralTypeShape::PrimitiveScalar(_))
                })
                .map(|declaration| declaration.id);
        }
        ProjectionTip::ByteElement => {}
    }
    let scalar = primitive_projection_type(declarations.clone(), root, path)?;
    declarations
        .leaf_declaration(&StructuralFieldType::Scalar(scalar))
        .map(|declaration| declaration.id)
}

pub fn primitive_projection_restriction<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<&'a StructuralFieldType> {
    if let Some(field) = primitive_read_field(declarations.clone(), root, path)
        && matches!(
            field.field_type,
            StructuralFieldType::Scalar(_)
                | StructuralFieldType::IeeeFloat(_)
                | StructuralFieldType::BoundedInteger(_)
                | StructuralFieldType::RefinedScalar(_)
        )
    {
        return crate::scalar_field_requires_evidence(&field.field_type)
            .then_some(&field.field_type);
    }
    runtime_structural_path_tip(declarations, root, path)?
        .scalar_restriction
        .as_ref()
}

pub fn borrowed_primitive_projection_declaration<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    expected: Option<StructuralTypeId>,
) -> Option<StructuralTypeId> {
    let expected = match expected {
        Some(expected) => Some(crate::structural_declaration(
            declarations.clone(),
            expected,
        )?),
        None => None,
    };
    let tip = walk_primitive_projection(
        declarations.clone(),
        root,
        path,
        |field| {
            if expected.is_some_and(|expected| expected.scalar_restriction.as_ref() == Some(field))
            {
                return field.scalar_type();
            }
            match field.shared_observation_shape()? {
                StructuralTypeShape::PrimitiveScalar(scalar) => Some(scalar),
                _ => None,
            }
        },
        |_| {},
    )?;
    if let ProjectionTip::Declared(declaration) = tip
        && matches!(declaration.shape, StructuralTypeShape::PrimitiveScalar(_))
    {
        return Some(declaration.id);
    }
    let scalar = tip.primitive_scalar()?;
    if let Some(field) = crate::primitive_read_field(declarations.clone(), root, path) {
        let carrier = match expected {
            Some(expected) => expected,
            None => crate::structural_declaration(declarations.clone(), field.inline_carrier?)?,
        };
        return field
            .field_type
            .borrowed_presentation_type(StructuralAccess::SharedBorrow, Some(carrier))?
            .declares_leaf(carrier)
            .then_some(carrier.id);
    }
    if let Some(expected) = expected {
        return (expected.shape == StructuralTypeShape::PrimitiveScalar(scalar)
            && expected.scalar_restriction.is_none())
        .then_some(expected.id);
    }
    declarations
        .leaf_declaration(&StructuralFieldType::Scalar(scalar))
        .map(|declaration| declaration.id)
}

pub fn primitive_read_projection_type<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<ScalarType> {
    walk_primitive_projection(
        declarations,
        root,
        path,
        primitive_read_scalar_field,
        |_| {},
    )
    .and_then(|tip| tip.primitive_scalar())
}

pub(crate) fn primitive_read_field<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<&'a StructuralFieldDeclaration> {
    let (StructuralPathSegment::Field(_), _) = path.split_last()? else {
        return None;
    };
    let field = crate::runtime_structural_field(declarations, root, path)?;
    integer_or_boolean_field(&field.field_type)?;
    Some(field)
}

fn integer_or_boolean_field(field: &StructuralFieldType) -> Option<ScalarType> {
    match field {
        StructuralFieldType::Scalar(
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
            | ScalarType::Integer(_),
        )
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_) => field.scalar_type(),
        _ => None,
    }
}

// Path identity and read typing must recognize the same primitive leaves.
// Atomic and byte storage use their own operations rather than this reader.
fn primitive_read_scalar_field(field: &StructuralFieldType) -> Option<ScalarType> {
    match field {
        StructuralFieldType::Atomic(_) | StructuralFieldType::AtomicBoundedInteger(_) => None,
        _ => field.scalar_type(),
    }
}

/// Returns the declared scalar type at a canonical path for contract checks.
/// Inline scalar fields need no separate structural type; the field row owns
/// its type and qualification directly.
pub fn canonical_primitive_read_type<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[CanonicalStructuralPathSegment],
) -> Option<ScalarType> {
    if let Some((CanonicalStructuralPathSegment::Field(field), prefix)) = path.split_last() {
        let field = super::record_field::observed_contract_field_declaration(
            declarations.clone(),
            root,
            prefix,
            *field,
        )?;
        if let StructuralFieldType::Structural(child) = field.field_type {
            let declaration = canonical_structural_path_tip(declarations, child, &[])?;
            match declaration.shape {
                StructuralTypeShape::PrimitiveScalar(scalar) => Some(scalar),
                _ => None,
            }
        } else if let StructuralFieldType::Erased {
            scalar: Some(scalar),
            ..
        } = field.field_type
        {
            Some(scalar)
        } else {
            primitive_read_scalar_field(&field.field_type)
        }
    } else {
        let declaration = canonical_structural_path_tip(declarations, root, path)?;
        match declaration.shape {
            StructuralTypeShape::PrimitiveScalar(scalar) => Some(scalar),
            _ => None,
        }
    }
}

pub fn canonical_primitive_path<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<Vec<CanonicalStructuralPathSegment>> {
    if path
        .iter()
        .any(|segment| matches!(segment, StructuralPathSegment::Case(_)))
    {
        return None;
    }
    canonical_primitive_read_path(declarations, root, path)
}

pub fn canonical_primitive_read_path<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<Vec<CanonicalStructuralPathSegment>> {
    let mut canonical = Some(Vec::with_capacity(path.len()));
    let tip = walk_primitive_projection(
        declarations,
        root,
        path,
        primitive_read_scalar_field,
        |step| match (step, &mut canonical) {
            (Some(segment), Some(canonical)) => canonical.push(segment),
            (None, canonical) => *canonical = None,
            (Some(_), None) => {}
        },
    )?;
    if matches!(tip, ProjectionTip::ByteElement) {
        return None;
    }
    tip.primitive_scalar()?;
    canonical
}

/// Returns the canonical path of the inline storage region named by `path` for
/// read, write, and move analyses.
///
/// Handles static storage projections, primitive scalar reads, and inline byte
/// descriptors (stopping at the field because a view's bytes live outside the
/// record). Payload fields include their enclosing sum's `Case` segment.
pub fn canonical_inline_region<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<Vec<CanonicalStructuralPathSegment>> {
    canonical_static_projection(declarations.clone(), root, path)
        .map(|(path, _)| path)
        .or_else(|| canonical_primitive_read_path(declarations.clone(), root, path))
        .or_else(|| {
            let (StructuralPathSegment::Field(_), carrier) = path.split_last()? else {
                return None;
            };
            let field = crate::runtime_structural_field(declarations.clone(), root, path)?;
            field.field_type.byte_sequence_carrier()?;
            let (carrier, case) = match carrier.split_last() {
                Some((StructuralPathSegment::Case(case), sum)) => (sum, Some(*case)),
                _ => (carrier, None),
            };
            let (mut canonical, _) = canonical_static_projection(declarations, root, carrier)?;
            canonical.extend(case.map(CanonicalStructuralPathSegment::Case));
            canonical.push(CanonicalStructuralPathSegment::Field(field.id));
            Some(canonical)
        })
}

pub fn canonical_static_projection<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<(
    Vec<CanonicalStructuralPathSegment>,
    &'a StructuralTypeDeclaration,
)> {
    let mut canonical = Vec::with_capacity(path.len());
    let tip = walk_static_projection(declarations, root, path, |segment| canonical.push(segment))?;
    Some((canonical, tip))
}

/// Validate the same static steps as canonical_static_projection without
/// building a second path when the caller only needs the declaration.
pub fn static_projection_tip<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<&'a StructuralTypeDeclaration> {
    walk_static_projection(declarations, root, path, |_| {})
}

fn walk_static_projection<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    mut record: impl FnMut(CanonicalStructuralPathSegment),
) -> Option<&'a StructuralTypeDeclaration> {
    let mut is_static = true;
    let tip =
        walk_primitive_projection(
            declarations,
            root,
            path,
            plain_scalar_field,
            |step| match step {
                Some(segment) if is_static => record(segment),
                None => is_static = false,
                Some(_) => {}
            },
        )?;
    match tip {
        ProjectionTip::Declared(declaration) if is_static => Some(declaration),
        _ => None,
    }
}

/// The read projections of a path that may select an element at run time:
/// each static step keeps its canonical segment, and each run-time index
/// becomes an `Index` over the selector's value. `rows[row]` yields
/// `[Index(row)]` where `canonical_static_projection` yields nothing. A
/// path with any other step that has no canonical form has none here either.
pub fn canonical_read_projection<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    value_type: impl Fn(semantic_vocabulary::ValueId) -> Option<ScalarType>,
) -> Option<(
    Vec<semantic_vocabulary::ScalarReadProjection>,
    &'a StructuralTypeDeclaration,
)> {
    use semantic_vocabulary::{ScalarReadProjection, ScalarTerm};
    let mut steps = Vec::with_capacity(path.len());
    let ProjectionTip::Declared(tip) =
        walk_primitive_projection(declarations, root, path, plain_scalar_field, |step| {
            steps.push(step)
        })?
    else {
        return None;
    };
    if steps.len() != path.len() {
        return None;
    }
    let projection = steps
        .into_iter()
        .zip(path)
        .map(|(step, segment)| match (step, segment) {
            (Some(segment), _) => Some(ScalarReadProjection::Static(segment)),
            (None, StructuralPathSegment::RuntimeIndex { index, .. }) => {
                Some(ScalarReadProjection::Index(Box::new(ScalarTerm::value(
                    *index,
                    value_type(*index)?,
                ))))
            }
            (None, _) => None,
        })
        .collect::<Option<Vec<_>>>()?;
    Some((projection, tip))
}

pub enum Position<Scalar = ScalarType, Carrier = StructuralTypeId> {
    Declared(Carrier),
    ScalarField(Scalar),
    ByteElement,
}

/// Resolves the tip of a runtime read path, treating inline scalar fields as
/// leaves even without a synthetic structural type row. Callers still check
/// byte elements and access permissions.
pub fn runtime_read_projection_tip<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<Position> {
    match walk_primitive_projection(
        declarations,
        root,
        path,
        primitive_read_scalar_field,
        |_| {},
    )? {
        ProjectionTip::Declared(declaration) => Some(Position::Declared(declaration.id)),
        ProjectionTip::ScalarField(Some(scalar)) => Some(Position::ScalarField(scalar)),
        ProjectionTip::ScalarField(None) => None,
        ProjectionTip::ByteElement => Some(Position::ByteElement),
    }
}

pub fn runtime_structural_path_tip<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<&'a StructuralTypeDeclaration> {
    structural_tip_with_policy(declarations, root, path, |_, _| true)
}

fn structural_tip_with_policy<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    may_step: impl FnMut(Option<StructuralTypeId>, &StructuralPathSegment) -> bool,
) -> Option<&'a StructuralTypeDeclaration> {
    match walk_primitive_projection_with_policy(
        declarations.clone(),
        root,
        path,
        plain_scalar_field,
        |_| {},
        may_step,
        None::<DependencySink<fn(StructuralTypeId)>>,
    )? {
        ProjectionTip::Declared(tip) => Some(tip),
        ProjectionTip::ScalarField(_) => {
            let field = crate::runtime_structural_field(declarations.clone(), root, path)?;
            declarations.inline_carrier(field)
        }
        ProjectionTip::ByteElement => None,
    }
}

/// Lookup adapter used during projection walks. Results must match scanning
/// the full declaration list (accepting only unique IDs), so an index such as
/// `StructuralTypeIndex` speeds up walks without changing results.
pub trait StructuralDeclarations<'a>: Clone {
    /// The first declaration with this identity.
    fn find_declaration(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        self.unique(id)
    }
    /// Reports whether any declaration with `id` satisfies `predicate`.
    fn any_with_id(
        &self,
        id: StructuralTypeId,
        predicate: impl Fn(&StructuralTypeDeclaration) -> bool,
    ) -> bool {
        self.find_declaration(id).is_some_and(predicate)
    }
    /// The one declaration with this identity; none when it is absent or
    /// declared twice.
    fn unique(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration>;
    /// `representation_views::declaration` over the same list.
    fn representation_view(
        &self,
        view: StructuralTypeId,
        stored: Option<ScalarType>,
    ) -> Option<&'a StructuralTypeDeclaration>;
    /// `inline_carrier_declaration` over the same list.
    fn inline_carrier(
        &self,
        field: &StructuralFieldDeclaration,
    ) -> Option<&'a StructuralTypeDeclaration>;
    /// `StructuralFieldType::leaf_declaration` over the same list.
    fn leaf_declaration(
        &self,
        field_type: &StructuralFieldType,
    ) -> Option<&'a StructuralTypeDeclaration>;
}

impl<'a, I> StructuralDeclarations<'a> for I
where
    I: Iterator<Item = &'a StructuralTypeDeclaration> + Clone,
{
    fn find_declaration(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        self.clone().find(|row| row.id == id)
    }

    fn any_with_id(
        &self,
        id: StructuralTypeId,
        predicate: impl Fn(&StructuralTypeDeclaration) -> bool,
    ) -> bool {
        self.clone().any(|row| row.id == id && predicate(row))
    }

    fn unique(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        exactly_one(self.clone(), |row| row.id == id)
    }

    fn representation_view(
        &self,
        view: StructuralTypeId,
        stored: Option<ScalarType>,
    ) -> Option<&'a StructuralTypeDeclaration> {
        terminal_psi::types::representation_views::declaration(self.clone(), view, stored)
    }

    fn inline_carrier(
        &self,
        field: &StructuralFieldDeclaration,
    ) -> Option<&'a StructuralTypeDeclaration> {
        crate::inline_carrier_declaration(self.clone(), field)
    }

    fn leaf_declaration(
        &self,
        field_type: &StructuralFieldType,
    ) -> Option<&'a StructuralTypeDeclaration> {
        field_type.leaf_declaration(self.clone())
    }
}

/// A caller's own identity lookup, with view and inline-carrier rows still
/// read from its declaration list.
#[derive(Clone)]
struct LookupWithList<I, F> {
    declarations: I,
    declaration: F,
}

pub(crate) fn declarations_with_lookup<'a>(
    declarations: impl StructuralDeclarations<'a>,
    declaration: impl Fn(StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> + Clone,
) -> impl StructuralDeclarations<'a> {
    LookupWithList {
        declarations,
        declaration,
    }
}

impl<'a, I, F> StructuralDeclarations<'a> for LookupWithList<I, F>
where
    I: StructuralDeclarations<'a>,
    F: Fn(StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> + Clone,
{
    fn find_declaration(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        (self.declaration)(id)
    }

    fn unique(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        (self.declaration)(id)
    }

    fn representation_view(
        &self,
        view: StructuralTypeId,
        stored: Option<ScalarType>,
    ) -> Option<&'a StructuralTypeDeclaration> {
        self.declarations.representation_view(view, stored)
    }

    fn inline_carrier(
        &self,
        field: &StructuralFieldDeclaration,
    ) -> Option<&'a StructuralTypeDeclaration> {
        self.declarations.inline_carrier(field)
    }

    fn leaf_declaration(
        &self,
        field_type: &StructuralFieldType,
    ) -> Option<&'a StructuralTypeDeclaration> {
        self.declarations.leaf_declaration(field_type)
    }
}

/// Returns the storage type of an inline field when borrowing its address.
/// Owned byte fields keep their owned storage type rather than a copied view.
pub fn borrowed_storage_field_type(field: &StructuralFieldType) -> Option<StructuralFieldType> {
    match field.byte_sequence_carrier() {
        Some(carrier @ ByteSequenceCarrier::BoundedOwned { .. }) => {
            Some(StructuralFieldType::ByteSequence(carrier))
        }
        _ if field.atomic_cell_type().is_some() => Some(field.clone()),
        _ => field.canonical_leaf_type(),
    }
}

/// Resolves the target type of a storage path, including scalar leaves without
/// a separate inline declaration. Grants neither bounds proof nor access rights.
pub fn borrowed_projection_type<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    expected: Option<StructuralTypeId>,
) -> Option<StructuralTypeId> {
    if let Some(selected) = runtime_structural_path_tip(declarations.clone(), root, path) {
        return Some(selected.id);
    }
    if matches!(path.last(), Some(StructuralPathSegment::Field(_))) {
        let field = crate::runtime_structural_field(declarations.clone(), root, path)?;
        // A field may omit an inline type ID, but an invalid explicit ID must fail.
        if field.relevance.is_erased() || field.inline_carrier.is_some() {
            return None;
        }
        let storage_type = borrowed_storage_field_type(&field.field_type)?;
        let carrier = declarations.leaf_declaration(&storage_type)?;
        return crate::structural_declaration(declarations, carrier.id).map(|row| row.id);
    }
    let scalar =
        borrowed_primitive_projection_declaration(declarations.clone(), root, path, expected)?;
    crate::structural_declaration(declarations, scalar).map(|row| row.id)
}

pub fn runtime_structural_copy_type<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    expected: Option<StructuralTypeId>,
) -> Option<StructuralTypeId> {
    for (position, segment) in path.iter().enumerate() {
        if matches!(segment, StructuralPathSegment::Referent) {
            let parent =
                runtime_structural_path_tip(declarations.clone(), root, &path[..position])?;
            if !matches!(parent.shape, StructuralTypeShape::Reference { access, .. }
                if access != terminal_psi::StructuralAccess::WriteOnlyBorrow)
            {
                return None;
            }
        }
    }
    if matches!(path.last(), Some(StructuralPathSegment::Field(_))) {
        let field = crate::runtime_structural_field(declarations.clone(), root, path)?;
        if let StructuralFieldType::Structural(child) = field.field_type {
            return Some(child);
        }
        let expected =
            crate::structural_declaration(declarations, expected.or(field.inline_carrier)?)?;
        return field
            .field_type
            .leaf_copy_type(Some(expected))?
            .declares_leaf(expected)
            .then_some(expected.id);
    }
    runtime_structural_path_tip(declarations, root, path).map(|declaration| declaration.id)
}

pub fn projection_stays_in_inline_storage<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> bool {
    walk_primitive_projection_with_policy(
        declarations.clone(),
        root,
        path,
        plain_scalar_field,
        |_| {},
        |current, segment| {
            if matches!(segment, StructuralPathSegment::Referent) {
                return false;
            }
            !matches!(
                segment,
                StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::RuntimeIndex { .. }
                    | StructuralPathSegment::RepresentationView { .. }
            ) || !current.is_some_and(|current| !{
                !declarations
                    .unique(current)
                    .is_some_and(|declaration| declaration.shape.is_view_descriptor())
            })
        },
        None::<DependencySink<fn(StructuralTypeId)>>,
    )
    .is_some()
}

/// Returns the declared descriptor stored at an inline path. A borrowed view's
/// descriptor lives inline in its container, while its elements live elsewhere.
pub fn inline_descriptor_type<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<&'a StructuralTypeDeclaration> {
    if !projection_stays_in_inline_storage(declarations.clone(), root, path) {
        return None;
    }
    runtime_structural_path_tip(declarations, root, path)
        .filter(|declaration| declaration.shape.is_borrowed_descriptor())
}

pub struct StructuralStorageSelection<'path> {
    path: &'path [StructuralPathSegment],
    pub place_count: usize, // Product of literal extents across all `RuntimeIndex` steps in `path`.
}

impl<'path> StructuralStorageSelection<'path> {
    pub fn new<'types>(
        declarations: impl StructuralDeclarations<'types>,
        root: StructuralTypeId,
        path: &'path [StructuralPathSegment],
    ) -> Option<Self> {
        Self::with_extents(declarations, root, path, |_, _| {})
    }

    // Observe each runtime selector at its carrier during the projection walk.
    // Looking up each prefix separately makes nested selections quadratic.
    fn with_extents<'types>(
        declarations: impl StructuralDeclarations<'types>,
        root: StructuralTypeId,
        path: &'path [StructuralPathSegment],
        mut record: impl FnMut(usize, usize),
    ) -> Option<Self> {
        let mut place_count = 1usize;
        let mut next_position = 0;
        structural_tip_with_policy(declarations.clone(), root, path, |carrier, segment| {
            let position = next_position;
            next_position += 1;
            if !matches!(segment, StructuralPathSegment::RuntimeIndex { .. }) {
                return true;
            }
            let Some(StructuralTypeShape::FixedArray {
                length: terminal_psi::ArrayExtent::Literal(length),
                ..
            }) = carrier
                .and_then(|id| declarations.unique(id))
                .map(|row| &row.shape)
            else {
                return false;
            };
            let Ok(extent) = usize::try_from(*length) else {
                return false;
            };
            let Some(count) = place_count.checked_mul(extent) else {
                return false;
            };
            place_count = count;
            record(position, extent);
            true
        })?;
        Some(Self { path, place_count })
    }

    pub fn relative_path<'stored>(
        &self,
        stored: &'stored [StructuralPathSegment],
    ) -> Option<&'stored [StructuralPathSegment]> {
        let (prefix, suffix) = stored.split_at_checked(self.path.len())?;
        prefix
            .iter()
            .zip(self.path)
            .all(|(resident, selected)| {
                resident == selected
                    || matches!(
                        (selected, resident),
                        (
                            StructuralPathSegment::RuntimeIndex { .. },
                            StructuralPathSegment::FixedIndex(_)
                        )
                    )
            })
            .then_some(suffix)
    }
}

pub fn stored_descriptor_paths<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    maximum: usize,
) -> Option<crate::borrowed_storage::SegmentPool<StructuralPathSegment>> {
    if maximum == 0 {
        return None;
    }
    let mut dimensions = Vec::new();
    let selection =
        StructuralStorageSelection::with_extents(declarations, root, path, |position, extent| {
            dimensions.push((position, extent))
        })?;
    if selection.place_count == 0 || selection.place_count > maximum {
        return None;
    }
    // Materialize only final paths, with the rightmost index changing fastest.
    let total_segments = selection.place_count.checked_mul(path.len())?;
    let mut candidates = crate::borrowed_storage::SegmentPool::default();
    candidates.try_reserve_exact(selection.place_count, total_segments)?;
    for ordinal in 0..selection.place_count {
        candidates.push_mut(path, |candidate| {
            let mut remaining = ordinal;
            for &(position, extent) in dimensions.iter().rev() {
                candidate[position] =
                    StructuralPathSegment::FixedIndex((remaining % extent) as u64);
                remaining /= extent;
            }
        })?;
    }
    Some(candidates)
}

type ProjectionTip<'a> = Position<Option<ScalarType>, &'a StructuralTypeDeclaration>;

fn plain_scalar_field(field: &StructuralFieldType) -> Option<ScalarType> {
    match field {
        StructuralFieldType::Scalar(scalar @ ScalarType::IeeeFloat(_)) => Some(*scalar),
        StructuralFieldType::IeeeFloat(format) => Some(ScalarType::IeeeFloat(*format)),
        _ => None,
    }
}

pub(crate) fn byte_carrier_geometry_matches(
    field: ByteSequenceCarrier,
    declared: ByteSequenceCarrier,
) -> bool {
    match (field, declared) {
        (
            ByteSequenceCarrier::BoundedOwned { capacity: field },
            ByteSequenceCarrier::BoundedOwned { capacity: declared },
        ) => field == declared,
        (
            ByteSequenceCarrier::BorrowedView { access: field },
            ByteSequenceCarrier::BorrowedView { access: declared },
        ) => declared.is_none() || declared == field,
        (
            ByteSequenceCarrier::BoundedView {
                capacity: field,
                access: field_access,
            },
            ByteSequenceCarrier::BoundedView {
                capacity: declared,
                access: declared_access,
            },
        ) => field == declared && (declared_access.is_none() || declared_access == field_access),
        _ => false,
    }
}

impl Position<Option<ScalarType>, &StructuralTypeDeclaration> {
    fn primitive_scalar(&self) -> Option<ScalarType> {
        match self {
            Self::ScalarField(scalar) => *scalar,
            Self::Declared(declaration) => match declaration.shape {
                StructuralTypeShape::PrimitiveScalar(scalar) => Some(scalar),
                _ => None,
            },
            Self::ByteElement => Some(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 8).expect("u8"),
            )),
        }
    }
}

fn walk_primitive_projection<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    scalar_field: impl Fn(&StructuralFieldType) -> Option<ScalarType>,
    step: impl FnMut(Option<CanonicalStructuralPathSegment>),
) -> Option<ProjectionTip<'a>> {
    walk_primitive_projection_with_policy(
        declarations,
        root,
        path,
        scalar_field,
        step,
        |_, _| true,
        None::<DependencySink<fn(StructuralTypeId)>>,
    )
}

pub(crate) fn projection_storage_dependencies<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    dependencies: &mut impl Extend<StructuralTypeId>,
    include_root: bool,
) -> Option<Option<StructuralTypeId>> {
    let backing = match path.split_last() {
        Some((StructuralPathSegment::FixedRange { .. }, backing)) => backing,
        _ => path,
    };
    let tip = walk_primitive_projection_with_policy(
        declarations,
        root,
        backing,
        plain_scalar_field,
        |_| {},
        |_, _| true,
        Some(DependencySink {
            include_root,
            on_dependency: |id| dependencies.extend(std::iter::once(id)),
        }),
    )?;
    Some(match tip {
        ProjectionTip::Declared(declaration) => Some(declaration.id),
        ProjectionTip::ScalarField(_) | ProjectionTip::ByteElement => None,
    })
}

struct DependencySink<D> {
    include_root: bool,
    on_dependency: D,
}

fn walk_primitive_projection_with_policy<'a, D: FnMut(StructuralTypeId)>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    scalar_field: impl Fn(&StructuralFieldType) -> Option<ScalarType>,
    mut step: impl FnMut(Option<CanonicalStructuralPathSegment>),
    mut may_step: impl FnMut(Option<StructuralTypeId>, &StructuralPathSegment) -> bool,
    mut dependency_sink: Option<DependencySink<D>>,
) -> Option<ProjectionTip<'a>> {
    let mut position = Position::Declared(root);
    let mut payload_fields = None;
    for (ordinal, segment) in path.iter().enumerate() {
        let declared = match position {
            Position::Declared(root) => Some(root),
            _ => None,
        };
        if let (Some(sink), Some(declared)) = (dependency_sink.as_mut(), declared)
            && (sink.include_root || ordinal > 0)
        {
            (sink.on_dependency)(declared);
        }
        if !may_step(declared, segment) {
            return None;
        }

        if let StructuralPathSegment::RepresentationView {
            structural_type,
            stored_scalar,
        } = segment
        {
            if payload_fields.is_some()
                || matches!(position, Position::Declared(root)
                    if matches!(declarations.unique(root)?.shape,
                        StructuralTypeShape::Opaque | StructuralTypeShape::BorrowingOpaque { .. } | StructuralTypeShape::Reference { .. }))
            {
                return None;
            }
            let view = declarations.representation_view(*structural_type, *stored_scalar)?;
            step(None);
            position = Position::Declared(view.id);
            continue;
        }
        let Position::Declared(root) = position else {
            return None;
        };
        let declaration = declarations.unique(root)?;
        if let StructuralPathSegment::FixedRange { start, end } = segment {
            if payload_fields.is_some()
                || declaration
                    .shape
                    .fixed_range_element(*start, *end)
                    .is_none()
                || !matches!(
                    path.get(ordinal + 1),
                    Some(StructuralPathSegment::RepresentationView { .. })
                )
            {
                return None;
            }
            step(None);
            continue;
        }
        if let StructuralPathSegment::Case(case) = segment {
            if payload_fields.is_some() {
                return None;
            }
            let cases = declaration.shape.sum_cases()?;
            let selected = exactly_one(cases.iter(), |candidate| candidate.id == *case)?;
            payload_fields = Some(selected.fields.as_slice());
            step(Some(CanonicalStructuralPathSegment::Case(*case)));
            continue;
        }
        if payload_fields.is_some() && !matches!(segment, StructuralPathSegment::Field(_)) {
            return None;
        }
        position = match (segment, &declaration.shape) {
            (StructuralPathSegment::Referent, StructuralTypeShape::Reference { referent, .. }) => {
                step(None);
                Position::Declared(*referent)
            }
            (StructuralPathSegment::Field(identity), shape) => {
                let fields = match payload_fields.take() {
                    Some(fields) => fields,
                    None => match shape {
                        terminal_psi::record_or_mixed_shape_pattern!(fields) => fields.as_slice(),
                        _ => return None,
                    },
                };
                let field = terminal_psi::live_field(fields, *identity)?;
                step(Some(CanonicalStructuralPathSegment::Field(field.id)));
                match field.field_type {
                    StructuralFieldType::Structural(child) => Position::Declared(child),
                    _ if field.field_type.atomic_cell_type().is_some()
                        && field.inline_carrier.is_some() =>
                    {
                        Position::Declared(declarations.inline_carrier(field)?.id)
                    }
                    _ => match field.field_type.byte_sequence_carrier() {
                        Some(carrier) => {
                            if !matches!(carrier, ByteSequenceCarrier::BoundedOwned { .. }) {
                                step(None);
                            }
                            Position::Declared(declarations.inline_carrier(field)?.id)
                        }
                        None => Position::ScalarField((
                            &field.field_type,
                            scalar_field(&field.field_type),
                        )),
                    },
                }
            }
            (
                StructuralPathSegment::FixedIndex(index),
                StructuralTypeShape::FixedArray { element, length },
            ) if !matches!(
                length,
                terminal_psi::ArrayExtent::Parameter { .. }
                    | terminal_psi::ArrayExtent::Application(_)
            ) && !length.literal().is_some_and(|length| !(*index < length)) =>
            {
                step(
                    length
                        .literal()
                        .map(|_| CanonicalStructuralPathSegment::FixedIndex(*index)),
                );
                Position::Declared(*element)
            }
            (
                StructuralPathSegment::FixedIndex(_),
                StructuralTypeShape::ElementView { element, .. },
            ) => {
                step(None);
                Position::Declared(*element)
            }
            (
                StructuralPathSegment::RuntimeIndex { .. },
                StructuralTypeShape::FixedArray { element, .. }
                | StructuralTypeShape::ElementView { element, .. },
            ) => {
                step(None);
                Position::Declared(*element)
            }
            (
                StructuralPathSegment::FixedIndex(index),
                StructuralTypeShape::ByteSequence(carrier),
            ) => {
                let capacity = match carrier {
                    ByteSequenceCarrier::BoundedOwned { capacity }
                    | ByteSequenceCarrier::BoundedView { capacity, .. } => Some(capacity),
                    ByteSequenceCarrier::BorrowedView { .. } => None,
                };
                if capacity.is_some_and(|capacity| index >= capacity) {
                    return None;
                }
                step(capacity.map(|_| CanonicalStructuralPathSegment::FixedIndex(*index)));
                Position::ByteElement
            }
            (StructuralPathSegment::RuntimeIndex { .. }, StructuralTypeShape::ByteSequence(_)) => {
                step(None);
                Position::ByteElement
            }
            _ => return None,
        };
    }
    if payload_fields.is_some() && dependency_sink.is_none() {
        return None;
    }
    match position {
        Position::Declared(root) => {
            let declaration = declarations.unique(root)?;
            if let Some(sink) = dependency_sink.as_mut()
                && (sink.include_root || !path.is_empty())
            {
                (sink.on_dependency)(root);
            }
            Some(ProjectionTip::Declared(declaration))
        }
        Position::ScalarField((_, scalar)) => Some(ProjectionTip::ScalarField(scalar)),
        Position::ByteElement => Some(ProjectionTip::ByteElement),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RuntimeIndexGoalError {
    InvalidPath,
    OpenExtent,
    MissingExtent,
    MissingSelector,
    UnsupportedSelector,
}

/// Find a live extent immediately before a projection. Only adjacent length
/// observations may intervene; no mutation can change the descriptor between
/// this measurement and the access whose bound it establishes.
pub fn preceding_collection_length(
    operations: &[terminal_psi::Operation],
    root: semantic_vocabulary::PlaceId,
    path: &[StructuralPathSegment],
    field: Option<semantic_vocabulary::StructuralFieldId>,
) -> Option<semantic_vocabulary::ValueId> {
    for operation in operations.iter().rev() {
        let matches = match &operation.kind {
            terminal_psi::OperationKind::ElementViewLength { source }
            | terminal_psi::OperationKind::ByteSequenceLength { source } => {
                source.place == root
                    && crate::structural_paths_select_same_location(&source.path, path)
                    && source.access == StructuralAccess::SharedBorrow
            }
            terminal_psi::OperationKind::StructuralByteSequenceFieldLength {
                source,
                path: observed,
                field: selected,
            } => {
                *source == root
                    && Some(*selected) == field
                    && path.split_last().is_some_and(|(step, prefix)| {
                        matches!(step, StructuralPathSegment::Field(_))
                            && crate::structural_paths_select_same_location(observed, prefix)
                    })
            }
            _ => return None,
        };
        if matches {
            let result = operation.result.scalar_ref()?;
            let count = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).ok()?);
            return (result.scalar_type == count).then_some(result.id);
        }
    }
    None
}

/// Formation of a collection selection, in its mathematical index domain.
pub fn scalar_index_bound(
    index: semantic_vocabulary::ScalarTerm,
    length: semantic_vocabulary::ScalarTerm,
) -> Option<Proposition> {
    use semantic_vocabulary::{IntegerMathTerm, IntegerValue, ScalarTerm};
    let integer = index
        .scalar_type()
        .as_integer()
        .filter(|integer| !integer.is_address())?;
    let upper = if index.scalar_type() == length.scalar_type() {
        Proposition::LessThan(index.clone(), length)
    } else {
        Proposition::IntegerMathLessThan(
            IntegerMathTerm::embed(index.clone())?,
            IntegerMathTerm::embed(length)?,
        )
    };
    Some(if integer.sign() == IntegerSign::Signed {
        Proposition::Conjunction(vec![
            Proposition::LessOrEqual(
                ScalarTerm::integer(integer, IntegerValue::Signed(0)).ok()?,
                index,
            ),
            upper,
        ])
    } else {
        upper
    })
}

/// Use the visited goals only when the indexed prefix is valid.
pub fn visit_runtime_index_goals<'a>(
    declarations: impl StructuralDeclarations<'a>,
    declaration: impl Fn(StructuralTypeId) -> Option<&'a StructuralTypeDeclaration>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    values: &impl crate::ValueTypes,
    application_type: impl Fn(semantic_vocabulary::ScalarApplicationId) -> Option<ScalarType>,
    mut measured_extent: impl FnMut(&[StructuralPathSegment]) -> Option<semantic_vocabulary::ValueId>,
    mut visit: impl FnMut(ObligationId, Proposition),
) -> Result<(), RuntimeIndexGoalError> {
    let Some(last_index) = path.iter().rposition(|step| step.runtime_index().is_some()) else {
        return Ok(());
    };
    let mut error = RuntimeIndexGoalError::InvalidPath;
    let mut position = 0;
    let walked = walk_primitive_projection_with_policy(
        declarations_with_lookup(declarations, &declaration),
        root,
        &path[..=last_index],
        plain_scalar_field,
        |_| {},
        |owner, step| {
            let prefix = &path[..position];
            position += 1;
            let Some((index, obligation)) = step.runtime_index() else {
                return true;
            };
            let Some(array) = owner.and_then(&declaration) else {
                return false;
            };
            let Some(carrier) = values.value_type(index) else {
                error = RuntimeIndexGoalError::MissingSelector;
                return false;
            };
            let goal = match array.shape {
                StructuralTypeShape::FixedArray {
                    length: terminal_psi::ArrayExtent::Literal(extent),
                    ..
                } => super::static_path::runtime_index_bound(index, carrier, extent),
                StructuralTypeShape::FixedArray {
                    length: terminal_psi::ArrayExtent::Parameter { value: length, .. },
                    ..
                } => {
                    let Some(length_type) = values.value_type(length) else {
                        error = RuntimeIndexGoalError::MissingExtent;
                        return false;
                    };
                    scalar_index_bound(
                        semantic_vocabulary::ScalarTerm::value(index, carrier),
                        semantic_vocabulary::ScalarTerm::value(length, length_type),
                    )
                }
                StructuralTypeShape::FixedArray {
                    length: terminal_psi::ArrayExtent::Application(application),
                    ..
                } => {
                    let Some(length_type) = application_type(application) else {
                        error = RuntimeIndexGoalError::MissingExtent;
                        return false;
                    };
                    scalar_index_bound(
                        semantic_vocabulary::ScalarTerm::value(index, carrier),
                        semantic_vocabulary::ScalarTerm::Application {
                            application,
                            scalar_type: length_type,
                        },
                    )
                }
                StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView {
                    capacity,
                    ..
                }) => super::static_path::runtime_index_bound(index, carrier, capacity),
                StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::ByteSequence(
                    ByteSequenceCarrier::BorrowedView { .. }
                    | ByteSequenceCarrier::BoundedOwned { .. },
                ) => {
                    let count = ScalarType::Integer(
                        IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
                    );
                    let Some(length) = measured_extent(prefix) else {
                        error = RuntimeIndexGoalError::MissingExtent;
                        return false;
                    };
                    Some(length)
                        .filter(|length| {
                            carrier == count && values.value_type(*length) == Some(count)
                        })
                        .map(|length| {
                            Proposition::LessThan(
                                semantic_vocabulary::ScalarTerm::value(index, count),
                                semantic_vocabulary::ScalarTerm::value(length, count),
                            )
                        })
                }
                _ => {
                    error = RuntimeIndexGoalError::OpenExtent;
                    return false;
                }
            };
            let Some(goal) = goal else {
                error = RuntimeIndexGoalError::UnsupportedSelector;
                return false;
            };
            visit(obligation, goal);
            true
        },
        None::<DependencySink<fn(StructuralTypeId)>>,
    );
    walked.ok_or(error).map(|_| ())
}

pub(crate) fn projection_tip_with_policy<'a>(
    declarations: impl StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    may_step: impl FnMut(Option<StructuralTypeId>, &StructuralPathSegment) -> bool,
) -> Option<Option<StructuralTypeId>> {
    match walk_primitive_projection_with_policy(
        declarations,
        root,
        path,
        plain_scalar_field,
        |_| {},
        may_step,
        None::<DependencySink<fn(StructuralTypeId)>>,
    )? {
        ProjectionTip::Declared(tip) => Some(Some(tip.id)),
        ProjectionTip::ScalarField(_) | ProjectionTip::ByteElement => Some(None),
    }
}

#[cfg(test)]
mod declaration_lookup_tests {
    use super::*;
    use crate::descriptor_lifetimes::StructuralTypeIndex;
    use semantic_vocabulary::StructuralFieldId;
    use terminal_psi::{BindingRelevance, StructuralRecordStorage, TerminalIdentityIndex};

    fn declaration(raw: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            id: StructuralTypeId::new(raw).unwrap(),
            identity: TerminalIdentityIndex(raw as u32),
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            quotient_carrier: None,
            scalar_restriction: None,
            shape,
        }
    }

    fn field(
        raw: u64,
        field_type: StructuralFieldType,
        inline_carrier: Option<u64>,
    ) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            id: StructuralFieldId::new(raw).unwrap(),
            identity: TerminalIdentityIndex(raw as u32),
            relevance: BindingRelevance::Relevant,
            storage: None,
            field_type,
            inline_carrier: inline_carrier.map(id),
        }
    }

    fn id(raw: u64) -> StructuralTypeId {
        StructuralTypeId::new(raw).unwrap()
    }

    fn byte() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap())
    }

    /// Record whose fields cover an inline scalar type, fixed array, scalar
    /// without a stored type, duplicate type, absent type, mismatched types,
    /// and representation views.
    fn declarations() -> Vec<StructuralTypeDeclaration> {
        let record = StructuralTypeShape::Record {
            storage: StructuralRecordStorage::Packed,
            fields: vec![
                field(
                    1,
                    StructuralFieldType::Scalar(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    )),
                    Some(2),
                ),
                field(2, StructuralFieldType::Structural(id(3)), None),
                field(3, StructuralFieldType::Scalar(byte()), None),
                field(4, StructuralFieldType::Structural(id(5)), None),
                field(5, StructuralFieldType::Structural(id(42)), None),
                field(6, StructuralFieldType::Scalar(byte()), Some(2)),
                field(
                    7,
                    StructuralFieldType::Scalar(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    )),
                    Some(5),
                ),
            ],
        };
        vec![
            declaration(1, record),
            declaration(
                2,
                StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            ),
            declaration(
                3,
                StructuralTypeShape::FixedArray {
                    element: id(2),
                    length: terminal_psi::ArrayExtent::Literal(4),
                },
            ),
            declaration(4, StructuralTypeShape::PrimitiveScalar(byte())),
            declaration(
                5,
                StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            ),
            declaration(
                5,
                StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            ),
        ]
    }

    fn field_step(raw: u32) -> StructuralPathSegment {
        StructuralPathSegment::Field(TerminalIdentityIndex(raw))
    }

    fn view(raw: u64, stored_scalar: Option<ScalarType>) -> StructuralPathSegment {
        StructuralPathSegment::RepresentationView {
            structural_type: id(raw),
            stored_scalar,
        }
    }

    fn runtime_step(obligation: u64) -> StructuralPathSegment {
        StructuralPathSegment::RuntimeIndex {
            index: semantic_vocabulary::ValueId::new(9).unwrap(),
            obligation: ObligationId::new(obligation).unwrap(),
        }
    }

    #[test]
    fn callable_premises_resolve_dense_and_shuffled_carriers() {
        use semantic_vocabulary::{
            DomainSemanticId, MachineId, PlaceId, StructuralCaseId, StructuralDomainId,
        };
        use terminal_psi::{
            BoundaryParameterKind, StructuralCaseDeclaration, StructuralDomainDeclaration,
            StructuralMultiplicity, StructuralParameterDeclaration, TerminalCallableEnvelope,
            TerminalCallableTermination, TerminalCallableTerminationPremise, TerminalModule,
        };

        let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
        let case = StructuralCaseId::new((1 << 32) + 10).unwrap();
        let mut member = field(20, StructuralFieldType::Structural(id(2)), None);
        member.identity = TerminalIdentityIndex(200);
        module.types.structural_types = vec![
            declaration(
                1,
                StructuralTypeShape::Mixed {
                    fields: vec![member.clone()],
                    cases: vec![StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: case,
                        identity: TerminalIdentityIndex(100),
                        fields: vec![member],
                    }],
                },
            ),
            declaration(
                2,
                StructuralTypeShape::FixedArray {
                    element: id(3),
                    length: terminal_psi::ArrayExtent::Literal(4),
                },
            ),
            declaration(3, StructuralTypeShape::Opaque),
        ];
        let domain = StructuralDomainId::new(1).unwrap();
        module
            .types
            .structural_domains
            .push(StructuralDomainDeclaration {
                id: domain,
                semantic_domain: DomainSemanticId::new(1).unwrap(),
                identity: TerminalIdentityIndex(1),
                carrier: id(3),
                required_memberships: None,
                complete_predicate_theory: true,
                predicate: None,
                subject_identity: Default::default(),
                content_projection: None,
                byte_predicate: None,
                establishment_routes: None,
                access_policy: None,
            });
        let parameters = [StructuralParameterDeclaration {
            place: PlaceId::new(1).unwrap(),
            position: 0,
            structural_type: id(1),
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::Owned,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        }];
        let check = |module: &TerminalModule, path| {
            let envelope = TerminalCallableEnvelope {
                service_reach: Vec::new(),
                invocations: Vec::new(),
                suspends: false,
                blocks: false,
                termination: TerminalCallableTermination::Terminates {
                    premises: vec![TerminalCallableTerminationPremise {
                        parameter: 0,
                        domain,
                        path,
                    }],
                },
            };
            crate::callable_envelopes::validate_callable_envelope(
                module,
                &envelope,
                &[BoundaryParameterKind::Structural],
                &[],
                &parameters,
            )
        };
        use StructuralPathSegment::{AllElements, Case, FixedIndex};
        let mismatch = Err("callable progress premise has a different projected carrier");
        let payload = || vec![Case(case), field_step(200), AllElements];
        assert_eq!(check(&module, payload()), Ok(()));
        assert_eq!(check(&module, vec![field_step(200), FixedIndex(3)]), Ok(()));
        assert_eq!(
            check(&module, vec![field_step(200), FixedIndex(4)]),
            mismatch
        );
        assert_eq!(
            check(&module, vec![Case(case), field_step(20), AllElements]),
            mismatch
        );
        assert_eq!(check(&module, vec![Case(case)]), mismatch);
        module.types.structural_types.swap(0, 2);
        assert_eq!(check(&module, payload()), Ok(()));
        module
            .types
            .structural_types
            .push(declaration(3, StructuralTypeShape::Opaque));
        assert_eq!(check(&module, payload()), mismatch);
    }

    #[test]
    fn window_descriptor_prefix_borrows_the_first_accessor_and_checks_the_leaf() {
        use crate::access::access_ram_origins::select_descriptor_prefix;
        use StructuralPathSegment::FixedIndex;

        let types = declarations();
        let path = [field_step(2), FixedIndex(3)];
        let select = |accessor, formal| {
            select_descriptor_prefix(types.iter(), id(1), &path, id(accessor), id(formal))
        };
        assert_eq!(select(1, 2), Some(&path[..0]));
        assert!(std::ptr::eq(select(3, 2).unwrap(), &path[..1]));
        assert_eq!(select(2, 2), Some(&path[..]));
        assert_eq!(select(3, 1), None);
        assert_eq!(select(2, 1), None);
        assert_eq!(select((1_u64 << 32) + 3, 1), Some(&path[..]));
        let invalid = [field_step(2), FixedIndex(4)];
        assert!(select_descriptor_prefix(types.iter(), id(1), &invalid, id(3), id(2)).is_none());
        let runtime = [field_step(2), runtime_step(1)];
        assert_eq!(
            select_descriptor_prefix(types.iter(), id(1), &runtime, id(3), id(2)),
            Some(&runtime[..1])
        );
    }

    #[test]
    fn canonical_and_qualification_paths_keep_distinct_field_identities() {
        use semantic_vocabulary::{CanonicalStructuralPathSegment as Canonical, StructuralCaseId};
        use terminal_psi::{StructuralCaseDeclaration, StructuralPathSegment as Runtime};

        let upper = 1_u64 << 32;
        let root = id(upper + 1);
        let leaf = id(upper + 2);
        let case_id = StructuralCaseId::new(upper + 10).unwrap();
        let field_id = StructuralFieldId::new(upper + 100).unwrap();
        let mut payload = field(7, StructuralFieldType::Structural(id(2)), None);
        payload.id = field_id;
        let direct = field(100, StructuralFieldType::Structural(id(1)), None);
        let variant = StructuralCaseDeclaration {
            declaration_identity: Default::default(),
            id: case_id,
            identity: TerminalIdentityIndex(10),
            fields: vec![direct.clone(), payload],
        };
        let other = StructuralCaseDeclaration {
            declaration_identity: Default::default(),
            id: StructuralCaseId::new(10).unwrap(),
            identity: TerminalIdentityIndex(11),
            fields: Vec::new(),
        };
        let mut owner = declaration(
            3,
            StructuralTypeShape::Mixed {
                fields: vec![direct.clone()],
                cases: vec![other, variant],
            },
        );
        owner.id = root;
        let mut selected = declaration(4, StructuralTypeShape::Opaque);
        selected.id = leaf;
        let mut types = [
            declaration(1, StructuralTypeShape::Opaque),
            declaration(
                2,
                StructuralTypeShape::FixedArray {
                    element: leaf,
                    length: terminal_psi::ArrayExtent::Literal(4),
                },
            ),
            owner,
            selected,
        ];
        let path = [
            Canonical::Case(case_id),
            Canonical::Field(field_id),
            Canonical::FixedIndex(3),
        ];
        let tip = canonical_structural_path_tip(types.iter(), root, &path).unwrap();
        assert!(std::ptr::eq(tip, &types[3]));
        let mut dependencies = Vec::new();
        crate::canonical_storage_dependencies(types.iter(), root, &path, &mut dependencies, true)
            .unwrap();
        assert_eq!(dependencies, [root, root, id(2), leaf]);
        let mut stored =
            crate::canonical_structural_storage_path(types.iter(), root, &path).unwrap();
        assert_eq!(
            stored,
            [
                Runtime::Case(case_id),
                field_step(7),
                Runtime::FixedIndex(3)
            ]
        );
        let prefix = |length, accessor, formal| {
            crate::access::access_ram_origins::select_descriptor_prefix(
                types.iter(),
                root,
                &stored[..length],
                accessor,
                formal,
            )
        };
        assert_eq!(prefix(3, root, leaf), Some(&stored[..0]));
        assert_eq!(prefix(3, id(2), leaf), Some(&stored[..2]));
        assert_eq!(prefix(3, id(2), id(2)), None);
        assert_eq!(prefix(1, root, leaf), None);
        stored[2] = Runtime::AllElements;
        assert_eq!(
            crate::qualification_path_carrier(types.iter(), root, &stored),
            Some(leaf)
        );
        assert_eq!(
            crate::qualification_path_carrier(
                types.iter(),
                root,
                &[Runtime::Case(case_id), field_step(100)]
            ),
            Some(id(1))
        );
        assert_eq!(
            canonical_structural_path_tip(types.iter(), root, &[Canonical::Field(direct.id)])
                .unwrap()
                .id,
            id(1)
        );
        assert!(canonical_structural_path_tip(types.iter(), root, &path[..1]).is_none());
        assert!(canonical_structural_path_tip(types.iter(), id(1), &path).is_none());

        // A unique runtime identity must also resolve to a unique structural field.
        let StructuralTypeShape::Mixed { cases, .. } = &mut types[2].shape else {
            unreachable!()
        };
        cases[1].fields[0].id = field_id;
        assert!(canonical_structural_path_tip(types.iter(), root, &path).is_none());
        assert!(crate::qualification_path_carrier(types.iter(), root, &stored).is_none());
    }

    #[test]
    fn storage_selection_borrows_the_exact_suffix_including_empty_and_long_paths() {
        use StructuralPathSegment::FixedIndex;
        let types = declarations();
        let path = [field_step(2), runtime_step(1)];
        let selection = StructuralStorageSelection::new(types.iter(), id(1), &path).unwrap();
        assert_eq!(selection.place_count, 4);
        assert_eq!(selection.relative_path(&path), Some(&[][..]));
        assert!(selection.relative_path(&path[..1]).is_none());
        assert!(
            selection
                .relative_path(&[field_step(1), FixedIndex(2)])
                .is_none()
        );
        assert!(
            selection
                .relative_path(&[field_step(2), runtime_step(2)])
                .is_none()
        );
        let mut stored = vec![field_step(2), FixedIndex(2)];
        stored.resize(1001, field_step(5));
        let suffix = selection.relative_path(&stored).unwrap();
        assert_eq!(suffix.len(), 999);
        assert!(std::ptr::eq(suffix, &stored[2..]));
        let exact = StructuralStorageSelection::new(types.iter(), id(1), &stored[..2]).unwrap();
        assert!(exact.relative_path(&path).is_none());
        let root = StructuralStorageSelection::new(types.iter(), id(1), &[]).unwrap();
        assert_eq!(root.relative_path(&stored), Some(stored.as_slice()));
    }

    #[test]
    fn descriptor_expansion_checks_the_whole_budget_and_keeps_storage_order() {
        use StructuralPathSegment::FixedIndex;
        let mut types = declarations();
        types.push(declaration(
            6,
            StructuralTypeShape::FixedArray {
                element: id(1),
                length: terminal_psi::ArrayExtent::Literal(2),
            },
        ));
        let path = [runtime_step(1), field_step(2), runtime_step(2)];
        let index = StructuralTypeIndex::new(&types);
        let selected = StructuralStorageSelection::new(&index, id(6), &path).unwrap();
        assert_eq!(selected.place_count, 8);
        assert!(stored_descriptor_paths(&index, id(6), &path, 7).is_none());
        let paths = stored_descriptor_paths(&index, id(6), &path, 8).unwrap();
        assert_eq!(paths.len(), 8);
        for (ordinal, stored) in paths.iter().enumerate() {
            let ordinal = ordinal as u64;
            assert_eq!(
                stored,
                [
                    FixedIndex(ordinal / 4),
                    field_step(2),
                    FixedIndex(ordinal % 4)
                ]
            );
            assert_eq!(selected.relative_path(stored), Some(&[][..]));
        }
        let single = stored_descriptor_paths(&index, id(1), &[field_step(1)], 1).unwrap();
        assert_eq!(single.len(), 1);
        assert_eq!(single.get(0), Some(&[field_step(1)][..]));
        assert!(stored_descriptor_paths(&index, id(1), &[], 0).is_none());
        for extent in [0, 10_001, u64::MAX] {
            types[6].shape = StructuralTypeShape::FixedArray {
                element: id(1),
                length: terminal_psi::ArrayExtent::Literal(extent),
            };
            assert!(stored_descriptor_paths(types.iter(), id(6), &path, 10_001).is_none());
        }
    }

    #[test]
    fn a_resolved_window_keeps_its_bounds_presentation_and_field() {
        use terminal_psi::ResolvedStructuralPathSegment as Resolved;
        let types = declarations();
        let index = StructuralTypeIndex::new(&types);
        let path = [
            StructuralPathSegment::FixedRange { start: 1, end: 3 },
            view(1, None),
            field_step(3),
        ];
        let resolved = crate::resolved_structural_path(&index, id(3), &path).unwrap();
        assert_eq!(
            resolved,
            [
                Resolved::FixedRange { start: 1, end: 3 },
                Resolved::RepresentationView {
                    structural_type: id(1),
                    stored_scalar: None
                },
                Resolved::Field(StructuralFieldId::new(3).unwrap()),
            ]
        );
        assert_eq!(
            index.descriptor_path(id(3), &resolved).as_deref(),
            Some(path.as_slice())
        );
        assert_eq!(index.descriptor_location_type(id(3), &resolved[..1]), None);
        for (start, end) in [(1, 5), (3, 2)] {
            let invalid = [
                StructuralPathSegment::FixedRange { start, end },
                view(1, None),
                field_step(3),
            ];
            assert!(crate::resolved_structural_path(&index, id(3), &invalid).is_err());
        }
    }

    fn paths() -> Vec<Vec<StructuralPathSegment>> {
        vec![
            vec![],
            vec![field_step(1)],
            vec![field_step(2)],
            vec![field_step(2), StructuralPathSegment::FixedIndex(1)],
            vec![field_step(2), StructuralPathSegment::FixedIndex(9)],
            vec![field_step(3)],
            vec![field_step(4)],
            vec![field_step(5)],
            vec![field_step(6)],
            vec![field_step(7)],
            vec![field_step(99)],
            vec![view(3, None), StructuralPathSegment::FixedIndex(0)],
            vec![view(5, None)],
            vec![view(
                2,
                Some(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            )],
        ]
    }

    fn read_tip(position: Option<Position>) -> Option<String> {
        position.map(|position| match position {
            Position::Declared(id) => format!("declared {}", id.get()),
            Position::ScalarField(scalar) => format!("scalar {scalar:?}"),
            Position::ByteElement => "byte".to_owned(),
        })
    }

    #[test]
    fn static_projection_tip_requires_unique_types_and_static_steps() {
        let types = declarations();
        let index = StructuralTypeIndex::new(&types);
        let element = [field_step(2), StructuralPathSegment::FixedIndex(1)];
        assert_eq!(
            static_projection_tip(&index, id(1), &element).unwrap().id,
            id(2)
        );
        assert!(static_projection_tip(&index, id(5), &[]).is_none());
        assert!(static_projection_tip(types.iter(), id(5), &[]).is_none());
        assert!(static_projection_tip(&index, id(3), &[view(1, None)]).is_none());
        let mut duplicate_child = types.clone();
        duplicate_child.push(types[1].clone());
        assert!(static_projection_tip(duplicate_child.iter(), id(1), &element).is_none());
    }

    #[test]
    fn the_type_index_walks_every_path_as_the_declaration_list_does() {
        let types = declarations();
        let index = StructuralTypeIndex::new(&types);
        for root in [1, 3, 5, 42].map(id) {
            for path in paths() {
                assert_eq!(
                    runtime_structural_path_tip(types.iter(), root, &path).map(std::ptr::from_ref),
                    runtime_structural_path_tip(&index, root, &path).map(std::ptr::from_ref),
                    "structural tip of {root:?} {path:?}"
                );
                assert_eq!(
                    read_tip(runtime_read_projection_tip(types.iter(), root, &path)),
                    read_tip(runtime_read_projection_tip(&index, root, &path)),
                    "read tip of {root:?} {path:?}"
                );
                assert_eq!(
                    crate::resolved_structural_path(types.iter(), root, &path),
                    crate::resolved_structural_path(&index, root, &path),
                    "resolved path of {root:?} {path:?}"
                );
                assert_eq!(
                    crate::runtime_structural_field(types.iter(), root, &path)
                        .map(std::ptr::from_ref),
                    crate::runtime_structural_field(&index, root, &path).map(std::ptr::from_ref),
                    "field of {root:?} {path:?}"
                );
                assert_eq!(
                    canonical_inline_region(types.iter(), root, &path),
                    canonical_inline_region(&index, root, &path),
                    "canonical inline region of {root:?} {path:?}"
                );
                assert_eq!(
                    canonical_static_projection(types.iter(), root, &path)
                        .map(|(p, d)| (p, std::ptr::from_ref(d))),
                    canonical_static_projection(&index, root, &path)
                        .map(|(p, d)| (p, std::ptr::from_ref(d))),
                    "canonical static projection of {root:?} {path:?}"
                );
                assert_eq!(
                    projection_stays_in_inline_storage(types.iter(), root, &path),
                    projection_stays_in_inline_storage(&index, root, &path),
                    "inline storage of {root:?} {path:?}"
                );
                if let Some(canonical) = canonical_inline_region(&index, root, &path) {
                    assert_eq!(
                        crate::canonical_structural_storage_path(types.iter(), root, &canonical),
                        crate::canonical_structural_storage_path(&index, root, &canonical),
                        "storage path of {root:?} {canonical:?}"
                    );
                    assert_eq!(
                        canonical_structural_path_tip(types.iter(), root, &canonical)
                            .map(std::ptr::from_ref),
                        canonical_structural_path_tip(&index, root, &canonical)
                            .map(std::ptr::from_ref),
                        "canonical tip of {root:?} {canonical:?}"
                    );
                }
            }
            for multiplicity in [
                terminal_psi::StructuralMultiplicity::Unrestricted,
                terminal_psi::StructuralMultiplicity::Affine,
            ] {
                assert_eq!(
                    crate::discardable_store_value(types.iter(), root, multiplicity, false),
                    crate::discardable_store_value(&index, root, multiplicity, false),
                    "discardable store value of {root:?} {multiplicity:?}"
                );
            }
        }
    }

    // The comparison above means something only if the fixture reaches each
    // lookup, both where it resolves and where it refuses.
    #[test]
    fn the_fixture_reaches_carriers_views_duplicates_and_absences() {
        let types = declarations();
        let index = StructuralTypeIndex::new(&types);
        let tip = |path: &[StructuralPathSegment]| {
            runtime_structural_path_tip(&index, id(1), path).map(|declaration| declaration.id)
        };
        assert_eq!(tip(&[]), Some(id(1)));
        assert_eq!(
            tip(&[field_step(1)]),
            Some(id(2)),
            "an inline scalar carrier"
        );
        assert_eq!(
            tip(&[field_step(2), StructuralPathSegment::FixedIndex(1)]),
            Some(id(2))
        );
        assert_eq!(
            tip(&[field_step(2), StructuralPathSegment::FixedIndex(9)]),
            None
        );
        assert_eq!(
            tip(&[field_step(3)]),
            None,
            "a scalar field without a carrier"
        );
        assert_eq!(tip(&[field_step(4)]), None, "a type declared twice");
        assert_eq!(tip(&[field_step(5)]), None, "an absent type");
        assert_eq!(tip(&[field_step(6)]), None, "a carrier of another scalar");
        assert_eq!(tip(&[field_step(7)]), None, "a carrier declared twice");
        assert_eq!(
            tip(&[view(3, None), StructuralPathSegment::FixedIndex(0)]),
            Some(id(2)),
            "a representation view"
        );
        assert_eq!(tip(&[view(5, None)]), None, "a view declared twice");
        assert_eq!(
            read_tip(runtime_read_projection_tip(&index, id(1), &[field_step(3)])),
            Some(format!("scalar {:?}", byte()))
        );
        assert_eq!(runtime_structural_path_tip(&index, id(5), &[]), None);
    }

    #[test]
    fn runtime_index_goals_accept_valid_selectors_and_refuse_invalid_selectors() {
        use semantic_vocabulary::{ObligationId, ValueId};

        struct MapValues(Vec<(ValueId, ScalarType)>);
        impl crate::ValueTypes for MapValues {
            fn value_type(&self, id: ValueId) -> Option<ScalarType> {
                self.0
                    .iter()
                    .find_map(|(known, ty)| (*known == id).then_some(*ty))
            }
        }

        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let u32_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let addr_ty = ScalarType::Integer(IntegerType::address(64).unwrap());
        let v_u64 = ValueId::new(1).unwrap();
        let v_u32 = ValueId::new(2).unwrap();
        let v_bool = ValueId::new(3).unwrap();
        let v_addr = ValueId::new(4).unwrap();
        let v_len = ValueId::new(5).unwrap();
        let values = MapValues(vec![
            (v_u64, u64_ty),
            (v_u32, u32_ty),
            (
                v_bool,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
            (v_addr, addr_ty),
            (v_len, u64_ty),
        ]);
        let obligation = ObligationId::new(1).unwrap();

        let types = [
            declaration(1, StructuralTypeShape::PrimitiveScalar(byte())),
            declaration(
                2,
                StructuralTypeShape::FixedArray {
                    element: id(1),
                    length: terminal_psi::ArrayExtent::Literal(8),
                },
            ),
            declaration(
                3,
                StructuralTypeShape::ElementView {
                    element: id(1),
                    access: Some(StructuralAccess::SharedBorrow),
                },
            ),
        ];
        let lookup = |target| types.iter().find(|decl| decl.id == target);

        let mut goals = Vec::new();
        assert_eq!(
            visit_runtime_index_goals(
                types.iter(),
                lookup,
                id(2),
                &[StructuralPathSegment::RuntimeIndex {
                    index: v_u32,
                    obligation,
                }],
                &values,
                |_| None,
                |_| None,
                |id, goal| goals.push((id, goal)),
            ),
            Ok(())
        );
        assert_eq!(goals.len(), 1);

        let mut view_goals = Vec::new();
        assert_eq!(
            visit_runtime_index_goals(
                types.iter(),
                lookup,
                id(3),
                &[StructuralPathSegment::RuntimeIndex {
                    index: v_u64,
                    obligation,
                }],
                &values,
                |_| None,
                |_| Some(v_len),
                |id, goal| view_goals.push((id, goal)),
            ),
            Ok(())
        );
        assert_eq!(view_goals.len(), 1);

        // Boolean or address selectors on fixed arrays, or non-u64 selectors on views, are refused.
        for (root, selector, measured) in [
            (id(2), v_bool, None),
            (id(2), v_addr, None),
            (id(3), v_u32, Some(v_len)),
        ] {
            assert_eq!(
                visit_runtime_index_goals(
                    types.iter(),
                    lookup,
                    root,
                    &[StructuralPathSegment::RuntimeIndex {
                        index: selector,
                        obligation,
                    }],
                    &values,
                    |_| None,
                    |_| measured,
                    |_, _| {},
                ),
                Err(RuntimeIndexGoalError::UnsupportedSelector)
            );
        }
        assert_eq!(
            visit_runtime_index_goals(
                types.iter(),
                lookup,
                id(3),
                &[StructuralPathSegment::RuntimeIndex {
                    index: v_u64,
                    obligation,
                }],
                &values,
                |_| None,
                |_| None,
                |_, _| {},
            ),
            Err(RuntimeIndexGoalError::MissingExtent)
        );
    }
}
