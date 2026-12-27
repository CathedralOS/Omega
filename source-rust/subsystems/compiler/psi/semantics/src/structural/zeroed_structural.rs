// Support module for `structural`: validates zero-initialized structural
// shapes, walks bounded zeroed leaves and sum-case selections, and checks
// pure byte-domain predicates on default zero bytes.

use crate::descriptors::descriptor_lifetimes::locations::StructuralTypeIndex;
use crate::exactly_one::exactly_one;
use semantic_vocabulary::{IntegerSign, ScalarType, StructuralCaseId, StructuralTypeId};
use terminal_psi::{
    StructuralFieldDeclaration, StructuralFieldType, StructuralPathSegment,
    StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
};

const MAX_ZEROED_LEAVES: usize = 131_072;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ZeroedStructuralLeaf {
    RecordField {
        path: Vec<StructuralPathSegment>,
        field: semantic_vocabulary::StructuralFieldId,
        scalar_type: ScalarType,
    },
    // The zero value of a readable descriptor is its established empty
    // view. A typed descriptor and an inline byte field share this owner;
    // neither creates an element or borrows unknown storage.
    EmptyView {
        path: Vec<StructuralPathSegment>,
        field: Option<semantic_vocabulary::StructuralFieldId>,
        carrier: StructuralFieldType,
    },
    CaseField {
        path: Vec<StructuralPathSegment>,
        case: StructuralCaseId,
        field: semantic_vocabulary::StructuralFieldId,
        scalar_type: ScalarType,
    },
    ArrayScalar {
        path: Vec<StructuralPathSegment>,
        scalar_type: ScalarType,
    },
    ByteArray {
        path: Vec<StructuralPathSegment>,
        length: u64,
    },
    EmptyScalarArray {
        path: Vec<StructuralPathSegment>,
        structural_type: StructuralTypeId,
    },
    SumSelection {
        path: Vec<StructuralPathSegment>,
        structural_type: StructuralTypeId,
        case: StructuralCaseId,
        scalar_type: ScalarType,
    },
}

/// Each element starts with the fields and case selected by zero storage.
/// A write supplies the contents for that element independently of its neighbors.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RepeatedZeroedElement {
    pub path: Vec<StructuralPathSegment>,
    pub array_type: StructuralTypeId,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ZeroedStructuralStorage {
    pub leaves: Vec<ZeroedStructuralLeaf>,
    pub arrays: Vec<RepeatedZeroedElement>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EstablishedErasedStructuralField {
    pub field_path: Vec<TerminalIdentityIndex>,
    pub carrier_type_identity: TerminalIdentityIndex,
}

fn established_field_identity(field: &StructuralFieldDeclaration) -> Option<TerminalIdentityIndex> {
    match &field.field_type {
        StructuralFieldType::Erased { type_identity, .. } if !type_identity.is_absent() => {
            Some(*type_identity)
        }
        _ => None,
    }
}

impl ZeroedStructuralLeaf {
    pub fn path(&self) -> &[StructuralPathSegment] {
        match self {
            ZeroedStructuralLeaf::RecordField { path, .. }
            | ZeroedStructuralLeaf::EmptyView { path, .. }
            | ZeroedStructuralLeaf::CaseField { path, .. }
            | ZeroedStructuralLeaf::ArrayScalar { path, .. }
            | ZeroedStructuralLeaf::ByteArray { path, .. }
            | ZeroedStructuralLeaf::EmptyScalarArray { path, .. }
            | ZeroedStructuralLeaf::SumSelection { path, .. } => path,
        }
    }
}

pub fn zeroed_structural_shape<'types>(
    types: impl Iterator<Item = &'types StructuralTypeDeclaration> + Clone,
    root: StructuralTypeId,
) -> bool {
    zeroed_structural_fields_satisfy(types, root, |_| true)
}

pub fn zeroed_structural_shape_indexed(
    types: &StructuralTypeIndex<'_>,
    root: StructuralTypeId,
) -> bool {
    zeroed_declaration_graph(types, root, false, false, &|_| true, &|_| true)
}

pub(crate) fn zeroed_structural_fields_satisfy<'types>(
    types: impl Iterator<Item = &'types StructuralTypeDeclaration> + Clone,
    root: StructuralTypeId,
    accepts_field: impl Fn(&StructuralFieldDeclaration) -> bool,
) -> bool {
    zeroed_structural_types_and_fields_satisfy(types, root, |_| true, accepts_field)
}

/// Check declaration-level contracts as well as fields without expanding
/// a fixed array once per element or visiting inactive sum payloads.
pub(crate) fn zeroed_structural_types_and_fields_satisfy<'types>(
    types: impl Iterator<Item = &'types StructuralTypeDeclaration> + Clone,
    root: StructuralTypeId,
    accepts_type: impl Fn(&StructuralTypeDeclaration) -> bool,
    accepts_field: impl Fn(&StructuralFieldDeclaration) -> bool,
) -> bool {
    let declarations: Vec<_> = types.collect();
    zeroed_declaration_graph(
        CollectedDeclarations::new(declarations.as_slice()),
        root,
        false,
        false,
        &accepts_type,
        &accepts_field,
    )
}

pub(crate) fn zeroed_structural_types_and_fields_satisfy_indexed(
    types: &StructuralTypeIndex<'_>,
    root: StructuralTypeId,
    accepts_type: impl Fn(&StructuralTypeDeclaration) -> bool,
    accepts_field: impl Fn(&StructuralFieldDeclaration) -> bool,
) -> bool {
    zeroed_declaration_graph(types, root, false, false, &accepts_type, &accepts_field)
}

/// The declaration lookups the zeroed walks need. A caller's plain list
/// scans it; the descriptor index answers in constant time. Both return
/// the first row with an identity, so either gives the same answer.
trait ZeroedDeclarations<'types>: Copy {
    fn len(self) -> usize;
    fn position(self, id: StructuralTypeId) -> Option<usize>;
    fn get(self, position: usize) -> &'types StructuralTypeDeclaration;
    fn any_with_id(
        self,
        id: StructuralTypeId,
        predicate: impl Fn(&StructuralTypeDeclaration) -> bool,
    ) -> bool;
    fn scalar_array_leaf_shape(self, root: StructuralTypeId) -> Option<(ScalarType, u64)>;
}

#[derive(Clone, Copy)]
struct CollectedDeclarations<'a, 'types> {
    rows: &'a [&'types StructuralTypeDeclaration],
    dense: bool, // True when `rows[i].id == i + 1` for all `i`, enabling O(1) lookup.
    strictly_sorted: bool, // True when `rows` are strictly ascending by `id`, enabling binary search.
}

impl<'a, 'types> CollectedDeclarations<'a, 'types> {
    fn new(rows: &'a [&'types StructuralTypeDeclaration]) -> Self {
        let mut dense = true;
        let mut strictly_sorted = true;
        let mut previous_id: Option<StructuralTypeId> = None;
        for (index, declaration) in rows.iter().enumerate() {
            if declaration.id.get() != (index as u64) + 1 {
                dense = false;
            }
            if previous_id.is_some_and(|prev| declaration.id <= prev) {
                strictly_sorted = false;
            }
            previous_id = Some(declaration.id);
        }
        Self {
            rows,
            dense,
            strictly_sorted,
        }
    }
}

impl<'types> ZeroedDeclarations<'types> for CollectedDeclarations<'_, 'types> {
    fn len(self) -> usize {
        self.rows.len()
    }

    fn position(self, id: StructuralTypeId) -> Option<usize> {
        if self.dense {
            let index = usize::try_from(id.get().checked_sub(1)?).ok()?;
            return (index < self.rows.len()).then_some(index);
        }
        if self.strictly_sorted {
            return self
                .rows
                .binary_search_by_key(&id, |declaration| declaration.id)
                .ok();
        }
        self.rows
            .iter()
            .position(|declaration| declaration.id == id)
    }

    fn get(self, position: usize) -> &'types StructuralTypeDeclaration {
        self.rows[position]
    }

    fn any_with_id(
        self,
        id: StructuralTypeId,
        predicate: impl Fn(&StructuralTypeDeclaration) -> bool,
    ) -> bool {
        if self.dense {
            return id
                .get()
                .checked_sub(1)
                .and_then(|raw| usize::try_from(raw).ok())
                .and_then(|index| self.rows.get(index))
                .is_some_and(|declaration| predicate(declaration));
        }
        if self.strictly_sorted {
            return self
                .rows
                .binary_search_by_key(&id, |declaration| declaration.id)
                .ok()
                .is_some_and(|index| predicate(self.rows[index]));
        }
        self.rows
            .iter()
            .any(|declaration| declaration.id == id && predicate(declaration))
    }

    fn scalar_array_leaf_shape(self, root: StructuralTypeId) -> Option<(ScalarType, u64)> {
        crate::scalar_array_leaf_shape(self.rows.iter().copied(), root)
    }
}

impl<'types> ZeroedDeclarations<'types> for &StructuralTypeIndex<'types> {
    fn len(self) -> usize {
        StructuralTypeIndex::len(self)
    }

    fn position(self, id: StructuralTypeId) -> Option<usize> {
        StructuralTypeIndex::position(self, id)
    }

    fn get(self, position: usize) -> &'types StructuralTypeDeclaration {
        StructuralTypeIndex::get(self, position)
    }

    fn any_with_id(
        self,
        id: StructuralTypeId,
        predicate: impl Fn(&StructuralTypeDeclaration) -> bool,
    ) -> bool {
        StructuralTypeIndex::any_with_id(self, id, predicate)
    }

    fn scalar_array_leaf_shape(self, root: StructuralTypeId) -> Option<(ScalarType, u64)> {
        crate::scalars::scalar_array::scalar_array_leaf_shape_indexed(self, root)
    }
}

fn is_reference<'types>(
    declarations: impl ZeroedDeclarations<'types>,
    member: StructuralTypeId,
) -> bool {
    declarations.any_with_id(member, |declaration| {
        matches!(declaration.shape, StructuralTypeShape::Reference { .. })
    })
}

fn zeroed_declaration_graph<'types>(
    declarations: impl ZeroedDeclarations<'types>,
    root: StructuralTypeId,
    allow_established_fields: bool,
    modulo_references: bool,
    accepts_type: &impl Fn(&StructuralTypeDeclaration) -> bool,
    accepts_field: &impl Fn(&StructuralFieldDeclaration) -> bool,
) -> bool {
    enum PendingNode {
        Enter(StructuralTypeId),
        Finish(usize),
    }

    const UNVISITED: u8 = 0;
    const ACTIVE: u8 = 1;
    const COMPLETE: u8 = 2;

    let mut state = vec![UNVISITED; declarations.len()];
    let mut pending = vec![PendingNode::Enter(root)];
    while let Some(node) = pending.pop() {
        let current = match node {
            PendingNode::Finish(position) => {
                state[position] = COMPLETE;
                continue;
            }
            PendingNode::Enter(current) => current,
        };
        let Some(position) = declarations.position(current) else {
            return false;
        };
        match state[position] {
            COMPLETE => continue,
            ACTIVE => return false,
            _ => {}
        }
        let declaration = declarations.get(position);
        if !accepts_type(declaration) {
            return false;
        }
        if declaration
            .scalar_restriction
            .as_ref()
            .is_some_and(|_| !crate::scalar_declaration_accepts_zero(declaration))
        {
            return false;
        }
        let (fields, cases) = match &declaration.shape {
            StructuralTypeShape::PrimitiveScalar(_) => {
                if !crate::scalar_declaration_accepts_zero(declaration) {
                    return false;
                }
                (&[][..], None)
            }
            StructuralTypeShape::AtomicCell(cell) => {
                if !cell.is_supported() || !crate::scalar_field_accepts_zero(&(*cell).into()) {
                    return false;
                }
                (&[][..], None)
            }
            StructuralTypeShape::ElementView {
                element,
                access: None | Some(terminal_psi::StructuralAccess::SharedBorrow),
            } => {
                // Empty has no member value whose default domain needs
                // establishment. The element declaration must still exist.
                if declarations.position(*element).is_none() {
                    return false;
                }
                (&[][..], None)
            }
            StructuralTypeShape::FixedArray { element, length } => {
                state[position] = ACTIVE;
                pending.push(PendingNode::Finish(position));
                if length.literal() != Some(0) {
                    pending.push(PendingNode::Enter(*element));
                } else if declarations.position(*element).is_none() {
                    return false;
                }
                continue;
            }
            StructuralTypeShape::Record {
                storage:
                    terminal_psi::StructuralRecordStorage::AccessView(_)
                    | terminal_psi::StructuralRecordStorage::Accessor(_),
                ..
            } => return false,
            StructuralTypeShape::Record { fields, .. } => (fields.as_slice(), None),
            StructuralTypeShape::Sum { cases } => (&[][..], Some(cases)),
            StructuralTypeShape::Mixed { fields, cases }
            | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                (fields.as_slice(), Some(cases))
            }
            _ => return false,
        };
        state[position] = ACTIVE;
        pending.push(PendingNode::Finish(position));
        let case_fields = match cases {
            Some(_) => {
                let Some((selected, _)) = declaration.shape.zero_case() else {
                    return false;
                };
                selected.fields.as_slice()
            }
            None => &[],
        };
        let common_fields = fields.iter().filter(|field| {
            !(allow_established_fields && established_field_identity(field).is_some())
        });
        for field in common_fields.chain(case_fields) {
            if field.relevance.is_erased() || !accepts_field(field) {
                return false;
            }
            if let Some(member) = field.field_type.as_structural() {
                if modulo_references && is_reference(declarations, member) {
                    continue;
                }
                pending.push(PendingNode::Enter(member));
            } else if zeroed_field_scalar(field).is_none() && !zeroed_byte_field(field) {
                return false;
            }
        }
    }
    true
}

fn zeroed_field_scalar(field: &StructuralFieldDeclaration) -> Option<ScalarType> {
    if field.relevance.is_erased() {
        return None;
    }
    crate::scalar_field_accepts_zero(&field.field_type)
        .then(|| field.field_type.scalar_type())
        .flatten()
}

fn zeroed_byte_field(field: &StructuralFieldDeclaration) -> bool {
    !field.relevance.is_erased()
        && matches!(
            field.field_type.byte_sequence_carrier(),
            Some(
                terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }
                    | terminal_psi::ByteSequenceCarrier::BorrowedView {
                        access: None | Some(terminal_psi::StructuralAccess::SharedBorrow),
                    }
            )
        )
        && field.field_type.byte_predicates().holds_for(&[])
}

pub fn zeroed_structural_leaves<'types>(
    types: impl Iterator<Item = &'types StructuralTypeDeclaration> + Clone,
    root: StructuralTypeId,
) -> Option<Vec<ZeroedStructuralLeaf>> {
    zeroed_structural_leaves_with_established_erased_fields(types, root, &[])
}

pub(crate) fn zeroed_structural_leaves_with_established_erased_fields<'types>(
    types: impl Iterator<Item = &'types StructuralTypeDeclaration> + Clone,
    root: StructuralTypeId,
    established_fields: &[EstablishedErasedStructuralField],
) -> Option<Vec<ZeroedStructuralLeaf>> {
    zeroed_structural_leaves_impl(types, root, established_fields, false, None)
}

pub fn zeroed_structural_leaves_modulo_references<'types>(
    types: impl Iterator<Item = &'types StructuralTypeDeclaration> + Clone,
    root: StructuralTypeId,
) -> Option<Vec<ZeroedStructuralLeaf>> {
    zeroed_structural_leaves_impl(types, root, &[], true, None)
}

pub fn zeroed_structural_storage<'types>(
    types: impl Iterator<Item = &'types StructuralTypeDeclaration> + Clone,
    root: StructuralTypeId,
    established_fields: &[EstablishedErasedStructuralField],
) -> Option<ZeroedStructuralStorage> {
    let mut arrays = Vec::new();
    let leaves =
        zeroed_structural_leaves_impl(types, root, established_fields, false, Some(&mut arrays))?;
    Some(ZeroedStructuralStorage { leaves, arrays })
}

fn is_byte_element<'types>(
    declarations: impl ZeroedDeclarations<'types>,
    element: StructuralTypeId,
) -> bool {
    declarations.any_with_id(element, |declaration| {
        matches!(
            declaration.shape,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(integer))
                if integer.sign() == IntegerSign::Unsigned
                    && integer.bits() == Some(8)
                    && !integer.is_address()
        )
    })
}

fn element_uses_declared_zeroes<'types>(
    declarations: impl ZeroedDeclarations<'types>,
    element: StructuralTypeId,
) -> bool {
    // Byte buffers, empty arrays and views each have a distinct storage representation.
    // Scalar fields, case tags and non-empty fixed byte arrays can be read from the
    // declaration until written.
    zeroed_declaration_graph(
        declarations,
        element,
        false,
        false,
        &|declaration| match &declaration.shape {
            StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. } => true,
            StructuralTypeShape::FixedArray { length, .. } => {
                length.literal().is_some_and(|length| length > 0)
            }
            _ => false,
        },
        &|field| !zeroed_byte_field(field),
    )
}

/// Receives the leaves of one zeroed walk. Materializing every leaf costs a
/// path copy each; a caller that needs only the case selections counts the
/// other leaves, so both callers share one walk and the same bounds.
trait ZeroedLeafSink {
    fn count(&self) -> usize;
    fn leaf(&mut self, leaf: impl FnOnce() -> ZeroedStructuralLeaf);
    fn selection(
        &mut self,
        path: &[StructuralPathSegment],
        structural_type: StructuralTypeId,
        case: StructuralCaseId,
        scalar_type: ScalarType,
    );
}

impl ZeroedLeafSink for Vec<ZeroedStructuralLeaf> {
    fn count(&self) -> usize {
        self.len()
    }

    fn leaf(&mut self, leaf: impl FnOnce() -> ZeroedStructuralLeaf) {
        self.push(leaf());
    }

    fn selection(
        &mut self,
        path: &[StructuralPathSegment],
        structural_type: StructuralTypeId,
        case: StructuralCaseId,
        scalar_type: ScalarType,
    ) {
        self.push(ZeroedStructuralLeaf::SumSelection {
            path: path.to_vec(),
            structural_type,
            case,
            scalar_type,
        });
    }
}

#[derive(Default)]
struct ZeroedSelections {
    count: usize,
    selections: Vec<(Vec<StructuralPathSegment>, StructuralCaseId)>,
}

impl ZeroedLeafSink for ZeroedSelections {
    fn count(&self) -> usize {
        self.count
    }

    fn leaf(&mut self, _: impl FnOnce() -> ZeroedStructuralLeaf) {
        self.count += 1;
    }

    fn selection(
        &mut self,
        path: &[StructuralPathSegment],
        _: StructuralTypeId,
        case: StructuralCaseId,
        _: ScalarType,
    ) {
        self.count += 1;
        self.selections.push((path.to_vec(), case));
    }
}

#[derive(Default)]
struct ZeroedSumPresence {
    count: usize,
    has_selection: bool,
}

impl ZeroedLeafSink for ZeroedSumPresence {
    fn count(&self) -> usize {
        self.count
    }

    fn leaf(&mut self, _: impl FnOnce() -> ZeroedStructuralLeaf) {
        self.count += 1;
    }

    fn selection(
        &mut self,
        _: &[StructuralPathSegment],
        _: StructuralTypeId,
        _: StructuralCaseId,
        _: ScalarType,
    ) {
        self.count += 1;
        self.has_selection = true;
    }
}

fn zeroed_structural_leaves_impl<'types>(
    types: impl Iterator<Item = &'types StructuralTypeDeclaration> + Clone,
    root: StructuralTypeId,
    established_fields: &[EstablishedErasedStructuralField],
    modulo_references: bool,
    arrays: Option<&mut Vec<RepeatedZeroedElement>>,
) -> Option<Vec<ZeroedStructuralLeaf>> {
    let declarations: Vec<&StructuralTypeDeclaration> = types.collect();
    let mut leaves = Vec::new();
    walk_zeroed_leaves(
        CollectedDeclarations::new(declarations.as_slice()),
        root,
        established_fields,
        modulo_references,
        arrays,
        &mut leaves,
    )?;
    Some(leaves)
}

/// Walk the zero value of `root` once: each record field, the case selected by zero storage of
/// each sum, and each array element, bounded by `MAX_ZEROED_LEAVES`.
fn walk_zeroed_leaves<'types>(
    declarations: impl ZeroedDeclarations<'types>,
    root: StructuralTypeId,
    established_fields: &[EstablishedErasedStructuralField],
    modulo_references: bool,
    mut arrays: Option<&mut Vec<RepeatedZeroedElement>>,
    leaves: &mut impl ZeroedLeafSink,
) -> Option<()> {
    if !zeroed_declaration_graph(
        declarations,
        root,
        !established_fields.is_empty(),
        modulo_references,
        &|_| true,
        &|_| true,
    ) {
        return None;
    }
    let mut consumed = vec![false; established_fields.len()];
    let mut pending = vec![(root, Vec::new())];
    let mut visited_cells = 0usize;
    while let Some((current, path)) = pending.pop() {
        let declaration = declarations.get(declarations.position(current)?);
        if !matches!(declaration.shape, StructuralTypeShape::PrimitiveScalar(_)) {
            visited_cells += 1;
            if visited_cells > MAX_ZEROED_LEAVES {
                return None;
            }
        }
        if let Some(fields) = declaration.shape.direct_fields() {
            for field in fields {
                if let Some(carrier) = established_field_identity(field) {
                    let mut field_path = path
                        .iter()
                        .map(|segment| match segment {
                            StructuralPathSegment::Field(identity) => Some(*identity),
                            _ => None,
                        })
                        .collect::<Option<Vec<_>>>()?;
                    field_path.push(field.identity);
                    let (index, _) =
                        exactly_one(established_fields.iter().enumerate(), |(_, established)| {
                            established.field_path == field_path
                                && established.carrier_type_identity == carrier
                        })?;
                    if consumed[index] {
                        return None;
                    }
                    consumed[index] = true;
                    continue;
                }
                if let Some(member) = field.field_type.as_structural() {
                    if modulo_references && is_reference(declarations, member) {
                        continue;
                    }
                    let mut member_path = path.clone();
                    member_path.push(StructuralPathSegment::Field(field.identity));
                    pending.push((member, member_path));
                } else if zeroed_byte_field(field) {
                    leaves.leaf(|| ZeroedStructuralLeaf::EmptyView {
                        path: path.clone(),
                        field: Some(field.id),
                        carrier: field.field_type.clone(),
                    });
                } else {
                    let scalar_type = zeroed_field_scalar(field)?;
                    leaves.leaf(|| ZeroedStructuralLeaf::RecordField {
                        path: path.clone(),
                        field: field.id,
                        scalar_type,
                    });
                }
                if leaves.count().saturating_add(pending.len()) > MAX_ZEROED_LEAVES {
                    return None;
                }
            }
        }
        match &declaration.shape {
            StructuralTypeShape::AtomicCell(cell) => {
                leaves.leaf(|| ZeroedStructuralLeaf::ArrayScalar {
                    path,
                    scalar_type: cell.scalar_type(),
                });
            }
            StructuralTypeShape::ElementView {
                access: None | Some(terminal_psi::StructuralAccess::SharedBorrow),
                ..
            } => {
                leaves.leaf(|| ZeroedStructuralLeaf::EmptyView {
                    path,
                    field: None,
                    carrier: StructuralFieldType::Structural(current),
                });
            }
            StructuralTypeShape::PrimitiveScalar(scalar_type) => {
                leaves.leaf(|| ZeroedStructuralLeaf::ArrayScalar {
                    path,
                    scalar_type: *scalar_type,
                });
            }
            StructuralTypeShape::FixedArray { .. }
                if declarations
                    .scalar_array_leaf_shape(current)
                    .is_some_and(|(_, count)| count == 0) =>
            {
                leaves.leaf(|| ZeroedStructuralLeaf::EmptyScalarArray {
                    path,
                    structural_type: current,
                });
            }
            StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
            } if *length != 0 && is_byte_element(declarations, *element) => {
                leaves.leaf(|| ZeroedStructuralLeaf::ByteArray {
                    path,
                    length: *length,
                });
            }
            StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
            } => {
                if let Some(arrays) = arrays.as_deref_mut()
                    && *length > 1
                    && element_uses_declared_zeroes(declarations, *element)
                {
                    if arrays.len().checked_add(leaves.count())? >= MAX_ZEROED_LEAVES {
                        return None;
                    }
                    arrays.push(RepeatedZeroedElement {
                        path,
                        array_type: current,
                    });
                    continue;
                }
                let extent = usize::try_from(*length).ok()?;
                if leaves
                    .count()
                    .saturating_add(pending.len())
                    .saturating_add(extent)
                    > MAX_ZEROED_LEAVES
                {
                    return None;
                }
                for index in 0..extent {
                    let mut element_path = path.clone();
                    element_path.push(StructuralPathSegment::FixedIndex(index as u64));
                    pending.push((*element, element_path));
                }
            }
            StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. } => {
                let (selected, tag_type) = declaration.shape.zero_case()?;
                leaves.selection(&path, declaration.id, selected.id, tag_type);
                for field in &selected.fields {
                    if let Some(member) = field.field_type.as_structural() {
                        if modulo_references && is_reference(declarations, member) {
                            continue;
                        }
                        let mut member_path = path.clone();
                        member_path.push(StructuralPathSegment::Case(selected.id));
                        member_path.push(StructuralPathSegment::Field(field.identity));
                        pending.push((member, member_path));
                    } else if zeroed_byte_field(field) {
                        let mut carrier = path.clone();
                        carrier.push(StructuralPathSegment::Case(selected.id));
                        leaves.leaf(|| ZeroedStructuralLeaf::EmptyView {
                            path: carrier,
                            field: Some(field.id),
                            carrier: field.field_type.clone(),
                        });
                    } else {
                        let scalar_type = zeroed_field_scalar(field)?;
                        leaves.leaf(|| ZeroedStructuralLeaf::CaseField {
                            path: path.clone(),
                            case: selected.id,
                            field: field.id,
                            scalar_type,
                        });
                    }
                    if leaves.count().saturating_add(pending.len()) > MAX_ZEROED_LEAVES {
                        return None;
                    }
                }
            }
            StructuralTypeShape::Record { .. } => {}
            _ => return None,
        }
        if leaves.count() + pending.len() > MAX_ZEROED_LEAVES {
            return None;
        }
    }
    let arrays = arrays.as_ref().map_or(0, |arrays| arrays.len());
    (arrays.checked_add(leaves.count())? <= MAX_ZEROED_LEAVES
        && consumed.iter().all(|consumed| *consumed))
    .then_some(())
}

/// Collect only the `SumSelection` `(path, case)` entries that
/// `zeroed_structural_leaves` produces, using `index` for constant-time
/// declaration lookups and counting the other leaves without copying their
/// paths.
pub(crate) fn zeroed_sum_selections_indexed(
    index: &StructuralTypeIndex<'_>,
    root: StructuralTypeId,
) -> Option<Vec<(Vec<StructuralPathSegment>, StructuralCaseId)>> {
    let mut selections = ZeroedSelections::default();
    walk_zeroed_leaves(index, root, &[], false, None, &mut selections)?;
    Some(selections.selections)
}

/// Summary of unrolled zeroed-storage traversal for one declaration when no
/// per-leaf paths are needed: `(visited_cells, leaf_count, has_sum_selection)`.
fn zeroed_sum_summary(
    index: &StructuralTypeIndex<'_>,
    current: StructuralTypeId,
    measured: &mut [Option<Option<(usize, usize, bool)>>],
) -> Option<(usize, usize, bool)> {
    let position = index.position(current)?;
    if let Some(entry) = measured[position] {
        return entry;
    }
    let result = (|| {
        let declaration = index.get(position);
        let mut cells = usize::from(!matches!(
            declaration.shape,
            StructuralTypeShape::PrimitiveScalar(_)
        ));
        let mut leaves = 0usize;
        let mut has_selection = false;
        if let Some(fields) = declaration.shape.direct_fields() {
            for field in fields {
                if established_field_identity(field).is_some() {
                    return None;
                }
                if let Some(member) = field.field_type.as_structural() {
                    let (mc, ml, ms) = zeroed_sum_summary(index, member, measured)?;
                    cells = cells.checked_add(mc)?;
                    leaves = leaves.checked_add(ml)?;
                    has_selection |= ms;
                } else if zeroed_byte_field(field) || zeroed_field_scalar(field).is_some() {
                    leaves = leaves.checked_add(1)?;
                } else {
                    return None;
                }
                if cells > MAX_ZEROED_LEAVES || leaves > MAX_ZEROED_LEAVES {
                    return None;
                }
            }
        }
        match &declaration.shape {
            StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::ElementView {
                access: None | Some(terminal_psi::StructuralAccess::SharedBorrow),
                ..
            }
            | StructuralTypeShape::PrimitiveScalar(_) => {
                leaves = leaves.checked_add(1)?;
            }
            StructuralTypeShape::FixedArray { .. }
                if index
                    .scalar_array_leaf_shape(current)
                    .is_some_and(|(_, count)| count == 0) =>
            {
                leaves = leaves.checked_add(1)?;
            }
            StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
            } if *length != 0 && is_byte_element(index, *element) => {
                leaves = leaves.checked_add(1)?;
            }
            StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
            } => {
                let extent = usize::try_from(*length).ok()?;
                if extent > MAX_ZEROED_LEAVES {
                    return None;
                }
                if extent > 0 {
                    let (ec, el, es) = zeroed_sum_summary(index, *element, measured)?;
                    cells = cells.checked_add(extent.checked_mul(ec)?)?;
                    leaves = leaves.checked_add(extent.checked_mul(el)?)?;
                    has_selection |= es;
                }
            }
            StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. } => {
                let (selected, _) = declaration.shape.zero_case()?;
                has_selection = true;
                leaves = leaves.checked_add(1)?;
                for field in &selected.fields {
                    if let Some(member) = field.field_type.as_structural() {
                        let (mc, ml, ms) = zeroed_sum_summary(index, member, measured)?;
                        cells = cells.checked_add(mc)?;
                        leaves = leaves.checked_add(ml)?;
                        has_selection |= ms;
                    } else if zeroed_byte_field(field) || zeroed_field_scalar(field).is_some() {
                        leaves = leaves.checked_add(1)?;
                    } else {
                        return None;
                    }
                    if cells > MAX_ZEROED_LEAVES || leaves > MAX_ZEROED_LEAVES {
                        return None;
                    }
                }
            }
            StructuralTypeShape::Record { .. } => {}
            _ => return None,
        }
        (cells <= MAX_ZEROED_LEAVES && leaves <= MAX_ZEROED_LEAVES).then_some((
            cells,
            leaves,
            has_selection,
        ))
    })();
    measured[position] = Some(result);
    result
}

/// Whether `EstablishZeroedStructural` on `root` is valid and establishes at
/// least one nested sum case. Avoids allocating per-element selection paths and
/// computes fixed-array counts without unrolling identical elements.
pub(crate) fn has_zeroed_sum_selections_indexed(
    index: &StructuralTypeIndex<'_>,
    root: StructuralTypeId,
) -> bool {
    if !zeroed_declaration_graph(index, root, false, false, &|_| true, &|_| true) {
        return false;
    }
    let mut measured = vec![None; index.len()];
    let Some((cells, leaves, has_selection)) = zeroed_sum_summary(index, root, &mut measured)
    else {
        return false;
    };
    if !has_selection {
        return false;
    }
    // Near the unrolled worklist bound, fall back to the exact walk to preserve
    // identical `leaves + pending <= MAX_ZEROED_LEAVES` cutoff behavior.
    const EXACT_BOUND_MARGIN: usize = 1024;
    if cells > MAX_ZEROED_LEAVES - EXACT_BOUND_MARGIN
        || leaves > MAX_ZEROED_LEAVES - EXACT_BOUND_MARGIN
    {
        let mut presence = ZeroedSumPresence::default();
        return walk_zeroed_leaves(index, root, &[], false, None, &mut presence).is_some()
            && presence.has_selection;
    }
    true
}

/// Judge the actual default bytes of each selected carrier. A byte view
/// starts empty; a fixed array contains its literal count of zero octets.
pub(crate) fn zeroed_byte_qualifications_hold<'a, 'path>(
    types: impl crate::StructuralDeclarations<'a>,
    domains: impl Iterator<Item = &'a terminal_psi::StructuralDomainDeclaration> + Clone,
    root: StructuralTypeId,
    mut qualifications: impl Iterator<
        Item = (
            &'path [StructuralPathSegment],
            semantic_vocabulary::StructuralDomainId,
        ),
    >,
) -> bool {
    qualifications.all(|(path, domain)| {
        let Some(domain) = domains.clone().find(|row| row.id == domain) else {
            return false;
        };
        // Default bytes cannot establish extra theories or access rules.
        if !domain.is_pure_predicate() {
            return false;
        }
        // A qualification may describe each element of an owned array.
        // Walk the declared carrier once per wildcard, never a runtime index.
        let mut carrier_root = root;
        let mut start = 0;
        for (index, segment) in path.iter().enumerate() {
            if matches!(
                segment,
                StructuralPathSegment::Case(_) | StructuralPathSegment::AllElements
            ) {
                let Some(parent) = crate::runtime_structural_path_tip(
                    types.clone(),
                    carrier_root,
                    &path[start..index],
                ) else {
                    return false;
                };
                if let StructuralPathSegment::Case(selected) = segment {
                    if parent.shape.zero_case().map(|(case, _)| case.id) != Some(*selected) {
                        return false;
                    }
                } else {
                    let StructuralTypeShape::FixedArray {
                        element,
                        length: terminal_psi::ArrayExtent::Literal(_),
                    } = parent.shape
                    else {
                        return false;
                    };
                    carrier_root = element;
                    start = index + 1;
                }
            }
        }
        let Some(carrier) =
            crate::runtime_structural_path_tip(types.clone(), carrier_root, &path[start..])
        else {
            return false;
        };
        let Some(predicates) =
            crate::byte_qualification_predicates_in(domains.clone(), carrier.id, &[domain.id])
        else {
            return false;
        };
        match carrier.shape {
            StructuralTypeShape::ByteSequence(carrier)
                if carrier.is_owned_or_shared_byte_carrier() =>
            {
                predicates.holds_for(&[])
            }
            StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
            } => {
                if !types.any_with_id(element, |ty| {
                    matches!(
                        ty.shape,
                        StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(integer))
                            if integer.sign() == IntegerSign::Unsigned
                                && integer.bits() == Some(8)
                                && !integer.is_address()
                    )
                }) {
                    return false;
                }
                predicates.predicates().all(|predicate| match predicate {
                    terminal_psi::ByteSequencePredicate::ValidUtf8
                    | terminal_psi::ByteSequencePredicate::AsciiOnly => true,
                    terminal_psi::ByteSequencePredicate::NoNul => length == 0,
                    terminal_psi::ByteSequencePredicate::NonEmpty => length != 0,
                })
            }
            _ => false,
        }
    })
}

pub fn zeroed_projected_byte_qualifications_hold<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    domains: impl Iterator<Item = &'a terminal_psi::StructuralDomainDeclaration> + Clone,
    root: StructuralTypeId,
    qualifications: &[terminal_psi::StructuralPathQualification],
) -> bool {
    qualifications.iter().all(|row| {
        if row.path.is_empty() {
            return false;
        }
        let Some(domain) = domains.clone().find(|domain| domain.id == row.domain) else {
            return false;
        };
        // Ordinary projected memberships are judged by the structural
        // membership owner; this query decides only byte contents.
        domain.byte_predicate.is_none()
            || zeroed_byte_qualifications_hold(
                types.clone(),
                std::iter::once(domain),
                root,
                std::iter::once((row.path.as_ref(), row.domain)),
            )
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        CallableContractId, IntegerType, StructuralFieldId, StructuralTypeId,
    };
    use terminal_psi::{
        ArrayExtent, BindingRelevance, StructuralAccess, StructuralCaseDeclaration,
        StructuralMultiplicity, StructuralRecordStorage,
    };

    fn ty(raw: u64) -> StructuralTypeId {
        StructuralTypeId::new(raw).unwrap()
    }

    fn decl(raw: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: ty(raw),
            identity: TerminalIdentityIndex(raw as u32),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    #[test]
    fn zeroed_structural_rejects_callable_primitive_scalars_and_arrays() {
        let callable = ScalarType::Callable(CallableContractId::new(1).unwrap());
        let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let types = [
            decl(1, StructuralTypeShape::PrimitiveScalar(callable)),
            decl(2, StructuralTypeShape::PrimitiveScalar(u32_scalar)),
            decl(
                3,
                StructuralTypeShape::FixedArray {
                    element: ty(1),
                    length: ArrayExtent::Literal(2),
                },
            ),
            decl(
                4,
                StructuralTypeShape::FixedArray {
                    element: ty(1),
                    length: ArrayExtent::Literal(0),
                },
            ),
            decl(
                5,
                StructuralTypeShape::Record {
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralFieldId::new(1).unwrap(),
                        identity: TerminalIdentityIndex(1),
                        field_type: StructuralFieldType::Structural(ty(1)),
                        storage: None,
                        inline_carrier: None,
                        relevance: BindingRelevance::Relevant,
                    }],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
        ];

        assert!(!crate::scalar_declaration_accepts_zero(&types[0]));
        assert!(crate::scalar_declaration_accepts_zero(&types[1]));
        assert!(!zeroed_structural_shape(types.iter(), ty(1)));
        assert!(zeroed_structural_shape(types.iter(), ty(2)));
        assert!(!zeroed_structural_shape(types.iter(), ty(3)));
        assert!(zeroed_structural_leaves(types.iter(), ty(3)).is_none());
        assert!(zeroed_structural_shape(types.iter(), ty(4)));
        assert!(!zeroed_structural_shape(types.iter(), ty(5)));
    }

    #[test]
    fn zeroed_structural_leaves_modulo_references_skips_zero_case_reference_fields() {
        let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let types = [
            decl(1, StructuralTypeShape::PrimitiveScalar(u32_scalar)),
            decl(
                2,
                StructuralTypeShape::Reference {
                    referent: ty(1),
                    access: StructuralAccess::SharedBorrow,
                },
            ),
            decl(
                3,
                StructuralTypeShape::Sum {
                    cases: vec![StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralCaseId::new(1).unwrap(),
                        identity: TerminalIdentityIndex(10),
                        fields: vec![
                            StructuralFieldDeclaration {
                                declaration_identity: Default::default(),
                                id: StructuralFieldId::new(1).unwrap(),
                                identity: TerminalIdentityIndex(11),
                                field_type: StructuralFieldType::Structural(ty(2)),
                                storage: None,
                                inline_carrier: None,
                                relevance: BindingRelevance::Relevant,
                            },
                            StructuralFieldDeclaration {
                                declaration_identity: Default::default(),
                                id: StructuralFieldId::new(2).unwrap(),
                                identity: TerminalIdentityIndex(12),
                                field_type: StructuralFieldType::Scalar(u32_scalar),
                                storage: None,
                                inline_carrier: None,
                                relevance: BindingRelevance::Relevant,
                            },
                        ],
                    }],
                },
            ),
        ];

        assert!(zeroed_structural_leaves(types.iter(), ty(3)).is_none());
        let leaves = zeroed_structural_leaves_modulo_references(types.iter(), ty(3))
            .expect("zero-case reference should be skipped modulo references");
        assert_eq!(leaves.len(), 2);
    }
}
