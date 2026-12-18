// Enumerates borrowed reference, view, and lifetime-retainer leaves inside a
// dynamic call result type in canonical path order.

use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{
    ByteSequenceCarrier, StructuralAccess, StructuralFieldDeclaration, StructuralMultiplicity,
    StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape,
};

#[derive(Clone, Copy)]
pub enum BorrowedResultLeafKind {
    Reference(StructuralTypeId), // Direct reference leaf carrying its referent type id.
    View,                        // ElementView or borrowed/bounded byte-sequence view descriptor.
    LifetimeRetainer, // Carrier with `has_erased_lifetimes`; retains shared borrow custody without exposing a direct pointer.
}

pub struct BorrowedResultLeaf {
    pub path: Vec<StructuralPathSegment>, // Path from the result root to this borrowed leaf.
    pub access: StructuralAccess,         // Effective borrow access; never `Owned`.
    pub kind: BorrowedResultLeafKind,
}

pub fn borrowed_result_leaves<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    multiplicity: StructuralMultiplicity,
    maximum_leaves: usize,
) -> Result<Vec<BorrowedResultLeaf>, &'static str> {
    borrowed_result_leaves_with(
        |id| {
            if let Some(declaration) = types.unique(id) {
                Ok(declaration)
            } else if types.find_declaration(id).is_some() {
                Err("dynamic result has an ambiguous structural type")
            } else {
                Err("dynamic result has an unknown structural type")
            }
        },
        root,
        multiplicity,
        maximum_leaves,
    )
}

pub(crate) fn borrowed_result_leaves_indexed<'types>(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'types>,
    root: StructuralTypeId,
    multiplicity: StructuralMultiplicity,
    maximum_leaves: usize,
) -> Result<Vec<BorrowedResultLeaf>, &'static str> {
    borrowed_result_leaves_with(
        |id| {
            if let Some(declaration) = types.unique(id) {
                Ok(declaration)
            } else if types.find(id).is_some() {
                Err("dynamic result has an ambiguous structural type")
            } else {
                Err("dynamic result has an unknown structural type")
            }
        },
        root,
        multiplicity,
        maximum_leaves,
    )
}

fn borrowed_result_leaves_with<'types>(
    lookup: impl Fn(StructuralTypeId) -> Result<&'types StructuralTypeDeclaration, &'static str>,
    root: StructuralTypeId,
    multiplicity: StructuralMultiplicity,
    maximum_leaves: usize,
) -> Result<Vec<BorrowedResultLeaf>, &'static str> {
    let mut roster = BorrowedResultRoster {
        lookup,
        multiplicity,
        maximum_leaves,
        active: Vec::new(),
        leaves: Vec::new(),
    };
    roster.visit(root, &mut Vec::new())?;
    if !roster
        .leaves
        .is_sorted_by(|left, right| left.path <= right.path)
    {
        roster
            .leaves
            .sort_unstable_by(|left, right| left.path.cmp(&right.path));
    }
    Ok(roster.leaves)
}

struct BorrowedResultRoster<F> {
    lookup: F,
    multiplicity: StructuralMultiplicity,
    maximum_leaves: usize, // Upper bound from the public region count; guards against huge fixed-array expansion.
    active: Vec<StructuralTypeId>, // Ancestor stack for cycle detection during recursive traversal.
    leaves: Vec<BorrowedResultLeaf>,
}

impl<'types, F: Fn(StructuralTypeId) -> Result<&'types StructuralTypeDeclaration, &'static str>>
    BorrowedResultRoster<F>
{
    fn push(
        &mut self,
        path: &[StructuralPathSegment],
        access: StructuralAccess,
        kind: BorrowedResultLeafKind,
    ) -> Result<(), &'static str> {
        if self.leaves.len() == self.maximum_leaves {
            return Err("dynamic result has more borrowed leaves than public regions");
        }
        if access == StructuralAccess::Owned {
            return Err("dynamic borrowed result leaf has owned access");
        }
        self.leaves.push(BorrowedResultLeaf {
            path: path.to_vec(),
            access,
            kind,
        });
        Ok(())
    }

    fn visit(
        &mut self,
        root: StructuralTypeId,
        path: &mut Vec<StructuralPathSegment>,
    ) -> Result<(), &'static str> {
        if self.active.contains(&root) {
            return Err("dynamic result contains a cyclic owned type");
        }
        let declaration = (self.lookup)(root)?;
        match &declaration.shape {
            StructuralTypeShape::Reference { access, referent } => {
                return self.push(path, *access, BorrowedResultLeafKind::Reference(*referent));
            }
            StructuralTypeShape::ElementView { access, .. }
            | StructuralTypeShape::ByteSequence(
                ByteSequenceCarrier::BorrowedView { access }
                | ByteSequenceCarrier::BoundedView { access, .. },
            ) => {
                let access = if path.is_empty() {
                    crate::descriptors::descriptor_results::descriptor_value_access_declaration(
                        declaration,
                        self.multiplicity,
                    )
                    .ok_or("dynamic result descriptor has incompatible access and multiplicity")?
                } else {
                    access.ok_or("stored result descriptor has no declared access")?
                };
                return self.push(path, access, BorrowedResultLeafKind::View);
            }
            _ => {}
        }
        if declaration.has_erased_lifetimes {
            self.push(
                path,
                StructuralAccess::SharedBorrow,
                BorrowedResultLeafKind::LifetimeRetainer,
            )?;
        }
        self.active.push(root);
        match &declaration.shape {
            StructuralTypeShape::FixedArray { element, length } if length.literal() != Some(0) => {
                // Visit element 0 once, then clone its leaf templates across
                // indices 1..length so large fixed arrays do not re-walk the
                // element type graph `length` times.
                let first = self.leaves.len();
                let depth = path.len();
                path.push(StructuralPathSegment::FixedIndex(0));
                self.visit(*element, path)?;
                path.pop();
                let per_element = self.leaves.len() - first;
                if per_element != 0 {
                    let length = length.literal().ok_or(
                        "dynamic result borrowed leaf enumeration requires a closed array extent",
                    )?;
                    let count = usize::try_from(length)
                        .ok()
                        .and_then(|length| length.checked_mul(per_element))
                        .and_then(|count| first.checked_add(count))
                        .ok_or("dynamic result borrowed leaf count overflows")?;
                    if count > self.maximum_leaves {
                        return Err("dynamic result has more borrowed leaves than public regions");
                    }
                    let extra = count - self.leaves.len();
                    self.leaves.reserve(extra);
                    for index in 1..length {
                        for offset in 0..per_element {
                            let template = &self.leaves[first + offset];
                            let mut cloned_path = template.path.clone();
                            cloned_path[depth] = StructuralPathSegment::FixedIndex(index);
                            let access = template.access;
                            let kind = template.kind;
                            self.leaves.push(BorrowedResultLeaf {
                                path: cloned_path,
                                access,
                                kind,
                            });
                        }
                    }
                }
            }
            StructuralTypeShape::Record { fields, .. }
            | StructuralTypeShape::Mixed { fields, .. } => self.fields(fields, path)?,
            _ => {}
        }
        if let terminal_psi::sum_or_mixed_shape_pattern!(cases) = &declaration.shape {
            for case in cases {
                path.push(StructuralPathSegment::Case(case.id));
                self.fields(&case.fields, path)?;
                path.pop();
            }
        }
        self.active.pop();
        Ok(())
    }

    fn fields(
        &mut self,
        fields: &[StructuralFieldDeclaration],
        path: &mut Vec<StructuralPathSegment>,
    ) -> Result<(), &'static str> {
        for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
            path.push(StructuralPathSegment::Field(field.identity));
            if let Some(child) = field.field_type.as_structural() {
                self.visit(child, path)?;
            } else if let Some(
                ByteSequenceCarrier::BorrowedView { access }
                | ByteSequenceCarrier::BoundedView { access, .. },
            ) = field.field_type.byte_sequence_carrier()
            {
                self.push(
                    path,
                    access.ok_or("stored result byte view has no declared access")?,
                    BorrowedResultLeafKind::View,
                )?;
            }
            path.pop();
        }
        Ok(())
    }
}
