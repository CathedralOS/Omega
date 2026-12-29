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
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => {}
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
            | StructuralTypeShape::Mixed { fields, .. }
            | StructuralTypeShape::TargetSum { fields, .. } => self.fields(fields, path)?,
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => {}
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

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        IntegerSign, IntegerType, ScalarType, StructuralCaseId, StructuralFieldId,
    };
    use terminal_psi::{
        BindingRelevance, LayoutApplicationId, StructuralCaseDeclaration, StructuralFieldType,
        StructuralSumStorage, TerminalIdentityIndex,
    };

    #[test]
    fn borrowed_result_leaves_enumerates_target_sum_direct_fields_and_cases() {
        let decl = |id, shape| StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: StructuralTypeId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Affine,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        };
        let scalar = decl(
            1,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
            )),
        );
        let shared_ref = decl(
            2,
            StructuralTypeShape::Reference {
                referent: scalar.id,
                access: StructuralAccess::SharedBorrow,
            },
        );
        let mut_ref = decl(
            3,
            StructuralTypeShape::Reference {
                referent: scalar.id,
                access: StructuralAccess::MutableBorrow,
            },
        );
        let direct_field_id = TerminalIdentityIndex(10);
        let case_field_id = TerminalIdentityIndex(11);
        let case_id = StructuralCaseId::new(1).unwrap();
        let target_sum = decl(
            4,
            StructuralTypeShape::TargetSum {
                storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: StructuralFieldId::new(1).unwrap(),
                    identity: direct_field_id,
                    relevance: BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Structural(shared_ref.id),
                    storage: None,
                }],
                cases: vec![StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: case_id,
                    identity: TerminalIdentityIndex(20),
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: StructuralFieldId::new(2).unwrap(),
                        identity: case_field_id,
                        relevance: BindingRelevance::Relevant,
                        field_type: StructuralFieldType::Structural(mut_ref.id),
                        storage: None,
                    }],
                }],
            },
        );
        let types = [scalar, shared_ref, mut_ref, target_sum];
        let leaves = borrowed_result_leaves(
            types.iter(),
            StructuralTypeId::new(4).unwrap(),
            StructuralMultiplicity::Affine,
            4,
        )
        .expect("both direct and case borrowed leaves must be enumerated");
        assert_eq!(leaves.len(), 2);
        assert!(leaves.iter().any(|leaf| {
            leaf.path == [StructuralPathSegment::Field(direct_field_id)]
                && leaf.access == StructuralAccess::SharedBorrow
        }));
        assert!(leaves.iter().any(|leaf| {
            leaf.path
                == [
                    StructuralPathSegment::Case(case_id),
                    StructuralPathSegment::Field(case_field_id),
                ]
                && leaf.access == StructuralAccess::MutableBorrow
        }));
        // Negative: insufficient region budget must reject when TargetSum direct field pushes count over limit.
        assert!(
            borrowed_result_leaves(
                types.iter(),
                StructuralTypeId::new(4).unwrap(),
                StructuralMultiplicity::Affine,
                1,
            )
            .is_err()
        );
    }
}
