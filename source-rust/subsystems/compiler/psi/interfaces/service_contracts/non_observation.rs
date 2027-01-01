// Reachability walk over boundary structural parameters to detect write-only borrows requiring checked non-observation.

use super::super::BoundaryMachineDeclaration;
use crate::{
    ByteSequenceCarrier, StructuralAccess, StructuralTypeDeclaration, StructuralTypeShape,
};
use semantic_vocabulary::StructuralTypeId;

// Hybrid visited set: `StructuralTypeId` is 1-based and normally small, so IDs below
// `DENSE_TYPE_LIMIT` hit a flat `Vec<bool>` in O(1) while any out-of-range IDs spill
// into a sorted `Vec<StructuralTypeId>` instead of allocating an unbounded bitset.
const DENSE_TYPE_LIMIT: usize = 65_536;

#[derive(Default)]
struct DenseTypeSet {
    dense: Vec<bool>,
    sparse: Vec<StructuralTypeId>,
}

impl DenseTypeSet {
    fn insert(&mut self, id: StructuralTypeId) -> bool {
        let raw = id.get() - 1;
        if raw < DENSE_TYPE_LIMIT as u64 {
            let index = raw as usize;
            if index >= self.dense.len() {
                self.dense.resize(index + 1, false);
            }
            if self.dense[index] {
                return false;
            }
            self.dense[index] = true;
            true
        } else if self.sparse.is_empty() {
            self.sparse.push(id);
            true
        } else {
            let last_index = self.sparse.len() - 1;
            match self.sparse[last_index].cmp(&id) {
                std::cmp::Ordering::Less => {
                    self.sparse.push(id);
                    true
                }
                std::cmp::Ordering::Equal => false,
                std::cmp::Ordering::Greater => match self.sparse[0].cmp(&id) {
                    std::cmp::Ordering::Greater => {
                        self.sparse.push(id);
                        self.sparse.rotate_right(1);
                        true
                    }
                    std::cmp::Ordering::Equal => false,
                    std::cmp::Ordering::Less => {
                        if last_index == 1 {
                            self.sparse.push(id);
                            self.sparse[1..].rotate_right(1);
                            true
                        } else {
                            match self.sparse[1..last_index].binary_search(&id) {
                                Ok(_) => false,
                                Err(slot) => {
                                    self.sparse.push(id);
                                    self.sparse[1 + slot..].rotate_right(1);
                                    true
                                }
                            }
                        }
                    }
                },
            }
        }
    }
}

impl BoundaryMachineDeclaration {
    pub fn requires_checked_non_observation<'types>(
        &self,
        lookup: impl Fn(StructuralTypeId) -> Option<&'types StructuralTypeDeclaration>,
    ) -> bool {
        if self.structural_parameters.is_empty() {
            return false;
        }
        if self
            .structural_parameters
            .iter()
            .any(|parameter| parameter.access == StructuralAccess::WriteOnlyBorrow)
        {
            return true;
        }
        let mut pending: Vec<_> = self
            .structural_parameters
            .iter()
            .map(|parameter| parameter.structural_type)
            .collect();
        let mut visited = DenseTypeSet::default();
        while let Some(current) = pending.pop() {
            if !visited.insert(current) {
                continue;
            }
            let Some(declaration) = lookup(current) else {
                continue;
            };
            let mut fields_require = |fields: &[crate::StructuralFieldDeclaration]| {
                for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
                    if field
                        .field_type
                        .byte_sequence_carrier()
                        .is_some_and(write_only_bytes)
                    {
                        return true;
                    }
                    if let Some(child) = field.field_type.as_structural() {
                        pending.push(child);
                    }
                }
                false
            };
            match &declaration.shape {
                StructuralTypeShape::Reference { referent, access } => {
                    if *access == StructuralAccess::WriteOnlyBorrow {
                        return true;
                    }
                    pending.push(*referent);
                }
                StructuralTypeShape::ElementView { element, access } => {
                    if *access == Some(StructuralAccess::WriteOnlyBorrow) {
                        return true;
                    }
                    pending.push(*element);
                }
                StructuralTypeShape::ByteSequence(carrier) => {
                    if write_only_bytes(*carrier) {
                        return true;
                    }
                }
                StructuralTypeShape::Record { fields, .. } => {
                    if fields_require(fields) {
                        return true;
                    }
                }
                StructuralTypeShape::Sum { cases } => {
                    if cases.iter().any(|case| fields_require(&case.fields)) {
                        return true;
                    }
                }
                StructuralTypeShape::Mixed { fields, cases }
                | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                    if fields_require(fields)
                        || cases.iter().any(|case| fields_require(&case.fields))
                    {
                        return true;
                    }
                }
                // A zero-length fixed array holds no elements and cannot expose a write-only borrow.
                StructuralTypeShape::FixedArray { element, length } => {
                    if *length != crate::ArrayExtent::Literal(0) {
                        pending.push(*element);
                    }
                }
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => {}
            }
        }
        false
    }
}

const fn write_only_bytes(carrier: ByteSequenceCarrier) -> bool {
    matches!(
        carrier,
        ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::WriteOnlyBorrow)
        } | ByteSequenceCarrier::BoundedView {
            access: Some(StructuralAccess::WriteOnlyBorrow),
            ..
        }
    )
}

#[cfg(test)]
mod tests {
    use crate::{
        BindingRelevance, BoundaryDeclarationRole, BoundaryMachineDeclaration,
        BoundaryMachineResult, BoundaryParameterKind, ByteSequenceCarrier, LayoutApplicationId,
        NominalDeclarationIdentity, StructuralAccess, StructuralCaseDeclaration,
        StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralParameterDeclaration, StructuralSumStorage, StructuralTypeDeclaration,
        StructuralTypeShape, TerminalIdentityIndex,
    };
    use semantic_vocabulary::{
        BoundaryCompletion, BoundaryMachineId, BoundaryRequirementKind, PlaceId, ScalarType,
        StructuralCaseId, StructuralFieldId, StructuralTypeId,
    };

    fn structural_type(id: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            id: StructuralTypeId::new(id).unwrap(),
            identity: TerminalIdentityIndex::ABSENT,
            declaration_identity: TerminalIdentityIndex::ABSENT,
            shape,
            nominal_cleanup: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Affine,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            quotient_carrier: None,
            requires: Vec::new(),
            scalar_restriction: None,
        }
    }

    fn structural_field(id: u64, field_type: StructuralFieldType) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: TerminalIdentityIndex::ABSENT,
            inline_carrier: None,
            id: StructuralFieldId::new(id).unwrap(),
            identity: TerminalIdentityIndex::ABSENT,
            relevance: BindingRelevance::Relevant,
            field_type,
            storage: None,
        }
    }

    fn boundary_with_parameter(structural_type: StructuralTypeId) -> BoundaryMachineDeclaration {
        BoundaryMachineDeclaration {
            id: BoundaryMachineId::new(1).unwrap(),
            declaration: None,
            numeric_intrinsic: None,
            role: BoundaryDeclarationRole::Callable,
            kind: BoundaryRequirementKind::Machine,
            completion: BoundaryCompletion::NormalReturn,
            unconditional_termination: false,
            identity: TerminalIdentityIndex::ABSENT,
            owner: NominalDeclarationIdentity::new(TerminalIdentityIndex::ABSENT),
            attachment: None,
            parameter_order: vec![BoundaryParameterKind::Structural],
            scalar_parameters: Vec::new(),
            scalar_secret_parameters: Vec::new(),
            crash_routes: Vec::new(),
            structural_parameters: vec![StructuralParameterDeclaration {
                place: PlaceId::new(1).unwrap(),
                position: 0,
                structural_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::Owned,
                qualifications: Default::default(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            }],
            result: BoundaryMachineResult::Unit,
            result_lifetimes: None,
            requires: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service: None,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
        }
    }

    #[test]
    fn target_sum_write_only_borrow_in_shared_field_or_case_requires_checked_non_observation() {
        let scalar = structural_type(
            1,
            StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        );
        let write_only_reference = structural_type(
            2,
            StructuralTypeShape::Reference {
                referent: scalar.id,
                access: StructuralAccess::WriteOnlyBorrow,
            },
        );
        let shared_field_target_sum = structural_type(
            3,
            StructuralTypeShape::TargetSum {
                storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                fields: vec![structural_field(
                    1,
                    StructuralFieldType::ByteSequence(ByteSequenceCarrier::BorrowedView {
                        access: Some(StructuralAccess::WriteOnlyBorrow),
                    }),
                )],
                cases: Vec::new(),
            },
        );
        let case_field_target_sum = structural_type(
            4,
            StructuralTypeShape::TargetSum {
                storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                fields: Vec::new(),
                cases: vec![StructuralCaseDeclaration {
                    declaration_identity: TerminalIdentityIndex::ABSENT,
                    id: StructuralCaseId::new(1).unwrap(),
                    identity: TerminalIdentityIndex::ABSENT,
                    fields: vec![structural_field(
                        2,
                        StructuralFieldType::Structural(write_only_reference.id),
                    )],
                }],
            },
        );
        let clean_target_sum = structural_type(
            5,
            StructuralTypeShape::TargetSum {
                storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                fields: vec![structural_field(
                    3,
                    StructuralFieldType::Scalar(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    )),
                )],
                cases: vec![StructuralCaseDeclaration {
                    declaration_identity: TerminalIdentityIndex::ABSENT,
                    id: StructuralCaseId::new(2).unwrap(),
                    identity: TerminalIdentityIndex::ABSENT,
                    fields: vec![structural_field(
                        4,
                        StructuralFieldType::Structural(scalar.id),
                    )],
                }],
            },
        );
        let declarations = [
            scalar,
            write_only_reference,
            shared_field_target_sum,
            case_field_target_sum,
            clean_target_sum,
        ];
        let lookup = |id| declarations.iter().find(|declaration| declaration.id == id);

        assert!(
            boundary_with_parameter(StructuralTypeId::new(3).unwrap())
                .requires_checked_non_observation(lookup)
        );
        assert!(
            boundary_with_parameter(StructuralTypeId::new(4).unwrap())
                .requires_checked_non_observation(lookup)
        );
        assert!(
            !boundary_with_parameter(StructuralTypeId::new(5).unwrap())
                .requires_checked_non_observation(lookup)
        );
    }
}
