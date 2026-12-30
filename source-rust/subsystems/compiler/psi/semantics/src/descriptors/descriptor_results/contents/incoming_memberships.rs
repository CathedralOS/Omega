// Support for descriptor_results::contents: selects and intersects payload membership contracts across element-view and fixed-array element steps.

use super::*;

fn intersect_sorted<T: Ord>(left: &mut Vec<T>, right: &[T]) {
    if left.is_empty() {
        return;
    }
    if right.is_empty() {
        left.clear();
        return;
    }
    debug_assert!(left.is_sorted() && right.is_sorted());
    let mut right_index = 0usize;
    left.retain(|item| {
        while right_index < right.len() && right[right_index] < *item {
            right_index += 1;
        }
        right_index < right.len() && right[right_index] == *item
    });
}

fn first_unmentioned_index(sorted_mentioned: &[u64], length: u64) -> Option<u64> {
    if (sorted_mentioned.len() as u64) >= length {
        return None;
    }
    let mut candidate = 0u64;
    for &index in sorted_mentioned {
        if index == candidate {
            candidate += 1;
        } else {
            break;
        }
    }
    (candidate < length).then_some(candidate)
}

pub(crate) fn select(
    types: &[StructuralTypeDeclaration],
    domains: &[terminal_psi::StructuralDomainDeclaration],
    contract: PayloadMembershipContract,
    steps: &[DescriptorContentsStep],
) -> Option<PayloadMembershipContract> {
    let count = steps
        .iter()
        .position(|step| matches!(step, DescriptorContentsStep::Element { .. }))
        .unwrap_or(steps.len());
    let mut contract = if count == 0 {
        super::select_payload_memberships(types, domains, &contract, &[])?
    } else {
        let address = steps[..count]
            .iter()
            .map(|step| match step {
                DescriptorContentsStep::Address(step) => Some(*step),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        super::select_payload_memberships(types, domains, &contract, &address)?
    };
    let carrier = contract.carrier;
    let Some(DescriptorContentsStep::Element { element, .. }) = steps.get(count) else {
        super::close_predicate_memberships(types, domains, &mut contract);
        return Some(contract);
    };
    let suffix = &steps[count + 1..];
    match terminal_psi::find_structural_type(types, carrier)?.shape {
        StructuralTypeShape::ElementView {
            element: actual, ..
        } if actual == *element => {
            let (qualifications, projected_qualifications) =
                terminal_psi::StructuralPathQualification::select(
                    &contract.qualifications,
                    &contract.projected_qualifications,
                    &[StructuralPathSegment::AllElements],
                );
            select(
                types,
                domains,
                PayloadMembershipContract {
                    scalar_observations: Vec::new(),
                    scalar_requirements: Vec::new(),
                    carrier: *element,
                    qualifications,
                    projected_qualifications,
                },
                suffix,
            )
        }
        StructuralTypeShape::FixedArray {
            element: actual,
            length: terminal_psi::ArrayExtent::Literal(length),
        } if actual == *element => {
            let mut has_fixed_index = false;
            let mut mentioned_indices = Vec::new();
            for row in &contract.projected_qualifications {
                if let Some(StructuralPathSegment::FixedIndex(index)) = row.path.first() {
                    has_fixed_index = true;
                    if *index < length {
                        mentioned_indices.push(*index);
                    }
                }
            }
            // Empty arrays have no elements to select, and arrays above 4096
            // elements with fixed-index qualifications refuse enumeration so
            // huge arrays cannot blow up per-index intersection.
            if length == 0 || (length > 4096 && has_fixed_index) {
                return None;
            }
            if mentioned_indices.len() > 1 {
                if !mentioned_indices.is_sorted() {
                    mentioned_indices.sort_unstable();
                }
                mentioned_indices.dedup();
            }
            // All unmentioned indices in `0..length` receive the exact same
            // `AllElements`-only projection, so evaluating one representative
            // unmentioned index alongside every mentioned index is exact.
            let representative_index = first_unmentioned_index(&mentioned_indices, length);
            let mut common: Option<PayloadMembershipContract> = None;
            for index in representative_index
                .into_iter()
                .chain(mentioned_indices.iter().copied())
            {
                let (qualifications, projected_qualifications) =
                    terminal_psi::StructuralPathQualification::select(
                        &contract.qualifications,
                        &contract.projected_qualifications,
                        &[StructuralPathSegment::FixedIndex(index)],
                    );
                let selected = select(
                    types,
                    domains,
                    PayloadMembershipContract {
                        scalar_observations: Vec::new(),
                        scalar_requirements: Vec::new(),
                        carrier: *element,
                        qualifications,
                        projected_qualifications,
                    },
                    suffix,
                )?;
                if let Some(common) = &mut common {
                    if common.carrier != selected.carrier {
                        return None;
                    }
                    intersect_sorted(&mut common.qualifications, &selected.qualifications);
                    intersect_sorted(
                        &mut common.projected_qualifications,
                        &selected.projected_qualifications,
                    );
                } else {
                    common = Some(selected);
                }
            }
            common
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{StructuralDomainId, StructuralFieldId};
    use terminal_psi::{
        ArrayExtent, BindingRelevance, StructuralFieldDeclaration, StructuralFieldType,
        StructuralMultiplicity, StructuralPathQualification, StructuralRecordStorage,
        TerminalIdentityIndex,
    };

    fn type_id(raw: u64) -> StructuralTypeId {
        StructuralTypeId::new(raw).unwrap()
    }

    fn domain_id(raw: u64) -> StructuralDomainId {
        StructuralDomainId::new(raw).unwrap()
    }

    fn field_id(raw: u64) -> StructuralFieldId {
        StructuralFieldId::new(raw).unwrap()
    }

    fn make_type(raw: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            id: type_id(raw),
            identity: TerminalIdentityIndex(raw as u32),
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            multiplicity: StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape,
        }
    }

    fn array_types(length: u64) -> Vec<StructuralTypeDeclaration> {
        let leaf = make_type(
            1,
            StructuralTypeShape::PrimitiveScalar(semantic_vocabulary::ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        );
        let item = make_type(
            2,
            StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: field_id(1),
                    identity: TerminalIdentityIndex(1),
                    relevance: BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Structural(type_id(1)),
                    storage: None,
                }],
                storage: StructuralRecordStorage::Packed,
            },
        );
        let array = make_type(
            3,
            StructuralTypeShape::FixedArray {
                element: type_id(2),
                length: ArrayExtent::Literal(length),
            },
        );
        vec![leaf, item, array]
    }

    #[test]
    fn sparse_large_fixed_array_select_intersects_without_scanning_all_elements() {
        let types = array_types(4096);
        let all_domain = domain_id(10);
        let only_seven = domain_id(20);
        let only_tail = domain_id(30);
        let field_all = domain_id(40);
        let field_sparse = domain_id(50);

        let contract = PayloadMembershipContract {
            scalar_observations: Vec::new(),
            scalar_requirements: Vec::new(),
            carrier: type_id(3),
            qualifications: Vec::new(),
            projected_qualifications: vec![
                StructuralPathQualification {
                    path: [StructuralPathSegment::AllElements].into(),
                    domain: all_domain,
                },
                StructuralPathQualification {
                    path: [StructuralPathSegment::FixedIndex(7)].into(),
                    domain: only_seven,
                },
                StructuralPathQualification {
                    path: [StructuralPathSegment::FixedIndex(4095)].into(),
                    domain: only_tail,
                },
                StructuralPathQualification {
                    path: [
                        StructuralPathSegment::AllElements,
                        StructuralPathSegment::Field(TerminalIdentityIndex(1)),
                    ]
                    .into(),
                    domain: field_all,
                },
                StructuralPathQualification {
                    path: [
                        StructuralPathSegment::FixedIndex(7),
                        StructuralPathSegment::Field(TerminalIdentityIndex(1)),
                    ]
                    .into(),
                    domain: field_sparse,
                },
            ],
        };

        let selected = select(
            &types,
            &[],
            contract,
            &[DescriptorContentsStep::any_element(type_id(2))],
        )
        .expect("large fixed array with sparse FixedIndex qualifications must select");

        assert_eq!(selected.carrier, type_id(2));
        assert_eq!(selected.qualifications, vec![all_domain]);
        assert_eq!(
            selected.projected_qualifications,
            vec![StructuralPathQualification {
                path: [StructuralPathSegment::Field(TerminalIdentityIndex(1))].into(),
                domain: field_all,
            }]
        );
    }

    #[test]
    fn fixed_array_select_handles_empty_uniform_and_full_fixed_indices() {
        // Empty array returns None.
        let empty_types = array_types(0);
        assert!(
            select(
                &empty_types,
                &[],
                PayloadMembershipContract {
                    scalar_observations: Vec::new(),
                    scalar_requirements: Vec::new(),
                    carrier: type_id(3),
                    qualifications: Vec::new(),
                    projected_qualifications: vec![StructuralPathQualification {
                        path: [StructuralPathSegment::AllElements].into(),
                        domain: domain_id(1),
                    }],
                },
                &[DescriptorContentsStep::any_element(type_id(2))],
            )
            .is_none()
        );

        // Full fixed-index coverage keeps only domains present on every element.
        let small_types = array_types(3);
        let shared = domain_id(1);
        let partial = domain_id(2);
        let selected = select(
            &small_types,
            &[],
            PayloadMembershipContract {
                scalar_observations: Vec::new(),
                scalar_requirements: Vec::new(),
                carrier: type_id(3),
                qualifications: Vec::new(),
                projected_qualifications: vec![
                    StructuralPathQualification {
                        path: [StructuralPathSegment::FixedIndex(0)].into(),
                        domain: shared,
                    },
                    StructuralPathQualification {
                        path: [StructuralPathSegment::FixedIndex(1)].into(),
                        domain: shared,
                    },
                    StructuralPathQualification {
                        path: [StructuralPathSegment::FixedIndex(2)].into(),
                        domain: shared,
                    },
                    StructuralPathQualification {
                        path: [StructuralPathSegment::FixedIndex(0)].into(),
                        domain: partial,
                    },
                    StructuralPathQualification {
                        path: [StructuralPathSegment::FixedIndex(2)].into(),
                        domain: partial,
                    },
                ],
            },
            &[DescriptorContentsStep::any_element(type_id(2))],
        )
        .expect("full fixed-index coverage must select");
        assert_eq!(selected.qualifications, vec![shared]);
    }
}
