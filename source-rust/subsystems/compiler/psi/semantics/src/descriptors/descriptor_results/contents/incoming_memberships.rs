use super::*;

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
    let address = steps[..count]
        .iter()
        .map(|step| match step {
            DescriptorContentsStep::Address(step) => Some(*step),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    let mut contract = super::select_payload_memberships(types, domains, &contract, &address)?;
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
        } if actual == *element
            && (length <= 4096
                || (length > 0
                    && contract.projected_qualifications.iter().all(|row| {
                        !matches!(row.path.first(), Some(StructuralPathSegment::FixedIndex(_)))
                    }))) =>
        {
            let uniform = contract
                .projected_qualifications
                .iter()
                .all(|row| !matches!(row.path.first(), Some(StructuralPathSegment::FixedIndex(_))));
            let indices = if uniform { 0..length.min(1) } else { 0..length };
            let mut common: Option<PayloadMembershipContract> = None;
            for index in indices {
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
                    common
                        .qualifications
                        .retain(|domain| selected.qualifications.contains(domain));
                    common
                        .projected_qualifications
                        .retain(|row| selected.projected_qualifications.contains(row));
                } else {
                    common = Some(selected);
                }
            }
            common
        }
        _ => None,
    }
}
