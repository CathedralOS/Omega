// Projects local boundary input and normal-result membership rows into portable service-surface coordinates for cross-component comparison and native boundary validation.

use super::*;

/// A declaration's exact input/normal-result subjects in the namespace of
/// its checked public service, independent of local value, place and domain IDs.
pub fn service_memberships(
    module: &TerminalModule,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
) -> Result<Vec<service_surface::ServiceDomainMembership>, String> {
    use semantic_vocabulary::CanonicalStructuralPathSegment as Path;
    use service_surface::{
        ServiceDomainMembership, ServiceMembershipProjection, ServiceMembershipSubject,
    };
    if boundary.membership_requires.is_empty() && boundary.membership_ensures.is_empty() {
        return Ok(Vec::new());
    }
    let type_index = StructuralTypeIndex::new(&module.types.structural_types);
    let dense_domains = module
        .types
        .structural_domains
        .iter()
        .enumerate()
        .all(|(index, row)| row.id.get() == (index + 1) as u64);
    validate_roster(None, &boundary.membership_ensures).map_err(|error| error.detail)?;
    let binding = boundary_binding(None, boundary).map_err(|error| error.detail)?;
    let identity = |index| {
        module
            .identities
            .text(index)
            .filter(|text| !text.is_empty())
            .ok_or("boundary membership lost its exact semantic identity")
    };
    validate_roster(None, &boundary.membership_requires).map_err(|error| error.detail)?;
    let scalar = boundary
        .scalar_contract_parameters()
        .ok_or("membership surface lost its boundary parameters")?;
    let project = |row, normal| {
        if normal && is_result_subject(&binding, row) {
            return Ok::<_, &'static str>((
                ServiceMembershipSubject::NormalResult,
                binding.clone(),
                row,
            ));
        }
        let (kind, index, binding) = inputs::formal_binding(
            &type_index,
            &scalar,
            &boundary.structural_parameters,
            row,
            None,
        )
        .map_err(|error| error.detail)?;
        let position = boundary
            .parameter_positions(kind)
            .nth(index)
            .and_then(|position| u32::try_from(position).ok())
            .ok_or("input membership does not identify one ordered formal")?;
        let subject = if normal {
            ServiceMembershipSubject::NormalInput(position)
        } else {
            ServiceMembershipSubject::Input(position)
        };
        Ok((subject, binding, row))
    };
    let outputs = boundary
        .membership_ensures
        .iter()
        .map(|row| project(row, true));
    let inputs = boundary
        .membership_requires
        .iter()
        .map(|row| project(row, false));
    let mut actual =
        Vec::with_capacity(boundary.membership_ensures.len() + boundary.membership_requires.len());
    for projected in inputs.chain(outputs) {
        let (subject, binding, row) = projected?;
        let _ = binding
            .membership(module, &type_index, None, row)
            .map_err(|error| error.detail)?;
        let (path, domain) = match row {
            RuntimeDomainMembership::Scalar { subject, domain } => {
                let path = match subject {
                    ScalarTerm::Value { .. } => &[][..],
                    ScalarTerm::BooleanField { path, .. }
                    | ScalarTerm::IntegerField { path, .. }
                    | ScalarTerm::IeeeFloatField { path, .. } => path.as_slice(),
                    _ => {
                        return Err(
                            "boundary membership has no exact formal or result selector".into()
                        );
                    }
                };
                let domain = crate::scalar_qualifications::scalar_domain(module, *domain)
                    .ok_or("boundary membership names an absent scalar domain")?;
                (path, identity(domain.identity)?)
            }
            RuntimeDomainMembership::Structural { path, domain, .. } => {
                let domain = if dense_domains {
                    usize::try_from(domain.get().saturating_sub(1))
                        .ok()
                        .and_then(|index| module.types.structural_domains.get(index))
                } else {
                    crate::exactly_one::exactly_one(module.types.structural_domains.iter(), |row| {
                        row.id == *domain
                    })
                }
                .ok_or("boundary membership names no unique structural domain")?;
                let carrier = type_index
                    .unique(domain.carrier)
                    .ok_or("boundary membership structural domain has no unique carrier")?;
                let domain_text = identity(domain.identity)?;
                let carrier_text = identity(carrier.identity)?;
                let family = terminal_psi::StructuralDomainDeclaration::carrier_qualified_family(
                    domain_text,
                    carrier_text,
                )
                .unwrap_or(domain_text);
                (path.as_slice(), family)
            }
        };
        let mut portable = Vec::with_capacity(path.len());
        if !path.is_empty() {
            let SubjectBinding::Structural { carrier, .. } = &binding else {
                return Err("membership projection has no structural subject".into());
            };
            for (ordinal, step) in path.iter().enumerate() {
                portable.push(match step {
                    Path::Field(field) => {
                        let field = crate::observed_field_declaration(
                            &type_index,
                            *carrier,
                            &path[..ordinal],
                            *field,
                        )
                        .ok_or("boundary membership field has no exact declaration")?;
                        ServiceMembershipProjection::Field(identity(field.identity)?.to_owned())
                    }
                    Path::Case(case) => {
                        let tip = crate::canonical_structural_path_tip(
                            &type_index,
                            *carrier,
                            &path[..ordinal],
                        )
                        .ok_or("boundary membership case has no exact carrier")?;
                        let cases = tip
                            .shape
                            .sum_cases()
                            .ok_or("boundary membership case is not a sum")?;
                        let case =
                            crate::exactly_one::exactly_one(cases.iter(), |row| row.id == *case)
                                .ok_or("boundary membership case has no unique declaration")?;
                        ServiceMembershipProjection::Case(identity(case.identity)?.to_owned())
                    }
                    Path::FixedIndex(index) => ServiceMembershipProjection::FixedIndex(*index),
                    Path::Referent => continue,
                });
            }
        }
        actual.push(ServiceDomainMembership {
            subject,
            path: portable,
            domain: domain.to_owned(),
        });
    }
    if actual.len() > 1 {
        if !actual.is_sorted() {
            actual.sort_unstable();
        }
        if actual.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err("boundary domain memberships repeat an exact service subject".into());
        }
    }
    Ok(actual)
}

/// Compare declarations from separately checked components in their own
/// namespaces. Rehashed source headers cannot move an obligation to another
/// argument or turn a premise into a normal-return promise.
pub fn same_boundary_memberships(
    receiver: &TerminalModule,
    required: &terminal_psi::BoundaryMachineDeclaration,
    provider: &TerminalModule,
    supplied: &terminal_psi::BoundaryMachineDeclaration,
) -> Result<bool, String> {
    Ok(service_memberships(receiver, required)? == service_memberships(provider, supplied)?)
}

/// Join a native boundary to the full, independently authored service method.
pub fn validate_boundary_memberships(
    module: &TerminalModule,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
    method: &service_surface::ServiceMethod,
) -> Result<(), String> {
    let actual = service_memberships(module, boundary)?;
    service_surface::ServiceDomainMembership::validate_entries(
        &method.domain_memberships,
        method.parameter_count,
        method.has_result,
    )?;
    if actual != method.domain_memberships {
        return Err("native requirement changes its authored domain membership contract".into());
    }
    Ok(())
}

/// Unwrap a carrier-qualified structural domain identity emitted by Stage 05
/// (`"{family_len}:{family}@{carrier_len}:{carrier}"`) back to the authored
/// domain family identity so service-surface checks compare the same domain
/// name for plain records, authored-layout records, and byte-view carriers.
#[cfg(test)]
mod carrier_identity_tests {
    use terminal_psi::StructuralDomainDeclaration;

    #[test]
    fn unwraps_canonical_carrier_qualified_domain_identities() {
        let family = "source:hash::ProtocolFields::Initialized";
        let carrier = "core::c_layout::CLayout<main::ProtocolFields>";
        let qualified = StructuralDomainDeclaration::carrier_qualified_identity(family, carrier);
        let nested = StructuralDomainDeclaration::carrier_qualified_identity(&qualified, carrier);
        assert_eq!(
            StructuralDomainDeclaration::carrier_qualified_family(&nested, carrier),
            Some(qualified.as_str())
        );
        assert_eq!(
            StructuralDomainDeclaration::carrier_qualified_family(
                &format!("{qualified}!"),
                carrier
            ),
            None
        );
        assert_eq!(
            terminal_psi::StructuralDomainDeclaration::carrier_qualified_family(
                &qualified, carrier
            ),
            Some(family)
        );
        assert_eq!(
            terminal_psi::StructuralDomainDeclaration::carrier_qualified_family(family, carrier),
            None,
            "plain domain identity stays unchanged"
        );
        assert_eq!(
            terminal_psi::StructuralDomainDeclaration::carrier_qualified_family(
                &qualified,
                "core::c_layout::CLayout<other::Other>"
            ),
            None,
            "mismatched carrier must not unwrap"
        );
        let leading_zero = format!("0{}:{family}@{}:{carrier}", family.len(), carrier.len());
        assert_eq!(
            terminal_psi::StructuralDomainDeclaration::carrier_qualified_family(
                &leading_zero,
                carrier
            ),
            None,
            "non-canonical length prefix must not unwrap"
        );
        let wrong_len = format!("{}:{family}@{}:{carrier}", family.len() + 1, carrier.len());
        assert_eq!(
            terminal_psi::StructuralDomainDeclaration::carrier_qualified_family(
                &wrong_len, carrier
            ),
            None,
            "mismatched length prefix must not unwrap"
        );
    }
}
