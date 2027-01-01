// Prepares the required `CallableHeader` for static conformance checking by
// stripping boundary-established result domains and appending fresh `ValueId`s
// for any captured scalar static inputs.

use super::{
    CallableContractView, CallableHeader, Checked, Elaboration, RefusalSite, StaticImplementation,
    ValueId, declarations, fault,
};
use std::borrow::Cow;
use terminal_check_tables::contracts::StaticConformanceQuestion;
use terminal_psi::{BoundaryParameterKind, ValueDeclaration};

pub(super) fn checking_header<'a>(
    elaboration: &Elaboration,
    question: &'a StaticConformanceQuestion,
    selected: CallableContractView<'_>,
) -> Checked<Cow<'a, CallableHeader>> {
    let boundary_authorizes =
        |boundary: &terminal_psi::BoundaryMachineDeclaration,
         decl: &terminal_psi::StructuralDomainDeclaration| {
            decl.authorizes_boundary_requirement(
                boundary.identity,
                boundary
                    .declaration
                    .as_ref()
                    .map(|callable| &callable.source.state),
            ) || boundary
                .declaration
                .as_ref()
                .and_then(|callable| callable.source.specialization.as_ref())
                .is_some_and(|spec| {
                    decl.establishment_routes.as_ref().is_some_and(|routes| {
                        routes.iter().any(|route| {
                            matches!(
                                route,
                                terminal_psi::StructuralEstablishmentRoute::BoundaryRequirement {
                                    requirement_identity,
                                    ..
                                } if *requirement_identity == spec.template_callable
                            )
                        })
                    })
                })
        };
    let boundary_established_result_domain = |header: &CallableHeader| -> Option<(
        semantic_vocabulary::PlaceId,
        &terminal_psi::BoundaryMachineDeclaration,
    )> {
        let source = question.provider.as_ref()?;
        let boundary = elaboration.module.boundary_machine(source.boundary)?;
        let result_place = header.result.structural().map(|result| result.place)?;
        let has_established = header.proof.membership_ensures.iter().any(|row| {
            matches!(
                row,
                terminal_psi::RuntimeDomainMembership::Structural {
                    root,
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    domain,
                    ..
                } if *root == result_place
                    && elaboration
                        .module
                        .types
                        .structural_domains
                        .iter()
                        .any(|decl| decl.id == *domain && boundary_authorizes(boundary, decl))
            )
        });
        has_established.then_some((result_place, boundary))
    };

    let captured = &question.captured_scalars;
    let established = boundary_established_result_domain(&question.required);
    if captured.is_empty() && established.is_none() {
        return Ok(Cow::Borrowed(&question.required));
    }
    let mut header = question.required.clone();
    if let Some((result_place, boundary)) = established {
        header.proof.membership_ensures.retain(|row| {
            !matches!(
                row,
                terminal_psi::RuntimeDomainMembership::Structural {
                    root,
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    domain,
                    ..
                } if *root == result_place
                    && elaboration
                        .module
                        .types
                        .structural_domains
                        .iter()
                        .any(|decl| decl.id == *domain && boundary_authorizes(boundary, decl))
            )
        });
    }
    if captured.is_empty() {
        return Ok(Cow::Owned(header));
    }
    let site = RefusalSite::Declaration(question.declaration);
    let StaticImplementation::Machine(machine) = question.implementation else {
        return Err(fault(
            site,
            "only a selected machine can supply static checking inputs",
        ));
    };
    let ordinary = question.required.scalar_parameters.len();
    if elaboration.value_parameters.get(machine) != Some(&captured.len())
        || !selected
            .scalar_parameters
            .get(ordinary..)
            .is_some_and(|tail| {
                tail.len() == captured.len()
                    && tail.iter().zip(captured).all(|(formal, ty)| {
                        formal.scalar_type == *ty && formal.qualifications.is_empty()
                    })
            })
    {
        return Err(fault(
            site,
            "callback application differs from its scalar static formals",
        ));
    }
    // Each captured static scalar gets a fresh `ValueId` past every existing
    // formal/result id so an enclosing const cannot alias an argument or result.
    let mut last = declarations(&header)
        .iter()
        .map(|(id, _)| id.get())
        .max()
        .unwrap_or(0);
    for &ty in captured {
        let id = last
            .checked_add(1)
            .and_then(ValueId::new)
            .ok_or_else(|| fault(site, "no fresh identity for a callback static input"))?;
        last = id.get();
        header.scalar_parameters.push(ValueDeclaration {
            id,
            scalar_type: ty,
            qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
            secrecy: semantic_vocabulary::ScalarSecrecy::Public,
        });
        header.parameter_order.push(BoundaryParameterKind::Scalar);
    }
    Ok(Cow::Owned(header))
}
