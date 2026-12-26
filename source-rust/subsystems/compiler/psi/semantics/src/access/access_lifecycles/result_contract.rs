// Validates and extracts the exact sum-type result contract and projected qualifications for `View` lifecycle boundaries.

use crate::descriptors::descriptor_lifetimes::StructuralTypeIndex;
use semantic_vocabulary::{IntegerSign, StructuralTypeId};
use terminal_psi::{
    BoundaryMachineResult, BoundaryStructuralResultDeclaration, StructuralCaseDeclaration,
    StructuralFieldDeclaration, StructuralMultiplicity, StructuralPathSegment, StructuralTypeShape,
    TerminalAccessLifecycleOperation, TerminalAccessLifecyclePlan, TerminalModule,
};

pub enum AccessResultContract<'module> {
    View {
        result: &'module BoundaryStructuralResultDeclaration,
        ready: &'module StructuralCaseDeclaration,
        rejected: &'module StructuralCaseDeclaration,
        failures: &'module [StructuralCaseDeclaration; 3], // Always `[range, alignment, incompatible]`.
        carrier: StructuralTypeId,
        access: terminal_psi::StructuralAccess,
    },
}

pub fn access_view_reference_slot(
    types: &[terminal_psi::StructuralTypeDeclaration],
    result: StructuralTypeId,
) -> Option<(Vec<StructuralPathSegment>, StructuralTypeId)> {
    let shape = &terminal_psi::find_structural_type(types, result)?.shape;
    let StructuralTypeShape::Sum { cases } = shape else {
        return None;
    };
    let [ready, _] = cases.as_slice() else {
        return None;
    };
    let [field] = ready.fields.as_slice() else {
        return None;
    };
    let StructuralTypeShape::Reference {
        referent,
        access: terminal_psi::reading_borrow_pair_pattern!(),
    } = terminal_psi::find_structural_type(types, field.field_type.as_structural()?)?.shape
    else {
        return None;
    };
    Some((
        terminal_psi::structural_case_initializer_path(shape, ready.id, 0, field.id)?,
        referent,
    ))
}

pub fn access_result_contract<'module>(
    module: &'module TerminalModule,
    plan: &TerminalAccessLifecyclePlan,
) -> Result<AccessResultContract<'module>, &'static str> {
    let boundary = module
        .boundary_machine(plan.boundary)
        .ok_or("placement result lost its boundary declaration")?;
    let type_index = StructuralTypeIndex::new(&module.types.structural_types);
    access_result_contract_with(module, plan, boundary, &type_index)
}

pub(crate) fn access_result_contract_with<'module>(
    module: &'module TerminalModule,
    plan: &TerminalAccessLifecyclePlan,
    boundary: &'module terminal_psi::BoundaryMachineDeclaration,
    type_index: &StructuralTypeIndex<'module>,
) -> Result<AccessResultContract<'module>, &'static str> {
    let BoundaryMachineResult::Structural(result) = &boundary.result else {
        return Err("access lifecycle must return its owned structural outcome");
    };
    if result.multiplicity != StructuralMultiplicity::Affine || !result.qualifications.is_empty() {
        return Err("placement outcome changed its core ownership or root qualifications");
    }
    let cases = sum_cases(type_index, result.structural_type)?;
    match plan.operation {
        TerminalAccessLifecycleOperation::View => {
            let [ready, rejected] = cases else {
                return Err("borrowed placement requires exactly Ready and Rejected outcomes");
            };
            let [view] = ready.fields.as_slice() else {
                return Err("borrowed placement Ready must carry one reference");
            };
            let Some(StructuralTypeShape::Reference { referent, access }) = type_index
                .find(structural_type(view)?)
                .map(|declaration| &declaration.shape)
            else {
                return Err("borrowed placement Ready does not retain its reference carrier");
            };
            let storage = boundary
                .structural_parameters
                .first()
                .ok_or("borrowed placement lost its exact storage parameter")?;
            if !matches!(access, terminal_psi::reading_borrow_pair_pattern!())
                || *access != storage.access
                || !type_index.find(*referent).is_some_and(|carrier| {
                    crate::borrowed_view_matches_lifecycle(
                        carrier,
                        &module.access.access_view_plans,
                        plan,
                    )
                })
            {
                return Err("borrowed placement Ready changed its exact placed interpretation");
            }
            let [returned, reason] = rejected.fields.as_slice() else {
                return Err("borrowed placement Rejected must retain its empty return and reason");
            };
            let returned = type_index
                .find(structural_type(returned)?)
                .ok_or("borrowed placement return record is absent")?;
            if returned.owns_linear_claim
                || !matches!(&returned.shape, StructuralTypeShape::Record { fields, .. } if fields.is_empty())
                || !result.projected_qualifications.iter().all(|qualification| {
                    // A shared, target-laid borrow may carry field restrictions on
                    // its Ready referent. It cannot mint a seal, authorize an
                    // operation, prove data-dependent facts or claim content.
                    plan.target.is_some()
                        && *referent == plan.schema
                        && *access == terminal_psi::StructuralAccess::SharedBorrow
                        && qualification.path.as_ref()
                            == [
                                StructuralPathSegment::Case(ready.id),
                                StructuralPathSegment::Field(view.identity),
                                StructuralPathSegment::Referent,
                            ]
                        && module
                            .structural_domain(qualification.domain)
                            .is_some_and(|domain| {
                                domain.carrier == *referent
                                    && domain.complete_predicate_theory
                                    && domain.has_no_required_memberships()
                                    && domain.establishment_routes.is_none()
                                    && domain.content_projection.is_none()
                                    && (domain.is_pure_predicate() || domain.access_policy.as_ref().is_some_and(|policy| {
                                        policy.issuance.is_none()
                                            && policy.readers.is_empty()
                                            && policy.writers.is_empty()
                                            && policy.reach.services().len() == 0
                                            && policy.observations.iter().all(|(_, demand)| matches!(demand,
                                                None | Some((access_vocabulary::ObservationDemand::Stable {
                                                    take: false, write: false, swap: false, ..
                                                }, _))))
                                    }))
                                    && domain.byte_predicate.is_none()
                                    && domain.predicate.as_ref().is_some_and(|predicate| {
                                        predicate.proposition
                                            == semantic_vocabulary::Proposition::Truth
                                    })
                            })
                })
            {
                return Err(
                    "borrowed placement must not manufacture returned storage or qualifications",
                );
            }
            Ok(AccessResultContract::View {
                result,
                ready,
                rejected,
                failures: failure_cases(type_index, reason)?,
                carrier: *referent,
                access: *access,
            })
        }
    }
}

fn failure_cases<'module>(
    type_index: &StructuralTypeIndex<'module>,
    reason: &StructuralFieldDeclaration,
) -> Result<&'module [StructuralCaseDeclaration; 3], &'static str> {
    let failures: &[StructuralCaseDeclaration; 3] =
        sum_cases(type_index, structural_type(reason)?)?
            .try_into()
            .map_err(|_| "placement rejection lost its three core failure cases")?;
    let [range, alignment, incompatible] = failures;
    for case in [range, alignment] {
        let [first, second] = case.fields.as_slice() else {
            return Err("placement failure must carry its two unsigned coordinates");
        };
        for field in [first, second] {
            if field.relevance.is_erased()
                || !field
                    .field_type
                    .scalar_type()
                    .and_then(|scalar| scalar.as_integer())
                    .is_some_and(|integer| {
                        !integer.is_address()
                            && integer.sign() == IntegerSign::Unsigned
                            && integer.bits() == Some(64)
                    })
            {
                return Err("placement failure coordinate is not a represented u64");
            }
        }
    }
    if !incompatible.fields.is_empty() {
        return Err("incompatible placement supply must have an empty payload");
    }
    Ok(failures)
}

fn sum_cases<'module>(
    type_index: &StructuralTypeIndex<'module>,
    structural_type: StructuralTypeId,
) -> Result<&'module [StructuralCaseDeclaration], &'static str> {
    match type_index.find(structural_type) {
        Some(declaration) if !declaration.owns_linear_claim => match &declaration.shape {
            StructuralTypeShape::Sum { cases } => Ok(cases),
            _ => Err("placement result requires its exact core sum declaration"),
        },
        _ => Err("placement result sum declaration is absent or has changed ownership"),
    }
}

fn structural_type(field: &StructuralFieldDeclaration) -> Result<StructuralTypeId, &'static str> {
    if field.relevance.is_erased() {
        return Err("placement result cannot erase an owned payload");
    }
    field
        .field_type
        .as_structural()
        .ok_or("placement result lost its structural payload")
}
