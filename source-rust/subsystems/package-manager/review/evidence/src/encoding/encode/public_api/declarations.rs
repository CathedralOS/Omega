// Canonical encoding for public API declaration shapes (traits, conformances, domains, operators, and data).

use super::super::{
    callable_policy::{crash_route, termination},
    declarations::{
        encode_conformance_bound, encode_data_member, encode_data_properties,
        encode_domain_alias_atom, encode_domain_establishment_route, encode_trait_parent,
        encode_type_identity,
    },
    values::{
        contracts::{encode_callable_contract, encode_contract_fact},
        declarations::{
            encode_evidence_interface, encode_operator_coordinate, operator_spelling_name,
            operator_spelling_tag,
        },
        effects::encode_synchronous_invocation,
        identity::encode_nominal,
    },
};
use super::signatures::formal;
use super::signatures::{encode_callable_behavior_tail, encode_callable_shape};
use crate::encoding::PackageReviewEncodingError;
use crate::encoding::encode::public_api::Encoder;
use crate::encoding::encode::public_api::type_parameter;
use crate::encoding::encode::values::identity::encode_service;
use crate::record::PackagePolicyConformanceShape;
use crate::record::PackagePolicyDataShape;
use crate::record::PackagePolicyDomainShape;
use crate::record::PackagePolicyOperatorShape;
use crate::record::PackagePolicyTraitShape;
use crate::record::PackageReviewDataKind;
use crate::record::PackageReviewDomainAccessCallerRule;
use crate::record::PackageReviewDomainAccessExposure;
use crate::record::PackageReviewDomainAccessPlan;
use crate::record::PackageReviewDomainAccessRegion;
use crate::record::PackageReviewDomainClassification;
use crate::record::PackageReviewDomainEstablishmentRoute;
use crate::record::PackageReviewDomainExternalRead;
use crate::record::PackageReviewDomainFieldObservation;
use crate::record::PackageReviewDomainObservationDemand;
use crate::record::PackageReviewDomainRequirements;
use crate::record::PackageReviewDomainSemanticRole;

pub(in crate::encoding::encode) fn mathematical_definition(
    encoder: &mut Encoder,
    definition: &crate::record::PackagePolicyMathematicalDefinition,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field_by("identity", &definition.identity, encode_nominal)?;
    encoder.sequence_field(
        "parameter_types",
        &definition.parameter_types,
        encode_type_identity,
    )?;
    encoder.field_by("result_type", &definition.result_type, encode_type_identity)?;
    encoder.field_by(
        "body",
        &definition.body,
        super::super::values::expressions::encode_contract_expression,
    )
}

pub(in crate::encoding::encode) fn type_alias(
    encoder: &mut Encoder,
    alias: &crate::record::PackagePolicyTypeAlias,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field_by("identity", &alias.identity, encode_nominal)?;
    encoder.usize_field("lifetime_parameter_count", alias.lifetime_parameter_count)?;
    encoder.sequence_field("type_parameters", &alias.type_parameters, type_parameter)?;
    encoder.sequence_field(
        "conformance_bounds",
        &alias.conformance_bounds,
        encode_conformance_bound,
    )?;
    encoder.field_by("expansion", &alias.expansion, encode_type_identity)
}

pub(in crate::encoding::encode) fn trait_shape(
    encoder: &mut Encoder,
    shape: &PackagePolicyTraitShape,
    baseline_schema: u16,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field_by("identity", &shape.identity, encode_nominal)?;
    encoder.boolean_field("is_boundary", shape.is_boundary)?;
    encoder.usize_field("lifetime_parameter_count", shape.lifetime_parameter_count)?;
    encoder.sequence_field("type_parameters", &shape.type_parameters, type_parameter)?;
    encoder.field("conformance_bounds", |encoder| {
        encoder.sequence(&shape.conformance_bounds, encode_conformance_bound)
    })?;
    encoder.sequence_field("parents", &shape.parents, encode_trait_parent)?;
    encoder.field("requirements", |encoder| {
        encoder.sequence(&shape.requirements, |encoder, requirement| {
            encoder.field_by("identity", &requirement.identity, encode_nominal)?;
            encoder.option_field("spelling", requirement.spelling.as_ref(), spelling)?;
            encoder.boolean_field(
                "has_default_realization",
                requirement.has_default_realization,
            )?;
            encoder.usize_field(
                "lifetime_parameter_count",
                requirement.lifetime_parameter_count,
            )?;
            encoder.field("type_parameters", |encoder| {
                encoder.sequence(&requirement.type_parameters, type_parameter)
            })?;
            encoder.sequence_field(
                "conformance_bounds",
                &requirement.conformance_bounds,
                encode_conformance_bound,
            )?;
            let lifetimes = shape
                .lifetime_parameter_count
                .checked_add(requirement.lifetime_parameter_count)
                .ok_or_else(|| {
                    PackageReviewEncodingError::new("trait requirement lifetime scope overflows")
                })?;
            encode_callable_shape!(
                encoder,
                &requirement.parameters,
                requirement.return_type.as_ref(),
                lifetimes
            );
            let positions = requirement.structural_parameter_positions();
            if positions.is_some()
                != (baseline_schema >= crate::encoding::BASELINE_WITH_STRUCTURAL_PARAMETERS)
            {
                return Err(PackageReviewEncodingError::new(
                    "public requirement structural parameters disagree with its policy version",
                ));
            }
            if let Some(positions) = positions {
                encoder.sequence_field(
                    "structural_parameter_positions",
                    positions,
                    |encoder, position| {
                        encoder.u32(*position);
                        Ok(())
                    },
                )?;
            }
            encode_callable_behavior_tail!(encoder, requirement, optional)?;
            encoder.u64_field(
                "admitted_same_stack_bytes",
                requirement.admitted_same_stack_bytes,
            )?;
            encoder.field("returned_borrow_origins", |encoder| {
                encoder.sequence(&requirement.returned_borrow_origins, |encoder, origin| {
                    encode_returned_borrow_origin(encoder, origin, baseline_schema)
                })
            })?;
            encoder.field("parameter_qualification_preconditions", |encoder| {
                encoder.sequence(
                    &requirement.parameter_qualification_preconditions,
                    encode_parameter_qualification,
                )
            })?;
            encoder.field("native_callback_parameters", |encoder| {
                encoder.sequence(
                    &requirement.native_callback_parameters,
                    |encoder, callback| {
                        encoder.field("name", |encoder| encoder.string(&callback.name))?;
                        encoder.field("binder", |encoder| encoder.string(&callback.binder))?;
                        encoder.u32_field("native_ordinal", callback.native_ordinal)?;
                        Ok(())
                    },
                )
            })
        })
    })
}

fn encode_returned_borrow_origin(
    encoder: &mut Encoder,
    origin: &crate::record::PackageReviewReturnedBorrowOrigin,
    version: u16,
) -> Result<(), PackageReviewEncodingError> {
    use crate::record::PackageReviewBorrowOrigin;
    use terminal_psi::{BoundaryLifetimeDependency, StructuralAccess};
    match &origin.origin {
        PackageReviewBorrowOrigin::Parameter { index } => {
            encoder.tag_field("origin", "parameter", 1)?;
            encoder.u32_field("parameter_index", *index)
        }
        PackageReviewBorrowOrigin::Invocation { carrier } => {
            encoder.tag_field("origin", "invocation", 2)?;
            encoder.field_by("carrier", carrier, encode_type_identity)
        }
        PackageReviewBorrowOrigin::Projected(group) => {
            if version < crate::encoding::BASELINE_WITH_PROJECTED_BORROWS {
                return Err(PackageReviewEncodingError::new(
                    "projected returned borrow requires a newer policy version",
                ));
            }
            encoder.tag_field("origin", "projected", 3)?;
            encoder.sequence_field("inputs", &group.inputs, |encoder, input| {
                let (index, access) = match input {
                    BoundaryLifetimeDependency::Referent {
                        argument_index,
                        access,
                    } => {
                        encoder.tag_field("input", "referent", 0)?;
                        (argument_index, access)
                    }
                    BoundaryLifetimeDependency::Stored {
                        argument_index,
                        path,
                        access,
                    } => {
                        encoder.tag_field("input", "stored", 1)?;
                        encoder.sequence_field("path", path, encode_lifetime_member)?;
                        (argument_index, access)
                    }
                };
                encoder.u32_field("parameter_index", *index)?;
                let (name, tag) = match access {
                    StructuralAccess::SharedBorrow => ("shared", 0),
                    StructuralAccess::MutableBorrow => ("mutable", 1),
                    StructuralAccess::WriteOnlyBorrow => ("write_only", 2),
                    StructuralAccess::Owned => {
                        return Err(PackageReviewEncodingError::new(
                            "returned borrow has owned access",
                        ));
                    }
                };
                encoder.tag_field("access", name, tag)
            })?;
            encoder.sequence_field("results", &group.results, |encoder, path| {
                encoder.sequence(path, encode_lifetime_member)
            })
        }
    }
}

fn encode_lifetime_member(
    encoder: &mut Encoder,
    member: &terminal_psi::LifetimeMember,
) -> Result<(), PackageReviewEncodingError> {
    use terminal_psi::LifetimeMember::*;
    match member {
        Field(name) | Case(name) => {
            match member {
                Field(_) => encoder.tag("field", 0),
                _ => encoder.tag("case", 1),
            }
            encoder.field("name", |encoder| encoder.string(name))
        }
        AllElements => {
            encoder.tag("all_elements", 2);
            Ok(())
        }
        Referent => {
            encoder.tag("referent", 3);
            Ok(())
        }
        FixedIndex(index) => {
            encoder.tag("fixed_index", 4);
            encoder.u64_field("index", *index)
        }
    }
}

fn encode_parameter_qualification(
    encoder: &mut Encoder,
    qualification: &crate::record::PackageReviewParameterQualification,
) -> Result<(), PackageReviewEncodingError> {
    encoder.u32_field("structural_index", qualification.structural_index())?;
    encoder.field_by("domain", qualification.domain(), encode_nominal)
}

pub(in crate::encoding) fn conformance_shape(
    encoder: &mut Encoder,
    shape: &PackagePolicyConformanceShape,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field_by("identity", &shape.identity, encode_nominal)?;
    encoder.usize_field("lifetime_parameter_count", shape.lifetime_parameter_count)?;
    encoder.sequence_field("type_parameters", &shape.type_parameters, type_parameter)?;
    encoder.field_by("interface", &shape.interface, encode_evidence_interface)
}

pub(in crate::encoding::encode) fn domain_shape(
    encoder: &mut Encoder,
    shape: &PackagePolicyDomainShape,
    version: u16,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field_by("identity", &shape.identity, encode_nominal)?;
    encoder.sequence_field("type_parameters", &shape.type_parameters, type_parameter)?;
    encoder.field_by("target_type", &shape.target_type, encode_type_identity)?;
    encoder.field("index_arguments", |encoder| {
        encoder.sequence(&shape.index_arguments, encode_type_identity)
    })?;
    encoder.field("predicate_presence", |encoder| {
        match shape.predicate_presence {
            language_core::DomainPredicatePresence::Absent => encoder.tag("bodyless", 0),
            language_core::DomainPredicatePresence::Present => encoder.tag("present", 1),
        };
        Ok(())
    })?;
    encoder.field("predicate_facts", |encoder| {
        encoder.sequence(&shape.predicate_facts, encode_contract_fact)
    })?;
    let requirements = shape
        .requirements_for_version(version)
        .map_err(PackageReviewEncodingError::new)?;
    match requirements {
        PackageReviewDomainRequirements::Legacy(declarations) => {
            encoder.field("alias_expansion", |encoder| {
                encoder.option(declarations.as_deref(), |encoder, atoms| {
                    encoder.sequence_field("atoms", atoms, encode_domain_alias_atom)
                })
            })?;
        }
        PackageReviewDomainRequirements::Inherited(atoms)
        | PackageReviewDomainRequirements::Alias(atoms) => {
            encoder.field("domain_requirements", |encoder| {
                if matches!(requirements, PackageReviewDomainRequirements::Alias(_)) {
                    encoder.tag("alias", 3);
                } else if atoms.is_empty() {
                    encoder.tag("none", 0);
                    return Ok(());
                } else {
                    encoder.tag("inherited", 2);
                }
                encoder.sequence_field("atoms", atoms, |encoder, atom| {
                    encoder.field_by("declaration", &atom.declaration, encode_nominal)?;
                    encoder.field("arguments", |encoder| {
                        encoder.sequence(&atom.arguments, Encoder::static_argument)
                    })?;
                    encode_domain_issuance(encoder, atom.issuance.as_deref())?;
                    if version >= crate::encoding::BASELINE_WITH_DOMAIN_ACCESS_PLANS {
                        encode_domain_access_plan(encoder, atom.access_plan.as_ref())?;
                    }
                    Ok(())
                })
            })?;
        }
    }
    encoder.field("classification", |encoder| {
        match shape.classification {
            None => encoder.tag("none", 0),
            Some(PackageReviewDomainClassification::ProgressProfile) => {
                encoder.tag("progress_profile", 1)
            }
        };
        Ok(())
    })?;
    encoder.field("semantic_roles", |encoder| {
        encoder.sequence(&shape.semantic_roles, |encoder, role| {
            encoder.field("role", |encoder| {
                match role {
                    PackageReviewDomainSemanticRole::DenotationDimension => {
                        encoder.tag("denotation_dimension", 0)
                    }
                    PackageReviewDomainSemanticRole::ArithmeticPolicy => {
                        encoder.tag("arithmetic_policy", 1)
                    }
                };
                Ok(())
            })?;
            Ok(())
        })
    })?;
    encode_domain_issuance(encoder, shape.issuance.as_deref())?;
    if version >= crate::encoding::BASELINE_WITH_DOMAIN_ACCESS_PLANS {
        encode_domain_access_plan(encoder, shape.access_plan.as_ref())?;
    }
    if version >= crate::encoding::BASELINE_WITH_DOMAIN_USES {
        encode_domain_uses(encoder, &shape.uses)?;
    }
    Ok(())
}

pub(in crate::encoding::encode) fn domain_issuance_row(
    encoder: &mut Encoder,
    shape: &PackagePolicyDomainShape,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field_by("domain", &shape.identity, encode_nominal)?;
    encode_domain_issuance(encoder, shape.issuance.as_deref())?;
    let atoms = match &shape.requirements {
        PackageReviewDomainRequirements::Legacy(_) => &[][..],
        PackageReviewDomainRequirements::Inherited(atoms)
        | PackageReviewDomainRequirements::Alias(atoms) => atoms.as_slice(),
    };
    let restricted_count = atoms.iter().filter(|atom| atom.issuance.is_some()).count();
    encoder.field("restricted_requirements", |encoder| {
        if restricted_count == 0 {
            return encoder.sequence_by_index(0, |_, _| Ok(()));
        }
        let cursor = std::cell::Cell::new(0usize);
        encoder.sequence_by_index(restricted_count, |encoder, _| {
            let mut index = cursor.get();
            while index < atoms.len() && atoms[index].issuance.is_none() {
                index += 1;
            }
            let atom = &atoms[index];
            cursor.set(index + 1);
            encoder.field_by("declaration", &atom.declaration, encode_nominal)?;
            encode_domain_issuance(encoder, atom.issuance.as_deref())
        })
    })
}

fn encode_domain_uses(
    encoder: &mut Encoder,
    uses: &[crate::record::PackageReviewDomainUse],
) -> Result<(), PackageReviewEncodingError> {
    encoder.sequence_field("uses", uses, |encoder, use_site| {
        encoder.field_by("owner", &use_site.owner, encode_nominal)?;
        encoder.field("position", |encoder| {
            match use_site.position {
                crate::record::PackageReviewDomainUsePosition::Parameter => {
                    encoder.tag("parameter", 0)
                }
                crate::record::PackageReviewDomainUsePosition::Result => encoder.tag("result", 1),
                crate::record::PackageReviewDomainUsePosition::Field => encoder.tag("field", 2),
                crate::record::PackageReviewDomainUsePosition::Predicate => {
                    encoder.tag("predicate", 3)
                }
            };
            Ok(())
        })?;
        encoder.boolean_field("at_boundary_or_service", use_site.at_boundary_or_service)
    })
}

fn encode_domain_issuance(
    encoder: &mut Encoder,
    issuance: Option<&[PackageReviewDomainEstablishmentRoute]>,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field("issuance", |encoder| {
        encoder.option(issuance, |encoder, routes| {
            encoder.sequence(routes, encode_domain_establishment_route)
        })
    })
}

fn encode_domain_access_plan(
    encoder: &mut Encoder,
    plan: Option<&PackageReviewDomainAccessPlan>,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field("access_plan", |encoder| {
        encoder.option(plan, |encoder, plan| {
            encoder.field_by("policy", &plan.policy, encode_nominal)?;
            encoder.sequence_field("readers", &plan.readers, encode_domain_access_caller_rule)?;
            encoder.sequence_field("writers", &plan.writers, encode_domain_access_caller_rule)?;
            encoder.sequence_field(
                "observations",
                &plan.observations,
                encode_domain_field_observation,
            )
        })
    })
}

fn encode_domain_access_caller_rule(
    encoder: &mut Encoder,
    rule: &PackageReviewDomainAccessCallerRule,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field("region", |encoder| match &rule.region {
        PackageReviewDomainAccessRegion::Subject => {
            encoder.tag("subject", 0);
            Ok(())
        }
        PackageReviewDomainAccessRegion::Field {
            case_name,
            field_name,
        } => {
            encoder.tag("field", 1);
            encoder.option_field("case_name", case_name.as_deref(), |encoder, name| {
                encoder.string(name)
            })?;
            encoder.field_by("field_name", field_name.as_str(), |encoder, name| {
                encoder.string(name)
            })
        }
    })?;
    encoder.sequence_field("callers", &rule.callers, |encoder, caller| {
        encoder.field_by("route", &caller.route, encode_domain_establishment_route)?;
        encoder.option_field(
            "application",
            caller.application.as_deref(),
            |encoder, value| encoder.string(value),
        )
    })
}

fn encode_domain_access_exposure(
    encoder: &mut Encoder,
    exposure: PackageReviewDomainAccessExposure,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field("exposure", |encoder| {
        match exposure {
            PackageReviewDomainAccessExposure::Exported => encoder.tag("exported", 0),
            PackageReviewDomainAccessExposure::BindingPrivate => encoder.tag("binding_private", 1),
        }
        Ok(())
    })
}

fn encode_domain_field_observation(
    encoder: &mut Encoder,
    observation: &PackageReviewDomainFieldObservation,
) -> Result<(), PackageReviewEncodingError> {
    encoder.option_field(
        "case_name",
        observation.case_name.as_deref(),
        |encoder, name| encoder.string(name),
    )?;
    encoder.field_by(
        "field_name",
        observation.field_name.as_str(),
        |encoder, name| encoder.string(name),
    )?;
    encoder.field("demand", |encoder| {
        encoder.option(
            observation.demand.as_ref(),
            |encoder, demand| match *demand {
                PackageReviewDomainObservationDemand::Stable {
                    read,
                    take,
                    write,
                    swap,
                    exposure,
                } => {
                    encoder.tag("stable", 0);
                    encoder.boolean_field("read", read)?;
                    encoder.boolean_field("take", take)?;
                    encoder.boolean_field("write", write)?;
                    encoder.boolean_field("swap", swap)?;
                    encode_domain_access_exposure(encoder, exposure)
                }
                PackageReviewDomainObservationDemand::External {
                    read,
                    write,
                    exposure,
                } => {
                    encoder.tag("external", 1);
                    encoder.field("read", |encoder| {
                        match read {
                            PackageReviewDomainExternalRead::None => encoder.tag("none", 0),
                            PackageReviewDomainExternalRead::Read => encoder.tag("read", 1),
                            PackageReviewDomainExternalRead::Take => encoder.tag("take", 2),
                        }
                        Ok(())
                    })?;
                    encoder.boolean_field("write", write)?;
                    encode_domain_access_exposure(encoder, exposure)
                }
                PackageReviewDomainObservationDemand::Atomic {
                    load,
                    store,
                    fetch_add,
                    fetch_sub,
                    fetch_xor,
                    fetch_or,
                    fetch_and,
                    swap,
                    compare_exchange,
                    compare_exchange_once,
                    try_exchange,
                    try_exchange_once,
                    exposure,
                } => {
                    encoder.tag("atomic", 2);
                    encoder.boolean_field("load", load)?;
                    encoder.boolean_field("store", store)?;
                    encoder.boolean_field("fetch_add", fetch_add)?;
                    encoder.boolean_field("fetch_sub", fetch_sub)?;
                    encoder.boolean_field("fetch_xor", fetch_xor)?;
                    encoder.boolean_field("fetch_or", fetch_or)?;
                    encoder.boolean_field("fetch_and", fetch_and)?;
                    encoder.boolean_field("swap", swap)?;
                    encoder.boolean_field("compare_exchange", compare_exchange)?;
                    encoder.boolean_field("compare_exchange_once", compare_exchange_once)?;
                    encoder.boolean_field("try_exchange", try_exchange)?;
                    encoder.boolean_field("try_exchange_once", try_exchange_once)?;
                    encode_domain_access_exposure(encoder, exposure)
                }
            },
        )
    })
}

pub(in crate::encoding::encode) fn operator_shape(
    encoder: &mut Encoder,
    shape: &PackagePolicyOperatorShape,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field_by("coordinate", &shape.coordinate, encode_operator_coordinate)?;
    encoder.boolean_field("is_boundary", shape.is_boundary)?;
    encoder.option_field("spelling", shape.spelling.as_ref(), spelling)?;
    encoder.usize_field("lifetime_parameter_count", shape.lifetime_parameter_count)?;
    encoder.sequence_field("type_parameters", &shape.type_parameters, type_parameter)?;
    encode_callable_shape!(
        encoder,
        &shape.parameters,
        shape.return_type.as_ref(),
        shape.lifetime_parameter_count
    );
    encoder.sequence_field("contracts", &shape.contracts, encode_callable_contract)?;
    encoder.sequence_field("published_crash", &shape.published_crash, crash_route)
}

pub(in crate::encoding::encode) fn data_shape(
    encoder: &mut Encoder,
    shape: &PackagePolicyDataShape,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field_by("identity", &shape.identity, encode_nominal)?;
    let kind = |encoder: &mut Encoder| {
        match &shape.kind {
            PackageReviewDataKind::Ordinary => encoder.tag("ordinary", 0),
            PackageReviewDataKind::Quotient { carrier, relation } => {
                encoder.tag("quotient", 1);
                encoder.field("carrier", |encoder| encode_type_identity(encoder, carrier))?;
                encoder.field("relation", |encoder| encode_nominal(encoder, relation))?;
            }
        };
        Ok(())
    };
    encoder.field("kind", |encoder| match &shape.cleanup {
        Some(cleanup) => {
            encoder.tag("with_cleanup", 2);
            encoder.field_by("cleanup", cleanup, encode_nominal)?;
            encoder.field("data_kind", kind)
        }
        None => kind(encoder),
    })?;
    encoder.field("supply", |encoder| {
        match shape.supply {
            language_core::DataSupplyMode::CheckedShape => encoder.tag("checked_shape", 0),
            language_core::DataSupplyMode::BoundaryOpaque => encoder.tag("boundary_opaque", 1),
        };
        Ok(())
    })?;
    encoder.usize_field("lifetime_parameter_count", shape.lifetime_parameter_count)?;
    encoder.sequence_field("type_parameters", &shape.type_parameters, type_parameter)?;
    encoder.field_by("properties", shape.properties, encode_data_properties)?;
    encoder.boolean_field("zero_gated", shape.zero_gated)?;
    encoder.sequence_field("invariants", &shape.invariants, encode_contract_fact)?;
    encoder.field("retired_identities", |encoder| {
        encoder.sequence(&shape.retired_identities, |encoder, identity| {
            encoder.u64_field("identity", *identity)?;
            Ok(())
        })
    })?;
    encoder.sequence_field("members", &shape.members, |encoder, member| {
        encode_data_member(encoder, member, shape.lifetime_parameter_count)
    })
}

fn spelling(
    encoder: &mut Encoder,
    value: &language_core::OperatorSpelling,
) -> Result<(), PackageReviewEncodingError> {
    encoder.tag(
        operator_spelling_name(*value),
        operator_spelling_tag(*value),
    );
    Ok(())
}
