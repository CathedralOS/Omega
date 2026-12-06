// Normalized public API meaning recovery sharing its enclosing baseline budget.

use super::behavior::synchronous_invocation;
use super::callable_policy::{crash_route, termination};
use super::contracts::{callable_contract, contract_fact, evidence_interface};
use super::declarations::{
    alias_atom, data_member, establishment_route, operator_spelling, trait_parent,
};
use super::identity::{nominal, operator_coordinate, signature_parameter, type_identity};
use super::reader::Reader;
use super::signatures::{conformance_bound, data_properties};
use super::{Error, declarations};
use crate::encoding::recovery::policy::identity::service;
use crate::record::{
    PackagePolicyConformanceShape, PackagePolicyDataShape, PackagePolicyDomainShape,
    PackagePolicyMachineParameterContract, PackagePolicyMachineParameterSignature,
    PackagePolicyOperatorShape, PackagePolicyPublicApi, PackagePolicyTraitRequirement,
    PackagePolicyTraitShape, PackagePolicyTypeParameter, PackagePolicyTypeParameterKind,
    PackageReviewBorrowOrigin, PackageReviewDataKind, PackageReviewDomainAccessCaller,
    PackageReviewDomainAccessCallerRule, PackageReviewDomainAccessExposure,
    PackageReviewDomainAccessPlan, PackageReviewDomainAccessRegion, PackageReviewDomainAtom,
    PackageReviewDomainClassification, PackageReviewDomainExternalRead,
    PackageReviewDomainFieldObservation, PackageReviewDomainObservationDemand,
    PackageReviewDomainRequirements, PackageReviewDomainSemanticRole,
    PackageReviewParameterQualification, PackageReviewPropositionParameterSignature,
    PackageReviewPropositionParameterValue, PackageReviewReturnedBorrowOrigin,
};

pub(in crate::encoding::recovery) fn public_api(
    reader: &mut Reader<'_>,
    schema_version: u16,
) -> Result<PackagePolicyPublicApi, Error> {
    Ok(PackagePolicyPublicApi {
        traits: reader.sequence(1, |reader| trait_shape(reader, schema_version))?,
        conformances: reader.sequence(1, conformance_shape)?,
        domains: reader.sequence(1, |reader| domain_shape(reader, schema_version))?,
        propositions: reader.sequence(1, declarations::proposition_shape)?,
        consts: reader.sequence(1, declarations::const_shape)?,
        operators: reader.sequence(1, operator_shape)?,
        data: reader.sequence(1, data_shape)?,
        type_aliases: if schema_version >= crate::encoding::BASELINE_WITH_TYPE_ALIASES {
            Some(reader.sequence(1, |reader| {
                Ok(crate::record::PackagePolicyTypeAlias {
                    identity: super::identity::nominal(reader)?,
                    lifetime_parameter_count: reader.usize()?,
                    type_parameters: reader.sequence(3, type_parameter)?,
                    conformance_bounds: reader
                        .sequence(62, super::signatures::conformance_bound)?,
                    expansion: super::identity::type_identity(reader)?,
                })
            })?)
        } else {
            None
        },
        mathematical_definitions: if schema_version
            >= crate::encoding::BASELINE_WITH_MATHEMATICAL_DEFINITIONS
        {
            reader.sequence(1, |reader| {
                Ok(crate::record::PackagePolicyMathematicalDefinition {
                    identity: nominal(reader)?,
                    parameter_types: reader.sequence(1, type_identity)?,
                    result_type: type_identity(reader)?,
                    body: super::expressions::expression(reader)?,
                })
            })?
        } else {
            Vec::new()
        },
    })
}

// Bounded recovery for public type parameters, machine parameter contracts, and machine signatures.

pub(in crate::encoding::recovery) fn type_parameter(
    reader: &mut Reader<'_>,
) -> Result<PackagePolicyTypeParameter, Error> {
    let kind = super::tag!(reader => {
        0 => PackagePolicyTypeParameterKind::Type,
        5 => PackagePolicyTypeParameterKind::Implementation,
        1 => PackagePolicyTypeParameterKind::Const(type_identity(reader)?),
        4 => PackagePolicyTypeParameterKind::Value(type_identity(reader)?),
        2 => PackagePolicyTypeParameterKind::Machine(machine_contract(reader)?),
        3 => PackagePolicyTypeParameterKind::Proposition(
            PackageReviewPropositionParameterSignature {
                parameters: reader.sequence(8, |reader| {
                    Ok(PackageReviewPropositionParameterValue {
                        type_identity: type_identity(reader)?,
                        is_const: reader.boolean()?,
                        is_mutable: reader.boolean()?,
                    })
                })?,
            },
        ),
    });
    Ok(PackagePolicyTypeParameter {
        kind,
        bounds: data_properties(reader)?,
    })
}

pub(in crate::encoding::recovery) fn machine_contract(
    reader: &mut Reader<'_>,
) -> Result<PackagePolicyMachineParameterContract, Error> {
    reader.nested(|reader| {
        Ok(super::tag!(reader => {
            0 => PackagePolicyMachineParameterContract::Structural(machine_signature(reader)?),
            1 => PackagePolicyMachineParameterContract::Nominal {
                trait_identity: nominal(reader)?,
                requirement_identity: nominal(reader)?,
                trait_arguments: reader.sequence(8, type_identity)?,
            },
            2 => PackagePolicyMachineParameterContract::RequirementIdentity,
        }))
    })
}

pub(in crate::encoding::recovery) fn machine_signature(
    reader: &mut Reader<'_>,
) -> Result<PackagePolicyMachineParameterSignature, Error> {
    Ok(PackagePolicyMachineParameterSignature {
        lifetime_parameter_count: reader.usize()?,
        type_parameters: reader.sequence(3, type_parameter)?,
        conformance_bounds: reader.sequence(62, super::signatures::conformance_bound)?,
        parameters: reader.sequence(18, signature_parameter)?,
        return_type: reader.option(type_identity)?,
        contracts: reader.sequence(4, callable_contract)?,
        published_crash: reader.option(|reader| reader.sequence(9, crash_route))?,
        service_reach: reader.option(|reader| reader.sequence(41, service))?,
        service_reach_is_installation_bound: reader.boolean()?,
        synchronous_invocations: reader.sequence(5, synchronous_invocation)?,
        suspends: reader.boolean()?,
        blocks: reader.boolean()?,
        termination: termination(reader)?,
    })
}

// Bounded recovery for public trait shapes, trait requirements, conformance shapes, and operator shapes.

pub(in crate::encoding::recovery) fn trait_shape(
    reader: &mut Reader<'_>,
    schema_version: u16,
) -> Result<PackagePolicyTraitShape, Error> {
    Ok(PackagePolicyTraitShape {
        identity: nominal(reader)?,
        is_boundary: reader.boolean()?,
        lifetime_parameter_count: reader.usize()?,
        type_parameters: reader.sequence(3, type_parameter)?,
        conformance_bounds: reader.sequence(62, conformance_bound)?,
        parents: reader.sequence(58, trait_parent)?,
        requirements: reader.sequence(112, |reader| trait_requirement(reader, schema_version))?,
    })
}

pub(in crate::encoding::recovery) fn trait_requirement(
    reader: &mut Reader<'_>,
    schema_version: u16,
) -> Result<PackagePolicyTraitRequirement, Error> {
    Ok(PackagePolicyTraitRequirement {
        identity: nominal(reader)?,
        spelling: reader.option(operator_spelling)?,
        has_default_realization: reader.boolean()?,
        lifetime_parameter_count: reader.usize()?,
        type_parameters: reader.sequence(3, type_parameter)?,
        conformance_bounds: reader.sequence(62, conformance_bound)?,
        parameters: reader.sequence(18, signature_parameter)?,
        return_type: reader.option(type_identity)?,
        structural_parameter_positions: if schema_version
            == crate::encoding::BASELINE_WITHOUT_STRUCTURAL_PARAMETERS
        {
            None
        } else {
            Some(reader.sequence(4, |reader| reader.u32())?)
        },
        contracts: reader.sequence(4, callable_contract)?,
        published_crash: reader.option(|reader| reader.sequence(9, crash_route))?,
        service_reach: reader.option(|reader| reader.sequence(41, service))?,
        service_reach_is_installation_bound: reader.boolean()?,
        synchronous_invocations: reader.sequence(5, synchronous_invocation)?,
        suspends: reader.boolean()?,
        blocks: reader.boolean()?,
        termination: termination(reader)?,
        admitted_same_stack_bytes: reader.u64()?,
        returned_borrow_origins: reader
            .sequence(5, |reader| returned_borrow_origin(reader, schema_version))?,
        parameter_qualification_preconditions: reader.sequence(5, parameter_qualification)?,
        native_callback_parameters: reader.sequence(6, |reader| {
            Ok(crate::record::PackageReviewNativeCallbackParameter {
                name: reader.string()?,
                binder: reader.string()?,
                native_ordinal: reader.u32()?,
            })
        })?,
    })
}

pub(in crate::encoding::recovery::policy::components::public_api) fn returned_borrow_origin(
    reader: &mut Reader<'_>,
    version: u16,
) -> Result<PackageReviewReturnedBorrowOrigin, Error> {
    use terminal_psi::{BoundaryLifetimeDependency, DeclaredResultLifetime, StructuralAccess};
    Ok(PackageReviewReturnedBorrowOrigin {
        origin: super::tag!(reader => {
            1 => PackageReviewBorrowOrigin::Parameter { index: reader.u32()? },
            2 => PackageReviewBorrowOrigin::Invocation { carrier: type_identity(reader)? },
            3 => {
                if version < crate::encoding::BASELINE_WITH_PROJECTED_BORROWS {
                    return Err(Error::InvalidTag);
                }
                PackageReviewBorrowOrigin::Projected(DeclaredResultLifetime {
                    inputs: reader.sequence(6, |reader| {
                        let path = super::tag!(reader => {
                            0 => None, 1 => Some(reader.sequence(1, lifetime_member)?),
                        });
                        let argument_index = reader.u32()?;
                        let access = super::tag!(reader => {
                            0 => StructuralAccess::SharedBorrow, 1 => StructuralAccess::MutableBorrow,
                            2 => StructuralAccess::WriteOnlyBorrow,
                        });
                        Ok(match path {
                            None => BoundaryLifetimeDependency::Referent { argument_index, access },
                            Some(path) => BoundaryLifetimeDependency::Stored { argument_index, path, access },
                        })
                    })?,
                    results: reader.sequence(4, |reader| reader.sequence(1, lifetime_member))?,
                })
            },
        }),
    })
}

fn lifetime_member(reader: &mut Reader<'_>) -> Result<terminal_psi::LifetimeMember, Error> {
    use terminal_psi::LifetimeMember::*;
    Ok(super::tag!(reader => {
        0 => Field(reader.string()?), 1 => Case(reader.string()?),
        2 => AllElements, 3 => Referent, 4 => FixedIndex(reader.u64()?),
    }))
}

pub(in crate::encoding::recovery::policy::components::public_api) fn parameter_qualification(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewParameterQualification, Error> {
    Ok(PackageReviewParameterQualification {
        structural_index: reader.u32()?,
        domain: nominal(reader)?,
    })
}

pub(in crate::encoding::recovery) fn conformance_shape(
    reader: &mut Reader<'_>,
) -> Result<PackagePolicyConformanceShape, Error> {
    Ok(PackagePolicyConformanceShape {
        identity: nominal(reader)?,
        lifetime_parameter_count: reader.usize()?,
        type_parameters: reader.sequence(3, type_parameter)?,
        interface: evidence_interface(reader)?,
    })
}

pub(in crate::encoding::recovery) fn operator_shape(
    reader: &mut Reader<'_>,
) -> Result<PackagePolicyOperatorShape, Error> {
    Ok(PackagePolicyOperatorShape {
        coordinate: operator_coordinate(reader)?,
        is_boundary: reader.boolean()?,
        spelling: reader.option(operator_spelling)?,
        lifetime_parameter_count: reader.usize()?,
        type_parameters: reader.sequence(3, type_parameter)?,
        parameters: reader.sequence(18, signature_parameter)?,
        return_type: reader.option(type_identity)?,
        contracts: reader.sequence(4, callable_contract)?,
        published_crash: reader.sequence(9, crash_route)?,
    })
}

// Bounded recovery for public data declaration shapes, supply modes, invariants, and members.

pub(in crate::encoding::recovery) fn data_shape(
    reader: &mut Reader<'_>,
) -> Result<PackagePolicyDataShape, Error> {
    let identity = nominal(reader)?;
    let tag = reader.byte()?;
    let (tag, cleanup) = if tag == 2 {
        let cleanup = nominal(reader)?;
        (reader.byte()?, Some(cleanup))
    } else {
        (tag, None)
    };
    let kind = match tag {
        0 => PackageReviewDataKind::Ordinary,
        1 => PackageReviewDataKind::Quotient {
            carrier: type_identity(reader)?,
            relation: nominal(reader)?,
        },
        _ => return Err(Error::InvalidValue),
    };
    Ok(PackagePolicyDataShape {
        identity,
        kind,
        cleanup,
        supply: super::tag!(reader => {
            0 => language_core::DataSupplyMode::CheckedShape,
            1 => language_core::DataSupplyMode::BoundaryOpaque,
        }),
        lifetime_parameter_count: reader.usize()?,
        type_parameters: reader.sequence(3, type_parameter)?,
        properties: data_properties(reader)?,
        zero_gated: reader.boolean()?,
        invariants: reader.sequence(2, contract_fact)?,
        retired_identities: reader.sequence(8, |reader| reader.u64())?,
        members: reader.sequence(19, data_member)?,
    })
}

// Bounded recovery for public domain declaration shapes, predicates, semantic roles, and establishment routes.

pub(in crate::encoding::recovery) fn domain_shape(
    reader: &mut Reader<'_>,
    version: u16,
) -> Result<PackagePolicyDomainShape, Error> {
    Ok(PackagePolicyDomainShape {
        identity: nominal(reader)?,
        type_parameters: reader.sequence(3, type_parameter)?,
        target_type: type_identity(reader)?,
        index_arguments: reader.sequence(8, type_identity)?,
        predicate_presence: super::tag!(reader => {
            0 => language_core::DomainPredicatePresence::Absent,
            1 => language_core::DomainPredicatePresence::Present,
        }),
        predicate_facts: reader.sequence(2, contract_fact)?,
        requirements: if version < crate::encoding::BASELINE_WITH_DOMAIN_REQUIREMENTS {
            PackageReviewDomainRequirements::Legacy(
                reader.option(|reader| reader.sequence(2, alias_atom))?,
            )
        } else {
            let tag = reader.byte()?;
            match tag {
                0 => PackageReviewDomainRequirements::Inherited(Vec::new()),
                2 | 3 => {
                    let atoms = reader.sequence(50, |reader| {
                        Ok(PackageReviewDomainAtom {
                            declaration: super::identity::nominal(reader)?,
                            arguments: reader.sequence(8, type_identity)?,
                            issuance: reader
                                .option(|reader| reader.sequence(42, establishment_route))?,
                            access_plan: if version
                                >= crate::encoding::BASELINE_WITH_DOMAIN_ACCESS_PLANS
                            {
                                reader.option(domain_access_plan)?
                            } else {
                                None
                            },
                        })
                    })?;
                    if tag == 2 {
                        PackageReviewDomainRequirements::Inherited(atoms)
                    } else {
                        PackageReviewDomainRequirements::Alias(atoms)
                    }
                }
                _ => return Err(Error::InvalidTag),
            }
        },
        classification: super::tag!(reader => {
            0 => None,
            1 => Some(PackageReviewDomainClassification::ProgressProfile),
        }),
        semantic_roles: reader.sequence(1, |reader| {
            Ok(super::tag!(reader => {
                0 => PackageReviewDomainSemanticRole::DenotationDimension,
                1 => PackageReviewDomainSemanticRole::ArithmeticPolicy,
            }))
        })?,
        issuance: reader.option(|reader| reader.sequence(42, establishment_route))?,
        access_plan: if version >= crate::encoding::BASELINE_WITH_DOMAIN_ACCESS_PLANS {
            reader.option(domain_access_plan)?
        } else {
            None
        },
        uses: if version >= crate::encoding::BASELINE_WITH_DOMAIN_USES {
            reader.sequence(18, domain_use)?
        } else {
            Vec::new()
        },
    })
}

fn domain_use(reader: &mut Reader<'_>) -> Result<crate::record::PackageReviewDomainUse, Error> {
    Ok(crate::record::PackageReviewDomainUse {
        owner: nominal(reader)?,
        position: super::tag!(reader => {
            0 => crate::record::PackageReviewDomainUsePosition::Parameter,
            1 => crate::record::PackageReviewDomainUsePosition::Result,
            2 => crate::record::PackageReviewDomainUsePosition::Field,
            3 => crate::record::PackageReviewDomainUsePosition::Predicate,
        }),
        at_boundary_or_service: reader.boolean()?,
    })
}

fn domain_access_plan(reader: &mut Reader<'_>) -> Result<PackageReviewDomainAccessPlan, Error> {
    Ok(PackageReviewDomainAccessPlan {
        policy: nominal(reader)?,
        readers: reader.sequence(42, domain_access_caller_rule)?,
        writers: reader.sequence(42, domain_access_caller_rule)?,
        observations: reader.sequence(42, domain_field_observation)?,
    })
}

fn domain_access_caller_rule(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewDomainAccessCallerRule, Error> {
    let region = super::tag!(reader => {
        0 => PackageReviewDomainAccessRegion::Subject,
        1 => PackageReviewDomainAccessRegion::Field {
            case_name: reader.option(Reader::string)?,
            field_name: reader.string()?,
        },
    });
    let callers = reader.sequence(42, |reader| {
        Ok(PackageReviewDomainAccessCaller {
            route: establishment_route(reader)?,
            application: reader.option(Reader::string)?,
        })
    })?;
    Ok(PackageReviewDomainAccessCallerRule { region, callers })
}

fn domain_access_exposure(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewDomainAccessExposure, Error> {
    Ok(super::tag!(reader => {
        0 => PackageReviewDomainAccessExposure::Exported,
        1 => PackageReviewDomainAccessExposure::BindingPrivate,
    }))
}

fn domain_field_observation(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewDomainFieldObservation, Error> {
    Ok(PackageReviewDomainFieldObservation {
        case_name: reader.option(Reader::string)?,
        field_name: reader.string()?,
        demand: reader.option(|reader| {
            Ok(super::tag!(reader => {
                0 => PackageReviewDomainObservationDemand::Stable {
                    read: reader.boolean()?,
                    take: reader.boolean()?,
                    write: reader.boolean()?,
                    swap: reader.boolean()?,
                    exposure: domain_access_exposure(reader)?,
                },
                1 => PackageReviewDomainObservationDemand::External {
                    read: super::tag!(reader => {
                        0 => PackageReviewDomainExternalRead::None,
                        1 => PackageReviewDomainExternalRead::Read,
                        2 => PackageReviewDomainExternalRead::Take,
                    }),
                    write: reader.boolean()?,
                    exposure: domain_access_exposure(reader)?,
                },
                2 => PackageReviewDomainObservationDemand::Atomic {
                    load: reader.boolean()?,
                    store: reader.boolean()?,
                    fetch_add: reader.boolean()?,
                    fetch_sub: reader.boolean()?,
                    fetch_xor: reader.boolean()?,
                    fetch_or: reader.boolean()?,
                    fetch_and: reader.boolean()?,
                    swap: reader.boolean()?,
                    compare_exchange: reader.boolean()?,
                    compare_exchange_once: reader.boolean()?,
                    try_exchange: reader.boolean()?,
                    try_exchange_once: reader.boolean()?,
                    exposure: domain_access_exposure(reader)?,
                },
            }))
        })?,
    })
}
