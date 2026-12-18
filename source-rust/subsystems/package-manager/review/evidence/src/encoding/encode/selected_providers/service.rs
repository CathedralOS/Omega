// Encodes provider service methods, domain memberships, entry/result claims,
// termination premises, and calling applications for `selected_providers`.

use super::{Encoder, PackageReviewEncodingError, encode_nominal};
use crate::encoding::encode::{
    calling::encode_application, values::providers::encode_carry_policy,
};
use crate::record::PackagePolicyServiceMethod;
use language_core::DomainPredicatePresence;
use semantic_vocabulary::BoundaryCompletion;
use service_surface::{
    ServiceEntryAuthorityFlow, ServiceProgressEstablishmentRouteKind, ServiceProgressSubject,
};
use service_surface::{ServiceMembershipProjection, ServiceSynchronousInvocation};

pub(in crate::encoding) fn encode_membership(
    encoder: &mut Encoder,
    membership: &service_surface::ServiceDomainMembership,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field("path", |encoder| {
        // Bare projections are the established normal-result format. An
        // input begins with its source ordinal before the same projections.
        let input = match membership.subject {
            service_surface::ServiceMembershipSubject::Input(index) => Some(("input", 3, index)),
            service_surface::ServiceMembershipSubject::NormalInput(index) => {
                Some(("normal_input", 4, index))
            }
            service_surface::ServiceMembershipSubject::NormalResult => None,
        };
        let prefix = usize::from(input.is_some());
        encoder.sequence_by_index(membership.path.len() + prefix, |encoder, ordinal| {
            if ordinal == 0
                && let Some((name, tag, index)) = input
            {
                encoder.tag(name, tag);
                return encoder.u32_field("index", index);
            }
            match &membership.path[ordinal - prefix] {
                ServiceMembershipProjection::Field(identity) => {
                    encoder.tag("field", 0);
                    encoder.string_field("identity", identity)
                }
                ServiceMembershipProjection::Case(identity) => {
                    encoder.tag("case", 1);
                    encoder.string_field("identity", identity)
                }
                ServiceMembershipProjection::FixedIndex(index) => {
                    encoder.tag("fixed_index", 2);
                    encoder.u64_field("index", *index)
                }
            }
        })
    })?;
    encoder.string_field("domain", &membership.domain)
}

pub(in crate::encoding::encode) fn method(
    encoder: &mut Encoder,
    method: &PackagePolicyServiceMethod,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field("name", |encoder| encoder.string(&method.name))?;
    encoder.field_by(
        "requirement_owner",
        &method.requirement_owner,
        encode_nominal,
    )?;
    encoder.field_by("requirement", &method.requirement, encode_nominal)?;
    encoder.field_by("signature", &method.signature, super::signature)?;
    encoder.field_by("authority", &method.authority, super::authority)?;
    encoder.usize_field("parameter_count", method.parameter_count)?;
    encoder.field("parameter_type_identities", |encoder| {
        encoder.sequence(&method.parameter_type_identities, |encoder, value| {
            encoder.field("value", |encoder| encoder.string(value))
        })
    })?;
    encoder.field("entry_claims", |encoder| {
        encoder.sequence(&method.entry_claims, |encoder, claim| {
            encoder.usize_field("parameter_index", claim.parameter_index)?;
            encoder.string_field(
                "carrier_identity",
                method.identities.text(claim.carrier_identity),
            )?;
            encoder.field("domain", |encoder| encoder.string(&claim.domain))?;
            encoder.field("predicate_presence", |encoder| {
                match claim.predicate_presence {
                    DomainPredicatePresence::Absent => encoder.tag("bodyless", 0),
                    DomainPredicatePresence::Present => encoder.tag("present", 1),
                };
                Ok(())
            })?;
            encoder.field_by(
                "effective_carry",
                claim.effective_carry,
                encode_carry_policy,
            )?;
            encoder.field("authority_flow", |encoder| {
                match claim.authority_flow {
                    ServiceEntryAuthorityFlow::Accepts => encoder.tag("accepts", 0),
                };
                Ok(())
            })?;
            Ok(())
        })
    })?;
    encoder.field("completion", |encoder| {
        match method.completion {
            BoundaryCompletion::NormalReturn => encoder.tag("normal_return", 0),
            BoundaryCompletion::External(
                semantic_vocabulary::ExternalCompletionKind::ProcessExit,
            ) => encoder.tag("process_exit", 1),
        };
        Ok(())
    })?;
    encoder.boolean_field("has_result", method.has_result)?;
    encoder.field("result_type_identity", |encoder| {
        encoder.option(method.result_type_identity.as_ref(), |encoder, value| {
            encoder.field("value", |encoder| encoder.string(value))
        })
    })?;
    encoder.field("domain_memberships", |encoder| {
        encoder.sequence(&method.domain_memberships, encode_membership)
    })?;
    encoder.field("result_claims", |encoder| {
        encoder.sequence(&method.result_claims, |encoder, claim| {
            encoder.field("domain", |encoder| encoder.string(&claim.domain))?;
            encoder.field_by(
                "effective_carry",
                claim.effective_carry,
                encode_carry_policy,
            )?;
            Ok(())
        })
    })?;
    encoder.field("service_reach", |encoder| {
        encoder.sequence(&method.service_reach, |encoder, value| {
            encoder.field("value", |encoder| encoder.string(value))
        })
    })?;
    encoder.field("synchronous_invocations", |encoder| {
        encoder.sequence(
            &method.synchronous_invocations,
            |encoder, entry| match entry {
                ServiceSynchronousInvocation::Parameter(position) => {
                    encoder.tag("parameter", 0);
                    encoder.u32_field("position", *position)
                }
                ServiceSynchronousInvocation::ProjectedParameter { parameter, path } => {
                    encoder.tag("projected_parameter", 2);
                    crate::encoding::encode::values::effects::encode_invocation_path(
                        encoder, *parameter, path,
                    )
                }
                ServiceSynchronousInvocation::Service(name) => {
                    encoder.tag("service", 1);
                    encoder.string_field("name", name)
                }
            },
        )
    })?;
    encoder.boolean_field("may_suspend", method.may_suspend)?;
    encoder.boolean_field("may_block", method.may_block)?;
    encoder.u64_field(
        "admitted_same_stack_bytes",
        method.admitted_same_stack_bytes,
    )?;
    encoder.boolean_field("terminates_guarantee", method.terminates_guarantee)?;
    encoder.field("termination_premises", |encoder| {
        encoder.sequence(&method.termination_premises, |encoder, premise| {
            encoder.field("profile", |encoder| encoder.string(&premise.profile))?;
            encoder.field("subject", |encoder| {
                match premise.subject {
                    ServiceProgressSubject::Parameter(position) => {
                        encoder.tag("parameter", 0);
                        encoder.field("position", |encoder| encoder.usize(position))?;
                    }
                };
                Ok(())
            })?;
            encoder.field("subject_projections", |encoder| {
                encoder.sequence(&premise.subject_projections, |encoder, value| {
                    encoder.field("value", |encoder| encoder.string(value))
                })
            })?;
            encoder.field("establishment_routes", |encoder| {
                encoder.sequence(&premise.establishment_routes, |encoder, route| {
                    encoder.field("kind", |encoder| {
                        match route.kind {
                            ServiceProgressEstablishmentRouteKind::CheckedRequirement => {
                                encoder.tag("checked_requirement", 0)
                            }
                            ServiceProgressEstablishmentRouteKind::BoundaryRequirement => {
                                encoder.tag("boundary_requirement", 1)
                            }
                        };
                        Ok(())
                    })?;
                    encoder.string_field(
                        "requirement_identity",
                        method.identities.text(route.requirement_identity),
                    )
                })
            })
        })
    })?;
    encoder.sequence_field("calling", &method.calling, encode_application)
}
