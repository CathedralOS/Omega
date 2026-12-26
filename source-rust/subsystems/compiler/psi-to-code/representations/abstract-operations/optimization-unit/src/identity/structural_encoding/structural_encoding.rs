// We encode structural declarations and custody records—places, types,
// fields, byte-sequence carriers, operation results, content conservation and
// transformations, provider candidates, affine cleanups, and scalar
// restrictions—into `CanonicalBytes` for `OptimizationUnitIdentity`.

// Crash-route and call-evidence encoders live in `contract.rs`, and
// sensitivity tests covering inline carriers, nominal cleanups, multiplicity,
// and owned cleanup invocations live in `tests.rs`.

use super::carrier_encoding::{
    encode_access, encode_ids, encode_integer_type, encode_integer_value, encode_multiplicity,
    encode_optional, encode_optional_access, encode_scalar_type, encode_structural_path_segment,
};
use super::proposition_encoding::{encode_content_term, encode_float_format, encode_proposition};
use super::{
    BindingRelevance, ByteSequenceCarrier, CanonicalBytes, ClaimContentProjection,
    CompletionClaimSource, ContentAlgebra, ContentAlgebraKind, ContentConservation,
    ContentConservationGuarantee, ContentPlaceSegment, ContentPlaceVersion, ContentStructuralPlace,
    EntryClaim, ProviderCandidateConformance, StructuralDomainRequirement,
    StructuralFieldDeclaration, StructuralFieldType, StructuralOperationResult,
    StructuralPlaceDeclaration, StructuralPlaceKind, StructuralTypeDeclaration,
    StructuralTypeShape, TerminalAffineCleanupAction,
};

mod contract;

pub(super) use contract::{
    encode_crash_cause, encode_crash_predicate, encode_crash_route_bucket,
    encode_outcome_specific_call_evidence,
};

pub(super) fn encode_place_declaration(
    bytes: &mut CanonicalBytes,
    place: StructuralPlaceDeclaration,
) {
    bytes.id(place.id);
    match place.kind {
        StructuralPlaceKind::BlockParameter { block, position } => {
            bytes.u8(8);
            bytes.id(block);
            bytes.u32(position);
        }
        StructuralPlaceKind::Parameter { position } => {
            bytes.u8(1);
            bytes.u32(position);
        }
        StructuralPlaceKind::Result => bytes.u8(2),
        StructuralPlaceKind::OperationResult {
            producer,
            structural_type,
        } => {
            bytes.u8(3);
            bytes.id(producer);
            bytes.id(structural_type);
        }
        StructuralPlaceKind::ByteSequenceLiteral {
            declaration_ordinal,
            structural_type,
        } => {
            bytes.u8(4);
            bytes.u32(declaration_ordinal);
            bytes.id(structural_type);
        }
        StructuralPlaceKind::ProviderAttachment {
            attachment,
            field,
            boundary,
        } => {
            bytes.u8(5);
            bytes.id(attachment);
            bytes.id(field);
            bytes.id(boundary);
        }
        StructuralPlaceKind::TrivialAffineLocal {
            declaration_ordinal,
            structural_type,
            construction,
        } => {
            bytes.u8(if construction.is_some() { 7 } else { 6 });
            bytes.u32(declaration_ordinal);
            bytes.id(structural_type);
            if let Some(construction) = construction {
                bytes.id(construction.root_structural_type);
                bytes.u64(construction.index);
            }
        }
    }
}

pub(super) fn encode_domain_requirement(
    bytes: &mut CanonicalBytes,
    requirement: &StructuralDomainRequirement,
) {
    bytes.u32(requirement.argument_index);
    bytes.slice(&requirement.path, encode_structural_path_segment);
    bytes.id(requirement.domain);
}

pub(super) fn encode_content_conservation_guarantee(
    bytes: &mut CanonicalBytes,
    guarantee: &ContentConservationGuarantee,
) {
    bytes.u64(guarantee.report_fingerprint);
    bytes.slice(&guarantee.structural_places, |bytes, place| {
        encode_place_declaration(bytes, *place)
    });
    encode_content_conservation(bytes, &guarantee.conservation);
}

pub(super) fn encode_content_transformation(
    bytes: &mut CanonicalBytes,
    derived: &terminal_psi::ContentTransformationDerivation,
) {
    encode_content_conservation(bytes, &derived.conservation);
    bytes.slice(&derived.lineage_roots, |bytes, root| bytes.id(*root));
    match &derived.custody {
        terminal_psi::ContentTransformationCustody::Derived => bytes.u8(0),
        terminal_psi::ContentTransformationCustody::Boundary {
            requirements,
            addresses,
        } => {
            bytes.u8(1);
            bytes.slice(requirements, |bytes, requirement| {
                bytes.id(requirement.boundary);
                encode_content_conservation_guarantee(bytes, &requirement.guarantee);
                bytes.slice(&requirement.substitutions, |bytes, substitution| {
                    encode_content_term(bytes, &substitution.source);
                    encode_content_term(bytes, &substitution.target);
                });
            });
            bytes.slice(addresses, |bytes, address| {
                for endpoint in [&address.input, &address.output] {
                    bytes.id(endpoint.claim);
                    encode_content_place(bytes, &endpoint.subject);
                }
            });
        }
    }
    bytes.slice(&derived.ancestry, |bytes, step| {
        bytes.id(step.producer_operation);
        bytes.slice(&step.inputs, |bytes, claim| bytes.id(*claim));
        bytes.slice(&step.outputs, |bytes, claim| bytes.id(*claim));
    });
    for bindings in [&derived.inputs, &derived.outputs] {
        bytes.slice(bindings, |bytes, binding| {
            bytes.id(binding.claim);
            encode_content_term(
                bytes,
                &semantic_vocabulary::ContentTerm::Projection {
                    projection: binding.projection,
                    subject: binding.subject.clone(),
                },
            );
        });
    }
}

pub(super) fn encode_content_conservation(
    bytes: &mut CanonicalBytes,
    conservation: &ContentConservation,
) {
    encode_content_algebra(bytes, conservation.algebra());
    encode_content_term(bytes, conservation.left());
    encode_content_term(bytes, conservation.right());
}

pub(super) fn encode_provider_candidate(
    bytes: &mut CanonicalBytes,
    candidate: &ProviderCandidateConformance,
) {
    bytes.id(candidate.boundary);
    bytes.u32(candidate.requirement_identity.0);
    bytes.u32(candidate.source_requirement_identity.0);
    bytes.u32(candidate.declaration_application.0);
    bytes.u32(candidate.receiving_application.0);
    bytes.slice(&candidate.receiving_region_arguments, |bytes, region| {
        bytes.u32(region.0);
    });
    bytes.u32(candidate.provider_identity.0);
    bytes.u32(candidate.provider_declaration.identity().0);
    bytes.u32(candidate.candidate_identity.0);
    bytes.u32(candidate.source_candidate_identity.0);
    encode_optional(
        bytes,
        candidate.source_candidate_package_identity.as_ref(),
        |bytes, package| {
            bytes.bytes(&package.digest());
        },
    );
    bytes.id(candidate.candidate);
    bytes.slice(&candidate.signature.parameters, |bytes, parameter| {
        bytes.u32(parameter.position);
        bytes.id(parameter.structural_type);
        encode_multiplicity(bytes, parameter.multiplicity);
        encode_access(bytes, parameter.access);
        encode_ids(bytes, &parameter.qualifications);
        encode_projected_qualification_roster(bytes, &parameter.projected_qualifications);
    });
    bytes.slice(
        &candidate.refinement.positional_parameters,
        |bytes, parameter| {
            bytes.u32(parameter.boundary_index);
            bytes.u32(parameter.candidate_index);
        },
    );
    bytes.slice(
        &candidate.refinement.required_domains,
        encode_domain_requirement,
    );
    encode_ids(bytes, &candidate.refinement.realized_service_ceiling);
}

pub(super) fn encode_structural_type(
    bytes: &mut CanonicalBytes,
    declaration: &StructuralTypeDeclaration,
) {
    bytes.u8(u8::from(declaration.quotient_carrier.is_some()));
    if let Some(carrier) = declaration.quotient_carrier {
        bytes.id(carrier);
    }
    bytes.id(declaration.id);
    bytes.u32(declaration.identity.0);
    bytes.u32(declaration.declaration_identity.0);
    bytes.u8(u8::from(declaration.no_code_affine_cleanup));
    bytes.u8(u8::from(declaration.owns_linear_claim));
    bytes.u8(u8::from(declaration.descriptor_cleanup));
    encode_multiplicity(bytes, declaration.multiplicity);
    encode_optional(
        bytes,
        declaration.nominal_cleanup.as_ref(),
        |bytes, selection| {
            bytes.u32(selection.declaration.identity().0);
            encode_optional(
                bytes,
                selection.cleanup_machine.as_ref(),
                |bytes, machine| {
                    bytes.id(*machine);
                },
            );
            bytes.slice(&selection.authorized_consumers, |bytes, consumer| {
                bytes.id(*consumer);
            });
        },
    );
    bytes.slice(&declaration.requires, encode_proposition);
    encode_optional(
        bytes,
        declaration.scalar_restriction.as_ref(),
        encode_scalar_restriction,
    );
    match &declaration.shape {
        // This tag distinguishes hash inputs; executable codecs reject open storage.
        StructuralTypeShape::TypeParameter => bytes.u8(20),
        StructuralTypeShape::Opaque => bytes.u8(19),
        StructuralTypeShape::BorrowingOpaque { lifetime_count } => {
            bytes.u8(21);
            bytes.u32(lifetime_count.get());
        }
        StructuralTypeShape::Reference { referent, access } => {
            bytes.u8(7);
            bytes.id(*referent);
            encode_access(bytes, *access);
        }
        StructuralTypeShape::PrimitiveScalar(scalar_type) => {
            bytes.u8(6);
            encode_scalar_type(bytes, *scalar_type);
        }
        StructuralTypeShape::AtomicCell(cell) => {
            bytes.u8(16);
            encode_scalar_restriction(bytes, &(*cell).into());
        }
        StructuralTypeShape::ByteSequence(carrier) => {
            bytes.u8(1);
            encode_byte_carrier(bytes, *carrier);
        }
        StructuralTypeShape::ElementView { element, access } => {
            bytes.u8(8);
            bytes.id(*element);
            encode_optional_access(bytes, *access);
        }
        StructuralTypeShape::Record { fields, storage } => {
            match storage {
                terminal_psi::StructuralRecordStorage::AccessView(storage) => {
                    bytes.u8(14);
                    bytes.u64(storage.byte_size);
                    bytes.u64(storage.byte_alignment);
                }
                terminal_psi::StructuralRecordStorage::Accessor(storage) => {
                    bytes.u8(15);
                    bytes.u64(storage.byte_size);
                    bytes.u64(storage.byte_alignment);
                }
                terminal_psi::StructuralRecordStorage::Packed => bytes.u8(2),
                terminal_psi::StructuralRecordStorage::FiniteFamily => bytes.u8(24),
                terminal_psi::StructuralRecordStorage::Authored(storage) => {
                    bytes.u8(10);
                    bytes.u64(storage.byte_size);
                    bytes.u64(storage.byte_alignment);
                }
                terminal_psi::StructuralRecordStorage::TargetLayout(application) => {
                    bytes.u8(13);
                    bytes.u32(application.0);
                }
            }
            bytes.slice(fields, encode_structural_field);
        }
        StructuralTypeShape::FixedArray { element, length } => {
            bytes.u8(3);
            bytes.id(*element);
            match length {
                terminal_psi::ArrayExtent::Parameter { owner, value } => {
                    bytes.u8(2);
                    bytes.id(*owner);
                    bytes.id(*value);
                }
                terminal_psi::ArrayExtent::Literal(length) => {
                    bytes.u8(0);
                    bytes.u64(*length);
                }
                terminal_psi::ArrayExtent::Application(application) => {
                    bytes.u8(1);
                    bytes.id(*application);
                }
            }
        }
        StructuralTypeShape::Sum { cases } => {
            bytes.u8(4);
            bytes.len(cases.len());
            for case in cases {
                bytes.id(case.id);
                bytes.u32(case.identity.0);
                bytes.u32(case.declaration_identity.0);
                bytes.slice(&case.fields, encode_structural_field);
            }
        }
        StructuralTypeShape::Mixed { fields, cases }
        | StructuralTypeShape::TargetSum { fields, cases, .. } => {
            if let StructuralTypeShape::TargetSum { storage, .. } = &declaration.shape {
                bytes.u8(22);
                let mut identity = Vec::new();
                storage.encode_identity(&mut identity);
                bytes.bytes(&identity);
            } else {
                bytes.u8(5);
            }
            bytes.slice(fields, encode_structural_field);
            bytes.len(cases.len());
            for case in cases {
                bytes.id(case.id);
                bytes.u32(case.identity.0);
                bytes.u32(case.declaration_identity.0);
                bytes.slice(&case.fields, encode_structural_field);
            }
        }
    }
}

fn encode_authored_field_storage(
    bytes: &mut CanonicalBytes,
    storage: Option<&semantic_vocabulary::AuthoredFieldStorage>,
) {
    use semantic_vocabulary::AuthoredFieldStorage;
    match storage {
        None => bytes.u8(0),
        Some(AuthoredFieldStorage::Scalar {
            byte_offset,
            stored_scalar,
        }) => {
            bytes.u8(if stored_scalar.is_some() { 2 } else { 1 });
            bytes.u64(*byte_offset);
            if let Some(scalar) = stored_scalar {
                encode_scalar_type(bytes, *scalar);
            }
        }
        Some(AuthoredFieldStorage::Repeated {
            byte_offset,
            element_stride,
        }) => {
            bytes.u8(3);
            bytes.u64(*byte_offset);
            bytes.u64(*element_stride);
        }
        Some(AuthoredFieldStorage::Direct { byte_offset }) => {
            bytes.u8(4);
            bytes.u64(*byte_offset);
        }
        Some(AuthoredFieldStorage::Fragmented(recipe)) => {
            bytes.u8(6);
            bytes.len(recipe.fragments().len());
            for fragment in recipe.fragments() {
                bytes.u64(fragment.container_byte_offset);
                bytes.u64(fragment.container_width_bits);
                bytes.u64(fragment.destination_lsb);
                bytes.u64(fragment.source_lsb);
                bytes.u64(fragment.width);
            }
        }
    }
}

pub(super) fn encode_structural_field(
    bytes: &mut CanonicalBytes,
    field: &StructuralFieldDeclaration,
) {
    bytes.id(field.id);
    bytes.u32(field.identity.0);
    bytes.u32(field.declaration_identity.0);
    bytes.u8(u8::from(field.inline_carrier.is_some()));
    if let Some(carrier) = field.inline_carrier {
        bytes.id(carrier);
    }
    bytes.u8(match field.relevance {
        BindingRelevance::Relevant => 1,
        BindingRelevance::Erased => 2,
    });
    encode_scalar_restriction(bytes, &field.field_type);
    encode_authored_field_storage(bytes, field.storage.as_ref());
}

pub(super) fn encode_byte_carrier(bytes: &mut CanonicalBytes, carrier: ByteSequenceCarrier) {
    match carrier {
        ByteSequenceCarrier::BorrowedView { access } => {
            bytes.u8(1);
            encode_optional_access(bytes, access);
        }
        ByteSequenceCarrier::BoundedView { access, capacity } => {
            bytes.u8(3);
            encode_optional_access(bytes, access);
            bytes.u64(capacity);
        }
        ByteSequenceCarrier::BoundedOwned { capacity } => {
            bytes.u8(2);
            bytes.u64(capacity);
        }
    }
}

pub(super) fn encode_structural_operation_result(
    bytes: &mut CanonicalBytes,
    result: &StructuralOperationResult,
) {
    bytes.id(result.place);
    bytes.id(result.structural_type);
    encode_multiplicity(bytes, result.multiplicity);
    encode_ids(bytes, &result.qualifications);
    encode_projected_qualification_roster(bytes, &result.projected_qualifications);
    encode_projected_qualification_roster(bytes, &result.additional_input_qualifications);
    bytes.slice(
        &result.qualification_establishments,
        |bytes, establishment| {
            bytes.id(establishment.domain);
            bytes.u32(establishment.route);
        },
    );
    bytes.len(result.claims.len());
    for claim in &result.claims {
        bytes.id(claim.claim);
        bytes.slice(&claim.path, encode_structural_path_segment);
    }
}

pub(super) fn encode_projected_qualification_roster(
    bytes: &mut CanonicalBytes,
    qualifications: &[terminal_psi::StructuralPathQualification],
) {
    match bytes {
        CanonicalBytes::Digest(encoder) => {
            encoder.absorb_word(qualifications.len() as u64, 0x1010_2020_3030_4048);
            for qualification in qualifications {
                encoder.absorb_word(qualification.path.len() as u64, 0x1010_2020_3030_4048);
                for segment in qualification.path.iter() {
                    crate::identity::carrier_encoding::encode_structural_path_segment_digest(
                        encoder, segment,
                    );
                }
                encoder.absorb_word(qualification.domain.get(), 0x1010_2020_3030_4048);
            }
        }
        CanonicalBytes::Collect(_) => {
            bytes.slice(qualifications, |bytes, qualification| {
                bytes.slice(&qualification.path, encode_structural_path_segment);
                bytes.id(qualification.domain);
            });
        }
    }
}

pub(super) fn encode_completion_claim_source(
    bytes: &mut CanonicalBytes,
    source: &CompletionClaimSource,
) {
    bytes.id(source.claim);
    encode_optional(bytes, source.entry.as_ref(), encode_entry_claim);
    encode_optional(bytes, source.content.as_ref(), encode_content_entry_claim);
}

pub(super) fn encode_entry_claim(bytes: &mut CanonicalBytes, claim: &EntryClaim) {
    bytes.id(claim.claim);
    bytes.id(claim.input);
    bytes.slice(&claim.path, encode_structural_path_segment);
}

pub(super) fn encode_content_entry_claim(
    bytes: &mut CanonicalBytes,
    claim: &terminal_psi::ContentEntryClaim,
) {
    bytes.id(claim.claim);
    encode_content_place(bytes, &claim.input);
    bytes.slice(&claim.projections, encode_claim_projection);
}

pub(super) fn encode_claim_projection(
    bytes: &mut CanonicalBytes,
    projection: &ClaimContentProjection,
) {
    bytes.id(projection.projection.domain);
    bytes.u64(projection.projection.projection_report_fingerprint);
    encode_content_algebra(bytes, &projection.algebra);
}

pub(super) fn encode_content_algebra(bytes: &mut CanonicalBytes, algebra: &ContentAlgebra) {
    bytes.u8(match algebra.kind {
        ContentAlgebraKind::IntervalSet => 1,
        ContentAlgebraKind::Quantity => 2,
    });
    bytes.string(&algebra.parameter);
}

pub(super) fn encode_content_place(bytes: &mut CanonicalBytes, place: &ContentStructuralPlace) {
    bytes.u8(match place.version {
        ContentPlaceVersion::Entry => 1,
        ContentPlaceVersion::Current => 2,
    });
    bytes.id(place.root);
    bytes.len(place.segments.len());
    for segment in &place.segments {
        match segment {
            ContentPlaceSegment::Field(value) => {
                bytes.u8(1);
                bytes.string(value);
            }
            ContentPlaceSegment::FixedIndex(value) => {
                bytes.u8(2);
                bytes.u64(*value);
            }
            ContentPlaceSegment::Case(value) => {
                bytes.u8(3);
                bytes.string(value);
            }
        }
    }
}

pub(super) fn encode_residual_cleanup(
    bytes: &mut CanonicalBytes,
    discard: &terminal_psi::StructuralAffineDiscard,
) {
    bytes.id(discard.place);
    bytes.slice(&discard.path, encode_structural_path_segment);
    bytes.id(discard.structural_type);
}

pub(super) fn encode_owned_cleanup(
    bytes: &mut CanonicalBytes,
    cleanup: &terminal_psi::OwnedCleanupInvocation,
) {
    bytes.u8(6);
    super::carrier_encoding::encode_structural_argument(bytes, &cleanup.subject);
    bytes.id(cleanup.structural_type);
    bytes.id(cleanup.cleanup_machine);
    bytes.slice(
        &cleanup.claim_transfers,
        super::operation_encoding::encode_claim_transfer,
    );
    encode_ids(bytes, &cleanup.requirement_obligations);
}

pub(super) fn encode_cleanup(bytes: &mut CanonicalBytes, action: &TerminalAffineCleanupAction) {
    match action {
        TerminalAffineCleanupAction::RetireHome(place) => {
            bytes.u8(4);
            bytes.id(*place);
        }
        TerminalAffineCleanupAction::DiscardRoot(place) => {
            bytes.u8(1);
            bytes.id(*place);
        }
        TerminalAffineCleanupAction::DiscardResidual(discard) => {
            bytes.u8(2);
            encode_residual_cleanup(bytes, discard);
        }
        TerminalAffineCleanupAction::InvokeOwned(cleanup) => encode_owned_cleanup(bytes, cleanup),
    }
}

pub(super) fn encode_scalar_restriction(
    bytes: &mut CanonicalBytes,
    field_type: &StructuralFieldType,
) {
    match field_type {
        StructuralFieldType::RefinedScalar(refinement) => {
            bytes.u8(9);
            encode_scalar_type(bytes, refinement.carrier());
            encode_proposition(bytes, refinement.predicate());
        }
        StructuralFieldType::AtomicBoundedInteger(bounds) => {
            bytes.u8(10);
            encode_integer_type(bytes, bounds.integer_type());
            encode_integer_value(bytes, bounds.minimum());
            encode_integer_value(bytes, bounds.maximum());
        }
        StructuralFieldType::Atomic(value) => {
            bytes.u8(8);
            encode_scalar_type(bytes, *value);
        }
        StructuralFieldType::BoundedInteger(bounds) => {
            bytes.u8(6);
            encode_integer_type(bytes, bounds.integer_type());
            encode_integer_value(bytes, bounds.minimum());
            encode_integer_value(bytes, bounds.maximum());
        }
        StructuralFieldType::Scalar(value) => {
            bytes.u8(1);
            encode_scalar_type(bytes, *value);
        }
        StructuralFieldType::IeeeFloat(value) => {
            bytes.u8(2);
            encode_float_format(bytes, *value);
        }
        StructuralFieldType::PredicateByteSequence {
            carrier,
            predicates,
        } => {
            bytes.u8(7);
            encode_byte_carrier(bytes, *carrier);
            bytes.u8(predicates.bits());
        }
        StructuralFieldType::ByteSequence(value) => {
            bytes.u8(3);
            encode_byte_carrier(bytes, *value);
        }
        StructuralFieldType::Structural(value) => {
            bytes.u8(4);
            bytes.id(*value);
        }
        StructuralFieldType::Erased {
            type_identity,
            scalar,
        } => {
            bytes.u8(5);
            bytes.u32(type_identity.0);
            encode_optional(bytes, scalar.as_ref(), |bytes, scalar| {
                encode_scalar_type(bytes, *scalar)
            });
        }
    }
}

#[cfg(test)]
mod tests;
