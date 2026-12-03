// Structural type, parameter, place, path, and field-initializer identity encoders.
//
// `encode_structural_type`, `encode_structural_place`, and `encode_authored_field_storage`
// serialize structural type declarations, place declarations, and authored field storage recipes
// so the plan identity and recovery codec share a single canonical wire format. Equal element-view
// geometry does not make stored backing permissions equal, so `ElementView` shapes encode their
// optional access ceiling alongside the element type.

use super::calling::{encode_placement, encode_shape};
use super::{
    encode_ids, encode_integer, encode_integer_type, encode_len, encode_option, encode_scalar_type,
};
use semantic_vocabulary::{IeeeFloatFormat, StructuralPlaceKind};
use terminal_psi::{
    BindingRelevance, ByteSequenceCarrier, ClaimTransfer, EntryClaim, StructuralAccess,
    StructuralArgument, StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
    StructuralParameterDeclaration, StructuralPathSegment, StructuralPlaceDeclaration,
    StructuralTypeDeclaration, StructuralTypeShape,
};

pub fn encode_window_root(
    bytes: &mut Vec<u8>,
    root: &operation_operands::structural_stores::StructuralWindowRoot,
) {
    match root {
        operation_operands::structural_stores::StructuralWindowRoot::Parameter(parameter) => {
            bytes.push(0);
            encode_structural_parameter(bytes, parameter);
        }
        operation_operands::structural_stores::StructuralWindowRoot::OwnedResult {
            producer,
            result,
        } => {
            bytes.push(1);
            crate::codec_bytes::push_encoded(bytes, producer.get().to_le_bytes());
            super::structural::encode_operation_result(bytes, result);
        }
        operation_operands::structural_stores::StructuralWindowRoot::OwnedBlockParameter {
            block,
            parameter,
        } => {
            bytes.push(2);
            crate::codec_bytes::push_encoded(bytes, block.get().to_le_bytes());
            encode_structural_parameter(bytes, parameter);
        }
    }
}

pub fn encode_structural_parameter(
    bytes: &mut Vec<u8>,
    parameter: &StructuralParameterDeclaration,
) {
    crate::codec_bytes::push_encoded(bytes, parameter.place.get().to_le_bytes());
    crate::codec_bytes::push_encoded(bytes, parameter.position.to_le_bytes());
    crate::codec_bytes::push_encoded(bytes, parameter.structural_type.get().to_le_bytes());
    encode_multiplicity(bytes, parameter.multiplicity);
    encode_access(bytes, parameter.access);
    encode_ids(
        bytes,
        parameter
            .qualifications
            .iter()
            .map(|qualification| qualification.get()),
    );
    encode_projected_qualifications(bytes, &parameter.projected_qualifications);
    encode_projected_qualifications(bytes, &parameter.additional_input_qualifications);
}

pub fn encode_target_structural_parameter(
    bytes: &mut Vec<u8>,
    parameter: &crate::TargetStructuralParameter,
) {
    crate::codec_bytes::push_encoded(bytes, parameter.place.get().to_le_bytes());
    crate::codec_bytes::push_encoded(bytes, parameter.structural_type.get().to_le_bytes());
    encode_multiplicity(bytes, parameter.multiplicity);
    encode_access(bytes, parameter.access);
    encode_shape(bytes, parameter.shape);
    encode_placement(bytes, &parameter.placement);
    encode_projected_qualifications(bytes, &parameter.projected_qualifications);
}

pub fn encode_projected_qualifications(
    bytes: &mut Vec<u8>,
    rows: &[terminal_psi::StructuralPathQualification],
) {
    encode_len(bytes, rows.len());
    for row in rows {
        encode_structural_path(bytes, &row.path);
        crate::codec_bytes::push_encoded(bytes, row.domain.get().to_le_bytes());
    }
}

pub fn encode_structural_argument(bytes: &mut Vec<u8>, argument: &StructuralArgument) {
    crate::codec_bytes::push_encoded(bytes, argument.place.get().to_le_bytes());
    encode_structural_path(bytes, &argument.path);
    encode_access(bytes, argument.access);
}

pub fn encode_reference_origin(
    bytes: &mut Vec<u8>,
    origin: &terminal_psi::StructuralReferenceOrigin,
) {
    match origin {
        terminal_psi::StructuralReferenceOrigin::Parameter(source) => {
            bytes.push(1);
            crate::codec_bytes::push_encoded(bytes, source.place.get().to_le_bytes());
        }
        terminal_psi::StructuralReferenceOrigin::UpgradedParameter(source) => {
            bytes.push(3);
            crate::codec_bytes::push_encoded(bytes, source.place.get().to_le_bytes());
        }
        terminal_psi::StructuralReferenceOrigin::Invocation { carrier_type, .. } => {
            bytes.push(2);
            crate::codec_bytes::push_encoded(bytes, carrier_type.get().to_le_bytes());
        }
    }
    bytes.push(match origin.extent() {
        semantic_vocabulary::ReferenceOriginExtent::Projected => 1,
        semantic_vocabulary::ReferenceOriginExtent::WithinRegion => 2,
    });
    encode_len(bytes, origin.path().len());
    for projection in origin.path() {
        match projection {
            terminal_psi::ReferenceOriginProjection::Exact(segment) => {
                encode_structural_projection(bytes, segment)
            }
            terminal_psi::ReferenceOriginProjection::Element => bytes.push(9),
        }
    }
    encode_access(bytes, origin.access());
}

pub fn encode_target_structural_argument(
    bytes: &mut Vec<u8>,
    argument: &crate::TargetStructuralArgument,
) {
    crate::codec_bytes::push_encoded(bytes, argument.place.get().to_le_bytes());
    encode_access(bytes, argument.access);
    encode_structural_path(bytes, &argument.path);
    crate::codec_bytes::push_encoded(bytes, argument.root_structural_type.get().to_le_bytes());
    crate::codec_bytes::push_encoded(bytes, argument.structural_type.get().to_le_bytes());
    encode_shape(bytes, argument.shape);
    crate::codec_bytes::push_encoded(bytes, argument.source_byte_offset.to_le_bytes());
    wire::codec_bytes::encode_option_u64(bytes, argument.opened_referent.map(|id| id.get()));
    wire::codec_bytes::encode_option_u64(bytes, argument.fixed_array_length);
    encode_option(bytes, argument.element_stride, |bytes, stride| {
        crate::codec_bytes::push_encoded(bytes, stride.to_le_bytes())
    });
    encode_len(bytes, argument.indices.len());
    for index in &argument.indices {
        super::normalized_foreign::encode_scalar_source(bytes, index.operand);
        crate::codec_bytes::push_encoded(bytes, index.stride.to_le_bytes());
        wire::codec_bytes::encode_option_u64(bytes, index.extent);
        crate::codec_bytes::push_encoded(bytes, index.obligation.get().to_le_bytes());
    }
    match &argument.source {
        crate::TargetStructuralArgumentSource::StructuralHome { psi_operation } => {
            bytes.push(5);
            crate::codec_bytes::push_encoded(bytes, psi_operation.get().to_le_bytes());
        }
        crate::TargetStructuralArgumentSource::EstablishedPrimitiveLocal { psi_operation } => {
            bytes.push(4);
            crate::codec_bytes::push_encoded(bytes, psi_operation.get().to_le_bytes());
        }
        crate::TargetStructuralArgumentSource::BlockParameter { block, place } => {
            bytes.push(2);
            crate::codec_bytes::push_encoded(bytes, block.get().to_le_bytes());
            crate::codec_bytes::push_encoded(bytes, place.get().to_le_bytes());
        }
        crate::TargetStructuralArgumentSource::Placement(placement) => {
            bytes.push(0);
            encode_placement(bytes, placement);
        }
        crate::TargetStructuralArgumentSource::EstablishedByteView { psi_operation } => {
            bytes.push(1);
            crate::codec_bytes::push_encoded(bytes, psi_operation.get().to_le_bytes());
        }
        crate::TargetStructuralArgumentSource::EstablishedElementView { psi_operation } => {
            bytes.push(6);
            crate::codec_bytes::push_encoded(bytes, psi_operation.get().to_le_bytes());
        }
    }
    encode_placement(bytes, &argument.destination);
}

pub fn encode_entry_claim(bytes: &mut Vec<u8>, claim: &EntryClaim) {
    crate::codec_bytes::push_encoded(bytes, claim.claim.get().to_le_bytes());
    crate::codec_bytes::push_encoded(bytes, claim.input.get().to_le_bytes());
    encode_structural_path(bytes, &claim.path);
}

pub fn encode_claim_transfers(bytes: &mut Vec<u8>, transfers: &[ClaimTransfer]) {
    encode_len(bytes, transfers.len());
    for ClaimTransfer {
        claim,
        argument_index,
        path,
    } in transfers
    {
        crate::codec_bytes::push_encoded(bytes, claim.get().to_le_bytes());
        crate::codec_bytes::push_encoded(bytes, argument_index.to_le_bytes());
        encode_structural_path(bytes, path);
    }
}

pub fn encode_structural_path(bytes: &mut Vec<u8>, path: &[StructuralPathSegment]) {
    encode_len(bytes, path.len());
    for segment in path {
        encode_structural_projection(bytes, segment);
    }
}

fn encode_structural_projection(bytes: &mut Vec<u8>, segment: &StructuralPathSegment) {
    terminal_psi::structural_path_encoding::encode_structural_path_segment(
        bytes,
        segment,
        Vec::extend_from_slice,
        encode_scalar_type,
    );
}

pub fn encode_structural_place(bytes: &mut Vec<u8>, place: StructuralPlaceDeclaration) {
    crate::codec_bytes::push_encoded(bytes, place.id.get().to_le_bytes());
    match place.kind {
        StructuralPlaceKind::BlockParameter { block, position } => {
            bytes.push(8);
            crate::codec_bytes::push_encoded(bytes, block.get().to_le_bytes());
            crate::codec_bytes::push_encoded(bytes, position.to_le_bytes());
        }
        StructuralPlaceKind::Parameter { position } => {
            bytes.push(1);
            crate::codec_bytes::push_encoded(bytes, position.to_le_bytes());
        }
        StructuralPlaceKind::Result => bytes.push(2),
        StructuralPlaceKind::OperationResult {
            producer,
            structural_type,
        } => {
            bytes.push(3);
            crate::codec_bytes::push_encoded(bytes, producer.get().to_le_bytes());
            crate::codec_bytes::push_encoded(bytes, structural_type.get().to_le_bytes());
        }
        StructuralPlaceKind::ByteSequenceLiteral {
            declaration_ordinal,
            structural_type,
        } => {
            bytes.push(4);
            crate::codec_bytes::push_encoded(bytes, declaration_ordinal.to_le_bytes());
            crate::codec_bytes::push_encoded(bytes, structural_type.get().to_le_bytes());
        }
        StructuralPlaceKind::ProviderAttachment {
            attachment,
            field,
            boundary,
        } => {
            bytes.push(5);
            crate::codec_bytes::push_encoded(bytes, attachment.get().to_le_bytes());
            crate::codec_bytes::push_encoded(bytes, field.get().to_le_bytes());
            crate::codec_bytes::push_encoded(bytes, boundary.get().to_le_bytes());
        }
        StructuralPlaceKind::TrivialAffineLocal {
            declaration_ordinal,
            structural_type,
            construction,
        } => {
            bytes.push(if construction.is_some() { 7 } else { 6 });
            crate::codec_bytes::push_encoded(bytes, declaration_ordinal.to_le_bytes());
            crate::codec_bytes::push_encoded(bytes, structural_type.get().to_le_bytes());
            if let Some(construction) = construction {
                crate::codec_bytes::push_encoded(
                    bytes,
                    construction.root_structural_type.get().to_le_bytes(),
                );
                crate::codec_bytes::push_encoded(bytes, construction.index.to_le_bytes());
            }
        }
    }
}

pub fn encode_type_requirements(
    bytes: &mut Vec<u8>,
    requirements: &[semantic_vocabulary::Proposition],
) -> Result<(), psi_declaration_encoding::CodecError> {
    encode_len(bytes, requirements.len());
    for requirement in requirements {
        let encoded =
            psi_declaration_encoding::terms::proposition::canonical_proposition_order_key(
                requirement,
            )?;
        encode_len(bytes, encoded.len());
        bytes.extend_from_slice(&encoded);
    }
    Ok(())
}

pub fn encode_structural_type(bytes: &mut Vec<u8>, declaration: &StructuralTypeDeclaration) {
    encode_type_requirements(bytes, &declaration.requires)
        .expect("canonical structural type requirements");
    crate::codec_bytes::push_encoded(bytes, declaration.id.get().to_le_bytes());
    bytes.extend_from_slice(&declaration.identity.0.to_le_bytes());
    bytes.extend_from_slice(&declaration.declaration_identity.0.to_le_bytes());
    bytes.push(u8::from(declaration.owns_linear_claim));
    bytes.push(u8::from(declaration.no_code_affine_cleanup));
    bytes.push(u8::from(declaration.descriptor_cleanup));
    encode_multiplicity(bytes, declaration.multiplicity);
    bytes.push(u8::from(declaration.nominal_cleanup.is_some()));
    if let Some(selection) = &declaration.nominal_cleanup {
        bytes.extend_from_slice(&selection.declaration.identity().0.to_le_bytes());
        bytes.extend_from_slice(&selection.cleanup_machine.get().to_le_bytes());
    }
    match &declaration.shape {
        // This tag distinguishes hash inputs; executable codecs reject open storage.
        StructuralTypeShape::TypeParameter => bytes.push(20),
        StructuralTypeShape::Opaque => bytes.push(19),
        StructuralTypeShape::BorrowingOpaque { lifetime_count } => {
            bytes.push(21);
            bytes.extend_from_slice(&lifetime_count.get().to_le_bytes());
        }
        StructuralTypeShape::Reference { referent, access } => {
            bytes.push(7);
            crate::codec_bytes::push_encoded(bytes, referent.get().to_le_bytes());
            encode_access(bytes, *access);
        }
        StructuralTypeShape::PrimitiveScalar(scalar_type) => {
            bytes.push(if declaration.scalar_restriction.is_some() {
                12
            } else {
                6
            });
            encode_scalar_type(bytes, *scalar_type);
            if let Some(restriction) = &declaration.scalar_restriction {
                encode_scalar_restriction(bytes, restriction);
            }
        }
        StructuralTypeShape::AtomicCell(cell) => {
            bytes.push(16);
            encode_scalar_restriction(bytes, &(*cell).into());
        }
        StructuralTypeShape::ByteSequence(carrier) => {
            bytes.push(1);
            encode_byte_sequence_carrier(bytes, *carrier);
        }
        StructuralTypeShape::ElementView { element, access } => {
            bytes.push(8);
            crate::codec_bytes::push_encoded(bytes, element.get().to_le_bytes());
            bytes.push(u8::from(access.is_some()));
            if let Some(access) = access {
                encode_access(bytes, *access);
            }
        }
        StructuralTypeShape::Record { fields, storage } => {
            match storage {
                terminal_psi::StructuralRecordStorage::AccessView(storage) => {
                    bytes.push(14);
                    crate::codec_bytes::push_encoded(bytes, storage.byte_size.to_le_bytes());
                    crate::codec_bytes::push_encoded(bytes, storage.byte_alignment.to_le_bytes());
                }
                terminal_psi::StructuralRecordStorage::Accessor(storage) => {
                    bytes.push(15);
                    crate::codec_bytes::push_encoded(bytes, storage.byte_size.to_le_bytes());
                    crate::codec_bytes::push_encoded(bytes, storage.byte_alignment.to_le_bytes());
                }
                terminal_psi::StructuralRecordStorage::Packed => bytes.push(2),
                terminal_psi::StructuralRecordStorage::Authored(storage) => {
                    bytes.push(10);
                    crate::codec_bytes::push_encoded(bytes, storage.byte_size.to_le_bytes());
                    crate::codec_bytes::push_encoded(bytes, storage.byte_alignment.to_le_bytes());
                }
                terminal_psi::StructuralRecordStorage::TargetLayout(application) => {
                    bytes.push(13);
                    crate::codec_bytes::push_encoded(bytes, application.0.to_le_bytes());
                }
            }
            encode_structural_fields(bytes, fields);
            if matches!(
                storage,
                terminal_psi::StructuralRecordStorage::Authored(_)
                    | terminal_psi::StructuralRecordStorage::AccessView(_)
                    | terminal_psi::StructuralRecordStorage::Accessor(_)
            ) {
                for field in fields {
                    encode_authored_field_storage(bytes, field.storage.as_ref());
                }
            }
        }
        StructuralTypeShape::FixedArray { element, length } => {
            bytes.push(3);
            crate::codec_bytes::push_encoded(bytes, element.get().to_le_bytes());
            match length {
                terminal_psi::ArrayExtent::Parameter { owner, value } => {
                    bytes.push(2);
                    crate::codec_bytes::push_encoded(bytes, owner.get().to_le_bytes());
                    crate::codec_bytes::push_encoded(bytes, value.get().to_le_bytes());
                }
                terminal_psi::ArrayExtent::Literal(length) => {
                    bytes.push(0);
                    crate::codec_bytes::push_encoded(bytes, length.to_le_bytes());
                }
                terminal_psi::ArrayExtent::Application(application) => {
                    bytes.push(1);
                    crate::codec_bytes::push_encoded(bytes, application.get().to_le_bytes());
                }
            }
        }
        StructuralTypeShape::Sum { cases } => {
            bytes.push(4);
            encode_len(bytes, cases.len());
            for case in cases {
                crate::codec_bytes::push_encoded(bytes, case.id.get().to_le_bytes());
                bytes.extend_from_slice(&case.identity.0.to_le_bytes());
                bytes.extend_from_slice(&case.declaration_identity.0.to_le_bytes());
                encode_structural_fields(bytes, &case.fields);
            }
        }
        StructuralTypeShape::Mixed { fields, cases }
        | StructuralTypeShape::TargetSum { fields, cases, .. } => {
            if let StructuralTypeShape::TargetSum { storage, .. } = &declaration.shape {
                bytes.push(22);
                storage.encode_identity(bytes);
            } else {
                bytes.push(5);
            }
            encode_structural_fields(bytes, fields);
            encode_len(bytes, cases.len());
            for case in cases {
                crate::codec_bytes::push_encoded(bytes, case.id.get().to_le_bytes());
                bytes.extend_from_slice(&case.identity.0.to_le_bytes());
                bytes.extend_from_slice(&case.declaration_identity.0.to_le_bytes());
                encode_structural_fields(bytes, &case.fields);
            }
            if matches!(declaration.shape, StructuralTypeShape::TargetSum { .. }) {
                for field in fields
                    .iter()
                    .chain(cases.iter().flat_map(|case| &case.fields))
                {
                    encode_authored_field_storage(bytes, field.storage.as_ref());
                }
            }
        }
    }
}

pub fn encode_authored_field_storage(
    bytes: &mut Vec<u8>,
    storage: Option<&semantic_vocabulary::AuthoredFieldStorage>,
) {
    use semantic_vocabulary::AuthoredFieldStorage;
    match storage {
        None => bytes.push(0),
        Some(AuthoredFieldStorage::Scalar {
            byte_offset,
            stored_scalar,
        }) => {
            bytes.push(if stored_scalar.is_some() { 2 } else { 1 });
            crate::codec_bytes::push_encoded(bytes, byte_offset.to_le_bytes());
            if let Some(scalar) = stored_scalar {
                encode_scalar_type(bytes, *scalar);
            }
        }
        Some(AuthoredFieldStorage::Repeated {
            byte_offset,
            element_stride,
        }) => {
            bytes.push(3);
            crate::codec_bytes::push_encoded(bytes, byte_offset.to_le_bytes());
            crate::codec_bytes::push_encoded(bytes, element_stride.to_le_bytes());
        }
        Some(AuthoredFieldStorage::Direct { byte_offset }) => {
            bytes.push(4);
            crate::codec_bytes::push_encoded(bytes, byte_offset.to_le_bytes());
        }
        Some(AuthoredFieldStorage::Fragmented(recipe)) => {
            bytes.push(6);
            encode_len(bytes, recipe.fragments().len());
            for fragment in recipe.fragments() {
                crate::codec_bytes::push_encoded(
                    bytes,
                    fragment.container_byte_offset.to_le_bytes(),
                );
                crate::codec_bytes::push_encoded(
                    bytes,
                    fragment.container_width_bits.to_le_bytes(),
                );
                crate::codec_bytes::push_encoded(bytes, fragment.destination_lsb.to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, fragment.source_lsb.to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, fragment.width.to_le_bytes());
            }
        }
    }
}

pub fn encode_structural_fields(bytes: &mut Vec<u8>, fields: &[StructuralFieldDeclaration]) {
    encode_len(bytes, fields.len());
    for field in fields {
        crate::codec_bytes::push_encoded(bytes, field.id.get().to_le_bytes());
        bytes.extend_from_slice(&field.identity.0.to_le_bytes());
        bytes.extend_from_slice(&field.declaration_identity.0.to_le_bytes());
        bytes.push(u8::from(field.inline_carrier.is_some()));
        if let Some(carrier) = field.inline_carrier {
            bytes.extend_from_slice(&carrier.get().to_le_bytes());
        }
        bytes.push(match field.relevance {
            BindingRelevance::Relevant => 1,
            BindingRelevance::Erased => 2,
        });
        encode_scalar_restriction(bytes, &field.field_type);
    }
}

pub fn encode_byte_sequence_carrier(bytes: &mut Vec<u8>, carrier: ByteSequenceCarrier) {
    match carrier {
        ByteSequenceCarrier::BorrowedView { .. } => bytes.push(1),
        ByteSequenceCarrier::BoundedView { access, capacity } => {
            bytes.push(3);
            bytes.push(match access {
                Some(access) => match access {
                    StructuralAccess::Owned => 1,
                    StructuralAccess::SharedBorrow => 2,
                    StructuralAccess::MutableBorrow => 3,
                    StructuralAccess::WriteOnlyBorrow => 4,
                },
                None => 0,
            });
            crate::codec_bytes::push_encoded(bytes, capacity.to_le_bytes());
        }
        ByteSequenceCarrier::BoundedOwned { capacity } => {
            bytes.push(2);
            crate::codec_bytes::push_encoded(bytes, capacity.to_le_bytes());
        }
    }
}

pub fn encode_multiplicity(bytes: &mut Vec<u8>, multiplicity: StructuralMultiplicity) {
    bytes.push(match multiplicity {
        StructuralMultiplicity::Unrestricted => 1,
        StructuralMultiplicity::Affine => 2,
        StructuralMultiplicity::Linear => 3,
    });
}

pub fn encode_access(bytes: &mut Vec<u8>, access: StructuralAccess) {
    bytes.push(match access {
        StructuralAccess::Owned => 1,
        StructuralAccess::SharedBorrow => 2,
        StructuralAccess::MutableBorrow => 3,
        StructuralAccess::WriteOnlyBorrow => 4,
    });
}

pub fn encode_string(bytes: &mut Vec<u8>, value: &str) {
    encode_len(bytes, value.len());
    bytes.extend_from_slice(value.as_bytes());
}

pub fn encode_record_initializers(
    bytes: &mut Vec<u8>,
    fields: &[terminal_psi::RecordFieldInitializer],
) {
    encode_len(bytes, fields.len());
    for field in fields {
        crate::codec_bytes::push_encoded(bytes, field.field.get().to_le_bytes());
        match &field.value {
            terminal_psi::RecordFieldValue::Uninitialized => bytes.push(2),
            terminal_psi::RecordFieldValue::PendingScalar { value } => {
                bytes.push(3);
                crate::codec_bytes::push_encoded(bytes, value.get().to_le_bytes());
            }
            terminal_psi::RecordFieldValue::Scalar {
                value,
                range_obligation,
            } => {
                bytes.push(0);
                crate::codec_bytes::push_encoded(bytes, value.get().to_le_bytes());
                wire::codec_bytes::encode_option_u64(bytes, range_obligation.map(|id| id.get()));
            }
            terminal_psi::RecordFieldValue::Structural(argument) => {
                bytes.push(1);
                encode_structural_argument(bytes, argument);
            }
        }
    }
}

fn encode_scalar_restriction(bytes: &mut Vec<u8>, field_type: &StructuralFieldType) {
    match field_type {
        StructuralFieldType::RefinedScalar(refinement) => {
            bytes.push(9);
            // A refinement is its carrier and its predicate, each bound by its
            // canonical encoding.
            super::encode_scalar_type(bytes, refinement.carrier());
            let predicate =
                psi_declaration_encoding::terms::proposition::canonical_proposition_order_key(
                    refinement.predicate(),
                )
                .expect("canonical refinement predicate");
            encode_len(bytes, predicate.len());
            bytes.extend_from_slice(&predicate);
        }
        StructuralFieldType::AtomicBoundedInteger(bounds) => {
            bytes.push(10);
            encode_integer_type(bytes, bounds.integer_type());
            encode_integer(bytes, bounds.minimum());
            encode_integer(bytes, bounds.maximum());
        }
        StructuralFieldType::Atomic(scalar) => {
            bytes.push(8);
            encode_scalar_type(bytes, *scalar);
        }
        StructuralFieldType::BoundedInteger(bounds) => {
            bytes.push(6);
            encode_integer_type(bytes, bounds.integer_type());
            encode_integer(bytes, bounds.minimum());
            encode_integer(bytes, bounds.maximum());
        }
        StructuralFieldType::Scalar(scalar) => {
            bytes.push(1);
            encode_scalar_type(bytes, *scalar);
        }
        StructuralFieldType::IeeeFloat(format) => {
            bytes.push(2);
            bytes.push(match format {
                IeeeFloatFormat::Binary32 => 1,
                IeeeFloatFormat::Binary64 => 2,
            });
        }
        StructuralFieldType::PredicateByteSequence {
            carrier,
            predicates,
        } => {
            bytes.push(7);
            encode_byte_sequence_carrier(bytes, *carrier);
            bytes.push(predicates.bits());
        }
        StructuralFieldType::ByteSequence(carrier) => {
            bytes.push(3);
            encode_byte_sequence_carrier(bytes, *carrier);
        }
        StructuralFieldType::Structural(structural_type) => {
            bytes.push(4);
            crate::codec_bytes::push_encoded(bytes, structural_type.get().to_le_bytes());
        }
        StructuralFieldType::Erased { type_identity, .. } => {
            bytes.push(5);
            bytes.extend_from_slice(&type_identity.0.to_le_bytes());
        }
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
#[test]
fn nominal_cleanup_selection_changes_structural_type_identity() {
    let mut encodings = Vec::new();
    for selection in [None, Some((2, 3)), Some((4, 3)), Some((2, 5))] {
        let declaration = StructuralTypeDeclaration {
            requires: Vec::new(),
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: selection.map(|(identity, machine)| {
                terminal_psi::NominalCleanupSelection {
                    declaration: terminal_psi::NominalDeclarationIdentity::new(
                        terminal_psi::TerminalIdentityIndex(identity),
                    ),
                    cleanup_machine: semantic_vocabulary::MachineId::new(machine).unwrap(),
                }
            }),
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            scalar_restriction: None,
            id: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
            identity: terminal_psi::TerminalIdentityIndex(1),
            declaration_identity: terminal_psi::TerminalIdentityIndex(1),
            shape: StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: terminal_psi::StructuralRecordStorage::Packed,
            },
        };
        let mut bytes = Vec::new();
        encode_structural_type(&mut bytes, &declaration);
        assert!(!encodings.contains(&bytes));
        encodings.push(bytes);
    }
}
