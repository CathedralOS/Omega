// Canonical encoding for `PackagePolicyCallingPlan` records and their
// receipt-free semantic children.
//
// We serialize each calling plan's declaration ABI identity, boundary and
// requirement arguments, shape graph, semantic-to-native parameter mapping,
// callback tables (delegated to `callbacks`), opaque representation uses, and
// physical calling details through a single `Encoder`. Semantic parameter and
// result types use `type_identity_in_scope` with `application.lifetime_scope()`
// so schema-scoped lifetime binders are validated against the exact enclosing
// declaration telescope.

// Scope boundary: this module only encodes already-planned calling records.
// The shared opaque-representation field sequence lives in
// `representation::encode_opaque_representation_fields!` so representation
// policies and calling opaque uses cannot drift in field order or tags.

mod callbacks;

use super::encoder::{Encoder, encode_canonical_component};
pub(super) use super::type_identity;
use crate::encoding::encode::declarations::{
    encode_boundary_shape_graph, encode_opaque_occurrence, encode_representation_target,
};
use crate::encoding::encode::public_api::type_parameter as encode_type_parameter;
use crate::encoding::encode::representation::encode_opaque_representation_fields;
use crate::encoding::encode::values::conformance_policy;
use crate::encoding::encode::values::encode_physical;
use crate::encoding::encode::values::identity::{encode_nominal, encode_selection_owner};
use crate::encoding::{CALLING_POLICY_MAGIC, PackageReviewEncodingError};
use crate::record::{
    PackagePolicyCallingOpaqueUse, PackagePolicyCallingPlan, PackagePolicyNativeParameterOrigin,
    PackageReviewOpaqueRepresentationApplicationOrigin,
    PackageReviewOpaqueRepresentationCopyDisposition,
    PackageReviewOpaqueRepresentationLifecycleDisposition,
};

fn ordinal(encoder: &mut Encoder, ordinal: &u32) -> Result<(), PackageReviewEncodingError> {
    encoder.u32_field("ordinal", *ordinal)?;
    Ok(())
}

// Canonical encoding for calling-policy applications and declaration ABIs.

impl PackagePolicyCallingPlan {
    encode_canonical_component!(CALLING_POLICY_MAGIC, encode_application);
}

pub(crate) fn encode_application(
    encoder: &mut Encoder,
    application: &PackagePolicyCallingPlan,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field_by("declaration_abi", &application.abi, encode_declaration_abi)?;
    encoder.field_by(
        "boundary_trait",
        &application.boundary_trait,
        encode_nominal,
    )?;
    encoder.field("boundary_arguments", |encoder| {
        encoder.sequence(&application.boundary_arguments, type_identity)
    })?;
    encoder.u32_field(
        "boundary_lifetime_parameter_count",
        application.boundary_lifetime_parameter_count,
    )?;
    encoder.field("boundary_lifetime_arguments", |encoder| {
        encoder.sequence(
            &application.boundary_lifetime_arguments,
            |encoder, ordinal| {
                encoder.u32(*ordinal);
                Ok(())
            },
        )
    })?;
    encoder.u32_field(
        "application_lifetime_parameter_count",
        application.application_lifetime_parameter_count,
    )?;
    encoder.field_by("requirement", &application.requirement, encode_nominal)?;
    encoder.field_by(
        "requirement_trait",
        &application.requirement_trait,
        encode_nominal,
    )?;
    encoder.field("requirement_arguments", |encoder| {
        encoder.sequence(&application.requirement_arguments, type_identity)
    })?;
    encoder.field("requirement_lifetime_arguments", |encoder| {
        encoder.sequence(&application.requirement_lifetime_arguments, ordinal)
    })?;
    encoder.u32_field(
        "requirement_lifetime_parameter_count",
        application.requirement_lifetime_parameter_count,
    )?;
    encoder.field("static_parameters", |encoder| {
        encoder.sequence(&application.static_parameters, encode_type_parameter)
    })?;
    encoder.field_by("target", application.target, encode_representation_target)?;
    encoder.field_by(
        "shape_graph",
        &application.shape_graph,
        encode_boundary_shape_graph,
    )?;
    let (_, lifetime_count) = application
        .lifetime_scope()
        .map_err(PackageReviewEncodingError::new)?;
    let signature_type = |encoder: &mut Encoder, identity: &_| {
        super::type_identity_in_scope(encoder, identity, Some(lifetime_count as usize))
    };
    encoder.field("semantic_parameters", |encoder| {
        encoder.sequence(&application.semantic_parameters, |encoder, parameter| {
            encoder.field("name", |encoder| encoder.string(&parameter.name))?;
            encoder.field_by("value_type", &parameter.value_type, signature_type)?;
            encoder.boolean_field("is_mutable", parameter.is_mutable)?;
            encoder.boolean_field("is_const", parameter.is_const)?;
            encoder.u16_field("shape_root", parameter.shape_root)?;
            Ok(())
        })
    })?;
    encoder.option_field(
        "semantic_result",
        application.semantic_result.as_ref(),
        signature_type,
    )?;
    encoder.option_field(
        "dispatch_only_formal",
        application.dispatch_only_formal.as_ref(),
        |encoder, ordinal| {
            encoder.u32(*ordinal);
            Ok(())
        },
    )?;
    encoder.field("native_parameters", |encoder| {
        encoder.sequence(&application.native_parameters, |encoder, parameter| {
            encoder.field("name", |encoder| encoder.string(&parameter.name))?;
            encoder.field("origin", |encoder| {
                match parameter.origin {
                    PackagePolicyNativeParameterOrigin::SemanticFormal {
                        formal_ordinal,
                        shape_root,
                    } => {
                        encoder.tag("semantic_formal", 0);
                        encoder.u32_field("formal_ordinal", formal_ordinal)?;
                        encoder.u16_field("shape_root", shape_root)?;
                    }
                    PackagePolicyNativeParameterOrigin::PrivateCallback {
                        binder_index,
                        byte_size,
                        alignment,
                    } => {
                        encoder.tag("private_callback", 1);
                        encoder.u32_field("binder_index", binder_index)?;
                        encoder.u16_field("byte_size", byte_size)?;
                        encoder.u16_field("alignment", alignment)?;
                    }
                };
                Ok(())
            })?;
            Ok(())
        })
    })?;
    encoder.field_by("callbacks", &application.callbacks, callbacks::encode)?;
    encoder.sequence_field("opaque_uses", &application.opaque_uses, encode)?;
    encoder.field_by("physical", &application.physical, encode_physical)
}

pub(crate) fn encode_declaration_abi(
    encoder: &mut Encoder,
    abi: &semantic_vocabulary::CallingAbiIdentity,
) -> Result<(), PackageReviewEncodingError> {
    encoder.u64_field("coordinate", abi.id().get())?;
    encoder.string_field("requirement", &abi.requirement_identity)?;
    encoder.string_field("declaring_application", &abi.declaring_application)?;
    encoder.sequence_field("operands", &abi.operands, |encoder, operand| {
        encoder.u32_field("ordinal", operand.ordinal)?;
        encoder.byte_field("kind", operand.kind as u8)?;
        encoder.string_field("identity", &operand.identity)
    })
}

// Canonical encoding for opaque representation uses within a calling-policy application.

fn encode(
    encoder: &mut Encoder,
    use_: &PackagePolicyCallingOpaqueUse,
) -> Result<(), PackageReviewEncodingError> {
    encode_opaque_representation_fields!(
        encoder,
        use_,
        "calling policy has unresolved selection ownership"
    )?;
    encoder.sequence_field("occurrences", &use_.occurrences, encode_opaque_occurrence)
}
