// Encodes shared callable shapes, behavior tails, type parameters, machine
// contracts, and formal parameters for `public_api` and peer encoders.

use super::super::{
    callable_policy::{crash_route, termination},
    declarations::{encode_data_properties, encode_type_identity},
    values::{
        contracts::encode_callable_contract, effects::encode_synchronous_invocation,
        identity::encode_nominal,
    },
};
use crate::encoding::PackageReviewEncodingError;
use crate::encoding::encode::public_api::Encoder;
use crate::encoding::encode::values::identity::encode_service;
use crate::record::PackagePolicyMachineParameterContract;
use crate::record::PackagePolicyTypeParameter;
use crate::record::PackagePolicyTypeParameterKind;
use crate::record::PackageReviewTypeIdentity;

macro_rules! encode_callable_shape {
    ($encoder:expr, $parameters:expr, $return_type:expr, $lifetimes:expr) => {
        ($encoder).field("parameters", |encoder| {
            encoder.sequence($parameters, |encoder, parameter| {
                formal(
                    encoder,
                    &parameter.name,
                    &parameter.type_identity,
                    parameter.is_const,
                    parameter.is_mutable,
                    $lifetimes,
                )
            })
        })?;
        ($encoder).field("return_type", |encoder| {
            encoder.option($return_type, |encoder, identity| {
                $crate::encoding::encode::type_identity_in_scope(
                    encoder,
                    identity,
                    Some($lifetimes),
                )
            })
        })?;
    };
}
pub(crate) use encode_callable_shape;

macro_rules! encode_callable_behavior_tail {
    (@ceiling $encoder:expr, $record:expr, $encoder_fn:ident) => {
        $encoder.sequence($record, $encoder_fn)
    };
    (@ceiling $encoder:expr, $record:expr, $encoder_fn:ident, optional) => {
        $encoder.option($record.as_ref(), |encoder, rows| encoder.sequence(rows, $encoder_fn))
    };
    ($encoder:expr, $record:ident $(, $optional:ident)?) => {{
        ($encoder).field("contracts", |encoder| {
            encoder.sequence(&$record.contracts, encode_callable_contract)
        })?;
        ($encoder).field("published_crash", |encoder| {
            encode_callable_behavior_tail!(@ceiling encoder, &$record.published_crash, crash_route $(, $optional)?)
        })?;
        ($encoder).field("service_reach", |encoder| {
            encode_callable_behavior_tail!(@ceiling encoder, &$record.service_reach, encode_service $(, $optional)?)
        })?;
        ($encoder).field("service_reach_is_installation_bound", |encoder| {
            encoder.boolean($record.service_reach_is_installation_bound);
            Ok(())
        })?;
        ($encoder).field("synchronous_invocations", |encoder| {
            encoder.sequence(
                &$record.synchronous_invocations,
                encode_synchronous_invocation,
            )
        })?;
        ($encoder).field("suspends", |encoder| {
            encoder.boolean($record.suspends);
            Ok(())
        })?;
        ($encoder).field("blocks", |encoder| {
            encoder.boolean($record.blocks);
            Ok(())
        })?;
        ($encoder).field("termination", |encoder| {
            termination(encoder, &$record.termination)
        })
    }};
}
pub(in crate::encoding) use encode_callable_behavior_tail;

// @Volatile: variant tags are non-contiguous in match order (`Implementation = 5`,
// `Value = 4`) to stay wire-compatible with existing baselines and `decode`.
pub(in crate::encoding::encode) fn type_parameter(
    encoder: &mut Encoder,
    parameter: &PackagePolicyTypeParameter,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field("kind", |encoder| {
        match &parameter.kind {
            PackagePolicyTypeParameterKind::Type => encoder.tag("type", 0),
            PackagePolicyTypeParameterKind::Implementation => encoder.tag("implementation", 5),
            PackagePolicyTypeParameterKind::Const(value) => {
                encoder.tag("const", 1);
                encoder.field_by("type_identity", value, encode_type_identity)?;
            }
            PackagePolicyTypeParameterKind::Value(value) => {
                encoder.tag("value", 4);
                encoder.field_by("type_identity", value, encode_type_identity)?;
            }
            PackagePolicyTypeParameterKind::Machine(value) => {
                encoder.tag("machine", 2);
                encoder.field("contract", |encoder| machine_contract(encoder, value))?;
            }
            PackagePolicyTypeParameterKind::Proposition(value) => {
                encoder.tag("proposition", 3);
                encoder.field("parameters", |encoder| {
                    encoder.sequence(&value.parameters, |encoder, parameter| {
                        encoder.field_by(
                            "type_identity",
                            &parameter.type_identity,
                            encode_type_identity,
                        )?;
                        encoder.boolean_field("is_const", parameter.is_const)?;
                        encoder.boolean_field("is_mutable", parameter.is_mutable)?;
                        Ok(())
                    })
                })?;
            }
        };
        Ok(())
    })?;
    encoder.field_by("bounds", parameter.bounds, encode_data_properties)?;
    Ok(())
}

// Guarded by `encoder.nested` because `Structural` machine contracts contain
// `type_parameters` that can recursively embed further `Machine` contracts.
pub(in crate::encoding) fn machine_contract(
    encoder: &mut Encoder,
    contract: &PackagePolicyMachineParameterContract,
) -> Result<(), PackageReviewEncodingError> {
    encoder.nested(|encoder| match contract {
        PackagePolicyMachineParameterContract::Structural(signature) => {
            encoder.tag("structural", 0);
            encoder.usize_field(
                "lifetime_parameter_count",
                signature.lifetime_parameter_count,
            )?;
            encoder.field("type_parameters", |encoder| {
                encoder.sequence(&signature.type_parameters, type_parameter)
            })?;
            encoder.sequence_field(
                "conformance_bounds",
                &signature.conformance_bounds,
                super::super::declarations::encode_conformance_bound,
            )?;
            encode_callable_shape!(
                encoder,
                &signature.parameters,
                signature.return_type.as_ref(),
                signature.lifetime_parameter_count
            );
            encode_callable_behavior_tail!(encoder, signature, optional)
        }
        PackagePolicyMachineParameterContract::Nominal {
            trait_identity,
            requirement_identity,
            trait_arguments,
        } => {
            encoder.tag("nominal", 1);
            encoder.field_by("trait_identity", trait_identity, encode_nominal)?;
            encoder.field_by("requirement_identity", requirement_identity, encode_nominal)?;
            encoder.sequence_field("trait_arguments", trait_arguments, encode_type_identity)
        }
        PackagePolicyMachineParameterContract::RequirementIdentity => {
            encoder.tag("requirement_identity", 2);
            Ok(())
        }
    })
}

pub(in crate::encoding) fn formal(
    encoder: &mut Encoder,
    name: &str,
    value: &PackageReviewTypeIdentity,
    is_const: bool,
    is_mutable: bool,
    lifetimes: usize,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field("name", |encoder| encoder.string(name))?;
    encoder.field_by("type_identity", value, |encoder, identity| {
        super::super::type_identity_in_scope(encoder, identity, Some(lifetimes))
    })?;
    encoder.boolean_field("is_const", is_const)?;
    encoder.boolean_field("is_mutable", is_mutable)?;
    Ok(())
}
