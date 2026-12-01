// Canonical encoding for proposition shapes, constant shapes, operator coordinates, and evidence interfaces.
// Equal scalar layout answers on `u8` (`size` and `alignment` both equal 1) must retain distinct public dependencies in target-dependent constant shapes.

use super::super::declarations::{encode_data_properties, encode_type_identity};
use super::super::encoder::Encoder;
use crate::encoding::PackageReviewEncodingError;
use crate::record::{
    PackageReviewConstMeaning, PackageReviewConstShape, PackageReviewEvidenceInterface,
    PackageReviewOperatorCoordinate, PackageReviewPropositionBinder,
    PackageReviewPropositionBinderKind, PackageReviewPropositionShape,
    PackageReviewPublicPropositionBody,
};

use super::contracts::encode_contract_fact;
use super::identity::encode_nominal;
use language_core::OperatorSpelling;

pub(crate) fn encode_proposition_shape(
    encoder: &mut Encoder,
    shape: &PackageReviewPropositionShape,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field_by("identity", &shape.identity, encode_nominal)?;
    encoder.sequence_field("binders", &shape.binders, encode_proposition_binder)?;
    encoder.field("parameter_types", |encoder| {
        encoder.sequence(&shape.parameter_types, encode_type_identity)
    })?;
    encoder.field("body", |encoder| {
        match &shape.body {
            PackageReviewPublicPropositionBody::Primitive => encoder.tag("primitive", 0),
            PackageReviewPublicPropositionBody::Witness(interface) => {
                encoder.tag("witness", 1);
                encoder.field_by("interface", interface, encode_evidence_interface)?;
            }
            PackageReviewPublicPropositionBody::Transparent(expansion) => {
                encoder.tag("transparent", 2);
                encoder.field_by("expansion", expansion, encode_contract_fact)?;
            }
        };
        Ok(())
    })?;
    Ok(())
}

pub(crate) fn encode_const_shape(
    encoder: &mut Encoder,
    shape: &PackageReviewConstShape,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field_by("identity", &shape.identity, encode_nominal)?;
    encoder.field_by("declared_type", &shape.declared_type, encode_type_identity)?;
    encoder.field_by("meaning", &shape.meaning, encode_const_meaning)
}

pub(super) fn encode_const_meaning(
    encoder: &mut Encoder,
    meaning: &PackageReviewConstMeaning,
) -> Result<(), PackageReviewEncodingError> {
    match meaning {
        PackageReviewConstMeaning::Evaluated(value) => {
            encoder.tag("evaluated", 0);
            encoder.string_field("canonical_value_encoding", value)
        }
        PackageReviewConstMeaning::TargetDependent(initializer) => {
            encoder.tag("target_dependent", 1);
            encoder.field_by(
                "initializer",
                initializer,
                super::expressions::encode_contract_expression,
            )
        }
    }
}

pub(crate) fn encode_operator_coordinate(
    encoder: &mut Encoder,
    coordinate: &PackageReviewOperatorCoordinate,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field_by("identity", &coordinate.identity, encode_nominal)?;
    encoder.string_field("parameter_dispatch", &coordinate.parameter_dispatch)?;
    encoder.string_field("result_dispatch", &coordinate.result_dispatch)
}

pub(crate) const fn operator_spelling_tag(spelling: OperatorSpelling) -> u8 {
    match spelling {
        OperatorSpelling::Add => 0,
        OperatorSpelling::Subtract => 1,
        OperatorSpelling::Multiply => 2,
        OperatorSpelling::Divide => 3,
        OperatorSpelling::Modulo => 4,
        OperatorSpelling::Equal => 5,
        OperatorSpelling::NotEqual => 6,
        OperatorSpelling::Less => 7,
        OperatorSpelling::LessEqual => 8,
        OperatorSpelling::Greater => 9,
        OperatorSpelling::GreaterEqual => 10,
        OperatorSpelling::Index => 11,
        OperatorSpelling::Range => 12,
        OperatorSpelling::BitAnd => 13,
        OperatorSpelling::BitOr => 14,
        OperatorSpelling::BitXor => 15,
        OperatorSpelling::BitNot => 16,
        OperatorSpelling::ShiftLeft => 17,
        OperatorSpelling::ShiftRight => 18,
    }
}

pub(crate) const fn operator_spelling_name(spelling: OperatorSpelling) -> &'static str {
    match spelling {
        OperatorSpelling::Add => "add",
        OperatorSpelling::Subtract => "subtract",
        OperatorSpelling::Multiply => "multiply",
        OperatorSpelling::Divide => "divide",
        OperatorSpelling::Modulo => "modulo",
        OperatorSpelling::Equal => "equal",
        OperatorSpelling::NotEqual => "not_equal",
        OperatorSpelling::Less => "less",
        OperatorSpelling::LessEqual => "less_equal",
        OperatorSpelling::Greater => "greater",
        OperatorSpelling::GreaterEqual => "greater_equal",
        OperatorSpelling::Index => "index",
        OperatorSpelling::Range => "range",
        OperatorSpelling::BitAnd => "bit_and",
        OperatorSpelling::BitOr => "bit_or",
        OperatorSpelling::BitXor => "bit_xor",
        OperatorSpelling::BitNot => "bit_not",
        OperatorSpelling::ShiftLeft => "shift_left",
        OperatorSpelling::ShiftRight => "shift_right",
    }
}

pub(crate) fn encode_proposition_binder(
    encoder: &mut Encoder,
    binder: &PackageReviewPropositionBinder,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field("kind", |encoder| {
        match &binder.kind {
            PackageReviewPropositionBinderKind::Type => encoder.tag("type", 0),
            PackageReviewPropositionBinderKind::Const(type_identity) => {
                encoder.tag("const", 1);
                encoder.field_by("type_identity", type_identity, encode_type_identity)?;
            }
            PackageReviewPropositionBinderKind::Machine => encoder.tag("machine", 2),
        };
        Ok(())
    })?;
    encoder.field_by("bounds", binder.bounds, encode_data_properties)?;
    Ok(())
}

pub(crate) fn encode_evidence_interface(
    encoder: &mut Encoder,
    interface: &PackageReviewEvidenceInterface,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field_by("trait_identity", &interface.trait_identity, encode_nominal)?;
    encoder.field("lifetime_arguments", |encoder| {
        encoder.sequence(&interface.lifetime_arguments, |encoder, argument| {
            encoder.u32_field("argument", *argument)?;
            Ok(())
        })
    })?;
    encoder.sequence_field("arguments", &interface.arguments, encode_type_identity)?;
    encoder.field("requirements", |encoder| {
        encoder.sequence(&interface.requirements, |encoder, requirement| {
            encoder.field_by(
                "declaring_trait",
                &requirement.declaring_trait,
                encode_nominal,
            )?;
            encoder.field("declaring_trait_lifetime_arguments", |encoder| {
                encoder.sequence(
                    &requirement.declaring_trait_lifetime_arguments,
                    |encoder, argument| {
                        encoder.u32_field("argument", *argument)?;
                        Ok(())
                    },
                )
            })?;
            encoder.field("declaring_trait_arguments", |encoder| {
                encoder.sequence(&requirement.declaring_trait_arguments, encode_type_identity)
            })?;
            encoder.field_by("requirement", &requirement.requirement, encode_nominal)
        })
    })
}

#[cfg(test)]
mod constant_meaning_tests {
    use super::*;
    use crate::record::{
        PackageReviewContractExpression as Expression, PackageReviewLayoutQueryKind,
        PackageReviewNominalIdentity, PackageReviewNominalOwner, PackageReviewTypeIdentity,
    };

    fn encoded(meaning: PackageReviewConstMeaning) -> Vec<u8> {
        let identity = PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(
                semantic_vocabulary::PackageKeyIdentity::from_digest([1; 32]).unwrap(),
            ),
            path: "OBSERVED_SIZE".to_owned(),
        };
        let shape = PackageReviewConstShape {
            identity,
            declared_type: PackageReviewTypeIdentity {
                canonical: "named(name(u64))".to_owned(),
            },
            meaning,
        };
        let mut encoder = Encoder::bounded(4096);
        encode_const_shape(&mut encoder, &shape).unwrap();
        encoder.finish().unwrap()
    }

    #[test]
    fn equal_scalar_layout_answers_keep_distinct_public_dependencies() {
        let query = |kind, operand: &str| {
            PackageReviewConstMeaning::TargetDependent(Expression::LayoutQuery {
                kind,
                operand: PackageReviewTypeIdentity {
                    canonical: operand.to_owned(),
                },
            })
        };
        let size = encoded(query(PackageReviewLayoutQueryKind::Size, "named(name(u8))"));
        let alignment = encoded(query(
            PackageReviewLayoutQueryKind::Alignment,
            "named(name(u8))",
        ));
        let other_operand = encoded(query(
            PackageReviewLayoutQueryKind::Size,
            "named(name(u16))",
        ));
        let ground = encoded(PackageReviewConstMeaning::Evaluated("1".to_owned()));
        assert_ne!(size, alignment);
        assert_ne!(size, other_operand);
        assert_ne!(size, ground);
        assert_eq!(
            ground,
            encoded(PackageReviewConstMeaning::Evaluated("1".to_owned()))
        );
        assert_ne!(
            ground,
            encoded(PackageReviewConstMeaning::Evaluated(
                "semantic-nan:f64".to_owned()
            ))
        );
    }

    #[test]
    fn constant_alias_retains_the_exact_nominal_dependency() {
        let alias = |path: &str| {
            PackageReviewConstMeaning::TargetDependent(Expression::Nominal(
                PackageReviewNominalIdentity {
                    owner: PackageReviewNominalOwner::Package(
                        semantic_vocabulary::PackageKeyIdentity::from_digest([1; 32]).unwrap(),
                    ),
                    path: path.to_owned(),
                },
            ))
        };
        assert_ne!(encoded(alias("RAW_SIZE")), encoded(alias("OTHER_SIZE")));
        assert_ne!(
            encoded(alias("RAW_SIZE")),
            encoded(PackageReviewConstMeaning::Evaluated("1".to_owned()))
        );
    }
}
