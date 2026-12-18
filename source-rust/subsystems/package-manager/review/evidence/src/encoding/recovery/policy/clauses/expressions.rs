// Support module recovering structural contract expressions, match patterns, evidence arguments, and static arguments without granting proof or invocation authority.

use super::Error;
use super::identity::{nominal, operator_coordinate, type_identity};
use super::reader::Reader;
use crate::record::{
    PackageReviewArithmeticDomain, PackageReviewAtomicLoadOrdering,
    PackageReviewByteSequencePredicate, PackageReviewCastForm, PackageReviewConstructorField,
    PackageReviewContractBinaryOperator, PackageReviewContractCallTarget,
    PackageReviewContractEvidenceArgument, PackageReviewContractEvidenceTerm,
    PackageReviewContractExpression, PackageReviewContractKind,
    PackageReviewContractOperatorMeaning, PackageReviewContractStaticArgument,
    PackageReviewContractUnaryOperator, PackageReviewFloatLiteral, PackageReviewMatchArm,
    PackageReviewMatchField, PackageReviewMatchFieldAction, PackageReviewMatchPattern,
    PackageReviewReferenceAccess,
};
use symbols::BuiltinFunction;

// @Volatile: numeric variant tags are wire-committed and must stay in sync with `encode/values/expressions.rs`.
// We enter `reader.nested` on recursive expressions, match patterns, and static arguments to enforce `maximum_depth`.
pub(in crate::encoding::recovery) fn expression(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewContractExpression, Error> {
    reader.nested(|reader| {
        use PackageReviewContractExpression as Expression;
        Ok(super::tag!(reader => {
            0 => Expression::Boolean(reader.boolean()?),
            1 => Expression::Integer(reader.string()?),
            2 => Expression::Parameter(reader.u32()?),
            3 => Expression::Result,
            4 => Expression::GenericBinder(reader.u32()?),
            5 => Expression::Nominal(nominal(reader)?),
            6 => Expression::Binary {
                meaning: operator_meaning(reader)?,
                operator: binary_operator(reader)?,
                left: reader.boxed(expression)?,
                right: reader.boxed(expression)?,
            },
            7 => Expression::Unary {
                operator: super::tag!(reader => {
                    0 => PackageReviewContractUnaryOperator::BitwiseNot,
                    1 => PackageReviewContractUnaryOperator::LogicalNot,
                    2 => PackageReviewContractUnaryOperator::Dereference,
                }),
                operand: reader.boxed(expression)?,
            },
            8 => Expression::Member {
                receiver: reader.boxed(expression)?,
                member: nominal(reader)?,
                case_variant: reader.option(nominal)?,
            },
            9 => Expression::Cast {
                value: reader.boxed(expression)?,
                target: type_identity(reader)?,
                arithmetic_domain: super::tag!(reader => {
                    0 => PackageReviewArithmeticDomain::Exact,
                    1 => PackageReviewArithmeticDomain::Wrapping,
                    2 => PackageReviewArithmeticDomain::Saturating,
                    3 => PackageReviewArithmeticDomain::Trapping,
                }),
                semantic_domain: reader.option(nominal)?,
                semantic_domain_arguments: reader.sequence(8, type_identity)?,
                form: super::tag!(reader => {
                    0 => PackageReviewCastForm::Value,
                    1 => PackageReviewCastForm::Recast(crate::record::PackageReviewReferenceAccess::Shared),
                    2 => PackageReviewCastForm::Recast(crate::record::PackageReviewReferenceAccess::Mutable),
                    3 => PackageReviewCastForm::Recast(crate::record::PackageReviewReferenceAccess::WriteOnly),
                    4 => PackageReviewCastForm::KeepDomain,
                    5 => PackageReviewCastForm::RemoveDomain,
                    6 => PackageReviewCastForm::AddDomain,
                }),
            },
            10 => Expression::DomainSubject,
            11 => Expression::Call {
                receiver: reader.option(|reader| reader.boxed(expression))?,
                target: call_target(reader)?,
                static_arguments: reader.sequence(1, static_argument)?,
                evidence_arguments: reader.sequence(96, evidence_argument)?,
                arguments: reader.sequence(1, expression)?,
            },
            12 => Expression::ByteSequence(reader.bytes()?),
            13 => Expression::ZeroValue(type_identity(reader)?),
            14 => Expression::Array(reader.sequence(1, expression)?),
            15 => Expression::Constructor {
                data: nominal(reader)?,
                case: reader.option(nominal)?,
                fields: reader.sequence(42, |reader| {
                    Ok(PackageReviewConstructorField {
                        field: nominal(reader)?,
                        value: expression(reader)?,
                    })
                })?,
            },
            16 => Expression::Indexed {
                meaning: operator_meaning(reader)?,
                collection: reader.boxed(expression)?,
                index: reader.boxed(expression)?,
            },
            17 => Expression::Range {
                start: reader.option(|reader| reader.boxed(expression))?,
                end: reader.option(|reader| reader.boxed(expression))?,
                end_inclusive: reader.boolean()?,
            },
            18 => Expression::CollectionLength {
                collection: reader.boxed(expression)?,
            },
            19 => Expression::Float(super::tag!(reader => {
                0 => PackageReviewFloatLiteral::F32(reader.u32()?),
                1 => PackageReviewFloatLiteral::F64(reader.u64()?),
            })),
            20 => Expression::Reference {
                access: super::tag!(reader => {
                    0 => PackageReviewReferenceAccess::Shared,
                    1 => PackageReviewReferenceAccess::Mutable,
                    2 => PackageReviewReferenceAccess::WriteOnly,
                }),
                target: reader.boxed(expression)?,
            },
            21 => {
                let ordering = super::tag!(reader => {
                    0 => PackageReviewAtomicLoadOrdering::NoOrdering,
                    1 => PackageReviewAtomicLoadOrdering::Receive,
                    2 => PackageReviewAtomicLoadOrdering::GlobalOrder,
                });
                Expression::AtomicLoad {
                    value: reader.boxed(expression)?,
                    ordering,
                }
            },
            22 => Expression::CaseMembership {
                subject: reader.boxed(expression)?,
                case: nominal(reader)?,
            },
            23 => Expression::CollectionCapacity {
                collection: reader.boxed(expression)?,
            },
            24 => Expression::Match {
                subjects: reader.sequence(1, expression)?,
                arms: reader.sequence(2, |reader| {
                    Ok(PackageReviewMatchArm {
                        patterns: reader.sequence(1, match_pattern)?,
                        guard: reader.option(expression)?,
                        value: expression(reader)?,
                    })
                })?,
            },
            25 => Expression::BuiltinTypeMember(super::tag!(reader => {
                0 => symbols::BuiltinTypeMember::AddressBound,
            })),
            26 => Expression::TypeEquality { left: type_identity(reader)?, right: type_identity(reader)?, negated: reader.boolean()? },
            28 => Expression::Constant {
                declared_type: type_identity(reader)?,
                meaning: reader.boxed(super::declarations::const_meaning)?,
            },
            27 => Expression::LayoutQuery {
                kind: super::tag!(reader => {
                    0 => crate::record::PackageReviewLayoutQueryKind::Size,
                    1 => crate::record::PackageReviewLayoutQueryKind::Alignment,
                }),
                operand: type_identity(reader)?,
            },
            30 => Expression::CallbackResultRelation {
                binder: reader.u32()?,
                arguments: reader.sequence(1, expression)?,
            },
            29 => Expression::SavedSubject {
                depth: reader.u32()?,
                case_component: reader.boolean()?,
                pattern_head: reader.option(nominal)?,
            },
        }))
    })
}

fn match_pattern(reader: &mut Reader<'_>) -> Result<PackageReviewMatchPattern, Error> {
    reader.nested(|reader| {
        Ok(super::tag!(reader => {
            0 => PackageReviewMatchPattern::Wildcard,
            1 => PackageReviewMatchPattern::Value(expression(reader)?),
            2 => PackageReviewMatchPattern::Destructure {
                head: reader.option(nominal)?,
                application_type: reader.option(type_identity)?,
                fields: reader.sequence(3, match_field)?,
                has_rest: reader.boolean()?,
                guard: reader.option(|reader| reader.boxed(expression))?,
            },
        }))
    })
}

fn match_field(reader: &mut Reader<'_>) -> Result<PackageReviewMatchField, Error> {
    Ok(PackageReviewMatchField {
        field: nominal(reader)?,
        case_component: reader.boolean()?,
        action: super::tag!(reader => {
            0 => PackageReviewMatchFieldAction::Bind,
            1 => PackageReviewMatchFieldAction::Equal(expression(reader)?),
            2 => PackageReviewMatchFieldAction::Waive,
        }),
    })
}

pub(in crate::encoding::recovery) fn operator_meaning(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewContractOperatorMeaning, Error> {
    Ok(super::tag!(reader => {
        0 => PackageReviewContractOperatorMeaning::Builtin,
        1 => PackageReviewContractOperatorMeaning::Declared(operator_coordinate(reader)?),
    }))
}

pub(in crate::encoding::recovery) fn binary_operator(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewContractBinaryOperator, Error> {
    use PackageReviewContractBinaryOperator as Operator;
    Ok(super::tag!(reader => {
        0 => Operator::Add,
        1 => Operator::And,
        2 => Operator::BitwiseAnd,
        3 => Operator::BitwiseOr,
        4 => Operator::BitwiseXor,
        5 => Operator::Divide,
        6 => Operator::Equal,
        7 => Operator::Greater,
        8 => Operator::GreaterOrEqual,
        9 => Operator::Less,
        10 => Operator::LessOrEqual,
        11 => Operator::Modulo,
        12 => Operator::Multiply,
        13 => Operator::NotEqual,
        14 => Operator::Or,
        15 => Operator::ShiftLeft,
        16 => Operator::ShiftRight,
        17 => Operator::Subtract,
    }))
}

pub(in crate::encoding::recovery) fn call_target(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewContractCallTarget, Error> {
    Ok(super::tag!(reader => {
        0 => PackageReviewContractCallTarget::Nominal(nominal(reader)?),
        1 => PackageReviewContractCallTarget::ByteSequencePredicate(super::tag!(reader => {
            0 => PackageReviewByteSequencePredicate::ValidUtf8,
            1 => PackageReviewByteSequencePredicate::NoNul,
            2 => PackageReviewByteSequencePredicate::AsciiOnly,
            3 => PackageReviewByteSequencePredicate::NonEmpty,
        })),
        2 => PackageReviewContractCallTarget::BuiltinFunction(
            BuiltinFunction::from_ordinal(usize::from(reader.u16()?)).ok_or(Error::InvalidTag)?,
        ),
        3 => PackageReviewContractCallTarget::ProofView {
            name: reader.string()?,
        },
    }))
}

pub(in crate::encoding::recovery) fn evidence_argument(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewContractEvidenceArgument, Error> {
    Ok(PackageReviewContractEvidenceArgument {
        lane_position: reader.u32()?,
        source: evidence_term(reader)?,
        parameter: evidence_term(reader)?,
    })
}

pub(in crate::encoding::recovery) fn evidence_term(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewContractEvidenceTerm, Error> {
    Ok(PackageReviewContractEvidenceTerm {
        owner: nominal(reader)?,
        kind: super::tag!(reader => {
            0 => PackageReviewContractKind::Requires,
            1 => PackageReviewContractKind::Ensures,
        }),
        lane_position: reader.u32()?,
    })
}

pub(in crate::encoding::recovery) fn static_argument(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewContractStaticArgument, Error> {
    reader.nested(|reader| {
        use PackageReviewContractStaticArgument as Argument;
        Ok(super::tag!(reader => {
            0 => Argument::Type(type_identity(reader)?),
            1 => Argument::GenericType {
                base: type_identity(reader)?,
                lifetime_arguments: reader.sequence(4, Reader::u32)?,
                arguments: reader.sequence(1, static_argument)?,
            },
            2 => Argument::ConstInteger(reader.string()?),
            3 => Argument::GenericMachineBinder(reader.u32()?),
            4 => Argument::ConcreteMachine(nominal(reader)?),
            5 => Argument::GenericTypeBinder(reader.u32()?),
            6 => Argument::GenericConstBinder(reader.u32()?),
            7 => Argument::ConstBoolean(reader.boolean()?),
            8 => Argument::ConformanceApplication {
                declaration: nominal(reader)?,
                arguments: reader.sequence(1, static_argument)?,
                trait_identity: nominal(reader)?,
                trait_arguments: reader.sequence(8, type_identity)?,
            },
            9 => Argument::ConstStructured {
                declared_type: type_identity(reader)?,
                canonical_value_encoding: reader.string()?,
            },
        }))
    })
}

#[cfg(test)]
mod codec_tests {
    use super::super::PackagePolicyRecoveryLimits;
    use super::*;

    #[test]
    fn private_constant_recovers_its_type_and_checked_value() {
        use crate::record::{PackageReviewConstMeaning, PackageReviewTypeIdentity};

        let canonical = "named(name(i64))";
        let value = "integer1:0";
        let mut bytes = vec![28];
        bytes.extend_from_slice(&(canonical.len() as u64).to_le_bytes());
        bytes.extend_from_slice(canonical.as_bytes());
        bytes.push(0);
        bytes.extend_from_slice(&(value.len() as u64).to_le_bytes());
        bytes.extend_from_slice(value.as_bytes());
        let mut reader = Reader::new(&bytes, PackagePolicyRecoveryLimits::default()).unwrap();
        assert_eq!(
            expression(&mut reader).unwrap(),
            PackageReviewContractExpression::Constant {
                declared_type: PackageReviewTypeIdentity {
                    canonical: canonical.to_string()
                },
                meaning: Box::new(PackageReviewConstMeaning::Evaluated(value.to_string())),
            }
        );
        reader.finish().unwrap();
        bytes.pop();
        let mut reader = Reader::new(&bytes, PackagePolicyRecoveryLimits::default()).unwrap();
        assert!(expression(&mut reader).is_err());
    }

    #[test]
    fn layout_queries_recover_exact_dependencies_and_refuse_malformed_frames() {
        use crate::record::{PackageReviewLayoutQueryKind, PackageReviewTypeIdentity};
        let canonical = "named(name(u8))";
        for (tag, kind) in [
            (0, PackageReviewLayoutQueryKind::Size),
            (1, PackageReviewLayoutQueryKind::Alignment),
        ] {
            let mut bytes = vec![27, tag];
            bytes.extend_from_slice(&(canonical.len() as u64).to_le_bytes());
            bytes.extend_from_slice(canonical.as_bytes());
            let mut reader = Reader::new(&bytes, PackagePolicyRecoveryLimits::default()).unwrap();
            assert_eq!(
                expression(&mut reader).unwrap(),
                PackageReviewContractExpression::LayoutQuery {
                    kind,
                    operand: PackageReviewTypeIdentity {
                        canonical: canonical.to_owned()
                    },
                }
            );
            reader.finish().unwrap();
            bytes.pop();
            let mut reader = Reader::new(&bytes, PackagePolicyRecoveryLimits::default()).unwrap();
            assert!(expression(&mut reader).is_err());
        }
        for bytes in [&[27][..], &[27, 2][..], &[27, 255][..]] {
            let mut reader = Reader::new(bytes, PackagePolicyRecoveryLimits::default()).unwrap();
            assert!(expression(&mut reader).is_err());
        }
    }

    #[test]
    fn cast_forms_recover_exact_modes_and_reject_unknown_tags() {
        use PackageReviewCastForm::*;
        for (tag, form) in [
            (0, Value),
            (1, Recast(PackageReviewReferenceAccess::Shared)),
            (2, Recast(PackageReviewReferenceAccess::Mutable)),
            (3, Recast(PackageReviewReferenceAccess::WriteOnly)),
            (4, KeepDomain),
            (5, RemoveDomain),
            (6, AddDomain),
        ] {
            let canonical = "named(name(u32))";
            let mut bytes = vec![9, 3];
            bytes.extend_from_slice(&(canonical.len() as u64).to_le_bytes());
            bytes.extend_from_slice(canonical.as_bytes());
            bytes.extend_from_slice(&[0, 0]);
            bytes.extend_from_slice(&0u64.to_le_bytes());
            bytes.push(tag);
            let mut reader = Reader::new(&bytes, PackagePolicyRecoveryLimits::default()).unwrap();
            let recovered = expression(&mut reader).unwrap();
            assert!(matches!(recovered, PackageReviewContractExpression::Cast {
                form: recovered_form, ..
            } if recovered_form == form));
            reader.finish().unwrap();
            bytes.pop();
            let mut reader = Reader::new(&bytes, PackagePolicyRecoveryLimits::default()).unwrap();
            assert!(expression(&mut reader).is_err());
            bytes.push(7);
            let mut reader = Reader::new(&bytes, PackagePolicyRecoveryLimits::default()).unwrap();
            assert!(expression(&mut reader).is_err());
        }
    }

    #[test]
    fn builtin_carrier_member_recovers_without_nominal_ownership() {
        let bytes = [25, 0];
        let mut reader = Reader::new(&bytes, PackagePolicyRecoveryLimits::default()).unwrap();
        assert_eq!(
            expression(&mut reader).unwrap(),
            PackageReviewContractExpression::BuiltinTypeMember(
                symbols::BuiltinTypeMember::AddressBound,
            )
        );
        reader.finish().unwrap();
    }

    #[test]
    fn unknown_or_truncated_builtin_carrier_members_are_rejected() {
        for bytes in [&[25, 1][..], &[25, 255][..], &[25][..]] {
            let mut reader = Reader::new(bytes, PackagePolicyRecoveryLimits::default()).unwrap();
            assert!(expression(&mut reader).is_err());
        }
    }

    #[test]
    fn match_and_saved_subject_round_trip_and_reject_unknown_tags() {
        use crate::encoding::encode::encoder::Encoder;
        use crate::encoding::encode::values::expressions::encode_contract_expression;
        use crate::record::{
            PackageReviewNominalIdentity, PackageReviewNominalOwner, PackageReviewTypeIdentity,
        };
        use semantic_vocabulary::PackageKeyIdentity;

        let package = PackageKeyIdentity::from_digest([7; 32]).unwrap();
        let nominal = |path: &str| PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(package),
            path: path.to_owned(),
        };
        let original = PackageReviewContractExpression::Match {
            subjects: vec![PackageReviewContractExpression::Result],
            arms: vec![
                PackageReviewMatchArm {
                    patterns: vec![PackageReviewMatchPattern::Destructure {
                        head: Some(nominal("vec.omg::PushOutcome::Pushed")),
                        application_type: Some(PackageReviewTypeIdentity {
                            canonical: "named(name(PushOutcome))".to_owned(),
                        }),
                        fields: vec![
                            PackageReviewMatchField {
                                field: nominal("vec.omg::PushOutcome::Pushed::vec"),
                                case_component: false,
                                action: PackageReviewMatchFieldAction::Bind,
                            },
                            PackageReviewMatchField {
                                field: nominal("vec.omg::PushOutcome::Pushed::tag"),
                                case_component: false,
                                action: PackageReviewMatchFieldAction::Equal(
                                    PackageReviewContractExpression::Integer("1".to_owned()),
                                ),
                            },
                            PackageReviewMatchField {
                                field: nominal("vec.omg::PushOutcome::Pushed::reason"),
                                case_component: false,
                                action: PackageReviewMatchFieldAction::Waive,
                            },
                        ],
                        has_rest: false,
                        guard: Some(Box::new(PackageReviewContractExpression::Boolean(true))),
                    }],
                    guard: None,
                    value: PackageReviewContractExpression::Member {
                        receiver: Box::new(PackageReviewContractExpression::SavedSubject {
                            depth: 0,
                            case_component: false,
                            pattern_head: Some(nominal("vec.omg::PushOutcome::Pushed")),
                        }),
                        member: nominal("vec.omg::PushOutcome::Pushed::vec"),
                        case_variant: Some(nominal("vec.omg::PushOutcome::Pushed")),
                    },
                },
                PackageReviewMatchArm {
                    patterns: vec![PackageReviewMatchPattern::Value(
                        PackageReviewContractExpression::Integer("0".to_owned()),
                    )],
                    guard: Some(PackageReviewContractExpression::Boolean(false)),
                    value: PackageReviewContractExpression::Boolean(true),
                },
                PackageReviewMatchArm {
                    patterns: vec![PackageReviewMatchPattern::Wildcard],
                    guard: None,
                    value: PackageReviewContractExpression::Boolean(false),
                },
            ],
        };

        let mut encoder = Encoder::bounded(4096);
        encode_contract_expression(&mut encoder, &original).unwrap();
        let mut bytes = encoder.finish().unwrap();
        let mut reader = Reader::new(&bytes, PackagePolicyRecoveryLimits::default()).unwrap();
        assert_eq!(expression(&mut reader).unwrap(), original);
        reader.finish().unwrap();

        bytes.pop();
        let mut reader = Reader::new(&bytes, PackagePolicyRecoveryLimits::default()).unwrap();
        assert!(expression(&mut reader).is_err());

        for bad in [&[29][..], &[29, 0, 0, 0, 0, 2][..], &[24][..]] {
            let mut reader = Reader::new(bad, PackagePolicyRecoveryLimits::default()).unwrap();
            assert!(expression(&mut reader).is_err());
        }
    }
}
