// Support module encoding contract expressions, match patterns, evidence arguments, and static arguments.

use super::super::declarations::encode_type_identity;
use super::super::encoder::Encoder;
use super::declarations::encode_operator_coordinate;
use crate::encoding::PackageReviewEncodingError;
use crate::encoding::encode::values::identity::encode_nominal;
use crate::record::{
    PackageReviewArithmeticDomain, PackageReviewAtomicLoadOrdering,
    PackageReviewByteSequencePredicate, PackageReviewCastForm, PackageReviewContractBinaryOperator,
    PackageReviewContractCallTarget, PackageReviewContractEvidenceArgument,
    PackageReviewContractExpression, PackageReviewContractKind,
    PackageReviewContractOperatorMeaning, PackageReviewContractStaticArgument,
    PackageReviewContractUnaryOperator, PackageReviewFloatLiteral, PackageReviewLayoutQueryKind,
    PackageReviewMatchField, PackageReviewMatchFieldAction, PackageReviewMatchPattern,
    PackageReviewReferenceAccess,
};

// We wrap recursive expression and pattern encoding in `encoder.nested` so nesting stays within the shared depth ceiling.
pub(crate) fn encode_contract_expression(
    encoder: &mut Encoder,
    expression: &PackageReviewContractExpression,
) -> Result<(), PackageReviewEncodingError> {
    encoder.nested(|encoder| encode_contract_expression_body(encoder, expression))
}

pub(crate) fn encode_contract_operator_meaning(
    encoder: &mut Encoder,
    meaning: &PackageReviewContractOperatorMeaning,
) -> Result<(), PackageReviewEncodingError> {
    match meaning {
        PackageReviewContractOperatorMeaning::Builtin => encoder.tag("builtin", 0),
        PackageReviewContractOperatorMeaning::Declared(coordinate) => {
            encoder.tag("declared", 1);
            encoder.field_by("coordinate", coordinate, encode_operator_coordinate)?;
        }
    }
    Ok(())
}

// @Volatile: numeric variant tags are wire-committed and non-contiguous where later variants were appended; keep in sync with `recovery/policy/clauses/expressions.rs`.
fn encode_contract_expression_body(
    encoder: &mut Encoder,
    expression: &PackageReviewContractExpression,
) -> Result<(), PackageReviewEncodingError> {
    match expression {
        PackageReviewContractExpression::Constant {
            declared_type,
            meaning,
        } => {
            encoder.tag("constant", 28);
            encoder.field_by("declared_type", declared_type, encode_type_identity)?;
            encoder.field_by(
                "meaning",
                &**meaning,
                super::declarations::encode_const_meaning,
            )?;
        }
        PackageReviewContractExpression::LayoutQuery { kind, operand } => {
            encoder.tag("layout_query", 27);
            encoder.field("kind", |encoder| {
                match kind {
                    PackageReviewLayoutQueryKind::Size => encoder.tag("size", 0),
                    PackageReviewLayoutQueryKind::Alignment => encoder.tag("alignment", 1),
                };
                Ok(())
            })?;
            encoder.field_by("operand", operand, encode_type_identity)?;
        }
        PackageReviewContractExpression::TypeEquality {
            left,
            right,
            negated,
        } => {
            encoder.tag("type_equality", 26);
            encoder.field_by("left", left, encode_type_identity)?;
            encoder.field_by("right", right, encode_type_identity)?;
            encoder.boolean_field("negated", *negated)?;
        }
        PackageReviewContractExpression::Boolean(value) => {
            encoder.tag("boolean", 0);
            encoder.boolean_field("value", *value)?;
        }
        PackageReviewContractExpression::Integer(value) => {
            encoder.tag("integer", 1);
            encoder.field("value", |encoder| encoder.string(value))?;
        }
        PackageReviewContractExpression::Float(value) => {
            encoder.tag("float", 19);
            encoder.field("literal", |encoder| {
                match value {
                    PackageReviewFloatLiteral::F32(bits) => {
                        encoder.tag("f32", 0);
                        encoder.u32_field("bits", *bits)?;
                    }
                    PackageReviewFloatLiteral::F64(bits) => {
                        encoder.tag("f64", 1);
                        encoder.u64_field("bits", *bits)?;
                    }
                };
                Ok(())
            })?;
        }
        PackageReviewContractExpression::Array(values) => {
            encoder.tag("array", 14);
            encoder.sequence_field("values", values, encode_contract_expression)?;
        }
        PackageReviewContractExpression::Constructor { data, case, fields } => {
            encoder.tag("constructor", 15);
            encoder.field("data", |encoder| encode_nominal(encoder, data))?;
            encoder.option_field("case", case.as_ref(), encode_nominal)?;
            encoder.field("fields", |encoder| {
                encoder.sequence(fields, |encoder, field| {
                    encoder.field("field", |encoder| encode_nominal(encoder, &field.field))?;
                    encoder.field_by("value", &field.value, encode_contract_expression)
                })
            })?;
        }
        PackageReviewContractExpression::Indexed {
            meaning,
            collection,
            index,
        } => {
            encoder.tag("indexed", 16);
            encoder.field_by("meaning", meaning, encode_contract_operator_meaning)?;
            encoder.field_by("collection", &**collection, encode_contract_expression)?;
            encoder.field_by("index", &**index, encode_contract_expression)?;
        }
        PackageReviewContractExpression::Range {
            start,
            end,
            end_inclusive,
        } => {
            encoder.tag("range", 17);
            encoder.option_field("start", start.as_deref(), encode_contract_expression)?;
            encoder.option_field("end", end.as_deref(), encode_contract_expression)?;
            encoder.boolean_field("end_inclusive", *end_inclusive)?;
        }
        PackageReviewContractExpression::ByteSequence(value) => {
            encoder.tag("byte_sequence", 12);
            encoder.field("value", |encoder| encoder.bytes(value))?;
        }
        PackageReviewContractExpression::DomainSubject => encoder.tag("domain_subject", 10),
        PackageReviewContractExpression::Parameter(position) => {
            encoder.tag("parameter", 2);
            encoder.u32_field("position", *position)?;
        }
        PackageReviewContractExpression::Result => encoder.tag("result", 3),
        PackageReviewContractExpression::CallbackResultRelation { binder, arguments } => {
            encoder.tag("callback_result_relation", 30);
            encoder.u32_field("binder", *binder)?;
            encoder.sequence_field("arguments", arguments, encode_contract_expression)?;
        }
        PackageReviewContractExpression::GenericBinder(position) => {
            encoder.tag("generic_binder", 4);
            encoder.u32_field("position", *position)?;
        }
        PackageReviewContractExpression::Nominal(identity) => {
            encoder.tag("nominal", 5);
            encoder.field("identity", |encoder| encode_nominal(encoder, identity))?;
        }
        PackageReviewContractExpression::BuiltinTypeMember(member) => {
            encoder.tag("builtin_type_member", 25);
            encoder.field("member", |encoder| {
                match member {
                    symbols::BuiltinTypeMember::AddressBound => encoder.tag("address_bound", 0),
                };
                Ok(())
            })?;
        }
        PackageReviewContractExpression::CaseMembership { subject, case } => {
            encoder.tag("case_membership", 22);
            encoder.field_by("subject", &**subject, encode_contract_expression)?;
            encoder.field("case", |encoder| encode_nominal(encoder, case))?;
        }
        PackageReviewContractExpression::Reference { access, target } => {
            encoder.tag("reference", 20);
            encoder.field("access", |encoder| {
                match access {
                    PackageReviewReferenceAccess::Shared => encoder.tag("shared", 0),
                    PackageReviewReferenceAccess::Mutable => encoder.tag("mutable", 1),
                    PackageReviewReferenceAccess::WriteOnly => encoder.tag("write_only", 2),
                };
                Ok(())
            })?;
            encoder.field_by("target", &**target, encode_contract_expression)?;
        }
        PackageReviewContractExpression::AtomicLoad { value, ordering } => {
            encoder.tag("atomic_load", 21);
            encoder.field("ordering", |encoder| {
                match ordering {
                    PackageReviewAtomicLoadOrdering::NoOrdering => encoder.tag("no_ordering", 0),
                    PackageReviewAtomicLoadOrdering::Receive => encoder.tag("receive", 1),
                    PackageReviewAtomicLoadOrdering::GlobalOrder => encoder.tag("global_order", 2),
                };
                Ok(())
            })?;
            encoder.field_by("value", &**value, encode_contract_expression)?;
        }
        PackageReviewContractExpression::ZeroValue(type_identity) => {
            encoder.tag("zero_value", 13);
            encoder.field_by("type_identity", type_identity, encode_type_identity)?;
        }
        PackageReviewContractExpression::CollectionLength { collection } => {
            encoder.tag("collection_length", 18);
            encoder.field_by("collection", &**collection, encode_contract_expression)?;
        }
        PackageReviewContractExpression::CollectionCapacity { collection } => {
            encoder.tag("collection_capacity", 23);
            encoder.field_by("collection", &**collection, encode_contract_expression)?;
        }
        PackageReviewContractExpression::Member {
            receiver,
            member,
            case_variant,
        } => {
            encoder.tag("member", 8);
            encoder.field_by("receiver", &**receiver, encode_contract_expression)?;
            encoder.field("member", |encoder| encode_nominal(encoder, member))?;
            encoder.option_field("case_variant", case_variant.as_ref(), encode_nominal)?;
        }
        PackageReviewContractExpression::Cast {
            value,
            target,
            arithmetic_domain,
            semantic_domain,
            semantic_domain_arguments,
            form,
        } => {
            encoder.tag("cast", 9);
            encoder.field_by("value", &**value, encode_contract_expression)?;
            encoder.field("target", |encoder| encode_type_identity(encoder, target))?;
            encoder.field("arithmetic_domain", |encoder| {
                match arithmetic_domain {
                    PackageReviewArithmeticDomain::Exact => encoder.tag("exact", 0),
                    PackageReviewArithmeticDomain::Wrapping => encoder.tag("wrapping", 1),
                    PackageReviewArithmeticDomain::Saturating => encoder.tag("saturating", 2),
                    PackageReviewArithmeticDomain::Trapping => encoder.tag("trapping", 3),
                };
                Ok(())
            })?;
            encoder.option_field("semantic_domain", semantic_domain.as_ref(), encode_nominal)?;
            encoder.field("semantic_domain_arguments", |encoder| {
                encoder.sequence(semantic_domain_arguments, encode_type_identity)
            })?;
            encoder.field("form", |encoder| {
                match form {
                    PackageReviewCastForm::Value => encoder.tag("value", 0),
                    PackageReviewCastForm::Recast(access) => match access {
                        PackageReviewReferenceAccess::Shared => encoder.tag("recast_shared", 1),
                        PackageReviewReferenceAccess::Mutable => encoder.tag("recast_mutable", 2),
                        PackageReviewReferenceAccess::WriteOnly => {
                            encoder.tag("recast_write_only", 3)
                        }
                    },
                    PackageReviewCastForm::KeepDomain => encoder.tag("keep_domain", 4),
                    PackageReviewCastForm::RemoveDomain => encoder.tag("remove_domain", 5),
                    PackageReviewCastForm::AddDomain => encoder.tag("add_domain", 6),
                };
                Ok(())
            })?;
        }
        PackageReviewContractExpression::Call {
            receiver,
            target,
            static_arguments,
            evidence_arguments,
            arguments,
        } => {
            encoder.tag("call", 11);
            encoder.option_field("receiver", receiver.as_deref(), encode_contract_expression)?;
            encoder.field("target", |encoder| {
                match target {
                    PackageReviewContractCallTarget::Nominal(identity) => {
                        encoder.tag("nominal", 0);
                        encoder.field("identity", |encoder| encode_nominal(encoder, identity))?;
                    }
                    PackageReviewContractCallTarget::BuiltinFunction(function) => {
                        encoder.tag("builtin_function", 2);
                        encoder.field("u16", |encoder| {
                            encoder.u16(u16::try_from(function.ordinal()).map_err(|_| {
                        PackageReviewEncodingError::new(
                            "compiler builtin-function ordinal exceeds the portable encoding range",
                        )
                    })?);
                            Ok(())
                        })?;
                    }
                    PackageReviewContractCallTarget::ByteSequencePredicate(predicate) => {
                        encoder.tag("byte_sequence_predicate", 1);
                        encoder.field("predicate", |encoder| {
                            match predicate {
                                PackageReviewByteSequencePredicate::ValidUtf8 => {
                                    encoder.tag("valid_utf8", 0)
                                }
                                PackageReviewByteSequencePredicate::NoNul => {
                                    encoder.tag("no_nul", 1)
                                }
                                PackageReviewByteSequencePredicate::AsciiOnly => {
                                    encoder.tag("ascii_only", 2)
                                }
                                PackageReviewByteSequencePredicate::NonEmpty => {
                                    encoder.tag("non_empty", 3)
                                }
                            };
                            Ok(())
                        })?;
                    }
                    PackageReviewContractCallTarget::ProofView { name } => {
                        encoder.tag("proof_view", 3);
                        encoder.field("name", |encoder| encoder.string(name))?;
                    }
                };
                Ok(())
            })?;
            encoder.field("static_arguments", |encoder| {
                encoder.sequence(static_arguments, encode_contract_static_argument)
            })?;
            encoder.field("evidence_arguments", |encoder| {
                encoder.sequence(evidence_arguments, encode_contract_evidence_argument)
            })?;
            encoder.sequence_field("arguments", arguments, encode_contract_expression)?;
        }
        PackageReviewContractExpression::Binary {
            meaning,
            operator,
            left,
            right,
        } => {
            encoder.tag("binary", 6);
            encoder.field_by("meaning", meaning, encode_contract_operator_meaning)?;
            encoder.field("operator", |encoder| {
                match operator {
                    PackageReviewContractBinaryOperator::Add => encoder.tag("add", 0),
                    PackageReviewContractBinaryOperator::And => encoder.tag("and", 1),
                    PackageReviewContractBinaryOperator::BitwiseAnd => {
                        encoder.tag("bitwise_and", 2)
                    }
                    PackageReviewContractBinaryOperator::BitwiseOr => encoder.tag("bitwise_or", 3),
                    PackageReviewContractBinaryOperator::BitwiseXor => {
                        encoder.tag("bitwise_xor", 4)
                    }
                    PackageReviewContractBinaryOperator::Divide => encoder.tag("divide", 5),
                    PackageReviewContractBinaryOperator::Equal => encoder.tag("equal", 6),
                    PackageReviewContractBinaryOperator::Greater => encoder.tag("greater", 7),
                    PackageReviewContractBinaryOperator::GreaterOrEqual => {
                        encoder.tag("greater_or_equal", 8)
                    }
                    PackageReviewContractBinaryOperator::Less => encoder.tag("less", 9),
                    PackageReviewContractBinaryOperator::LessOrEqual => {
                        encoder.tag("less_or_equal", 10)
                    }
                    PackageReviewContractBinaryOperator::Modulo => encoder.tag("modulo", 11),
                    PackageReviewContractBinaryOperator::Multiply => encoder.tag("multiply", 12),
                    PackageReviewContractBinaryOperator::NotEqual => encoder.tag("not_equal", 13),
                    PackageReviewContractBinaryOperator::Or => encoder.tag("or", 14),
                    PackageReviewContractBinaryOperator::ShiftLeft => encoder.tag("shift_left", 15),
                    PackageReviewContractBinaryOperator::ShiftRight => {
                        encoder.tag("shift_right", 16)
                    }
                    PackageReviewContractBinaryOperator::Subtract => encoder.tag("subtract", 17),
                };
                Ok(())
            })?;
            encoder.field("left", |encoder| encode_contract_expression(encoder, left))?;
            encoder.field_by("right", &**right, encode_contract_expression)?;
        }
        PackageReviewContractExpression::Unary { operator, operand } => {
            encoder.tag("unary", 7);
            encoder.field("operator", |encoder| {
                match operator {
                    PackageReviewContractUnaryOperator::BitwiseNot => encoder.tag("bitwise_not", 0),
                    PackageReviewContractUnaryOperator::LogicalNot => encoder.tag("logical_not", 1),
                    PackageReviewContractUnaryOperator::Dereference => {
                        encoder.tag("dereference", 2)
                    }
                };
                Ok(())
            })?;
            encoder.field_by("operand", &**operand, encode_contract_expression)?;
        }
        PackageReviewContractExpression::Match { subjects, arms } => {
            encoder.tag("match", 24);
            encoder.sequence_field("subjects", subjects, encode_contract_expression)?;
            encoder.field("arms", |encoder| {
                encoder.sequence(arms, |encoder, arm| {
                    encoder.sequence_field("patterns", &arm.patterns, encode_match_pattern)?;
                    encoder.option_field(
                        "guard",
                        arm.guard.as_ref(),
                        encode_contract_expression,
                    )?;
                    encoder.field_by("value", &arm.value, encode_contract_expression)
                })
            })?;
        }
        PackageReviewContractExpression::SavedSubject {
            depth,
            case_component,
            pattern_head,
        } => {
            encoder.tag("saved_subject", 29);
            encoder.u32_field("depth", *depth)?;
            encoder.boolean_field("case_component", *case_component)?;
            encoder.option_field("pattern_head", pattern_head.as_ref(), encode_nominal)?;
        }
    }
    Ok(())
}

fn encode_match_pattern(
    encoder: &mut Encoder,
    pattern: &PackageReviewMatchPattern,
) -> Result<(), PackageReviewEncodingError> {
    encoder.nested(|encoder| {
        match pattern {
            PackageReviewMatchPattern::Wildcard => encoder.tag("wildcard", 0),
            PackageReviewMatchPattern::Value(value) => {
                encoder.tag("value", 1);
                encoder.field_by("value", value, encode_contract_expression)?;
            }
            PackageReviewMatchPattern::Destructure {
                head,
                application_type,
                fields,
                has_rest,
                guard,
            } => {
                encoder.tag("destructure", 2);
                encoder.option_field("head", head.as_ref(), encode_nominal)?;
                encoder.option_field(
                    "application_type",
                    application_type.as_ref(),
                    encode_type_identity,
                )?;
                encoder.sequence_field("fields", fields, encode_match_field)?;
                encoder.boolean_field("has_rest", *has_rest)?;
                encoder.option_field("guard", guard.as_deref(), encode_contract_expression)?;
            }
        }
        Ok(())
    })
}

fn encode_match_field(
    encoder: &mut Encoder,
    field: &PackageReviewMatchField,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field("field", |encoder| encode_nominal(encoder, &field.field))?;
    encoder.boolean_field("case_component", field.case_component)?;
    encoder.field("action", |encoder| {
        match &field.action {
            PackageReviewMatchFieldAction::Bind => encoder.tag("bind", 0),
            PackageReviewMatchFieldAction::Equal(value) => {
                encoder.tag("equal", 1);
                encoder.field_by("value", value, encode_contract_expression)?;
            }
            PackageReviewMatchFieldAction::Waive => encoder.tag("waive", 2),
        }
        Ok(())
    })
}

// Evidence arguments record both the supplying source lane and the target parameter lane for each obligation coordinate.
fn encode_contract_evidence_argument(
    encoder: &mut Encoder,
    argument: &PackageReviewContractEvidenceArgument,
) -> Result<(), PackageReviewEncodingError> {
    encoder.u32_field("lane_position", argument.lane_position())?;
    for (field, term) in [
        ("source", argument.source()),
        ("parameter", argument.parameter()),
    ] {
        encoder.field(field, |encoder| {
            encoder.field("owner", |encoder| encode_nominal(encoder, term.owner()))?;
            encoder.field("kind", |encoder| {
                match term.kind() {
                    PackageReviewContractKind::Requires => encoder.tag("requires", 0),
                    PackageReviewContractKind::Ensures => encoder.tag("ensures", 1),
                };
                Ok(())
            })?;
            encoder.u32_field("lane_position", term.lane_position())?;
            Ok(())
        })?;
    }
    Ok(())
}

// Static arguments can nest inside generic types and conformance applications, so we enter a nested depth frame here too.
pub(crate) fn encode_contract_static_argument(
    encoder: &mut Encoder,
    argument: &PackageReviewContractStaticArgument,
) -> Result<(), PackageReviewEncodingError> {
    encoder.nested(|encoder| encode_contract_static_argument_body(encoder, argument))
}

pub(in crate::encoding::encode::values::expressions) fn encode_contract_static_argument_body(
    encoder: &mut Encoder,
    argument: &PackageReviewContractStaticArgument,
) -> Result<(), PackageReviewEncodingError> {
    match argument {
        PackageReviewContractStaticArgument::Type(identity) => {
            encoder.tag("type", 0);
            encoder.field_by("identity", identity, encode_type_identity)?;
        }
        PackageReviewContractStaticArgument::GenericTypeBinder(position) => {
            encoder.tag("generic_type_binder", 5);
            encoder.u32_field("position", *position)?;
        }
        PackageReviewContractStaticArgument::GenericType {
            base,
            lifetime_arguments,
            arguments,
        } => {
            encoder.tag("generic_type", 1);
            encoder.field("base", |encoder| encode_type_identity(encoder, base))?;
            encoder.field("lifetime_arguments", |encoder| {
                encoder.sequence(lifetime_arguments, |encoder, argument| {
                    encoder.u32_field("argument", *argument)?;
                    Ok(())
                })
            })?;
            encoder.sequence_field("arguments", arguments, encode_contract_static_argument)?;
        }
        PackageReviewContractStaticArgument::ConstInteger(value) => {
            encoder.tag("const_integer", 2);
            encoder.field("value", |encoder| encoder.string(value))?;
        }
        PackageReviewContractStaticArgument::ConstBoolean(value) => {
            encoder.tag("const_boolean", 7);
            encoder.boolean_field("value", *value)?;
        }
        PackageReviewContractStaticArgument::ConstStructured {
            declared_type,
            canonical_value_encoding,
        } => {
            encoder.tag("const_structured", 9);
            encoder.field_by("declared_type", declared_type, encode_type_identity)?;
            encoder.string_field("canonical_value_encoding", canonical_value_encoding)?;
        }
        PackageReviewContractStaticArgument::GenericConstBinder(position) => {
            encoder.tag("generic_const_binder", 6);
            encoder.u32_field("position", *position)?;
        }
        PackageReviewContractStaticArgument::GenericMachineBinder(position) => {
            encoder.tag("generic_machine_binder", 3);
            encoder.u32_field("position", *position)?;
        }
        PackageReviewContractStaticArgument::ConcreteMachine(identity) => {
            encoder.tag("concrete_machine", 4);
            encoder.field("identity", |encoder| encode_nominal(encoder, identity))?;
        }
        PackageReviewContractStaticArgument::ConformanceApplication {
            declaration,
            arguments,
            trait_identity,
            trait_arguments,
        } => {
            encoder.tag("conformance_application", 8);
            encoder.field_by("declaration", declaration, encode_nominal)?;
            encoder.sequence_field("arguments", arguments, encode_contract_static_argument)?;
            encoder.field_by("trait_identity", trait_identity, encode_nominal)?;
            encoder.sequence_field("trait_arguments", trait_arguments, encode_type_identity)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod codec_tests {
    use super::*;

    #[test]
    fn cast_forms_keep_distinct_stable_wire_tags() {
        use crate::record::{
            PackageReviewArithmeticDomain, PackageReviewCastForm, PackageReviewReferenceAccess,
            PackageReviewTypeIdentity,
        };
        use PackageReviewCastForm::*;
        for (form, tag) in [
            (Value, 0),
            (Recast(PackageReviewReferenceAccess::Shared), 1),
            (Recast(PackageReviewReferenceAccess::Mutable), 2),
            (Recast(PackageReviewReferenceAccess::WriteOnly), 3),
            (KeepDomain, 4),
            (RemoveDomain, 5),
            (AddDomain, 6),
        ] {
            let canonical = "named(name(u32))";
            let expression = PackageReviewContractExpression::Cast {
                value: Box::new(PackageReviewContractExpression::Result),
                target: PackageReviewTypeIdentity {
                    canonical: canonical.to_owned(),
                },
                arithmetic_domain: PackageReviewArithmeticDomain::Exact,
                semantic_domain: None,
                semantic_domain_arguments: Vec::new(),
                form,
            };
            let mut expected = vec![9, 3];
            expected.extend_from_slice(&(canonical.len() as u64).to_le_bytes());
            expected.extend_from_slice(canonical.as_bytes());
            expected.extend_from_slice(&[0, 0]);
            expected.extend_from_slice(&0u64.to_le_bytes());
            expected.push(tag);
            let mut encoder = Encoder::bounded(expected.len());
            encode_contract_expression(&mut encoder, &expression).unwrap();
            assert_eq!(encoder.finish().unwrap(), expected);
        }
    }

    #[test]
    fn builtin_carrier_member_has_a_closed_wire_identity() {
        let expression = PackageReviewContractExpression::BuiltinTypeMember(
            symbols::BuiltinTypeMember::AddressBound,
        );
        let mut encoder = Encoder::bounded(2);
        encode_contract_expression(&mut encoder, &expression).unwrap();
        assert_eq!(encoder.finish().unwrap(), [25, 0]);
    }

    #[test]
    fn same_spelled_unresolved_nominal_still_requires_ownership() {
        let expression =
            PackageReviewContractExpression::Nominal(crate::record::PackageReviewNominalIdentity {
                owner: crate::record::PackageReviewNominalOwner::Unresolved,
                path: "address::Bound".to_owned(),
            });
        let mut encoder = Encoder::bounded(64);
        assert!(encode_contract_expression(&mut encoder, &expression).is_err());
    }
}
