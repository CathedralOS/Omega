// We encode propositions, scalar terms, integer math terms, content terms,
// and IEEE float contract identities into `CanonicalBytes` for unit hashing.

use super::carrier_encoding::{
    encode_integer_type, encode_integer_value, encode_optional, encode_scalar_type,
};
use super::structural_encoding::{encode_content_algebra, encode_content_place};
use super::{
    CanonicalBytes, CanonicalStructuralPathSegment, ContentTerm, IeeeFloatComparisonKind,
    IeeeFloatFormat, IeeeFloatStructuralField, IntegerMathTerm, IntegerType, Proposition,
    ScalarTerm, StructuralCaseSubject,
};
fn encode_read_path(
    bytes: &mut CanonicalBytes,
    path: &[semantic_vocabulary::ScalarReadProjection],
) {
    bytes.len(path.len());
    for projection in path {
        match projection {
            semantic_vocabulary::ScalarReadProjection::Referent => bytes.u8(3),
            semantic_vocabulary::ScalarReadProjection::Extent => bytes.u8(4),
            semantic_vocabulary::ScalarReadProjection::Alignment => bytes.u8(5),
            semantic_vocabulary::ScalarReadProjection::Static(segment) => {
                bytes.u8(1);
                encode_canonical_path(bytes, std::slice::from_ref(segment));
            }
            semantic_vocabulary::ScalarReadProjection::Index(index) => {
                bytes.u8(2);
                encode_scalar_term(bytes, index);
            }
        }
    }
}

pub(super) fn encode_proposition(bytes: &mut CanonicalBytes, proposition: &Proposition) {
    match proposition {
        Proposition::Truth => bytes.u8(1),
        Proposition::Falsehood => bytes.u8(2),
        Proposition::IsMere(inner) => {
            bytes.u8(24);
            encode_proposition(bytes, inner);
        }
        Proposition::Squash(inner) => {
            bytes.u8(26);
            encode_proposition(bytes, inner);
        }
        Proposition::Boxed(inner) => {
            bytes.u8(27);
            encode_proposition(bytes, inner);
        }
        Proposition::Universal {
            carrier,
            binder,
            body,
        } => {
            bytes.u8(25);
            bytes.id(*carrier);
            bytes.id(*binder);
            encode_proposition(bytes, body);
        }
        Proposition::PortWritten { port, byte } => {
            bytes.u8(28);
            encode_scalar_term(bytes, port);
            encode_scalar_term(bytes, byte);
        }
        Proposition::ModelSpecificWritten { index, value } => {
            bytes.u8(29);
            encode_scalar_term(bytes, index);
            encode_scalar_term(bytes, value);
        }
        Proposition::CpuSupports(feature) => {
            let (architecture, tag) = feature.tags();
            bytes.u8(30);
            bytes.u8(architecture);
            bytes.u8(tag);
        }
        Proposition::Atom(id) => {
            bytes.u8(3);
            bytes.id(*id);
        }
        Proposition::Equal(left, right) => {
            bytes.u8(4);
            encode_scalar_term(bytes, left);
            encode_scalar_term(bytes, right);
        }
        Proposition::LessThan(left, right) => {
            bytes.u8(5);
            encode_scalar_term(bytes, left);
            encode_scalar_term(bytes, right);
        }
        Proposition::LessOrEqual(left, right) => {
            bytes.u8(6);
            encode_scalar_term(bytes, left);
            encode_scalar_term(bytes, right);
        }
        Proposition::IntegerMathEqual(left, right) => {
            bytes.u8(14);
            encode_integer_math_term(bytes, left);
            encode_integer_math_term(bytes, right);
        }
        Proposition::IntegerMathLessThan(left, right) => {
            bytes.u8(15);
            encode_integer_math_term(bytes, left);
            encode_integer_math_term(bytes, right);
        }
        Proposition::IntegerMathLessOrEqual(left, right) => {
            bytes.u8(16);
            encode_integer_math_term(bytes, left);
            encode_integer_math_term(bytes, right);
        }
        Proposition::Conjunction(values) => {
            bytes.u8(7);
            bytes.slice(values, encode_proposition);
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            bytes.u8(8);
            encode_proposition(bytes, premise);
            encode_proposition(bytes, conclusion);
        }
        Proposition::ContentConservation(value) => {
            bytes.u8(9);
            encode_content_algebra(bytes, value.algebra());
            encode_content_term(bytes, value.left());
            encode_content_term(bytes, value.right());
        }
        Proposition::Disjunction(values) => {
            bytes.u8(10);
            bytes.slice(values, encode_proposition);
        }
        Proposition::IeeeFloatComparison {
            kind,
            format,
            left,
            right,
        } => {
            bytes.u8(11);
            encode_float_comparison(bytes, *kind);
            encode_float_format(bytes, *format);
            encode_float_field(bytes, left);
            encode_float_field(bytes, right);
        }
        Proposition::StructuralCaseMembership { subject, case } => {
            bytes.u8(13);
            encode_case_subject(bytes, subject);
            bytes.id(*case);
        }
        Proposition::ScalarIeeeFloatComparison {
            kind,
            format,
            left,
            right,
        } => {
            bytes.u8(17);
            encode_float_comparison(bytes, *kind);
            encode_float_format(bytes, *format);
            encode_scalar_term(bytes, left);
            encode_scalar_term(bytes, right);
        }
        Proposition::FloatIntegerConversion(clause) => {
            bytes.u8(20);
            encode_scalar_term(bytes, &clause.source);
            encode_scalar_term(bytes, &clause.result);
            encode_float_projection_contract(bytes, &clause.projection);
            encode_float_semantic_contract(bytes, &clause.operation);
        }
        Proposition::IeeeFloatIntegerExact { source, target } => {
            bytes.u8(21);
            encode_scalar_term(bytes, source);
            encode_integer_type(bytes, *target);
        }
        Proposition::IntegerIeeeFloatExact { source, target } => {
            bytes.u8(22);
            encode_scalar_term(bytes, source);
            encode_float_format(bytes, *target);
        }
        // Psi publishes only an Identity of inputs, scalar terms and float
        // meanings, but this encoder cannot refuse, so it binds every
        // field of the clause instead.
        Proposition::DeclarationIdentity(clause) => {
            use semantic_vocabulary::{ClauseCarrier, ClauseOperand};
            bytes.u8(23);
            bytes.slice(&clause.values, |bytes, value| {
                match value.carrier {
                    ClauseCarrier::Parameter(index) => {
                        bytes.u8(0);
                        bytes.u32(index);
                    }
                    ClauseCarrier::Scalar(scalar) => {
                        bytes.u8(1);
                        encode_scalar_type(bytes, scalar);
                    }
                    ClauseCarrier::Structural(structural) => {
                        bytes.u8(2);
                        bytes.id(structural);
                    }
                    ClauseCarrier::FloatMeaning(format) => {
                        bytes.u8(3);
                        encode_float_format(bytes, format);
                    }
                    ClauseCarrier::ByteContents => {
                        bytes.u8(4);
                    }
                }
                match &value.operand {
                    ClauseOperand::Scalar(term) => {
                        bytes.u8(0);
                        encode_scalar_term(bytes, term);
                    }
                    ClauseOperand::ProjectedInput(subject) => {
                        bytes.u8(6);
                        bytes.id(subject.root);
                        encode_read_path(bytes, &subject.path);
                    }
                    ClauseOperand::Input(subject) => {
                        bytes.u8(1);
                        encode_case_subject(bytes, subject);
                    }
                    ClauseOperand::Formal(index) => {
                        bytes.u8(2);
                        bytes.u32(*index);
                    }
                    ClauseOperand::Application {
                        declaration,
                        arguments,
                    } => {
                        bytes.u8(3);
                        encode_clause_declaration(bytes, *declaration);
                        bytes.slice(arguments, |bytes, argument| bytes.u32(*argument));
                    }
                    ClauseOperand::MathematicalApplication { machine, arguments } => {
                        bytes.u8(5);
                        bytes.u64(machine.get());
                        bytes.slice(arguments, |bytes, argument| bytes.u32(*argument));
                    }
                    ClauseOperand::Construction { case, arguments } => {
                        bytes.u8(7);
                        bytes.u8(u8::from(case.is_some()));
                        if let Some(case) = case {
                            bytes.id(*case);
                        }
                        bytes.slice(arguments, |bytes, argument| bytes.u32(*argument));
                    }
                    ClauseOperand::CaseTest { case, subject } => {
                        bytes.u8(8);
                        bytes.id(*case);
                        bytes.u32(*subject);
                    }
                    ClauseOperand::FloatMeaning(row) => {
                        use semantic_vocabulary::{
                            FloatMeaningClauseOperand as Operand, FloatMeaningClauseValue as Value,
                        };
                        bytes.u8(4);
                        match row {
                            Value::Projection { source, contract } => {
                                bytes.u8(0);
                                encode_scalar_term(bytes, source);
                                encode_float_projection_contract(bytes, contract);
                            }
                            Value::Application {
                                contract,
                                format,
                                operands,
                            } => {
                                bytes.u8(1);
                                encode_float_semantic_contract(bytes, contract);
                                encode_float_format(bytes, *format);
                                bytes.slice(operands, |bytes, operand| match operand {
                                    Operand::Format(format) => {
                                        bytes.u8(0);
                                        encode_float_format(bytes, *format);
                                    }
                                    Operand::Meaning(slot) => {
                                        bytes.u8(1);
                                        bytes.u32(slot.0);
                                    }
                                    Operand::Integer(source) => {
                                        bytes.u8(2);
                                        encode_scalar_term(bytes, source);
                                    }
                                });
                            }
                        }
                    }
                    ClauseOperand::ByteContents(contents) => {
                        bytes.u8(9);
                        match contents {
                            semantic_vocabulary::ByteContentsClauseValue::Observation {
                                version,
                                root,
                                path,
                            } => {
                                bytes.u8(0);
                                bytes.u8(match version {
                                    semantic_vocabulary::ContentPlaceVersion::Entry => 1,
                                    semantic_vocabulary::ContentPlaceVersion::Current => 2,
                                });
                                bytes.id(*root);
                                encode_read_path(bytes, path);
                            }
                            semantic_vocabulary::ByteContentsClauseValue::Literal(literal) => {
                                bytes.u8(1);
                                bytes.bytes(literal);
                            }
                        }
                    }
                }
            });
            bytes.u32(clause.left);
            bytes.u32(clause.right);
        }
    }
}

fn encode_integer_math_term(bytes: &mut CanonicalBytes, term: &IntegerMathTerm) {
    match term {
        IntegerMathTerm::Embed(term) => {
            bytes.u8(7);
            encode_scalar_term(bytes, term);
        }
        IntegerMathTerm::IntegerLiteral(literal) => {
            bytes.u8(1);
            bytes.boolean(literal.negative());
            bytes.u128(literal.magnitude());
        }
        IntegerMathTerm::MathValue { source_type, value } => {
            bytes.u8(2);
            encode_integer_type(bytes, *source_type);
            bytes.id(*value);
        }
        IntegerMathTerm::Add(left, right) => {
            bytes.u8(3);
            encode_integer_math_term(bytes, left);
            encode_integer_math_term(bytes, right);
        }
        IntegerMathTerm::Subtract(left, right) => {
            bytes.u8(4);
            encode_integer_math_term(bytes, left);
            encode_integer_math_term(bytes, right);
        }
        IntegerMathTerm::Multiply(left, right) => {
            bytes.u8(5);
            encode_integer_math_term(bytes, left);
            encode_integer_math_term(bytes, right);
        }
        IntegerMathTerm::Quotient(left, right) => {
            bytes.u8(8);
            encode_integer_math_term(bytes, left);
            encode_integer_math_term(bytes, right);
        }
        IntegerMathTerm::Remainder(left, right) => {
            bytes.u8(9);
            encode_integer_math_term(bytes, left);
            encode_integer_math_term(bytes, right);
        }
        IntegerMathTerm::ShiftLeft { value, count } => {
            bytes.u8(6);
            encode_integer_math_term(bytes, value);
            encode_integer_math_term(bytes, count);
        }
    }
}

pub(super) fn encode_content_term(bytes: &mut CanonicalBytes, term: &ContentTerm) {
    match term {
        ContentTerm::Projection {
            projection,
            subject,
        } => {
            bytes.u8(1);
            bytes.id(projection.domain);
            bytes.u64(projection.projection_report_fingerprint);
            encode_content_place(bytes, subject);
        }
        ContentTerm::Separate(terms) => {
            bytes.u8(2);
            bytes.slice(terms, encode_content_term);
        }
    }
}

fn encode_clause_declaration(
    bytes: &mut CanonicalBytes,
    declaration: semantic_vocabulary::ClauseDeclaration,
) {
    match declaration {
        semantic_vocabulary::ClauseDeclaration::Source { supplier, member } => {
            bytes.boolean(supplier.is_some());
            if let Some((slot, generation)) = supplier {
                bytes.u32(slot);
                bytes.u32(generation);
            }
            bytes.u32(member.0);
            bytes.u32(member.1);
        }
        semantic_vocabulary::ClauseDeclaration::Selected(selection) => {
            bytes.u8(2);
            bytes.slice(&selection, |bytes, byte| bytes.u8(*byte));
        }
    }
}

pub(super) fn encode_scalar_term(bytes: &mut CanonicalBytes, term: &ScalarTerm) {
    use ScalarTerm as S;
    match term {
        S::DeclarationApplication {
            declaration,
            arguments,
            scalar_type,
        } => {
            bytes.u8(45);
            encode_clause_declaration(bytes, *declaration);
            encode_scalar_type(bytes, *scalar_type);
            bytes.slice(arguments, encode_scalar_term);
        }
        S::Application {
            application,
            scalar_type,
        } => {
            bytes.u8(41);
            bytes.id(*application);
            encode_scalar_type(bytes, *scalar_type);
        }
        S::IeeeFloatField {
            version,
            root,
            path,
            format,
        } => {
            bytes.u8(match version {
                semantic_vocabulary::ContentPlaceVersion::Current => 38,
                semantic_vocabulary::ContentPlaceVersion::Entry => 44,
            });
            bytes.id(*root);
            encode_canonical_path(bytes, path);
            encode_float_format(bytes, *format);
        }
        S::IeeeFloatLiteral(value) => {
            bytes.u8(37);
            match value {
                semantic_vocabulary::IeeeFloatValue::Binary32(bits) => {
                    bytes.u8(1);
                    bytes.u32(*bits);
                }
                semantic_vocabulary::IeeeFloatValue::Binary64(bits) => {
                    bytes.u8(2);
                    bytes.u64(*bits);
                }
            }
        }
        S::Value { id, scalar_type } => {
            bytes.u8(1);
            bytes.id(*id);
            encode_scalar_type(bytes, *scalar_type);
        }
        S::Boolean(value) => {
            bytes.u8(2);
            bytes.boolean(*value);
        }
        S::WideInteger { scalar_type, value } => {
            bytes.u8(46);
            encode_integer_type(bytes, *scalar_type);
            bytes.boolean(value.is_negative());
            bytes.slice(value.magnitude_words(), |bytes, word| bytes.u64(*word));
        }
        S::Integer { scalar_type, value } => {
            bytes.u8(3);
            encode_integer_type(bytes, *scalar_type);
            encode_integer_value(bytes, *value);
        }
        S::BooleanField {
            version,
            root,
            path,
            width,
        } => {
            bytes.u8(match version {
                semantic_vocabulary::ContentPlaceVersion::Current => 4,
                semantic_vocabulary::ContentPlaceVersion::Entry => 42,
            });
            bytes.id(*root);
            encode_canonical_path(bytes, path);
            bytes.u16(width.bits());
        }
        S::IntegerField {
            version,
            root,
            path,
            scalar_type,
        } => {
            bytes.u8(match version {
                semantic_vocabulary::ContentPlaceVersion::Current => 5,
                semantic_vocabulary::ContentPlaceVersion::Entry => 43,
            });
            bytes.id(*root);
            encode_canonical_path(bytes, path);
            encode_integer_type(bytes, *scalar_type);
        }
        S::BooleanNot { operand } => encode_scalar_unary(bytes, 6, None, operand),
        S::BooleanEqual { left, right } => encode_scalar_binary(bytes, 7, None, left, right),
        S::IntegerEqual {
            scalar_type,
            left,
            right,
        } => encode_scalar_binary(bytes, 8, Some(*scalar_type), left, right),
        S::IntegerLessThan {
            scalar_type,
            left,
            right,
        } => encode_scalar_binary(bytes, 9, Some(*scalar_type), left, right),
        S::IntegerLessOrEqual {
            scalar_type,
            left,
            right,
        } => encode_scalar_binary(bytes, 10, Some(*scalar_type), left, right),
        S::IntegerBitwiseNot {
            scalar_type,
            operand,
        } => encode_scalar_unary(bytes, 11, Some(*scalar_type), operand),
        S::IeeeFloatBits { format, operand } => {
            bytes.u8(47);
            encode_float_format(bytes, *format);
            encode_scalar_term(bytes, operand);
        }
        S::IntegerWiden {
            source_type,
            target_type,
            operand,
        } => encode_scalar_cast(bytes, 12, *source_type, *target_type, operand),
        S::IntegerExactCast {
            source_type,
            target_type,
            operand,
        } => encode_scalar_cast(bytes, 13, *source_type, *target_type, operand),
        S::IntegerBitwiseAnd {
            scalar_type,
            left,
            right,
        } => encode_scalar_binary(bytes, 14, Some(*scalar_type), left, right),
        S::IntegerBitwiseOr {
            scalar_type,
            left,
            right,
        } => encode_scalar_binary(bytes, 15, Some(*scalar_type), left, right),
        S::IntegerBitwiseXor {
            scalar_type,
            left,
            right,
        } => encode_scalar_binary(bytes, 16, Some(*scalar_type), left, right),
        S::WrappingIntegerShiftLeft {
            value_type,
            count_type,
            value,
            count,
        } => encode_scalar_shift(bytes, 17, *value_type, *count_type, value, count),
        S::WrappingIntegerShiftRight {
            value_type,
            count_type,
            value,
            count,
        } => encode_scalar_shift(bytes, 18, *value_type, *count_type, value, count),
        S::ExactIntegerShiftRight {
            value_type,
            count_type,
            value,
            count,
        } => encode_scalar_shift(bytes, 19, *value_type, *count_type, value, count),
        S::ExactIntegerShiftLeft {
            value_type,
            count_type,
            value,
            count,
        } => encode_scalar_shift(bytes, 20, *value_type, *count_type, value, count),
        S::ExactIntegerAdd {
            scalar_type,
            left,
            right,
        } => encode_scalar_binary(bytes, 21, Some(*scalar_type), left, right),
        S::ExactIntegerSubtract {
            scalar_type,
            left,
            right,
        } => encode_scalar_binary(bytes, 22, Some(*scalar_type), left, right),
        S::ExactIntegerMultiply {
            scalar_type,
            left,
            right,
        } => encode_scalar_binary(bytes, 23, Some(*scalar_type), left, right),
        S::ExactIntegerDivide {
            scalar_type,
            left,
            right,
        } => encode_scalar_binary(bytes, 24, Some(*scalar_type), left, right),
        S::ExactIntegerRemainder {
            scalar_type,
            left,
            right,
        } => encode_scalar_binary(bytes, 25, Some(*scalar_type), left, right),
        S::WrappingIntegerDivide {
            scalar_type,
            left,
            right,
        } => encode_scalar_binary(bytes, 26, Some(*scalar_type), left, right),
        S::WrappingIntegerRemainder {
            scalar_type,
            left,
            right,
        } => encode_scalar_binary(bytes, 27, Some(*scalar_type), left, right),
        S::SaturatingIntegerDivide {
            scalar_type,
            left,
            right,
        } => encode_scalar_binary(bytes, 28, Some(*scalar_type), left, right),
        S::SaturatingIntegerRemainder {
            scalar_type,
            left,
            right,
        } => encode_scalar_binary(bytes, 29, Some(*scalar_type), left, right),
        S::WrappingIntegerAdd {
            scalar_type,
            left,
            right,
        } => encode_scalar_binary(bytes, 30, Some(*scalar_type), left, right),
        S::SaturatingIntegerAdd {
            scalar_type,
            left,
            right,
        } => encode_scalar_binary(bytes, 31, Some(*scalar_type), left, right),
        S::WrappingIntegerSubtract {
            scalar_type,
            left,
            right,
        } => encode_scalar_binary(bytes, 32, Some(*scalar_type), left, right),
        S::SaturatingIntegerSubtract {
            scalar_type,
            left,
            right,
        } => encode_scalar_binary(bytes, 33, Some(*scalar_type), left, right),
        S::WrappingIntegerMultiply {
            scalar_type,
            left,
            right,
        } => encode_scalar_binary(bytes, 34, Some(*scalar_type), left, right),
        S::SaturatingIntegerMultiply {
            scalar_type,
            left,
            right,
        } => encode_scalar_binary(bytes, 35, Some(*scalar_type), left, right),
        S::ByteSequencePredicate {
            predicate,
            root,
            path,
        } => {
            bytes.u8(39);
            bytes.u8(predicate.mask_bit());
            bytes.id(*root);
            encode_canonical_path(bytes, path);
        }
        S::StructuralRead {
            version,
            root,
            path,
            scalar_type,
        } => {
            bytes.u8(40);
            bytes.u8(match version {
                semantic_vocabulary::ContentPlaceVersion::Entry => 1,
                semantic_vocabulary::ContentPlaceVersion::Current => 2,
            });
            bytes.id(*root);
            encode_scalar_type(bytes, *scalar_type);
            encode_read_path(bytes, path);
        }
        S::ViewExtent {
            root,
            path,
            scalar_type,
        } => {
            bytes.u8(36);
            bytes.id(*root);
            encode_canonical_path(bytes, path);
            encode_integer_type(bytes, *scalar_type);
        }
    }
}

pub(super) fn encode_scalar_unary(
    bytes: &mut CanonicalBytes,
    tag: u8,
    scalar_type: Option<IntegerType>,
    operand: &ScalarTerm,
) {
    bytes.u8(tag);
    encode_optional(bytes, scalar_type.as_ref(), |bytes, value| {
        encode_integer_type(bytes, *value)
    });
    encode_scalar_term(bytes, operand);
}
pub(super) fn encode_scalar_binary(
    bytes: &mut CanonicalBytes,
    tag: u8,
    scalar_type: Option<IntegerType>,
    left: &ScalarTerm,
    right: &ScalarTerm,
) {
    bytes.u8(tag);
    encode_optional(bytes, scalar_type.as_ref(), |bytes, value| {
        encode_integer_type(bytes, *value)
    });
    encode_scalar_term(bytes, left);
    encode_scalar_term(bytes, right);
}
pub(super) fn encode_scalar_cast(
    bytes: &mut CanonicalBytes,
    tag: u8,
    source: IntegerType,
    target: IntegerType,
    operand: &ScalarTerm,
) {
    bytes.u8(tag);
    encode_integer_type(bytes, source);
    encode_integer_type(bytes, target);
    encode_scalar_term(bytes, operand);
}
pub(super) fn encode_scalar_shift(
    bytes: &mut CanonicalBytes,
    tag: u8,
    value_type: IntegerType,
    count_type: IntegerType,
    value: &ScalarTerm,
    count: &ScalarTerm,
) {
    bytes.u8(tag);
    encode_integer_type(bytes, value_type);
    encode_integer_type(bytes, count_type);
    encode_scalar_term(bytes, value);
    encode_scalar_term(bytes, count);
}

pub(super) fn encode_canonical_path(
    bytes: &mut CanonicalBytes,
    path: &[CanonicalStructuralPathSegment],
) {
    bytes.len(path.len());
    for segment in path {
        match segment {
            CanonicalStructuralPathSegment::Referent => bytes.u8(4),
            CanonicalStructuralPathSegment::Field(value) => {
                bytes.u8(1);
                bytes.id(*value);
            }
            CanonicalStructuralPathSegment::FixedIndex(value) => {
                bytes.u8(2);
                bytes.u64(*value);
            }
            CanonicalStructuralPathSegment::Case(value) => {
                bytes.u8(3);
                bytes.id(*value);
            }
        }
    }
}

fn encode_float_projection_contract(
    bytes: &mut CanonicalBytes,
    contract: &numerics::float_projection::FloatProjectionContractIdentity,
) {
    bytes.u16(contract.format);
    bytes.u8(contract.operation);
    bytes.u8(contract.declaration);
    bytes.u16(contract.catalog_version);
    bytes.bytes(&contract.commitment);
}

fn encode_float_semantic_contract(
    bytes: &mut CanonicalBytes,
    contract: &numerics::float_semantics::FloatSemanticContractIdentity,
) {
    use numerics::float_semantics::FloatSemanticOperationIdentity as Operation;
    let (tag, carrier) = match contract.operation {
        Operation::Fixed(row) => {
            bytes.u8(0);
            bytes.u8(row);
            (0, None)
        }
        Operation::FromInteger(carrier) => (1, Some(carrier)),
        Operation::ToIntegerExact(carrier) => (2, Some(carrier)),
        Operation::ToIntegerSaturating(carrier) => (3, Some(carrier)),
    };
    if let Some(carrier) = carrier {
        bytes.u8(tag);
        bytes.boolean(carrier.is_signed());
        bytes.u64(carrier.width());
    }
    bytes.u16(contract.catalog_version);
    bytes.bytes(&contract.commitment);
}

pub(super) fn encode_float_format(bytes: &mut CanonicalBytes, value: IeeeFloatFormat) {
    bytes.u8(match value {
        IeeeFloatFormat::Binary32 => 1,
        IeeeFloatFormat::Binary64 => 2,
    });
}
pub(super) fn encode_float_comparison(bytes: &mut CanonicalBytes, value: IeeeFloatComparisonKind) {
    bytes.u8(match value {
        IeeeFloatComparisonKind::Equal => 1,
        IeeeFloatComparisonKind::NotEqual => 2,
        IeeeFloatComparisonKind::LessThan => 3,
        IeeeFloatComparisonKind::LessOrEqual => 4,
        IeeeFloatComparisonKind::NotLessThan => 5,
        IeeeFloatComparisonKind::NotLessOrEqual => 6,
    });
}
macro_rules! encode_rooted_field {
    ($name:ident, $t:ty) => {
        pub(super) fn $name(bytes: &mut CanonicalBytes, value: &$t) {
            bytes.id(value.root());
            encode_canonical_path(bytes, value.path());
        }
    };
}

encode_rooted_field!(encode_float_field, IeeeFloatStructuralField);
encode_rooted_field!(encode_case_subject, StructuralCaseSubject);

#[cfg(test)]
mod tests;
