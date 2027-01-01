// Support for `search`: lazy exact-match, implication, and value-indexed CSR
// fact tables (`ExactFacts`, `ImplicationConclusions`, `BoundFacts`), plus
// `ProofSearchActivity` counters and parallel-continuation budget tracking.

use super::super::*;
use semantic_vocabulary::IntegerSign;

#[inline]
fn scalar_leaf(term: &ScalarTerm) -> bool {
    matches!(
        term,
        ScalarTerm::Value { .. }
            | semantic_vocabulary::scalar_integer_literal!()
            | ScalarTerm::Boolean(_)
            | ScalarTerm::IeeeFloatLiteral(_)
    )
}

const FNV_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0100_0000_01b3;
const FINGERPRINT_MAX_DEPTH: u8 = 4;
const FINGERPRINT_MAX_NODES: usize = 32;

#[inline]
fn mix_u64(hash: &mut u64, value: u64) {
    *hash ^= value;
    *hash = hash.wrapping_mul(FNV_PRIME);
}

#[inline]
fn mix_u8(hash: &mut u64, value: u8) {
    mix_u64(hash, u64::from(value));
}

#[inline]
fn mix_integer_type(hash: &mut u64, int_type: IntegerType) {
    mix_u64(hash, u64::from(int_type.bits().unwrap_or(0)));
    mix_u8(
        hash,
        match int_type.sign() {
            IntegerSign::Unsigned => 0,
            IntegerSign::Signed => 1,
        },
    );
}

#[inline]
fn mix_scalar_type(hash: &mut u64, scalar_type: ScalarType) {
    match scalar_type {
        ScalarType::UnsizedBoolean => {
            mix_u8(hash, 5);
        }
        ScalarType::BooleanBits(width) => {
            mix_u8(hash, 1);
            mix_u64(hash, u64::from(width.bits()));
        }
        ScalarType::Integer(int_type) => {
            mix_u8(hash, 2);
            mix_integer_type(hash, int_type);
        }
        ScalarType::IeeeFloat(format) => {
            mix_u8(hash, 3);
            mix_u8(hash, format.byte_size() as u8);
        }
        ScalarType::Callable(contract) => {
            mix_u8(hash, 4);
            mix_u64(hash, contract.get());
        }
    }
}

#[inline]
fn mix_content_version(hash: &mut u64, version: semantic_vocabulary::ContentPlaceVersion) {
    mix_u8(
        hash,
        match version {
            semantic_vocabulary::ContentPlaceVersion::Entry => 0,
            semantic_vocabulary::ContentPlaceVersion::Current => 1,
        },
    );
}

#[inline]
fn mix_float_comparison(hash: &mut u64, operator: semantic_vocabulary::IeeeFloatComparisonKind) {
    mix_u8(
        hash,
        match operator {
            semantic_vocabulary::IeeeFloatComparisonKind::Equal => 0,
            semantic_vocabulary::IeeeFloatComparisonKind::NotEqual => 1,
            semantic_vocabulary::IeeeFloatComparisonKind::LessThan => 2,
            semantic_vocabulary::IeeeFloatComparisonKind::LessOrEqual => 3,
            semantic_vocabulary::IeeeFloatComparisonKind::NotLessThan => 4,
            semantic_vocabulary::IeeeFloatComparisonKind::NotLessOrEqual => 5,
        },
    );
}

#[derive(Clone, Copy)]
enum FingerprintItem<'a> {
    Prop(&'a Proposition, u8),
    Scalar(&'a ScalarTerm, u8),
    Math(&'a IntegerMathTerm, u8),
}

fn bounded_structural_fingerprint(root: FingerprintItem<'_>) -> u64 {
    let mut hash = FNV_OFFSET_BASIS;
    let mut worklist: [Option<FingerprintItem<'_>>; FINGERPRINT_MAX_NODES] =
        [None; FINGERPRINT_MAX_NODES];
    let mut top = 1usize;
    worklist[0] = Some(root);
    let mut visited = 0usize;
    fn push<'a>(
        worklist: &mut [Option<FingerprintItem<'a>>; FINGERPRINT_MAX_NODES],
        top: &mut usize,
        item: FingerprintItem<'a>,
    ) {
        if *top < FINGERPRINT_MAX_NODES {
            worklist[*top] = Some(item);
            *top += 1;
        }
    }
    while top > 0 && visited < FINGERPRINT_MAX_NODES {
        top -= 1;
        let Some(item) = worklist[top].take() else {
            continue;
        };
        visited += 1;
        match item {
            FingerprintItem::Prop(prop, depth) => {
                mix_u8(&mut hash, 0x10);
                match prop {
                    Proposition::Truth => mix_u8(&mut hash, 0),
                    Proposition::Falsehood => mix_u8(&mut hash, 1),
                    Proposition::Equal(left, right) => {
                        mix_u8(&mut hash, 2);
                        if depth < FINGERPRINT_MAX_DEPTH {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, depth + 1),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, depth + 1),
                            );
                        }
                    }
                    Proposition::LessThan(left, right) => {
                        mix_u8(&mut hash, 3);
                        if depth < FINGERPRINT_MAX_DEPTH {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, depth + 1),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, depth + 1),
                            );
                        }
                    }
                    Proposition::LessOrEqual(left, right) => {
                        mix_u8(&mut hash, 4);
                        if depth < FINGERPRINT_MAX_DEPTH {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, depth + 1),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, depth + 1),
                            );
                        }
                    }
                    Proposition::IntegerMathEqual(left, right) => {
                        mix_u8(&mut hash, 5);
                        if depth < FINGERPRINT_MAX_DEPTH {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Math(right, depth + 1),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Math(left, depth + 1),
                            );
                        }
                    }
                    Proposition::IntegerMathLessThan(left, right) => {
                        mix_u8(&mut hash, 6);
                        if depth < FINGERPRINT_MAX_DEPTH {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Math(right, depth + 1),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Math(left, depth + 1),
                            );
                        }
                    }
                    Proposition::IntegerMathLessOrEqual(left, right) => {
                        mix_u8(&mut hash, 7);
                        if depth < FINGERPRINT_MAX_DEPTH {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Math(right, depth + 1),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Math(left, depth + 1),
                            );
                        }
                    }
                    Proposition::Conjunction(parts) => {
                        mix_u8(&mut hash, 8);
                        mix_u64(&mut hash, parts.len() as u64);
                        if depth < FINGERPRINT_MAX_DEPTH {
                            for part in parts.iter().take(4).rev() {
                                push(
                                    &mut worklist,
                                    &mut top,
                                    FingerprintItem::Prop(part, depth + 1),
                                );
                            }
                        }
                    }
                    Proposition::Disjunction(parts) => {
                        mix_u8(&mut hash, 9);
                        mix_u64(&mut hash, parts.len() as u64);
                        if depth < FINGERPRINT_MAX_DEPTH {
                            for part in parts.iter().take(4).rev() {
                                push(
                                    &mut worklist,
                                    &mut top,
                                    FingerprintItem::Prop(part, depth + 1),
                                );
                            }
                        }
                    }
                    Proposition::Implication {
                        premise,
                        conclusion,
                    } => {
                        mix_u8(&mut hash, 10);
                        if depth < FINGERPRINT_MAX_DEPTH {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Prop(conclusion, depth + 1),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Prop(premise, depth + 1),
                            );
                        }
                    }
                    Proposition::Atom(id) => {
                        mix_u8(&mut hash, 11);
                        mix_u64(&mut hash, id.get());
                    }
                    Proposition::DeclarationIdentity(identity) => {
                        mix_u8(&mut hash, 12);
                        mix_u64(&mut hash, identity.values.len() as u64);
                        mix_u64(&mut hash, u64::from(identity.left));
                        mix_u64(&mut hash, u64::from(identity.right));
                    }
                    Proposition::StructuralCaseMembership { subject, case } => {
                        mix_u8(&mut hash, 13);
                        mix_content_version(&mut hash, subject.version());
                        mix_u64(&mut hash, case.get());
                        mix_u64(&mut hash, subject.root().get());
                        mix_u64(&mut hash, subject.path().len() as u64);
                    }
                    Proposition::ScalarIeeeFloatComparison {
                        kind,
                        format,
                        left,
                        right,
                    } => {
                        mix_u8(&mut hash, 14);
                        mix_float_comparison(&mut hash, *kind);
                        mix_u8(&mut hash, format.byte_size() as u8);
                        if depth < FINGERPRINT_MAX_DEPTH {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, depth + 1),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, depth + 1),
                            );
                        }
                    }
                    Proposition::IeeeFloatComparison {
                        kind,
                        format,
                        left,
                        right,
                    } => {
                        mix_u8(&mut hash, 15);
                        mix_float_comparison(&mut hash, *kind);
                        mix_u8(&mut hash, format.byte_size() as u8);
                        mix_u64(&mut hash, left.root().get());
                        mix_u64(&mut hash, left.path().len() as u64);
                        mix_u64(&mut hash, right.root().get());
                        mix_u64(&mut hash, right.path().len() as u64);
                    }
                    Proposition::FloatIntegerConversion(conversion) => {
                        mix_u8(&mut hash, 16);
                        if depth < FINGERPRINT_MAX_DEPTH {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(&conversion.result, depth + 1),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(&conversion.source, depth + 1),
                            );
                        }
                    }
                    Proposition::IntegerIeeeFloatExact { source, target } => {
                        mix_u8(&mut hash, 17);
                        mix_u8(&mut hash, target.byte_size() as u8);
                        if depth < FINGERPRINT_MAX_DEPTH {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(source, depth + 1),
                            );
                        }
                    }
                    Proposition::IeeeFloatIntegerExact { source, target } => {
                        mix_u8(&mut hash, 18);
                        mix_integer_type(&mut hash, *target);
                        if depth < FINGERPRINT_MAX_DEPTH {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(source, depth + 1),
                            );
                        }
                    }
                    Proposition::ContentConservation(_conservation) => {
                        mix_u8(&mut hash, 19);
                    }
                    Proposition::CpuSupports(feature) => {
                        mix_u8(&mut hash, 20);
                        let (arch, tag) = feature.tags();
                        mix_u8(&mut hash, arch);
                        mix_u8(&mut hash, tag);
                    }
                    Proposition::IsMere(inner) => {
                        mix_u8(&mut hash, 21);
                        if depth < FINGERPRINT_MAX_DEPTH {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Prop(inner, depth + 1),
                            );
                        }
                    }
                    Proposition::Squash(inner) => {
                        mix_u8(&mut hash, 22);
                        if depth < FINGERPRINT_MAX_DEPTH {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Prop(inner, depth + 1),
                            );
                        }
                    }
                    Proposition::Boxed(inner) => {
                        mix_u8(&mut hash, 23);
                        if depth < FINGERPRINT_MAX_DEPTH {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Prop(inner, depth + 1),
                            );
                        }
                    }
                    Proposition::Universal {
                        carrier,
                        binder,
                        body,
                    } => {
                        mix_u8(&mut hash, 24);
                        mix_u64(&mut hash, carrier.get());
                        mix_u64(&mut hash, binder.get());
                        if depth < FINGERPRINT_MAX_DEPTH {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Prop(body, depth + 1),
                            );
                        }
                    }
                    Proposition::PortWritten { port, byte } => {
                        mix_u8(&mut hash, 25);
                        if depth < FINGERPRINT_MAX_DEPTH {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(byte, depth + 1),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(port, depth + 1),
                            );
                        }
                    }
                    Proposition::ModelSpecificWritten { index, value } => {
                        mix_u8(&mut hash, 26);
                        if depth < FINGERPRINT_MAX_DEPTH {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(value, depth + 1),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(index, depth + 1),
                            );
                        }
                    }
                }
            }
            FingerprintItem::Scalar(term, depth) => {
                mix_u8(&mut hash, 0x20);
                let next_depth = depth + 1;
                let descend = depth < FINGERPRINT_MAX_DEPTH;
                match term {
                    ScalarTerm::Value { id, scalar_type } => {
                        mix_u8(&mut hash, 0);
                        mix_u64(&mut hash, id.get());
                        mix_scalar_type(&mut hash, *scalar_type);
                    }
                    ScalarTerm::Boolean(value) => {
                        mix_u8(&mut hash, 1);
                        mix_u8(&mut hash, u8::from(*value));
                    }
                    ScalarTerm::Integer { scalar_type, value } => {
                        mix_u8(&mut hash, 2);
                        mix_integer_type(&mut hash, *scalar_type);
                        match value {
                            IntegerValue::Signed(signed) => {
                                mix_u8(&mut hash, 0);
                                mix_u64(&mut hash, *signed as u64);
                                mix_u64(&mut hash, (*signed as u128 >> 64) as u64);
                            }
                            IntegerValue::Unsigned(unsigned) => {
                                mix_u8(&mut hash, 1);
                                mix_u64(&mut hash, *unsigned as u64);
                                mix_u64(&mut hash, (*unsigned >> 64) as u64);
                            }
                        }
                    }
                    ScalarTerm::WideInteger { scalar_type, .. } => {
                        mix_u8(&mut hash, 3);
                        mix_integer_type(&mut hash, *scalar_type);
                    }
                    ScalarTerm::IeeeFloatLiteral(value) => {
                        mix_u8(&mut hash, 4);
                        match value {
                            semantic_vocabulary::IeeeFloatValue::Binary32(bits) => {
                                mix_u8(&mut hash, 32);
                                mix_u64(&mut hash, u64::from(*bits));
                            }
                            semantic_vocabulary::IeeeFloatValue::Binary64(bits) => {
                                mix_u8(&mut hash, 64);
                                mix_u64(&mut hash, *bits);
                            }
                        }
                    }
                    ScalarTerm::Application {
                        application,
                        scalar_type,
                    } => {
                        mix_u8(&mut hash, 5);
                        mix_u64(&mut hash, application.get());
                        mix_scalar_type(&mut hash, *scalar_type);
                    }
                    ScalarTerm::DeclarationApplication {
                        arguments,
                        scalar_type,
                        ..
                    } => {
                        mix_u8(&mut hash, 6);
                        mix_u64(&mut hash, arguments.len() as u64);
                        mix_scalar_type(&mut hash, *scalar_type);
                        if descend {
                            for arg in arguments.iter().take(4).rev() {
                                push(
                                    &mut worklist,
                                    &mut top,
                                    FingerprintItem::Scalar(arg, next_depth),
                                );
                            }
                        }
                    }
                    ScalarTerm::StructuralRead {
                        version,
                        root,
                        path,
                        scalar_type,
                    } => {
                        mix_u8(&mut hash, 7);
                        mix_content_version(&mut hash, *version);
                        mix_u64(&mut hash, root.get());
                        mix_u64(&mut hash, path.len() as u64);
                        mix_scalar_type(&mut hash, *scalar_type);
                    }
                    ScalarTerm::BooleanField {
                        version,
                        root,
                        path,
                        width,
                    } => {
                        mix_u8(&mut hash, 8);
                        mix_content_version(&mut hash, *version);
                        mix_u64(&mut hash, root.get());
                        mix_u64(&mut hash, path.len() as u64);
                        mix_u64(&mut hash, u64::from(width.bits()));
                    }
                    ScalarTerm::IntegerField {
                        version,
                        root,
                        path,
                        scalar_type,
                    } => {
                        mix_u8(&mut hash, 9);
                        mix_content_version(&mut hash, *version);
                        mix_u64(&mut hash, root.get());
                        mix_u64(&mut hash, path.len() as u64);
                        mix_integer_type(&mut hash, *scalar_type);
                    }
                    ScalarTerm::IeeeFloatField {
                        version,
                        root,
                        path,
                        format,
                    } => {
                        mix_u8(&mut hash, 10);
                        mix_content_version(&mut hash, *version);
                        mix_u64(&mut hash, root.get());
                        mix_u64(&mut hash, path.len() as u64);
                        mix_u8(&mut hash, format.byte_size() as u8);
                    }
                    ScalarTerm::ViewExtent {
                        root,
                        path,
                        scalar_type,
                    } => {
                        mix_u8(&mut hash, 11);
                        mix_u64(&mut hash, root.get());
                        mix_u64(&mut hash, path.len() as u64);
                        mix_integer_type(&mut hash, *scalar_type);
                    }
                    ScalarTerm::ByteSequencePredicate {
                        predicate,
                        root,
                        path,
                    } => {
                        mix_u8(&mut hash, 12);
                        mix_u8(
                            &mut hash,
                            match predicate {
                                semantic_vocabulary::ByteSequencePredicate::ValidUtf8 => 0,
                                semantic_vocabulary::ByteSequencePredicate::NoNul => 1,
                                semantic_vocabulary::ByteSequencePredicate::AsciiOnly => 2,
                                semantic_vocabulary::ByteSequencePredicate::NonEmpty => 3,
                            },
                        );
                        mix_u64(&mut hash, root.get());
                        mix_u64(&mut hash, path.len() as u64);
                    }
                    ScalarTerm::BooleanNot { operand } => {
                        mix_u8(&mut hash, 13);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(operand, next_depth),
                            );
                        }
                    }
                    ScalarTerm::IntegerBitwiseNot {
                        scalar_type,
                        operand,
                    } => {
                        mix_u8(&mut hash, 14);
                        mix_integer_type(&mut hash, *scalar_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(operand, next_depth),
                            );
                        }
                    }
                    ScalarTerm::IntegerWiden {
                        source_type,
                        target_type,
                        operand,
                    } => {
                        mix_u8(&mut hash, 15);
                        mix_integer_type(&mut hash, *source_type);
                        mix_integer_type(&mut hash, *target_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(operand, next_depth),
                            );
                        }
                    }
                    ScalarTerm::IntegerExactCast {
                        source_type,
                        target_type,
                        operand,
                    } => {
                        mix_u8(&mut hash, 16);
                        mix_integer_type(&mut hash, *source_type);
                        mix_integer_type(&mut hash, *target_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(operand, next_depth),
                            );
                        }
                    }
                    ScalarTerm::IeeeFloatBits { format, operand } => {
                        mix_u8(&mut hash, 17);
                        mix_u8(&mut hash, format.byte_size() as u8);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(operand, next_depth),
                            );
                        }
                    }
                    ScalarTerm::BooleanEqual { left, right } => {
                        mix_u8(&mut hash, 18);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, next_depth),
                            );
                        }
                    }
                    ScalarTerm::IntegerEqual {
                        scalar_type,
                        left,
                        right,
                    } => {
                        mix_u8(&mut hash, 19);
                        mix_integer_type(&mut hash, *scalar_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, next_depth),
                            );
                        }
                    }
                    ScalarTerm::IntegerLessThan {
                        scalar_type,
                        left,
                        right,
                    } => {
                        mix_u8(&mut hash, 20);
                        mix_integer_type(&mut hash, *scalar_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, next_depth),
                            );
                        }
                    }
                    ScalarTerm::IntegerLessOrEqual {
                        scalar_type,
                        left,
                        right,
                    } => {
                        mix_u8(&mut hash, 21);
                        mix_integer_type(&mut hash, *scalar_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, next_depth),
                            );
                        }
                    }
                    ScalarTerm::IntegerBitwiseAnd {
                        scalar_type,
                        left,
                        right,
                    } => {
                        mix_u8(&mut hash, 22);
                        mix_integer_type(&mut hash, *scalar_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, next_depth),
                            );
                        }
                    }
                    ScalarTerm::IntegerBitwiseOr {
                        scalar_type,
                        left,
                        right,
                    } => {
                        mix_u8(&mut hash, 23);
                        mix_integer_type(&mut hash, *scalar_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, next_depth),
                            );
                        }
                    }
                    ScalarTerm::IntegerBitwiseXor {
                        scalar_type,
                        left,
                        right,
                    } => {
                        mix_u8(&mut hash, 24);
                        mix_integer_type(&mut hash, *scalar_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, next_depth),
                            );
                        }
                    }
                    ScalarTerm::ExactIntegerAdd {
                        scalar_type,
                        left,
                        right,
                    } => {
                        mix_u8(&mut hash, 25);
                        mix_integer_type(&mut hash, *scalar_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, next_depth),
                            );
                        }
                    }
                    ScalarTerm::ExactIntegerSubtract {
                        scalar_type,
                        left,
                        right,
                    } => {
                        mix_u8(&mut hash, 26);
                        mix_integer_type(&mut hash, *scalar_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, next_depth),
                            );
                        }
                    }
                    ScalarTerm::ExactIntegerMultiply {
                        scalar_type,
                        left,
                        right,
                    } => {
                        mix_u8(&mut hash, 27);
                        mix_integer_type(&mut hash, *scalar_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, next_depth),
                            );
                        }
                    }
                    ScalarTerm::ExactIntegerDivide {
                        scalar_type,
                        left,
                        right,
                    } => {
                        mix_u8(&mut hash, 28);
                        mix_integer_type(&mut hash, *scalar_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, next_depth),
                            );
                        }
                    }
                    ScalarTerm::ExactIntegerRemainder {
                        scalar_type,
                        left,
                        right,
                    } => {
                        mix_u8(&mut hash, 29);
                        mix_integer_type(&mut hash, *scalar_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, next_depth),
                            );
                        }
                    }
                    ScalarTerm::WrappingIntegerAdd {
                        scalar_type,
                        left,
                        right,
                    } => {
                        mix_u8(&mut hash, 30);
                        mix_integer_type(&mut hash, *scalar_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, next_depth),
                            );
                        }
                    }
                    ScalarTerm::WrappingIntegerSubtract {
                        scalar_type,
                        left,
                        right,
                    } => {
                        mix_u8(&mut hash, 31);
                        mix_integer_type(&mut hash, *scalar_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, next_depth),
                            );
                        }
                    }
                    ScalarTerm::WrappingIntegerMultiply {
                        scalar_type,
                        left,
                        right,
                    } => {
                        mix_u8(&mut hash, 32);
                        mix_integer_type(&mut hash, *scalar_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, next_depth),
                            );
                        }
                    }
                    ScalarTerm::WrappingIntegerDivide {
                        scalar_type,
                        left,
                        right,
                    } => {
                        mix_u8(&mut hash, 33);
                        mix_integer_type(&mut hash, *scalar_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, next_depth),
                            );
                        }
                    }
                    ScalarTerm::WrappingIntegerRemainder {
                        scalar_type,
                        left,
                        right,
                    } => {
                        mix_u8(&mut hash, 34);
                        mix_integer_type(&mut hash, *scalar_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, next_depth),
                            );
                        }
                    }
                    ScalarTerm::SaturatingIntegerAdd {
                        scalar_type,
                        left,
                        right,
                    } => {
                        mix_u8(&mut hash, 35);
                        mix_integer_type(&mut hash, *scalar_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, next_depth),
                            );
                        }
                    }
                    ScalarTerm::SaturatingIntegerSubtract {
                        scalar_type,
                        left,
                        right,
                    } => {
                        mix_u8(&mut hash, 36);
                        mix_integer_type(&mut hash, *scalar_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, next_depth),
                            );
                        }
                    }
                    ScalarTerm::SaturatingIntegerMultiply {
                        scalar_type,
                        left,
                        right,
                    } => {
                        mix_u8(&mut hash, 37);
                        mix_integer_type(&mut hash, *scalar_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, next_depth),
                            );
                        }
                    }
                    ScalarTerm::SaturatingIntegerDivide {
                        scalar_type,
                        left,
                        right,
                    } => {
                        mix_u8(&mut hash, 38);
                        mix_integer_type(&mut hash, *scalar_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, next_depth),
                            );
                        }
                    }
                    ScalarTerm::SaturatingIntegerRemainder {
                        scalar_type,
                        left,
                        right,
                    } => {
                        mix_u8(&mut hash, 39);
                        mix_integer_type(&mut hash, *scalar_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(left, next_depth),
                            );
                        }
                    }
                    ScalarTerm::WrappingIntegerShiftLeft {
                        value_type,
                        count_type,
                        value,
                        count,
                    } => {
                        mix_u8(&mut hash, 40);
                        mix_integer_type(&mut hash, *value_type);
                        mix_integer_type(&mut hash, *count_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(count, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(value, next_depth),
                            );
                        }
                    }
                    ScalarTerm::WrappingIntegerShiftRight {
                        value_type,
                        count_type,
                        value,
                        count,
                    } => {
                        mix_u8(&mut hash, 41);
                        mix_integer_type(&mut hash, *value_type);
                        mix_integer_type(&mut hash, *count_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(count, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(value, next_depth),
                            );
                        }
                    }
                    ScalarTerm::ExactIntegerShiftLeft {
                        value_type,
                        count_type,
                        value,
                        count,
                    } => {
                        mix_u8(&mut hash, 42);
                        mix_integer_type(&mut hash, *value_type);
                        mix_integer_type(&mut hash, *count_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(count, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(value, next_depth),
                            );
                        }
                    }
                    ScalarTerm::ExactIntegerShiftRight {
                        value_type,
                        count_type,
                        value,
                        count,
                    } => {
                        mix_u8(&mut hash, 43);
                        mix_integer_type(&mut hash, *value_type);
                        mix_integer_type(&mut hash, *count_type);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(count, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(value, next_depth),
                            );
                        }
                    }
                }
            }
            FingerprintItem::Math(term, depth) => {
                mix_u8(&mut hash, 0x30);
                let next_depth = depth + 1;
                let descend = depth < FINGERPRINT_MAX_DEPTH;
                match term {
                    IntegerMathTerm::IntegerLiteral(literal) => {
                        mix_u8(&mut hash, 0);
                        mix_u8(&mut hash, u8::from(literal.negative()));
                        mix_u64(&mut hash, literal.magnitude() as u64);
                        mix_u64(&mut hash, (literal.magnitude() >> 64) as u64);
                    }
                    IntegerMathTerm::MathValue { source_type, value } => {
                        mix_u8(&mut hash, 1);
                        mix_integer_type(&mut hash, *source_type);
                        mix_u64(&mut hash, value.get());
                    }
                    IntegerMathTerm::Embed(scalar) => {
                        mix_u8(&mut hash, 2);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Scalar(scalar, next_depth),
                            );
                        }
                    }
                    IntegerMathTerm::Add(left, right) => {
                        mix_u8(&mut hash, 3);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Math(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Math(left, next_depth),
                            );
                        }
                    }
                    IntegerMathTerm::Subtract(left, right) => {
                        mix_u8(&mut hash, 4);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Math(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Math(left, next_depth),
                            );
                        }
                    }
                    IntegerMathTerm::Multiply(left, right) => {
                        mix_u8(&mut hash, 5);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Math(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Math(left, next_depth),
                            );
                        }
                    }
                    IntegerMathTerm::ShiftLeft { value, count } => {
                        mix_u8(&mut hash, 6);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Math(count, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Math(value, next_depth),
                            );
                        }
                    }
                    IntegerMathTerm::Quotient(left, right) => {
                        mix_u8(&mut hash, 7);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Math(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Math(left, next_depth),
                            );
                        }
                    }
                    IntegerMathTerm::Remainder(left, right) => {
                        mix_u8(&mut hash, 8);
                        if descend {
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Math(right, next_depth),
                            );
                            push(
                                &mut worklist,
                                &mut top,
                                FingerprintItem::Math(left, next_depth),
                            );
                        }
                    }
                }
            }
        }
    }
    hash
}

#[inline]
fn fingerprint_scalar_pair(tag: u8, left: &ScalarTerm, right: &ScalarTerm) -> u64 {
    let mut hash = FNV_OFFSET_BASIS;
    mix_u8(&mut hash, 0x10);
    mix_u8(&mut hash, tag);
    mix_u64(
        &mut hash,
        bounded_structural_fingerprint(FingerprintItem::Scalar(left, 1)),
    );
    mix_u64(
        &mut hash,
        bounded_structural_fingerprint(FingerprintItem::Scalar(right, 1)),
    );
    hash
}

#[inline]
fn exact_fact_fallback_bucket(
    hash_builder: &impl BuildHasher,
    proposition: &Proposition,
) -> (u8, u64) {
    let tag = match proposition {
        Proposition::Truth => return (0, 0),
        Proposition::Falsehood => return (1, 0),
        Proposition::Equal(left, right) => return (2, fingerprint_scalar_pair(2, left, right)),
        Proposition::LessThan(left, right) => return (3, fingerprint_scalar_pair(3, left, right)),
        Proposition::LessOrEqual(left, right) => {
            return (4, fingerprint_scalar_pair(4, left, right));
        }
        Proposition::IntegerMathEqual(..) => 5,
        Proposition::IntegerMathLessThan(..) => 6,
        Proposition::IntegerMathLessOrEqual(..) => 7,
        Proposition::Conjunction(_) => 8,
        Proposition::Disjunction(parts) => return (9, parts.len() as u64),
        Proposition::Implication { premise, .. } => {
            return (
                10,
                ImplicationConclusions::predicate_key(hash_builder, premise),
            );
        }
        Proposition::Atom(id) => return (11, id.get()),
        Proposition::DeclarationIdentity(_) => 12,
        Proposition::StructuralCaseMembership { .. } => 13,
        Proposition::ScalarIeeeFloatComparison { .. } => 14,
        Proposition::IeeeFloatComparison { .. } => 15,
        Proposition::FloatIntegerConversion(_) => 16,
        Proposition::IntegerIeeeFloatExact { .. } => 17,
        Proposition::IeeeFloatIntegerExact { .. } => 18,
        Proposition::ContentConservation(_) => 19,
        Proposition::CpuSupports(_) => 20,
        Proposition::IsMere(_) => 21,
        Proposition::Squash(_) => 22,
        Proposition::Boxed(_) => 23,
        Proposition::Universal { .. } => 24,
        Proposition::PortWritten { .. } => 25,
        Proposition::ModelSpecificWritten { .. } => 26,
    };
    (
        tag,
        bounded_structural_fingerprint(FingerprintItem::Prop(proposition, 0)),
    )
}

/// Key into `ExactFacts::positions`: non-hash-eligible facts stay partitioned by
/// non-recursive variant/head tags without hashing any recursive terms, while
/// leaf facts use their full hash.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::proofs::prove) enum ExactKey {
    Fallback(u8, u64),
    Hashed(u64),
}

impl ExactKey {
    #[cfg(test)]
    pub(in crate::proofs::prove) const fn is_fallback(self) -> bool {
        matches!(self, Self::Fallback(..))
    }
}

/// Hash only terms whose existing derived hash cannot recurse. Proposition's
/// logical traversal is iterative, but scalar and mathematical terms still
/// derive recursive Hash. Other forms keep exact equality in variant-partitioned
/// fallback buckets. Equal propositions always make the same eligibility choice.
pub(in crate::proofs::prove) fn exact_fact_hash_eligible(proposition: &Proposition) -> bool {
    match proposition {
        Proposition::Truth | Proposition::Falsehood => true,
        Proposition::Equal(left, right)
        | Proposition::LessThan(left, right)
        | Proposition::LessOrEqual(left, right) => scalar_leaf(left) && scalar_leaf(right),
        Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => false,
    }
}

/// Match an implication by its conclusion before attempting to prove its
/// premise. Simple comparisons get their own keys. Other conclusions share
/// a bucket with predicates of the same kind. Exact matching still decides
/// which rows to try, in the order the premises supplied them.
pub(in crate::proofs::prove) struct ImplicationConclusions {
    pub(in crate::proofs::prove) hash_builder: CandidateHash,
    pub(in crate::proofs::prove) positions: Vec<(u64, usize)>,
}

impl ImplicationConclusions {
    pub(in crate::proofs::prove) fn new(facts: &[Fact]) -> Self {
        let mut index = Self {
            hash_builder: CandidateHash::default(),
            positions: Vec::new(),
        };
        for (ordinal, fact) in facts.iter().enumerate() {
            if let Proposition::Implication { conclusion, .. } = fact.proposition() {
                index.positions.push((index.key(conclusion), ordinal));
            }
        }
        if index.positions.len() > 1 && !index.positions.is_sorted() {
            index.positions.sort_unstable();
        }
        index
    }

    pub(in crate::proofs::prove) fn key(&self, proposition: &Proposition) -> u64 {
        Self::predicate_key(&self.hash_builder, proposition)
    }

    // The exact fact table indexes implication premises using the same
    // bounded key as the conclusion index. Never hash through recursive terms.
    fn predicate_key(hash_builder: &impl BuildHasher, proposition: &Proposition) -> u64 {
        let endpoints = if exact_fact_hash_eligible(proposition) {
            match proposition {
                Proposition::Equal(left, right) => {
                    // Equality matches in either order. Only the matching
                    // rule below can decide whether the terms are equal.
                    let left_key = hash_builder.hash_one(left);
                    let right_key = hash_builder.hash_one(right);
                    Some(if left_key <= right_key {
                        [left_key, right_key]
                    } else {
                        [right_key, left_key]
                    })
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::Conjunction(_)
                | Proposition::Disjunction(_)
                | Proposition::Implication { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => {
                    Some([hash_builder.hash_one(proposition), 0])
                }
            }
        } else {
            match proposition {
                Proposition::Equal(left, right) => {
                    let left_key = bounded_structural_fingerprint(FingerprintItem::Scalar(left, 0));
                    let right_key =
                        bounded_structural_fingerprint(FingerprintItem::Scalar(right, 0));
                    Some(if left_key <= right_key {
                        [left_key, right_key]
                    } else {
                        [right_key, left_key]
                    })
                }
                Proposition::IntegerMathEqual(left, right) => {
                    let left_key = bounded_structural_fingerprint(FingerprintItem::Math(left, 0));
                    let right_key = bounded_structural_fingerprint(FingerprintItem::Math(right, 0));
                    Some(if left_key <= right_key {
                        [left_key, right_key]
                    } else {
                        [right_key, left_key]
                    })
                }
                Proposition::Conjunction(_) | Proposition::Disjunction(_) => None,
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::Implication { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => Some([
                    bounded_structural_fingerprint(FingerprintItem::Prop(proposition, 0)),
                    0,
                ]),
            }
        };
        hash_builder.hash_one((std::mem::discriminant(proposition), endpoints))
    }

    pub(in crate::proofs::prove) fn candidates(
        &self,
        goal: &Proposition,
    ) -> std::ops::Range<usize> {
        if self.positions.is_empty() {
            return 0..0;
        }
        let key = self.key(goal);
        let start = self.positions.partition_point(|&(stored, _)| stored < key);
        let len = self.positions[start..]
            .iter()
            .take_while(|&&(stored, _)| stored == key)
            .count();
        start..start + len
    }
}

/// Find an equal fact without scanning unrelated predicates for every goal.
/// Facts are immutable after Known finishes; each prover owns its own index.
/// Hashes only choose candidates: existing equality decides them, in original
/// ordinal order even when hashes collide. Store no cloned propositions or
/// answers that could cross a branch's premise context.
#[derive(Default)]
pub(in crate::proofs::prove) struct ExactFacts<S = CandidateHash> {
    pub(in crate::proofs::prove) hash_builder: S,
    pub(in crate::proofs::prove) positions: Vec<(u32, ExactKey, usize)>,
    next: Vec<usize>,
    epoch: u32,
    #[cfg(test)]
    pub(in crate::proofs::prove) broad_count: usize,
    tail: Vec<(ExactKey, usize)>, // Small unsorted branch-local suffix in increasing fact ordinal order (avoids cloning/merging `positions` on child splits).
    first_falsehood: Option<usize>, // Earliest `Proposition::Falsehood` fact ordinal, if any.
}

impl ExactFacts {
    #[cfg(test)]
    pub(in crate::proofs::prove) fn new(facts: &[Fact]) -> Self {
        Self::with_hasher(facts, CandidateHash::default())
    }

    pub(in crate::proofs::prove) fn clear(&mut self) {
        self.next.clear();
        self.tail.clear();
        if self.tail.capacity() > 8192 {
            self.tail = Vec::new();
        }
        self.first_falsehood = None;
    }

    /// Reuse the immutable parent prefix in place for a child branch
    /// and append only `facts[parent_len..]` to the small branch-local `tail`,
    /// eliminating O(parent) allocation and merge work on every case split.
    pub(in crate::proofs::prove) fn push_range(
        &mut self,
        facts: &[Fact],
        start: usize,
    ) -> (usize, Option<usize>) {
        let tail_watermark = self.tail.len();
        let saved_first_falsehood = self.first_falsehood;
        let tail_added = facts.len().saturating_sub(start);
        self.tail.reserve(tail_added);
        for (offset, fact) in facts[start..].iter().enumerate() {
            let ordinal = start + offset;
            if matches!(fact.proposition(), Proposition::Falsehood)
                && self.first_falsehood.is_none()
            {
                self.first_falsehood = Some(ordinal);
            }
            let key = self.key(fact.proposition());
            self.tail.push((key, ordinal));
        }
        (tail_watermark, saved_first_falsehood)
    }

    pub(in crate::proofs::prove) fn truncate_tail(
        &mut self,
        tail_watermark: usize,
        saved_first_falsehood: Option<usize>,
    ) {
        self.tail.truncate(tail_watermark);
        self.first_falsehood = saved_first_falsehood;
    }
}

impl<S: BuildHasher> ExactFacts<S> {
    #[cfg(test)]
    pub(in crate::proofs::prove) fn with_hasher(facts: &[Fact], hash_builder: S) -> Self {
        let mut index = Self {
            hash_builder,
            positions: Vec::new(),
            next: Vec::new(),
            epoch: 0,
            broad_count: 0,
            tail: Vec::new(),
            first_falsehood: None,
        };
        index.prepare(facts);
        index
    }

    pub(in crate::proofs::prove) fn prepare(&mut self, facts: &[Fact]) {
        debug_assert!(self.tail.is_empty() && self.first_falsehood.is_none());
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.positions.clear();
            self.epoch = 1;
        }
        #[cfg(test)]
        {
            self.broad_count = 0;
        }
        let size = (facts.len() * 2).next_power_of_two();
        if self.positions.len() < size {
            self.positions.resize(size, (0, ExactKey::Hashed(0), 0));
        }
        self.next.resize(facts.len(), usize::MAX);
        // Prepend in reverse so equal keys retain ascending premise order.
        for (ordinal, fact) in facts.iter().enumerate().rev() {
            if matches!(fact.proposition(), Proposition::Falsehood) {
                self.first_falsehood = Some(ordinal);
            }
            let key = self.key(fact.proposition());
            #[cfg(test)]
            {
                self.broad_count += usize::from(key.is_fallback());
            }
            let slot = self.slot(key);
            if self.positions[slot].0 == self.epoch {
                self.next[ordinal] = self.positions[slot].2;
            }
            self.positions[slot] = (self.epoch, key, ordinal);
        }
    }

    fn slot(&self, key: ExactKey) -> usize {
        let hash = match key {
            ExactKey::Hashed(hash) => hash,
            ExactKey::Fallback(tag, head) => head.wrapping_mul(0x9e3779b97f4a7c15) ^ u64::from(tag),
        };
        let mask = self.positions.len() - 1;
        let mut slot = (hash ^ (hash >> 32)) as usize & mask;
        while self.positions[slot].0 == self.epoch && self.positions[slot].1 != key {
            slot = (slot + 1) & mask;
        }
        slot
    }

    fn candidates(&self, key: ExactKey) -> impl Iterator<Item = usize> + '_ {
        let first = if self.next.is_empty() {
            None
        } else {
            let (epoch, _, ordinal) = self.positions[self.slot(key)];
            (epoch == self.epoch).then_some(ordinal)
        };
        std::iter::successors(first, |&ordinal| {
            let next = self.next[ordinal];
            (next != usize::MAX).then_some(next)
        })
    }

    pub(in crate::proofs::prove) const fn falsehood_fact(&self) -> Option<usize> {
        self.first_falsehood
    }

    pub(in crate::proofs::prove) fn has_disjunction_of_len(&self, arity: usize) -> bool {
        let key = ExactKey::Fallback(9, arity as u64);
        self.candidates(key).next().is_some() || self.tail.iter().any(|&(stored, _)| stored == key)
    }

    pub(in crate::proofs::prove) fn key(&self, proposition: &Proposition) -> ExactKey {
        if exact_fact_hash_eligible(proposition) {
            let hash = match proposition {
                Proposition::Truth => self.hash_builder.hash_one(0u8),
                Proposition::Falsehood => self.hash_builder.hash_one(1u8),
                Proposition::Equal(left, right) => self.hash_builder.hash_one((2u8, left, right)),
                Proposition::LessThan(left, right) => {
                    self.hash_builder.hash_one((3u8, left, right))
                }
                Proposition::LessOrEqual(left, right) => {
                    self.hash_builder.hash_one((4u8, left, right))
                }
                Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::Conjunction(_)
                | Proposition::Disjunction(_)
                | Proposition::Implication { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => {
                    unreachable!("exact_fact_hash_eligible matched unexpected variant")
                }
            };
            ExactKey::Hashed(hash)
        } else {
            let (tag, head) = exact_fact_fallback_bucket(&self.hash_builder, proposition);
            ExactKey::Fallback(tag, head)
        }
    }

    fn find_by_key(
        &self,
        facts: &[Fact],
        key: ExactKey,
        matches_goal: impl Fn(&Proposition) -> bool,
        activity: &mut ProofSearchActivity,
    ) -> Option<usize> {
        #[cfg(test)]
        let mut comparisons = 0usize;
        let found = self
            .candidates(key)
            .find(|&ordinal| {
                #[cfg(test)]
                {
                    comparisons = comparisons.saturating_add(1);
                }
                matches_goal(facts[ordinal].proposition())
            })
            .or_else(|| {
                self.tail.iter().find_map(|&(stored, ordinal)| {
                    if stored != key {
                        return None;
                    }
                    #[cfg(test)]
                    {
                        comparisons = comparisons.saturating_add(1);
                    }
                    matches_goal(facts[ordinal].proposition()).then_some(ordinal)
                })
            });
        #[cfg(test)]
        {
            let work = &mut activity.exact_fact_work;
            work.lookups = work.lookups.saturating_add(1);
            work.comparisons = work.comparisons.saturating_add(comparisons);
            if found.is_none() {
                work.misses = work.misses.saturating_add(1);
                work.miss_comparisons = work.miss_comparisons.saturating_add(comparisons);
            }
            if key.is_fallback() {
                work.fallback_lookups = work.fallback_lookups.saturating_add(1);
                work.fallback_comparisons = work.fallback_comparisons.saturating_add(comparisons);
                if found.is_none() {
                    work.fallback_misses = work.fallback_misses.saturating_add(1);
                    work.fallback_miss_comparisons =
                        work.fallback_miss_comparisons.saturating_add(comparisons);
                }
            }
        }
        #[cfg(not(test))]
        let _ = activity;
        found
    }

    pub(in crate::proofs::prove) fn find(
        &self,
        facts: &[Fact],
        goal: &Proposition,
        activity: &mut ProofSearchActivity,
    ) -> Option<usize> {
        self.find_by_key(facts, self.key(goal), |prop| prop == goal, activity)
    }

    pub(in crate::proofs::prove) fn find_reversed_equal(
        &self,
        facts: &[Fact],
        left: &ScalarTerm,
        right: &ScalarTerm,
        activity: &mut ProofSearchActivity,
    ) -> Option<usize> {
        let key = if scalar_leaf(right) && scalar_leaf(left) {
            ExactKey::Hashed(self.hash_builder.hash_one((2u8, right, left)))
        } else {
            ExactKey::Fallback(2, fingerprint_scalar_pair(2, right, left))
        };
        self.find_by_key(
            facts,
            key,
            |prop| matches!(prop, Proposition::Equal(a, b) if a == right && b == left),
            activity,
        )
    }

    pub(in crate::proofs::prove) fn find_less_than(
        &self,
        facts: &[Fact],
        left: &ScalarTerm,
        right: &ScalarTerm,
        activity: &mut ProofSearchActivity,
    ) -> Option<usize> {
        let key = if scalar_leaf(left) && scalar_leaf(right) {
            ExactKey::Hashed(self.hash_builder.hash_one((3u8, left, right)))
        } else {
            ExactKey::Fallback(3, fingerprint_scalar_pair(3, left, right))
        };
        self.find_by_key(
            facts,
            key,
            |prop| matches!(prop, Proposition::LessThan(a, b) if a == left && b == right),
            activity,
        )
    }

    pub(in crate::proofs::prove) fn contains_without_accounting(
        &self,
        facts: &[Fact],
        target: &Proposition,
    ) -> bool {
        let key = self.key(target);
        self.candidates(key)
            .any(|ordinal| facts[ordinal].proposition() == target)
            || self
                .tail
                .iter()
                .any(|&(stored, ordinal)| stored == key && facts[ordinal].proposition() == target)
    }

    /// Avoid scanning every implication for every conjunct of every arm.
    /// The candidate key permits reversed equalities, but only a negation
    /// query may match one. Branch normalization requires the exact premise.
    fn implication_candidates(&self, target: &Proposition) -> impl Iterator<Item = usize> + '_ {
        let key = ExactKey::Fallback(
            10,
            ImplicationConclusions::predicate_key(&self.hash_builder, target),
        );
        self.candidates(key)
    }

    pub(in crate::proofs::prove) fn has_implication_premise(
        &self,
        facts: &[Fact],
        target: &Proposition,
    ) -> bool {
        self.implication_candidates(target)
            .chain(self.tail.iter().map(|&(_, ordinal)| ordinal))
            .any(|ordinal| {
                matches!(
                    facts[ordinal].proposition(),
                    Proposition::Implication { premise, .. } if premise.as_ref() == target
                )
            })
    }

    pub(in crate::proofs::prove) fn has_negation(
        &self,
        facts: &[Fact],
        target: &Proposition,
    ) -> bool {
        self.implication_candidates(target).any(|ordinal| {
            let Proposition::Implication {
                premise,
                conclusion,
            } = facts[ordinal].proposition()
            else {
                return false;
            };
            if !matches!(conclusion.as_ref(), Proposition::Falsehood) {
                return false;
            }
            if premise.as_ref() == target {
                return true;
            }
            matches!(
                (premise.as_ref(), target),
                (Proposition::Equal(a, b), Proposition::Equal(c, d)) if a == d && b == c
            )
        })
    }
}

#[cfg(test)]
#[derive(Debug, Default)]
pub(in crate::proofs::prove) struct ExactFactWork {
    pub(in crate::proofs::prove) prepared_facts: usize,
    pub(in crate::proofs::prove) prepared_fallback_facts: usize,
    pub(in crate::proofs::prove) lookups: usize,
    pub(in crate::proofs::prove) comparisons: usize,
    pub(in crate::proofs::prove) misses: usize,
    pub(in crate::proofs::prove) miss_comparisons: usize,
    pub(in crate::proofs::prove) fallback_lookups: usize,
    pub(in crate::proofs::prove) fallback_comparisons: usize,
    pub(in crate::proofs::prove) fallback_misses: usize,
    pub(in crate::proofs::prove) fallback_miss_comparisons: usize,
}

#[cfg(test)]
impl ExactFactWork {
    pub(in crate::proofs::prove) fn merge(&mut self, other: Self) {
        self.prepared_facts = self.prepared_facts.saturating_add(other.prepared_facts);
        self.prepared_fallback_facts = self
            .prepared_fallback_facts
            .saturating_add(other.prepared_fallback_facts);
        self.lookups = self.lookups.saturating_add(other.lookups);
        self.comparisons = self.comparisons.saturating_add(other.comparisons);
        self.misses = self.misses.saturating_add(other.misses);
        self.miss_comparisons = self.miss_comparisons.saturating_add(other.miss_comparisons);
        self.fallback_lookups = self.fallback_lookups.saturating_add(other.fallback_lookups);
        self.fallback_comparisons = self
            .fallback_comparisons
            .saturating_add(other.fallback_comparisons);
        self.fallback_misses = self.fallback_misses.saturating_add(other.fallback_misses);
        self.fallback_miss_comparisons = self
            .fallback_miss_comparisons
            .saturating_add(other.fallback_miss_comparisons);
    }
}

/// Flat two-pass CSR index mapping `ValueFamily` members (and rare overflow
/// values via a flat sorted CSR) to strictly ascending fact ordinals. Mirrors
/// `proofs/search/fact_tables.omg` so empty tables (such as `disjunctions_by_value`
/// when no unanimous disjunctions exist) allocate zero bytes and non-empty tables
/// avoid per-value heap `Vec`s.
#[derive(Default)]
pub(in crate::proofs::prove) struct ValueFactCsr {
    offsets: Vec<u32>, // Row offsets (`family.len() + 1`) into `facts`; empty if no member facts exist.
    facts: Vec<usize>, // Strictly ascending `Prover::facts` ordinals per dense `ValueFamily` slot.
    overflow_keys: Vec<ValueId>, // Sorted unique `ValueId`s outside dense family slots.
    overflow_offsets: Vec<u32>, // Row offsets (`overflow_keys.len() + 1`) into `overflow_facts`.
    overflow_facts: Vec<usize>, // Strictly ascending `Prover::facts` ordinals per overflow key.
}

impl ValueFactCsr {
    fn pack_overflow_pairs(
        mut overflow_pairs: Vec<(ValueId, usize)>,
    ) -> (Vec<ValueId>, Vec<u32>, Vec<usize>) {
        if overflow_pairs.is_empty() {
            return (Vec::new(), Vec::new(), Vec::new());
        }
        if overflow_pairs.windows(2).any(|pair| pair[0] >= pair[1]) {
            overflow_pairs.sort_unstable();
            overflow_pairs.dedup();
        }
        let mut overflow_keys = Vec::new();
        let mut overflow_offsets = Vec::new();
        let mut overflow_facts = Vec::with_capacity(overflow_pairs.len());
        overflow_offsets.push(0u32);
        for (value, fact_index) in overflow_pairs {
            if overflow_keys.last() != Some(&value) {
                if !overflow_keys.is_empty() {
                    overflow_offsets.push(overflow_facts.len() as u32);
                }
                overflow_keys.push(value);
            }
            overflow_facts.push(fact_index);
        }
        overflow_offsets.push(overflow_facts.len() as u32);
        (overflow_keys, overflow_offsets, overflow_facts)
    }

    #[cfg(test)]
    fn from_member_pairs(
        member_count: usize,
        pairs: &[(usize, usize)],
        overflow_pairs: Vec<(ValueId, usize)>,
    ) -> Self {
        Self::default().pack(member_count, pairs, overflow_pairs)
    }

    fn pack(
        self,
        member_count: usize,
        pairs: &[(usize, usize)],
        overflow_pairs: Vec<(ValueId, usize)>,
    ) -> Self {
        let mut offsets = self.offsets;
        let mut facts = self.facts;
        let (overflow_keys, overflow_offsets, overflow_facts) =
            Self::pack_overflow_pairs(overflow_pairs);
        if pairs.is_empty() {
            return Self {
                offsets,
                facts,
                overflow_keys,
                overflow_offsets,
                overflow_facts,
            };
        }
        offsets.resize(member_count + 1, 0);
        for &(slot, _) in pairs {
            offsets[slot + 1] += 1;
        }
        for slot in 0..member_count {
            offsets[slot + 1] += offsets[slot];
        }
        let total = offsets[member_count] as usize;
        facts.resize(total, 0);
        for &(slot, fact_index) in pairs {
            let write_pos = offsets[slot] as usize;
            facts[write_pos] = fact_index;
            offsets[slot] = (write_pos + 1) as u32;
        }
        offsets.copy_within(0..member_count, 1);
        offsets[0] = 0;
        Self {
            offsets,
            facts,
            overflow_keys,
            overflow_offsets,
            overflow_facts,
        }
    }

    fn get(&self, family: &crate::known::ValueFamily, value: ValueId) -> &[usize] {
        if let Some(slot) = family.index(value) {
            if self.offsets.is_empty() {
                return &[];
            }
            let start = self.offsets[slot] as usize;
            let end = self.offsets[slot + 1] as usize;
            return &self.facts[start..end];
        }
        if self.overflow_keys.is_empty() || !family.contains_in_namespace(value) {
            return &[];
        }
        self.overflow_keys
            .binary_search(&value)
            .ok()
            .map(|key_index| {
                let start = self.overflow_offsets[key_index] as usize;
                let end = self.overflow_offsets[key_index + 1] as usize;
                &self.overflow_facts[start..end]
            })
            .unwrap_or(&[])
    }
}

pub(in crate::proofs::prove) fn is_integer_relation_proposition(proposition: &Proposition) -> bool {
    match proposition {
        Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IntegerMathLessThan(..) => true,
        Proposition::Equal(left, right)
        | Proposition::LessOrEqual(left, right)
        | Proposition::LessThan(left, right) => {
            left.scalar_type()
                .as_integer()
                .is_some_and(IntegerType::is_computational)
                && right
                    .scalar_type()
                    .as_integer()
                    .is_some_and(IntegerType::is_computational)
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => false,
    }
}

/// Bound construction needs a fact naming the queried value. Keep its original
/// ordinal so both passes retain their first proof when endpoints tie. Other
/// searches, including contradiction, still read the complete fact context.
#[derive(Default)]
pub(in crate::proofs::prove) struct BoundFacts {
    filed_values: Option<arena::EpochMarks>,
    member_pairs: Vec<(usize, usize)>,
    disjunction_pairs: Vec<(usize, usize)>,
    pub(in crate::proofs::prove) has_mixed_or_shifted_order: bool, // Gates `premise_order` on bare value-to-value goals.
    has_scalar_order: bool, // True if any `LessOrEqual` or `LessThan` fact exists.
    has_integer_relation: bool, // True if any computational or mathematical integer relation exists.
    math_le_facts: Vec<usize>,  // `IntegerMathLessOrEqual` fact ordinals.
    math_composed_orders: [Vec<usize>; 2], // Indexed by `Direction::index()`; math orders with an `Add` on that side.
    family: crate::known::ValueFamily, // Dense value-ID mapping shared with `Prover::definitions`.
    by_value: ValueFactCsr, // Order/equality facts mentioning each value, in ascending ordinal order.
    tail_by_value: Vec<(ValueId, usize)>, // Unsorted branch-local suffix of `(value, fact_ordinal)` in increasing fact ordinal order.
    disjunctions_by_value: ValueFactCsr, // Disjunctions whose arms unanimously bound each value on the same side.
    tail_disjunctions_by_value: Vec<(ValueId, usize)>, // Branch-local suffix of `(value, disjunction_ordinal)` in increasing fact ordinal order.
    all_disjunctions: Vec<usize>, // All `Proposition::Disjunction` fact ordinals.
    // Literal comparisons on compound expressions no longer mention the
    // result value after normalization. Index them separately by bound side.
    pub(in crate::proofs::prove) expression_orders: [Vec<usize>; 2],
    exact_cast_definitions: Vec<usize>, // `Value == IntegerExactCast(..)` fact ordinals.
    ieee_float_facts: Vec<usize>, // IEEE comparison facts and implications whose premise is one.
    /// 1-byte packed IEEE-754 float domain fact bitmasks indexed by dense
    /// `ValueFamily` slot (`finite`, `non_nan`, `non_zero`, `non_negative`).
    /// Empty when the fact roster carries no float facts (zero overhead for
    /// integer-only machines).
    float_fact_masks: std::sync::Arc<[terminal_semantics::FloatFactMask]>,
    math_equalities: Vec<usize>, // `IntegerMathEqual` fact ordinals.
    non_axiom_facts: Vec<usize>, // Fact ordinals with `axiom.is_none()` (assumptions and derived facts).
    pub(in crate::proofs::prove) fallback: Vec<usize>, // Facts whose `visit_value_ids` was incomplete (opaque terms); merged in ordinal order.
}

/// Watermarks saved before `BoundFacts::push_tail` and restored on `fast_branch` rewind.
pub(in crate::proofs::prove) struct BoundFactsCheckpoint {
    has_mixed_or_shifted_order: bool,
    has_scalar_order: bool,
    has_integer_relation: bool,
    math_le_len: usize,
    math_composed_lens: [usize; 2],
    tail_by_value_len: usize,
    tail_disjunctions_len: usize,
    all_disjunctions_len: usize,
    expression_order_lens: [usize; 2],
    exact_cast_len: usize,
    ieee_float_len: usize,
    math_equalities_len: usize,
    non_axiom_len: usize,
    fallback_len: usize,
}

#[derive(Default)]
pub(in crate::proofs::prove) struct BoundFactCursor {
    pub(in crate::proofs::prove) value_position: usize, // Next unread index in `by_value` slice.
    pub(in crate::proofs::prove) tail_position: usize,  // Next unread index in `tail_by_value`.
    pub(in crate::proofs::prove) fallback_position: usize, // Next unread index in `BoundFacts::fallback`.
}

impl BoundFacts {
    #[cfg(test)]
    pub(in crate::proofs::prove) fn new(
        facts: &[Fact],
        declarations: &ValueRows<Option<usize>>,
    ) -> Self {
        *Self::prepare(Box::default(), facts, declarations)
    }

    pub(in crate::proofs::prove) fn clear(&mut self) {
        fn reset<T>(column: &mut Vec<T>) {
            if column.capacity() > 8192 {
                *column = Vec::new();
            } else {
                column.clear();
            }
        }
        if self
            .filed_values
            .as_ref()
            .is_some_and(|marks| marks.len() > 8192)
        {
            self.filed_values = None;
        }
        reset(&mut self.math_le_facts);
        reset(&mut self.all_disjunctions);
        reset(&mut self.exact_cast_definitions);
        reset(&mut self.ieee_float_facts);
        reset(&mut self.math_equalities);
        reset(&mut self.non_axiom_facts);
        reset(&mut self.fallback);
        reset(&mut self.tail_by_value);
        reset(&mut self.tail_disjunctions_by_value);
        reset(&mut self.member_pairs);
        reset(&mut self.disjunction_pairs);
        reset(&mut self.by_value.facts);
        reset(&mut self.by_value.offsets);
        reset(&mut self.disjunctions_by_value.facts);
        reset(&mut self.disjunctions_by_value.offsets);

        for column in self
            .math_composed_orders
            .iter_mut()
            .chain(&mut self.expression_orders)
        {
            reset(column);
        }
        for csr in [&mut self.by_value, &mut self.disjunctions_by_value] {
            csr.overflow_keys = Vec::new();
            csr.overflow_facts = Vec::new();
            csr.overflow_offsets = Vec::new();
        }
        self.family = Default::default();
        self.float_fact_masks = Default::default();
    }

    pub(in crate::proofs::prove) fn prepare(
        mut storage: Box<Self>,
        facts: &[Fact],
        declarations: &ValueRows<Option<usize>>,
    ) -> Box<Self> {
        let family = declarations.family().clone();
        let member_count = family.len();
        let mut has_mixed_or_shifted_order = false;
        let mut has_scalar_order = false;
        let mut has_integer_relation = false;
        let mut math_le_facts = std::mem::take(&mut storage.math_le_facts);
        let mut math_composed_orders = std::mem::take(&mut storage.math_composed_orders);
        let mut by_value_pairs = std::mem::take(&mut storage.member_pairs);
        let mut by_value_overflow: Vec<(ValueId, usize)> = Vec::new();
        let mut disjunction_pairs = std::mem::take(&mut storage.disjunction_pairs);
        let mut disjunction_overflow: Vec<(ValueId, usize)> = Vec::new();
        let mut all_disjunctions = std::mem::take(&mut storage.all_disjunctions);
        let mut expression_orders = std::mem::take(&mut storage.expression_orders);
        let mut exact_cast_definitions = std::mem::take(&mut storage.exact_cast_definitions);
        let mut ieee_float_facts = std::mem::take(&mut storage.ieee_float_facts);
        let mut float_accumulators: Vec<terminal_semantics::FloatFactAccumulator> = Vec::new();
        let mut math_equalities = std::mem::take(&mut storage.math_equalities);
        let mut non_axiom_facts = std::mem::take(&mut storage.non_axiom_facts);
        let mut fallback = std::mem::take(&mut storage.fallback);
        // Values the current fact has already been filed under.
        let mut filed_values = storage
            .filed_values
            .take()
            .unwrap_or_else(|| arena::EpochMarks::new(member_count));
        filed_values.clear_and_resize(member_count);

        for (index, fact) in facts.iter().enumerate() {
            if fact.axiom.is_none() {
                non_axiom_facts.push(index);
            }
            match fact.proposition() {
                Proposition::ScalarIeeeFloatComparison { .. } => {
                    ieee_float_facts.push(index);
                    terminal_semantics::collect_proposition_float_facts(
                        fact.proposition(),
                        &mut |value, raw_bits| {
                            if let Some(slot) = family.index(value) {
                                if float_accumulators.is_empty() {
                                    float_accumulators.resize(
                                        member_count,
                                        terminal_semantics::FloatFactAccumulator::new(),
                                    );
                                }
                                float_accumulators[slot].record_raw(raw_bits);
                            }
                        },
                    );
                }
                Proposition::IeeeFloatIntegerExact { .. } => {
                    terminal_semantics::collect_proposition_float_facts(
                        fact.proposition(),
                        &mut |value, raw_bits| {
                            if let Some(slot) = family.index(value) {
                                if float_accumulators.is_empty() {
                                    float_accumulators.resize(
                                        member_count,
                                        terminal_semantics::FloatFactAccumulator::new(),
                                    );
                                }
                                float_accumulators[slot].record_raw(raw_bits);
                            }
                        },
                    );
                }
                Proposition::Implication { premise, .. }
                    if matches!(
                        premise.as_ref(),
                        Proposition::ScalarIeeeFloatComparison { .. }
                    ) =>
                {
                    ieee_float_facts.push(index);
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::Conjunction(_)
                | Proposition::Disjunction(_)
                | Proposition::Implication { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => {}
            }
            if let Proposition::Disjunction(arms) = fact.proposition() {
                all_disjunctions.push(index);
                if !arms.is_empty() && arms.len() <= 64 {
                    filed_values.clear();
                    for value in unanimous_disjunction_bound_values(arms) {
                        if !family.contains_in_namespace(value) {
                            continue;
                        }
                        if let Some(slot) = family.index(value) {
                            if filed_values.mark(slot as u32) {
                                disjunction_pairs.push((slot, index));
                            }
                        } else {
                            disjunction_overflow.push((value, index));
                        }
                    }
                }
                continue;
            }
            // Bound construction and order chains use these comparisons.
            // Contradictions and other disjunctions keep their own searches.
            if !matches!(
                fact.proposition(),
                Proposition::LessOrEqual(..)
                    | Proposition::LessThan(..)
                    | Proposition::Equal(..)
                    | Proposition::IntegerMathEqual(..)
                    | Proposition::IntegerMathLessOrEqual(..)
                    | Proposition::IntegerMathLessThan(..)
            ) {
                continue;
            }
            if matches!(
                fact.proposition(),
                Proposition::Equal(
                    ScalarTerm::Value { .. },
                    ScalarTerm::IntegerExactCast { .. }
                )
            ) {
                exact_cast_definitions.push(index);
            } else if matches!(fact.proposition(), Proposition::IntegerMathEqual(..)) {
                math_equalities.push(index);
            } else if matches!(fact.proposition(), Proposition::IntegerMathLessOrEqual(..)) {
                math_le_facts.push(index);
            }
            if let Some((_, left, right)) = order(fact.proposition()) {
                has_scalar_order = true;
                if !is_bare_scalar(left) && right.integer_value().is_some() {
                    expression_orders[Direction::Upper.index()].push(index);
                }
                if !is_bare_scalar(right) && left.integer_value().is_some() {
                    expression_orders[Direction::Lower.index()].push(index);
                }
            }
            if !has_integer_relation && is_integer_relation_proposition(fact.proposition()) {
                has_integer_relation = true;
            }
            match fact.proposition() {
                Proposition::IntegerMathLessOrEqual(left, right)
                | Proposition::IntegerMathLessThan(left, right) => {
                    if matches!(left, IntegerMathTerm::Add(..)) {
                        math_composed_orders[Direction::Upper.index()].push(index);
                    }
                    if matches!(right, IntegerMathTerm::Add(..)) {
                        math_composed_orders[Direction::Lower.index()].push(index);
                    }
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::Conjunction(_)
                | Proposition::Disjunction(_)
                | Proposition::Implication { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => {}
            }
            if !has_mixed_or_shifted_order {
                has_mixed_or_shifted_order = match fact.proposition() {
                    Proposition::IntegerMathEqual(..)
                    | Proposition::IntegerMathLessThan(..)
                    | Proposition::IntegerMathLessOrEqual(..) => true,
                    Proposition::Equal(left_term, right_term)
                    | Proposition::LessThan(left_term, right_term)
                    | Proposition::LessOrEqual(left_term, right_term) => {
                        [left_term, right_term]
                            .into_iter()
                            .all(|term| term.scalar_type().as_integer().is_some())
                            && [left_term, right_term]
                                .into_iter()
                                .any(|term| !matches!(term, ScalarTerm::Value { .. }))
                    }
                    Proposition::Truth
                    | Proposition::Falsehood
                    | Proposition::Atom(_)
                    | Proposition::CpuSupports(_)
                    | Proposition::IeeeFloatComparison { .. }
                    | Proposition::ScalarIeeeFloatComparison { .. }
                    | Proposition::StructuralCaseMembership { .. }
                    | Proposition::Conjunction(_)
                    | Proposition::Disjunction(_)
                    | Proposition::Implication { .. }
                    | Proposition::ContentConservation(_)
                    | Proposition::FloatIntegerConversion(_)
                    | Proposition::IeeeFloatIntegerExact { .. }
                    | Proposition::IntegerIeeeFloatExact { .. }
                    | Proposition::DeclarationIdentity(_)
                    | Proposition::IsMere(_)
                    | Proposition::Squash(_)
                    | Proposition::Boxed(_)
                    | Proposition::Universal { .. }
                    | Proposition::PortWritten { .. }
                    | Proposition::ModelSpecificWritten { .. } => false,
                };
            }
            filed_values.clear();
            let complete = fact.proposition().visit_value_ids(|value| {
                if !family.contains_in_namespace(value) {
                    return;
                }
                if let Some(slot) = family.index(value) {
                    if filed_values.mark(slot as u32) {
                        by_value_pairs.push((slot, index));
                    }
                } else {
                    by_value_overflow.push((value, index));
                }
            });
            if !complete {
                // Opaque terms need the ordinary matcher even when the
                // visitor exposed no subject. Partial visits may also have
                // indexed this fact; the ordinal merge removes that duplicate.
                fallback.push(index);
            }
        }
        let float_fact_masks = if float_accumulators.is_empty() {
            std::sync::Arc::from([])
        } else {
            std::sync::Arc::from(
                float_accumulators
                    .into_iter()
                    .map(terminal_semantics::FloatFactAccumulator::finalize)
                    .collect::<Vec<_>>(),
            )
        };
        *storage = Self {
            has_mixed_or_shifted_order,
            has_scalar_order,
            has_integer_relation,
            math_le_facts,
            math_composed_orders,
            by_value: std::mem::take(&mut storage.by_value).pack(
                member_count,
                &by_value_pairs,
                by_value_overflow,
            ),
            tail_by_value: std::mem::take(&mut storage.tail_by_value),
            disjunctions_by_value: std::mem::take(&mut storage.disjunctions_by_value).pack(
                member_count,
                &disjunction_pairs,
                disjunction_overflow,
            ),

            tail_disjunctions_by_value: std::mem::take(&mut storage.tail_disjunctions_by_value),
            all_disjunctions,
            expression_orders,
            exact_cast_definitions,
            ieee_float_facts,
            float_fact_masks,
            math_equalities,
            non_axiom_facts,
            family,
            fallback,
            filed_values: Some(filed_values),
            member_pairs: by_value_pairs,
            disjunction_pairs,
        };
        storage
    }

    /// Incrementally index newly appended `fast_branch` facts at `facts[start..]`
    /// without rebuilding the parent CSR. Caller guarantees `facts[start..]`
    /// contains no float facts (so `float_fact_masks` stays unchanged).
    pub(in crate::proofs::prove) fn push_tail(
        &mut self,
        facts: &[Fact],
        start: usize,
    ) -> BoundFactsCheckpoint {
        let checkpoint = BoundFactsCheckpoint {
            has_mixed_or_shifted_order: self.has_mixed_or_shifted_order,
            has_scalar_order: self.has_scalar_order,
            has_integer_relation: self.has_integer_relation,
            math_le_len: self.math_le_facts.len(),
            math_composed_lens: [
                self.math_composed_orders[0].len(),
                self.math_composed_orders[1].len(),
            ],
            tail_by_value_len: self.tail_by_value.len(),
            tail_disjunctions_len: self.tail_disjunctions_by_value.len(),
            all_disjunctions_len: self.all_disjunctions.len(),
            expression_order_lens: [
                self.expression_orders[0].len(),
                self.expression_orders[1].len(),
            ],
            exact_cast_len: self.exact_cast_definitions.len(),
            ieee_float_len: self.ieee_float_facts.len(),
            math_equalities_len: self.math_equalities.len(),
            non_axiom_len: self.non_axiom_facts.len(),
            fallback_len: self.fallback.len(),
        };
        let mut seen_values: Vec<ValueId> = Vec::new();
        for (offset, fact) in facts[start..].iter().enumerate() {
            let index = start + offset;
            if fact.axiom.is_none() {
                self.non_axiom_facts.push(index);
            }
            if let Proposition::Disjunction(arms) = fact.proposition() {
                self.all_disjunctions.push(index);
                if !arms.is_empty() && arms.len() <= 64 {
                    seen_values.clear();
                    for value in unanimous_disjunction_bound_values(arms) {
                        if !self.family.contains_in_namespace(value) {
                            continue;
                        }
                        if !seen_values.contains(&value) {
                            seen_values.push(value);
                            self.tail_disjunctions_by_value.push((value, index));
                        }
                    }
                }
                continue;
            }
            if !matches!(
                fact.proposition(),
                Proposition::LessOrEqual(..)
                    | Proposition::LessThan(..)
                    | Proposition::Equal(..)
                    | Proposition::IntegerMathEqual(..)
                    | Proposition::IntegerMathLessOrEqual(..)
                    | Proposition::IntegerMathLessThan(..)
            ) {
                continue;
            }
            if matches!(
                fact.proposition(),
                Proposition::Equal(
                    ScalarTerm::Value { .. },
                    ScalarTerm::IntegerExactCast { .. }
                )
            ) {
                self.exact_cast_definitions.push(index);
            } else if matches!(fact.proposition(), Proposition::IntegerMathEqual(..)) {
                self.math_equalities.push(index);
            } else if matches!(fact.proposition(), Proposition::IntegerMathLessOrEqual(..)) {
                self.math_le_facts.push(index);
            }
            if let Some((_, left, right)) = order(fact.proposition()) {
                self.has_scalar_order = true;
                if !is_bare_scalar(left) && right.integer_value().is_some() {
                    self.expression_orders[Direction::Upper.index()].push(index);
                }
                if !is_bare_scalar(right) && left.integer_value().is_some() {
                    self.expression_orders[Direction::Lower.index()].push(index);
                }
            }
            if !self.has_integer_relation && is_integer_relation_proposition(fact.proposition()) {
                self.has_integer_relation = true;
            }
            match fact.proposition() {
                Proposition::IntegerMathLessOrEqual(left, right)
                | Proposition::IntegerMathLessThan(left, right) => {
                    if matches!(left, IntegerMathTerm::Add(..)) {
                        self.math_composed_orders[Direction::Upper.index()].push(index);
                    }
                    if matches!(right, IntegerMathTerm::Add(..)) {
                        self.math_composed_orders[Direction::Lower.index()].push(index);
                    }
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::Conjunction(_)
                | Proposition::Disjunction(_)
                | Proposition::Implication { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => {}
            }
            if !self.has_mixed_or_shifted_order {
                self.has_mixed_or_shifted_order = match fact.proposition() {
                    Proposition::IntegerMathEqual(..)
                    | Proposition::IntegerMathLessThan(..)
                    | Proposition::IntegerMathLessOrEqual(..) => true,
                    Proposition::Equal(left_term, right_term)
                    | Proposition::LessThan(left_term, right_term)
                    | Proposition::LessOrEqual(left_term, right_term) => {
                        [left_term, right_term]
                            .into_iter()
                            .all(|term| term.scalar_type().as_integer().is_some())
                            && [left_term, right_term]
                                .into_iter()
                                .any(|term| !matches!(term, ScalarTerm::Value { .. }))
                    }
                    Proposition::Truth
                    | Proposition::Falsehood
                    | Proposition::Atom(_)
                    | Proposition::CpuSupports(_)
                    | Proposition::IeeeFloatComparison { .. }
                    | Proposition::ScalarIeeeFloatComparison { .. }
                    | Proposition::StructuralCaseMembership { .. }
                    | Proposition::Conjunction(_)
                    | Proposition::Disjunction(_)
                    | Proposition::Implication { .. }
                    | Proposition::ContentConservation(_)
                    | Proposition::FloatIntegerConversion(_)
                    | Proposition::IeeeFloatIntegerExact { .. }
                    | Proposition::IntegerIeeeFloatExact { .. }
                    | Proposition::DeclarationIdentity(_)
                    | Proposition::IsMere(_)
                    | Proposition::Squash(_)
                    | Proposition::Boxed(_)
                    | Proposition::Universal { .. }
                    | Proposition::PortWritten { .. }
                    | Proposition::ModelSpecificWritten { .. } => false,
                };
            }
            seen_values.clear();
            let complete = fact.proposition().visit_value_ids(|value| {
                if !self.family.contains_in_namespace(value) {
                    return;
                }
                if !seen_values.contains(&value) {
                    seen_values.push(value);
                    self.tail_by_value.push((value, index));
                }
            });
            if !complete {
                self.fallback.push(index);
            }
        }
        checkpoint
    }

    pub(in crate::proofs::prove) fn pop_tail(&mut self, checkpoint: BoundFactsCheckpoint) {
        self.has_mixed_or_shifted_order = checkpoint.has_mixed_or_shifted_order;
        self.has_scalar_order = checkpoint.has_scalar_order;
        self.has_integer_relation = checkpoint.has_integer_relation;
        self.math_le_facts.truncate(checkpoint.math_le_len);
        self.math_composed_orders[0].truncate(checkpoint.math_composed_lens[0]);
        self.math_composed_orders[1].truncate(checkpoint.math_composed_lens[1]);
        self.tail_by_value.truncate(checkpoint.tail_by_value_len);
        self.tail_disjunctions_by_value
            .truncate(checkpoint.tail_disjunctions_len);
        self.all_disjunctions
            .truncate(checkpoint.all_disjunctions_len);
        self.expression_orders[0].truncate(checkpoint.expression_order_lens[0]);
        self.expression_orders[1].truncate(checkpoint.expression_order_lens[1]);
        self.exact_cast_definitions
            .truncate(checkpoint.exact_cast_len);
        self.ieee_float_facts.truncate(checkpoint.ieee_float_len);
        self.math_equalities
            .truncate(checkpoint.math_equalities_len);
        self.non_axiom_facts.truncate(checkpoint.non_axiom_len);
        self.fallback.truncate(checkpoint.fallback_len);
    }

    pub(in crate::proofs::prove) fn tracks_value(&self, value: ValueId) -> bool {
        self.family.contains_in_namespace(value)
    }

    pub(in crate::proofs::prove) fn tracks_float_value(&self, value: ValueId) -> bool {
        self.family.index(value).is_some()
    }

    pub(in crate::proofs::prove) fn value_facts_len(&self, value: ValueId) -> usize {
        let base = self.by_value.get(&self.family, value).len();
        if self.tail_by_value.is_empty() {
            base
        } else {
            base + self
                .tail_by_value
                .iter()
                .filter(|&&(vid, _)| vid == value)
                .count()
        }
    }

    pub(in crate::proofs::prove) fn for_each_value_fact(
        &self,
        value: ValueId,
        mut visit: impl FnMut(usize) -> bool,
    ) -> bool {
        for &fact_index in self.by_value.get(&self.family, value) {
            if !visit(fact_index) {
                return false;
            }
        }
        for &(vid, fact_index) in &self.tail_by_value {
            if vid == value && !visit(fact_index) {
                return false;
            }
        }
        true
    }

    pub(in crate::proofs::prove) fn has_scalar_order(&self) -> bool {
        self.has_scalar_order
    }

    pub(in crate::proofs::prove) fn has_integer_relation(&self) -> bool {
        self.has_integer_relation
    }

    pub(in crate::proofs::prove) fn math_le_facts(&self) -> &[usize] {
        &self.math_le_facts
    }

    pub(in crate::proofs::prove) fn has_math_composed_order(&self, direction: Direction) -> bool {
        !self.math_composed_orders[direction.index()].is_empty()
    }

    pub(in crate::proofs::prove) fn has_any_for(&self, value: ValueId) -> bool {
        !self.fallback.is_empty()
            || !self.by_value.get(&self.family, value).is_empty()
            || !self
                .disjunctions_by_value
                .get(&self.family, value)
                .is_empty()
            || self.tail_by_value.iter().any(|&(vid, _)| vid == value)
            || self
                .tail_disjunctions_by_value
                .iter()
                .any(|&(vid, _)| vid == value)
    }

    pub(in crate::proofs::prove) fn exact_cast_definitions(&self) -> &[usize] {
        &self.exact_cast_definitions
    }

    pub(in crate::proofs::prove) fn ieee_float_facts(&self) -> &[usize] {
        &self.ieee_float_facts
    }

    /// O(1) lookup of the 1-byte packed IEEE-754 float domain fact bitmask for `value`.
    #[inline]
    pub(in crate::proofs::prove) fn float_facts(
        &self,
        value: ValueId,
    ) -> terminal_semantics::FloatFactMask {
        if self.float_fact_masks.is_empty() {
            return terminal_semantics::FloatFactMask::EMPTY;
        }
        self.family
            .index(value)
            .and_then(|slot| self.float_fact_masks.get(slot).copied())
            .unwrap_or(terminal_semantics::FloatFactMask::EMPTY)
    }

    pub(in crate::proofs::prove) fn math_equalities(&self) -> &[usize] {
        &self.math_equalities
    }

    pub(in crate::proofs::prove) fn non_axiom_facts(&self) -> &[usize] {
        &self.non_axiom_facts
    }

    pub(in crate::proofs::prove) fn non_empty_member_values(&self) -> Vec<ValueId> {
        let count = if self.by_value.offsets.is_empty() {
            0
        } else {
            self.family.len()
        };
        let mut out: Vec<ValueId> = (0..count)
            .filter(|&slot| self.by_value.offsets[slot] < self.by_value.offsets[slot + 1])
            .map(|slot| self.family.member(slot))
            .collect();
        if !self.tail_by_value.is_empty() {
            for &(vid, _) in &self.tail_by_value {
                let already = self.family.index(vid).is_some_and(|slot| {
                    slot < count && self.by_value.offsets[slot] < self.by_value.offsets[slot + 1]
                });
                if !already && !out.contains(&vid) {
                    out.push(vid);
                }
            }
        }
        out
    }

    pub(in crate::proofs::prove) fn has_disjunctions_for(&self, value: ValueId) -> bool {
        !self
            .disjunctions_by_value
            .get(&self.family, value)
            .is_empty()
            || self
                .tail_disjunctions_by_value
                .iter()
                .any(|&(vid, _)| vid == value)
    }

    pub(in crate::proofs::prove) fn disjunction_count(&self, value: ValueId) -> usize {
        let base = self.disjunctions_by_value.get(&self.family, value).len();
        if self.tail_disjunctions_by_value.is_empty() {
            base
        } else {
            base + self
                .tail_disjunctions_by_value
                .iter()
                .filter(|&&(vid, _)| vid == value)
                .count()
        }
    }

    pub(in crate::proofs::prove) fn disjunction_at(&self, value: ValueId, ordinal: usize) -> usize {
        let base = self.disjunctions_by_value.get(&self.family, value);
        if ordinal < base.len() {
            return base[ordinal];
        }
        let mut remaining = ordinal - base.len();
        for &(vid, fact_index) in &self.tail_disjunctions_by_value {
            if vid == value {
                if remaining == 0 {
                    return fact_index;
                }
                remaining -= 1;
            }
        }
        unreachable!("disjunction_at ordinal out of bounds")
    }

    pub(in crate::proofs::prove) fn all_disjunctions(&self) -> &[usize] {
        &self.all_disjunctions
    }

    pub(in crate::proofs::prove) fn next(
        &self,
        value: ValueId,
        cursor: &mut BoundFactCursor,
    ) -> Option<usize> {
        let base_slice = self.by_value.get(&self.family, value);
        let (local, from_tail, next_tail_pos) = if cursor.value_position < base_slice.len() {
            (
                Some(base_slice[cursor.value_position]),
                false,
                cursor.tail_position,
            )
        } else {
            let mut pos = cursor.tail_position;
            let mut found = None;
            while pos < self.tail_by_value.len() {
                let (vid, fact_idx) = self.tail_by_value[pos];
                pos += 1;
                if vid == value {
                    found = Some(fact_idx);
                    break;
                }
            }
            (found, true, pos)
        };
        let fallback = self.fallback.get(cursor.fallback_position).copied();
        match (local, fallback) {
            (Some(local), Some(fallback)) => {
                if local <= fallback {
                    if from_tail {
                        cursor.tail_position = next_tail_pos;
                    } else {
                        cursor.value_position += 1;
                    }
                }
                if fallback <= local {
                    cursor.fallback_position += 1;
                }
                Some(local.min(fallback))
            }
            (Some(index), None) => {
                if from_tail {
                    cursor.tail_position = next_tail_pos;
                } else {
                    cursor.value_position += 1;
                }
                Some(index)
            }
            (None, Some(index)) => {
                if from_tail {
                    cursor.tail_position = next_tail_pos;
                }
                cursor.fallback_position += 1;
                Some(index)
            }
            (None, None) => {
                if from_tail {
                    cursor.tail_position = next_tail_pos;
                }
                None
            }
        }
    }
}

// Index the value sides of an arm relation. The other side can supply an
// endpoint either directly as a literal or through its established bound.
fn direct_scalar_bound_values(
    proposition: &Proposition,
) -> impl Iterator<Item = (ValueId, bool, bool)> {
    let sides = match proposition {
        Proposition::Equal(left, right) => [(left, right, true, true), (right, left, true, true)],
        Proposition::LessOrEqual(left, right) | Proposition::LessThan(left, right) => {
            [(left, right, false, true), (right, left, true, false)]
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => return [None, None].into_iter().flatten(),
    };
    sides
        .map(|(subject, other, lower, upper)| {
            let ScalarTerm::Value { id, scalar_type } = subject else {
                return None;
            };
            (scalar_type.as_integer().is_some()
                && match other {
                    ScalarTerm::Value { .. } => {
                        subject != other && *scalar_type == other.scalar_type()
                    }
                    ScalarTerm::DeclarationApplication { .. }
                    | ScalarTerm::Application { .. }
                    | ScalarTerm::StructuralRead { .. }
                    | ScalarTerm::IeeeFloatLiteral(_)
                    | ScalarTerm::BooleanField { .. }
                    | ScalarTerm::IntegerField { .. }
                    | ScalarTerm::IeeeFloatField { .. }
                    | ScalarTerm::ViewExtent { .. }
                    | ScalarTerm::Boolean(_)
                    | ScalarTerm::BooleanNot { .. }
                    | ScalarTerm::BooleanEqual { .. }
                    | ScalarTerm::IntegerEqual { .. }
                    | ScalarTerm::IntegerLessThan { .. }
                    | ScalarTerm::IntegerLessOrEqual { .. }
                    | ScalarTerm::IntegerBitwiseAnd { .. }
                    | ScalarTerm::IntegerBitwiseNot { .. }
                    | ScalarTerm::IntegerWiden { .. }
                    | ScalarTerm::IntegerExactCast { .. }
                    | ScalarTerm::IntegerBitwiseOr { .. }
                    | ScalarTerm::IntegerBitwiseXor { .. }
                    | ScalarTerm::WrappingIntegerShiftLeft { .. }
                    | ScalarTerm::WrappingIntegerShiftRight { .. }
                    | ScalarTerm::ExactIntegerShiftLeft { .. }
                    | ScalarTerm::ExactIntegerShiftRight { .. }
                    | ScalarTerm::ExactIntegerAdd { .. }
                    | ScalarTerm::ExactIntegerSubtract { .. }
                    | ScalarTerm::ExactIntegerMultiply { .. }
                    | ScalarTerm::ExactIntegerDivide { .. }
                    | ScalarTerm::ExactIntegerRemainder { .. }
                    | ScalarTerm::WrappingIntegerDivide { .. }
                    | ScalarTerm::WrappingIntegerRemainder { .. }
                    | ScalarTerm::SaturatingIntegerDivide { .. }
                    | ScalarTerm::SaturatingIntegerRemainder { .. }
                    | ScalarTerm::Integer { .. }
                    | ScalarTerm::WrappingIntegerAdd { .. }
                    | ScalarTerm::SaturatingIntegerAdd { .. }
                    | ScalarTerm::WrappingIntegerSubtract { .. }
                    | ScalarTerm::SaturatingIntegerSubtract { .. }
                    | ScalarTerm::WrappingIntegerMultiply { .. }
                    | ScalarTerm::SaturatingIntegerMultiply { .. }
                    | ScalarTerm::ByteSequencePredicate { .. }
                    | ScalarTerm::WideInteger { .. }
                    | ScalarTerm::IeeeFloatBits { .. } => {
                        BoundLiteral::from_scalar(other).is_some()
                    }
                })
            .then_some((*id, lower, upper))
        })
        .into_iter()
        .flatten()
}

fn unanimous_disjunction_bound_values(arms: &[Proposition]) -> Vec<ValueId> {
    struct CandidateBounds {
        value: ValueId,
        all_lower: bool,
        all_upper: bool,
        arm_lower: bool,
        arm_upper: bool,
    }

    const INLINE_CANDIDATE_LIMIT: usize = 16;
    const EMPTY_SLOT: u32 = u32::MAX;

    fn hash_value_id(value: ValueId) -> usize {
        let mixed = value.get().wrapping_mul(0x9e37_79b9_7f4a_7c15);
        (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9) as usize
    }

    fn rebuild_candidate_slots(candidates: &[CandidateBounds], slots: &mut Vec<u32>) {
        if candidates.len() <= INLINE_CANDIDATE_LIMIT {
            slots.clear();
            return;
        }
        let slot_capacity = ((candidates.len() * 10) / 7 + 1)
            .next_power_of_two()
            .max(32);
        slots.clear();
        slots.resize(slot_capacity, EMPTY_SLOT);
        let slot_mask = slot_capacity - 1;
        for (candidate_index, entry) in candidates.iter().enumerate() {
            let candidate_slot =
                u32::try_from(candidate_index).expect("candidate bounds table exceeded u32 limit");
            assert!(
                candidate_slot != EMPTY_SLOT,
                "candidate bounds table exceeded u32 limit"
            );
            let mut slot_index = hash_value_id(entry.value) & slot_mask;
            while slots[slot_index] != EMPTY_SLOT {
                slot_index = (slot_index + 1) & slot_mask;
            }
            slots[slot_index] = candidate_slot;
        }
    }

    fn find_candidate_index(
        candidates: &[CandidateBounds],
        slots: &[u32],
        value: ValueId,
    ) -> Option<usize> {
        if slots.is_empty() {
            return candidates.iter().position(|entry| entry.value == value);
        }
        let slot_mask = slots.len() - 1;
        let mut slot_index = hash_value_id(value) & slot_mask;
        loop {
            let candidate_slot = slots[slot_index];
            if candidate_slot == EMPTY_SLOT {
                return None;
            }
            let candidate_index = candidate_slot as usize;
            if candidates[candidate_index].value == value {
                return Some(candidate_index);
            }
            slot_index = (slot_index + 1) & slot_mask;
        }
    }

    let mut candidates: Vec<CandidateBounds> = Vec::new();
    let mut candidate_slots: Vec<u32> = Vec::new();
    let mut stack = vec![&arms[0]];
    while let Some(current) = stack.pop() {
        if let Proposition::Conjunction(parts) = current {
            stack.extend(parts.iter());
            continue;
        }
        for (value, lower, upper) in direct_scalar_bound_values(current) {
            if let Some(candidate_index) =
                find_candidate_index(&candidates, &candidate_slots, value)
            {
                let entry = &mut candidates[candidate_index];
                entry.all_lower |= lower;
                entry.all_upper |= upper;
            } else {
                let candidate_index = candidates.len();
                candidates.push(CandidateBounds {
                    value,
                    all_lower: lower,
                    all_upper: upper,
                    arm_lower: false,
                    arm_upper: false,
                });
                if candidate_slots.is_empty() {
                    if candidates.len() > INLINE_CANDIDATE_LIMIT {
                        rebuild_candidate_slots(&candidates, &mut candidate_slots);
                    }
                } else if candidates.len() * 10 >= candidate_slots.len() * 7 {
                    rebuild_candidate_slots(&candidates, &mut candidate_slots);
                } else {
                    let candidate_slot = u32::try_from(candidate_index)
                        .expect("candidate bounds table exceeded u32 limit");
                    assert!(
                        candidate_slot != EMPTY_SLOT,
                        "candidate bounds table exceeded u32 limit"
                    );
                    let slot_mask = candidate_slots.len() - 1;
                    let mut slot_index = hash_value_id(value) & slot_mask;
                    while candidate_slots[slot_index] != EMPTY_SLOT {
                        slot_index = (slot_index + 1) & slot_mask;
                    }
                    candidate_slots[slot_index] = candidate_slot;
                }
            }
        }
    }
    if candidates.is_empty() {
        return Vec::new();
    }
    for arm in &arms[1..] {
        for entry in &mut candidates {
            entry.arm_lower = false;
            entry.arm_upper = false;
        }
        stack.clear();
        stack.push(arm);
        while let Some(current) = stack.pop() {
            if let Proposition::Conjunction(parts) = current {
                stack.extend(parts.iter());
                continue;
            }
            for (value, lower, upper) in direct_scalar_bound_values(current) {
                if let Some(candidate_index) =
                    find_candidate_index(&candidates, &candidate_slots, value)
                {
                    let entry = &mut candidates[candidate_index];
                    entry.arm_lower |= lower;
                    entry.arm_upper |= upper;
                }
            }
        }
        let prior_len = candidates.len();
        candidates.retain_mut(|entry| {
            entry.all_lower &= entry.arm_lower;
            entry.all_upper &= entry.arm_upper;
            entry.all_lower || entry.all_upper
        });
        if candidates.is_empty() {
            return Vec::new();
        }
        if candidates.len() != prior_len && !candidate_slots.is_empty() {
            rebuild_candidate_slots(&candidates, &mut candidate_slots);
        }
    }
    candidates.into_iter().map(|entry| entry.value).collect()
}

/// Explicit per-worker scratch buffers carried through `ProofSearchActivity`
/// so checking holds no hidden interior mutable state.
#[derive(Default)]
pub(crate) struct CheckingScratch {
    worker: Option<Box<WorkerBuffers>>,
}

// Move one pointer between machine, arrival and narrowed search scopes. In
// particular, empty result slots do not embed every normalization vector.
#[derive(Default)]
pub(crate) struct WorkerBuffers {
    pub(crate) join_description: crate::control_flow::joins::DescriptionScratch,
    pub(crate) flat: crate::prove::FlatFacts,
    pub(crate) dominator_trail: crate::prove::dominator_trail::DominatorTrailState,
    pub(in crate::proofs::prove) goals: Option<Box<terminal_check_tables::MachinePropositions>>,
    pub(in crate::proofs::prove) spare_bounds: Option<Box<crate::prove::BoundTable>>,
    pub(crate) knowledge: Option<crate::KnowledgeIndex>,
    pub(crate) known: crate::known::KnownScratch,
    pub(in crate::proofs::prove) spare_bound_facts: Option<Box<BoundFacts>>,
    pub(crate) prover_pool: Vec<crate::prove::ProverScratchPool>,
    pub(crate) batch_verify: crate::discharge::verification::BatchVerifyScratch,
}

impl std::fmt::Debug for CheckingScratch {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("CheckingScratch")
            .finish_non_exhaustive()
    }
}

impl CheckingScratch {
    pub(crate) fn worker(&mut self) -> &mut WorkerBuffers {
        self.worker.get_or_insert_with(Default::default)
    }

    // Goal identity is purely structural. Only the interner is shared across
    // scopes. Every proof and failure remains private to its premise set.
    pub(in crate::proofs::prove) fn intern_goal(
        &mut self,
        goal: &Proposition,
    ) -> terminal_check_tables::PropId {
        self.worker()
            .goals
            .get_or_insert_with(Default::default)
            .intern_ref(goal)
    }

    pub(crate) fn begin_machine(&mut self) {
        if let Some(worker) = &mut self.worker {
            worker.goals = None;
            worker.known.trim_for_reuse();
            worker.batch_verify.trim_after_machine();
            if worker
                .spare_bounds
                .as_ref()
                .is_some_and(|bounds| bounds.rows.capacity() > 1024)
            {
                worker.spare_bounds = None;
            }
        }
    }

    pub(crate) fn finish_wave(&mut self) {
        self.worker = None;
    }
}

impl CheckingScratch {
    pub(crate) fn take_knowledge(&mut self) -> Option<crate::KnowledgeIndex> {
        self.worker.as_mut()?.knowledge.take()
    }

    pub(crate) fn return_knowledge(&mut self, index: crate::KnowledgeIndex) {
        self.worker().knowledge.get_or_insert(index);
    }

    pub(crate) fn acquire_prover(&mut self) -> crate::prove::ProverScratchPool {
        self.worker().prover_pool.pop().unwrap_or_default()
    }

    pub(crate) fn release_prover(&mut self, mut scratch: crate::prove::ProverScratchPool) {
        scratch.clear_for_reuse();
        let pool = &mut self.worker().prover_pool;
        if pool.len() < crate::prove::MAX_PROVER_SCRATCH_POOL_SLOTS {
            pool.push(scratch);
        }
    }
}

/// Searches started during one explicit proof invocation. Callers retain the
/// activity across proof evidence reuse to detect any additional search.
#[derive(Debug, Default)]
pub struct ProofSearchActivity {
    pub(in crate::proofs::prove) mode: crate::AutomaticDischargeMode,
    pub(crate) index_expansion_terms: Option<usize>,
    #[cfg(test)]
    pub(in crate::proofs::prove) normalization_checks: usize,
    pub(in crate::proofs::prove) started: usize,
    /// Steps spent by goals whose search ran out of budget
    /// (`EXHAUSTED_SCOPE_ALLOWANCE`).
    pub(in crate::proofs::prove) exhausted_steps: usize,
    /// Active recursive proof-search frames on the current OS stack segment.
    pub(in crate::proofs::prove) stack_depth: u16,
    /// Whether the current OS stack segment is a freshly spawned 8 MiB
    /// continuation stack.
    pub(in crate::proofs::prove) on_fresh_stack: bool,
    pub(crate) scratch: CheckingScratch,
    #[cfg(test)]
    pub(in crate::proofs::prove) sign_queries: usize,
    #[cfg(test)]
    pub(in crate::proofs::prove) contradiction_searches: usize,
    #[cfg(test)]
    pub(in crate::proofs::prove) in_progress_bound_reuses: usize,
    #[cfg(test)]
    pub(in crate::proofs::prove) disjunction_materializations: usize,
    /// Owned proof evidence copies returned by `bound`, excluding scalar-only queries.
    #[cfg(test)]
    pub(in crate::proofs::prove) bound_proof_evidence_copies: usize,
    /// Nodes emitted for the candidate fact, excluding the opposite search.
    #[cfg(test)]
    pub(in crate::proofs::prove) refutation_fact_nodes: usize,
    /// Fact nodes materialized for compound order candidates.
    #[cfg(test)]
    pub(in crate::proofs::prove) compound_order_fact_nodes: usize,
    /// Fact nodes expanded for direct literal-bound candidates.
    #[cfg(test)]
    pub(in crate::proofs::prove) literal_bound_fact_nodes: usize,
    #[cfg(test)]
    pub(in crate::proofs::prove) bound_value_searches: usize,
    #[cfg(test)]
    pub(in crate::proofs::prove) bound_fact_visits: usize,
    #[cfg(test)]
    pub(in crate::proofs::prove) exact_fact_work: ExactFactWork,
    /// Value rows each prepared context allocated (`ValueRows`).
    #[cfg(test)]
    pub(in crate::proofs::prove) value_rows: usize,
}

impl ProofSearchActivity {
    pub fn with_mode(mode: crate::AutomaticDischargeMode) -> Self {
        Self {
            mode,
            ..Self::default()
        }
    }

    pub const fn mode(&self) -> crate::AutomaticDischargeMode {
        self.mode
    }

    pub(crate) fn set_mode(&mut self, mode: crate::AutomaticDischargeMode) {
        self.mode = mode;
    }

    pub const fn index_expansion_terms(&self) -> usize {
        match self.index_expansion_terms {
            Some(limit) => limit,
            None => crate::DEFAULT_PROOF_INDEX_EXPANSION_TERMS,
        }
    }

    pub(crate) fn set_index_expansion_terms(&mut self, limit: usize) {
        self.index_expansion_terms = Some(limit);
    }

    pub(crate) const fn exhausted_steps(&self) -> usize {
        self.exhausted_steps
    }

    pub(crate) fn set_exhausted_steps(&mut self, exhausted_steps: usize) {
        self.exhausted_steps = exhausted_steps;
    }

    /// True whenever every independent search in a parallel batch sees the same
    /// per-goal step budget: either no goal has exhausted yet (full budget) or
    /// the scope allowance is already spent (reduced budget for all further
    /// goals).
    pub(crate) fn has_constant_search_budget(&self) -> bool {
        self.exhausted_steps == 0 || self.exhausted_steps >= EXHAUSTED_SCOPE_ALLOWANCE
    }

    /// An independent machine or concrete witness inherits the Product's proof
    /// policy and starts its own allowance for goals that exhaust the budget.
    pub(crate) fn independent_scope(&self) -> Self {
        Self {
            mode: self.mode,
            index_expansion_terms: self.index_expansion_terms,
            ..Self::default()
        }
    }

    pub(crate) fn independent_scope_with_scratch(&self, scratch: CheckingScratch) -> Self {
        Self {
            mode: self.mode,
            index_expansion_terms: self.index_expansion_terms,
            scratch,
            ..Self::default()
        }
    }

    /// A sequential probe has an independent allowance but borrows the
    /// current lane's storage. Parallel continuations still own separate lanes.
    pub(crate) fn take_probe(&mut self) -> Self {
        let mut probe = self.continuation();
        probe.scratch = std::mem::take(&mut self.scratch);
        probe
    }

    pub(crate) fn finish_probe(&mut self, mut probe: Self, charge_exhaustion: bool) {
        if !charge_exhaustion {
            probe.exhausted_steps = 0;
        }
        std::mem::swap(&mut self.scratch, &mut probe.scratch);
        self.merge(probe);
    }

    /// Each result search in an immutable inference batch starts with the
    /// same spent allowance as the serial search it may replace.
    pub(crate) fn continuation(&self) -> Self {
        Self {
            exhausted_steps: self.exhausted_steps,
            ..self.independent_scope()
        }
    }

    /// Count every search that ran. Only a continuation used in serial
    /// order may charge an exhausted goal to the next machine's budget.
    pub(crate) fn record_continuation_work(&mut self, searched: &mut Self) {
        let mut work = std::mem::take(searched);
        searched.exhausted_steps = std::mem::take(&mut work.exhausted_steps);
        searched.mode = work.mode;
        searched.scratch = std::mem::take(&mut work.scratch);
        self.merge(work);
    }

    #[cfg(test)]
    pub(crate) fn finish_continuation(&mut self, searched: Self) -> bool {
        let was_full = self.exhausted_steps < EXHAUSTED_SCOPE_ALLOWANCE;
        self.exhausted_steps = self.exhausted_steps.max(searched.exhausted_steps);
        let is_full = self.exhausted_steps < EXHAUSTED_SCOPE_ALLOWANCE;
        was_full != is_full
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn started(&self) -> usize {
        self.started
    }

    pub(crate) fn merge(&mut self, other: Self) {
        self.started = self.started.saturating_add(other.started);
        self.exhausted_steps = self.exhausted_steps.saturating_add(other.exhausted_steps);
        if self.scratch.worker.is_none() {
            self.scratch = other.scratch;
        }
        #[cfg(test)]
        {
            self.sign_queries = self.sign_queries.saturating_add(other.sign_queries);
            self.contradiction_searches = self
                .contradiction_searches
                .saturating_add(other.contradiction_searches);
            self.in_progress_bound_reuses = self
                .in_progress_bound_reuses
                .saturating_add(other.in_progress_bound_reuses);
            self.disjunction_materializations = self
                .disjunction_materializations
                .saturating_add(other.disjunction_materializations);
            self.bound_proof_evidence_copies = self
                .bound_proof_evidence_copies
                .saturating_add(other.bound_proof_evidence_copies);
            self.refutation_fact_nodes = self
                .refutation_fact_nodes
                .saturating_add(other.refutation_fact_nodes);
            self.compound_order_fact_nodes = self
                .compound_order_fact_nodes
                .saturating_add(other.compound_order_fact_nodes);
            self.literal_bound_fact_nodes = self
                .literal_bound_fact_nodes
                .saturating_add(other.literal_bound_fact_nodes);
            self.bound_value_searches = self
                .bound_value_searches
                .saturating_add(other.bound_value_searches);
            self.bound_fact_visits = self
                .bound_fact_visits
                .saturating_add(other.bound_fact_visits);
            self.exact_fact_work.merge(other.exact_fact_work);
            self.value_rows = self.value_rows.saturating_add(other.value_rows);
            self.normalization_checks = self
                .normalization_checks
                .saturating_add(other.normalization_checks);
        }
    }
}

#[derive(Debug)]
pub(in crate::proofs::prove) struct ActiveCut {
    pub(in crate::proofs::prove) proposition: Proposition,
    pub(in crate::proofs::prove) origin: Option<crate::known::DisjunctionOrigin>,
}

#[derive(Clone, Copy)]
pub(crate) enum PropositionSlice<'a> {
    Contiguous(&'a [Proposition]),
    Borrowed(&'a [&'a Proposition]),
    BorrowedPlus(&'a [&'a Proposition], &'a [Proposition]),
}

impl<'a> PropositionSlice<'a> {
    #[inline]
    pub(crate) fn len(&self) -> usize {
        match self {
            Self::Contiguous(slice) => slice.len(),
            Self::Borrowed(slice) => slice.len(),
            Self::BorrowedPlus(base, extra) => base.len() + extra.len(),
        }
    }

    #[inline]
    pub(crate) fn get(&self, index: usize) -> Option<&'a Proposition> {
        match self {
            Self::Contiguous(slice) => slice.get(index),
            Self::Borrowed(slice) => slice.get(index).copied(),
            Self::BorrowedPlus(base, extra) => {
                if index < base.len() {
                    Some(base[index])
                } else {
                    extra.get(index - base.len())
                }
            }
        }
    }

    #[inline]
    pub(crate) fn iter(&self) -> PropositionSliceIter<'a> {
        PropositionSliceIter {
            slice: *self,
            front: 0,
            back: self.len(),
        }
    }

    pub(crate) fn to_vec(self) -> Vec<Proposition> {
        match self {
            Self::Contiguous(slice) => slice.to_vec(),
            Self::Borrowed(slice) => slice.iter().map(|prop| (*prop).clone()).collect(),
            Self::BorrowedPlus(base, extra) => {
                let mut out = Vec::with_capacity(base.len() + extra.len());
                out.extend(base.iter().map(|prop| (*prop).clone()));
                out.extend(extra.iter().cloned());
                out
            }
        }
    }

    pub(crate) fn to_cow(self) -> std::borrow::Cow<'a, [Proposition]> {
        match self {
            Self::Contiguous(slice) => std::borrow::Cow::Borrowed(slice),
            Self::Borrowed(_) | Self::BorrowedPlus(_, _) => std::borrow::Cow::Owned(self.to_vec()),
        }
    }
}

impl<'a> IntoIterator for PropositionSlice<'a> {
    type Item = &'a Proposition;
    type IntoIter = PropositionSliceIter<'a>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

pub(crate) struct PropositionSliceIter<'a> {
    slice: PropositionSlice<'a>,
    front: usize,
    back: usize,
}

impl<'a> Iterator for PropositionSliceIter<'a> {
    type Item = &'a Proposition;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if self.front >= self.back {
            return None;
        }
        let item = self.slice.get(self.front)?;
        self.front += 1;
        Some(item)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = self.back.saturating_sub(self.front);
        (remaining, Some(remaining))
    }
}

impl<'a> DoubleEndedIterator for PropositionSliceIter<'a> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.front >= self.back {
            return None;
        }
        self.back -= 1;
        self.slice.get(self.back)
    }
}

impl ExactSizeIterator for PropositionSliceIter<'_> {}

#[derive(Clone)]
pub(in crate::proofs::prove) struct Assumptions<'a> {
    pub(in crate::proofs::prove) original: PropositionSlice<'a>,
    pub(in crate::proofs::prove) local: Vec<std::borrow::Cow<'a, Proposition>>,
    /// Extra kernel assumption slots opened around the current proof node
    /// without preparing a nested `Prover` (such as the active disjunction
    /// branch premise while `branch` attempts direct refutation).
    pub(in crate::proofs::prove) scoped_depth: usize,
}

impl<'source> Assumptions<'source> {
    pub(in crate::proofs::prove) fn len(&self) -> usize {
        self.original.len() + self.local.len() + self.scoped_depth
    }

    pub(in crate::proofs::prove) fn iter(&self) -> impl Iterator<Item = &Proposition> + '_ {
        self.original
            .iter()
            .chain(self.local.iter().map(std::borrow::Cow::as_ref))
    }

    pub(in crate::proofs::prove) fn iter_source(
        &self,
    ) -> impl Iterator<Item = &'source Proposition> + '_ {
        self.original.iter().chain(self.local.iter().map(|prop| {
            let std::borrow::Cow::Borrowed(proposition) = prop else {
                unreachable!("Prover::prepare receives borrowed child assumptions")
            };
            *proposition
        }))
    }

    pub(in crate::proofs::prove) fn borrowed_for_child<'child>(
        &'child self,
    ) -> Assumptions<'child> {
        Assumptions {
            original: self.original,
            local: self
                .local
                .iter()
                .map(|prop| std::borrow::Cow::Borrowed(prop.as_ref()))
                .collect(),
            scoped_depth: self.scoped_depth,
        }
    }
}

#[cfg(test)]
mod csr_tests {
    use super::ValueFactCsr;
    use crate::known::{ProofValues, ValueFamily};
    use semantic_vocabulary::{Proposition, ScalarTerm, ScalarType, ValueId};

    struct RangeValues(u64, usize);

    impl<'a> From<&'a RangeValues> for ProofValues<'a> {
        fn from(range: &'a RangeValues) -> Self {
            Self::Range {
                start: range.0,
                count: range.1,
            }
        }
    }

    fn named_bool(raw: u64) -> Proposition {
        Proposition::Equal(
            ScalarTerm::value(
                ValueId::new(raw).unwrap(),
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
            ScalarTerm::Boolean(true),
        )
    }

    #[test]
    fn value_fact_csr_preserves_ascending_slices_and_handles_empty_and_overflow() {
        let props = [named_bool(1), named_bool(3)];
        let family = ValueFamily::of(&RangeValues(1, 10), &props);
        let value_1 = ValueId::new(1).unwrap();
        let value_2 = ValueId::new(2).unwrap();
        let value_3 = ValueId::new(3).unwrap();
        let value_5 = ValueId::new(5).unwrap();
        let value_6 = ValueId::new(6).unwrap();
        let out_of_ns = ValueId::new(99).unwrap();

        let empty = ValueFactCsr::from_member_pairs(family.len(), &[], Vec::new());
        assert!(empty.offsets.is_empty() && empty.facts.is_empty());
        assert!(empty.overflow_keys.is_empty() && empty.overflow_offsets.is_empty());
        assert!(empty.get(&family, value_1).is_empty());

        // Interleaved unsorted overflow pairs with duplicates across multiple values.
        let overflow = vec![
            (value_5, 8),
            (value_2, 6),
            (value_2, 2),
            (value_5, 3),
            (value_2, 2),
            (value_5, 8),
        ];

        let pairs = [(0, 0), (1, 1), (1, 4), (0, 5), (1, 7)];
        let csr = ValueFactCsr::from_member_pairs(family.len(), &pairs, overflow);
        assert_eq!(csr.get(&family, value_1), &[0, 5]);
        assert_eq!(csr.get(&family, value_3), &[1, 4, 7]);
        assert_eq!(csr.get(&family, value_2), &[2, 6]);
        assert_eq!(csr.get(&family, value_5), &[3, 8]);
        assert!(csr.get(&family, value_6).is_empty());
        assert!(csr.get(&family, out_of_ns).is_empty());
    }

    #[test]
    fn unanimous_disjunction_bound_values_tracks_per_side_unanimity() {
        let integer =
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap();
        let u64_ty = ScalarType::Integer(integer);
        let value_1 = ValueId::new(1).unwrap();
        let value_2 = ValueId::new(2).unwrap();
        let value_3 = ValueId::new(3).unwrap();
        let t1 = ScalarTerm::value(value_1, u64_ty);
        let t2 = ScalarTerm::value(value_2, u64_ty);
        let t3 = ScalarTerm::value(value_3, u64_ty);
        let c0 =
            ScalarTerm::integer(integer, semantic_vocabulary::IntegerValue::Unsigned(0)).unwrap();
        let c5 =
            ScalarTerm::integer(integer, semantic_vocabulary::IntegerValue::Unsigned(5)).unwrap();
        let c10 =
            ScalarTerm::integer(integer, semantic_vocabulary::IntegerValue::Unsigned(10)).unwrap();

        // Arm 0 bounds v1 (upper), v2 (lower + upper via Eq), v3 (lower).
        // Arm 1 bounds v1 (upper), v2 (lower only), v3 (upper only -> drops out).
        let arms = [
            Proposition::Conjunction(vec![
                Proposition::LessOrEqual(t1.clone(), c5.clone()),
                Proposition::Equal(t2.clone(), c5.clone()),
                Proposition::LessOrEqual(c0.clone(), t3.clone()),
            ]),
            Proposition::Conjunction(vec![
                Proposition::LessThan(t1, c10.clone()),
                Proposition::LessOrEqual(c0.clone(), t2),
                Proposition::LessOrEqual(t3, c10),
            ]),
        ];
        // Stack traversal pops conjunction parts from right to left (v3, v2, v1); v3 drops out.
        assert_eq!(
            super::unanimous_disjunction_bound_values(&arms),
            &[value_2, value_1]
        );

        // Exercise the open-addressed candidate table (> 16 distinct values) and shrinking rebuilds.
        let many_values: Vec<ValueId> = (1u64..=30u64)
            .map(|raw| ValueId::new(raw).unwrap())
            .collect();
        let arm0_parts: Vec<Proposition> = many_values
            .iter()
            .map(|&value_id| {
                Proposition::LessOrEqual(c0.clone(), ScalarTerm::value(value_id, u64_ty))
            })
            .collect();
        let arm1_parts: Vec<Proposition> = many_values
            .iter()
            .filter(|value_id| value_id.get() % 2 == 0)
            .map(|&value_id| {
                Proposition::LessOrEqual(c0.clone(), ScalarTerm::value(value_id, u64_ty))
            })
            .collect();
        let arm2_parts: Vec<Proposition> = many_values
            .iter()
            .filter(|value_id| value_id.get() % 6 == 0)
            .map(|&value_id| {
                Proposition::LessOrEqual(c0.clone(), ScalarTerm::value(value_id, u64_ty))
            })
            .collect();
        let large_arms = [
            Proposition::Conjunction(arm0_parts),
            Proposition::Conjunction(arm1_parts),
            Proposition::Conjunction(arm2_parts),
        ];
        let expected: Vec<ValueId> = many_values
            .into_iter()
            .rev()
            .filter(|value_id| value_id.get() % 6 == 0)
            .collect();
        assert_eq!(
            super::unanimous_disjunction_bound_values(&large_arms),
            expected
        );
    }

    #[test]
    fn bound_facts_indexes_subclasses_and_non_axiom_facts() {
        use super::BoundFacts;
        use crate::known::Known;
        use semantic_vocabulary::{
            IeeeFloatComparisonKind, IeeeFloatFormat, IntegerMathLiteral, IntegerMathTerm,
            IntegerSign, IntegerType, PropositionContext,
        };

        let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let value_1 = ValueId::new(1).unwrap();
        let value_2 = ValueId::new(2).unwrap();
        let value_3 = ValueId::new(3).unwrap();
        let value_4 = ValueId::new(4).unwrap();
        let cast_prop = Proposition::Equal(
            ScalarTerm::value(value_2, ScalarType::Integer(u64_ty)),
            ScalarTerm::IntegerExactCast {
                source_type: u32_ty,
                target_type: u64_ty,
                operand: Box::new(ScalarTerm::value(value_1, ScalarType::Integer(u32_ty))),
            },
        );
        let math_eq_prop = Proposition::IntegerMathEqual(
            IntegerMathTerm::MathValue {
                source_type: u64_ty,
                value: value_2,
            },
            IntegerMathTerm::IntegerLiteral(IntegerMathLiteral::new(false, 7).unwrap()),
        );
        let float_prop = Proposition::ScalarIeeeFloatComparison {
            kind: IeeeFloatComparisonKind::LessThan,
            format: IeeeFloatFormat::Binary64,
            left: ScalarTerm::value(value_3, ScalarType::IeeeFloat(IeeeFloatFormat::Binary64)),
            right: ScalarTerm::value(value_4, ScalarType::IeeeFloat(IeeeFloatFormat::Binary64)),
        };
        let context = PropositionContext::from_value_types([
            (value_1, ScalarType::Integer(u32_ty)),
            (value_2, ScalarType::Integer(u64_ty)),
            (value_3, ScalarType::IeeeFloat(IeeeFloatFormat::Binary64)),
            (value_4, ScalarType::IeeeFloat(IeeeFloatFormat::Binary64)),
        ])
        .unwrap();
        let assumptions = [math_eq_prop, float_prop];
        let axioms = [cast_prop];
        let known = Known::prepare(
            &context,
            assumptions.iter(),
            &axioms,
            &RangeValues(1, 4),
            None,
        );
        let bound_facts = BoundFacts::new(&known.facts, &known.definitions);
        assert!(bound_facts.tracks_value(value_1));
        assert!(bound_facts.tracks_value(value_2));
        assert_eq!(bound_facts.exact_cast_definitions().len(), 1);
        assert_eq!(bound_facts.math_equalities().len(), 1);
        assert_eq!(bound_facts.ieee_float_facts().len(), 1);
        assert!(
            bound_facts
                .non_axiom_facts()
                .iter()
                .all(|&idx| known.facts[idx].axiom.is_none())
        );
        assert!(bound_facts.non_axiom_facts().len() >= 2);
        // `v3 < v4` establishes `non_nan` for both endpoints, but not `finite` or `non_negative`.
        assert!(bound_facts.float_facts(value_3).is_non_nan());
        assert!(bound_facts.float_facts(value_4).is_non_nan());
        assert!(!bound_facts.float_facts(value_3).is_finite());
        assert!(!bound_facts.float_facts(value_4).is_non_negative());
        // Integer values carry an empty float fact mask.
        assert!(bound_facts.float_facts(value_1).is_empty());
    }

    #[test]
    fn bound_facts_packs_one_byte_float_fact_bitmasks_with_positive_and_negative_twins() {
        use super::BoundFacts;
        use crate::known::Known;
        use semantic_vocabulary::{
            IeeeFloatComparisonKind, IeeeFloatFormat, IeeeFloatValue, PropositionContext,
        };

        assert_eq!(std::mem::size_of::<terminal_semantics::FloatFactMask>(), 1);
        let f64_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
        let value_1 = ValueId::new(1).unwrap();
        let value_2 = ValueId::new(2).unwrap();
        let value_3 = ValueId::new(3).unwrap();
        let t1 = ScalarTerm::value(value_1, f64_ty);
        let t2 = ScalarTerm::value(value_2, f64_ty);
        let t3 = ScalarTerm::value(value_3, f64_ty);
        let zero = ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0.0_f64.to_bits()));
        let hundred = ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(100.0_f64.to_bits()));

        let context = PropositionContext::from_value_types([
            (value_1, f64_ty),
            (value_2, f64_ty),
            (value_3, f64_ty),
        ])
        .unwrap();
        // Positive twin: `0.0 < v1` and `v1 <= 100.0` => finite, non_nan, non_zero, non_negative.
        // One-sided twin: `0.0 <= v2` => non_nan & non_negative, NOT finite & NOT non_zero.
        // Negative twin: `v3 != 0.0` => non_zero only, NOT non_nan & NOT finite.
        let assumptions = [
            Proposition::ScalarIeeeFloatComparison {
                kind: IeeeFloatComparisonKind::LessThan,
                format: IeeeFloatFormat::Binary64,
                left: zero.clone(),
                right: t1.clone(),
            },
            Proposition::ScalarIeeeFloatComparison {
                kind: IeeeFloatComparisonKind::LessOrEqual,
                format: IeeeFloatFormat::Binary64,
                left: t1,
                right: hundred,
            },
            Proposition::ScalarIeeeFloatComparison {
                kind: IeeeFloatComparisonKind::LessOrEqual,
                format: IeeeFloatFormat::Binary64,
                left: zero.clone(),
                right: t2,
            },
            Proposition::ScalarIeeeFloatComparison {
                kind: IeeeFloatComparisonKind::NotEqual,
                format: IeeeFloatFormat::Binary64,
                left: t3,
                right: zero,
            },
        ];
        let known = Known::prepare(&context, assumptions.iter(), &[], &RangeValues(1, 3), None);
        let bound_facts = BoundFacts::new(&known.facts, &known.definitions);

        let m1 = bound_facts.float_facts(value_1);
        assert!(m1.is_finite());
        assert!(m1.is_non_nan());
        assert!(m1.is_non_zero());
        assert!(m1.is_non_negative());

        let m2 = bound_facts.float_facts(value_2);
        assert!(!m2.is_finite());
        assert!(m2.is_non_nan());
        assert!(!m2.is_non_zero());
        assert!(m2.is_non_negative());

        let m3 = bound_facts.float_facts(value_3);
        assert!(!m3.is_finite());
        assert!(!m3.is_non_nan());
        assert!(m3.is_non_zero());
        assert!(!m3.is_non_negative());
    }

    #[test]
    fn exact_facts_partitioned_fallback_and_zero_clone_lookups() {
        use super::{ExactFacts, ProofSearchActivity};
        use crate::known::Known;
        use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, PropositionContext};

        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let value_1 = ValueId::new(1).unwrap();
        let value_2 = ValueId::new(2).unwrap();
        let t1 = ScalarTerm::value(value_1, ScalarType::Integer(u64_ty));
        let t2 = ScalarTerm::value(value_2, ScalarType::Integer(u64_ty));
        let lit5 = ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(5)).unwrap();
        let sum = ScalarTerm::exact_integer_add(u64_ty, t1.clone(), lit5.clone()).unwrap();
        let context = PropositionContext::from_value_types([
            (value_1, ScalarType::Integer(u64_ty)),
            (value_2, ScalarType::Integer(u64_ty)),
        ])
        .unwrap();

        let assumptions = [
            Proposition::Equal(t2.clone(), t1.clone()),
            Proposition::LessThan(t1.clone(), lit5.clone()),
            Proposition::Equal(t2.clone(), sum.clone()),
        ];
        let known = Known::prepare(&context, assumptions.iter(), &[], &RangeValues(1, 2), None);
        let exact = ExactFacts::new(&known.facts);
        let mut activity = ProofSearchActivity::default();

        assert_eq!(exact.falsehood_fact(), None);
        assert!(
            exact
                .find_reversed_equal(&known.facts, &t1, &t2, &mut activity)
                .is_some()
        );
        assert!(
            exact
                .find_reversed_equal(&known.facts, &t1, &lit5, &mut activity)
                .is_none()
        );
        assert!(
            exact
                .find_less_than(&known.facts, &t1, &lit5, &mut activity)
                .is_some()
        );
        assert!(
            exact
                .find_less_than(&known.facts, &lit5, &t1, &mut activity)
                .is_none()
        );

        // Fallback partitioning: querying a Conjunction does 0 comparisons
        // against Equal/IntegerMath fallback facts.
        let before_comparisons = activity.exact_fact_work.fallback_comparisons;
        let absent_conj = Proposition::Conjunction(vec![
            Proposition::LessThan(t1.clone(), lit5.clone()),
            Proposition::LessThan(t2.clone(), lit5.clone()),
        ]);
        assert_eq!(exact.find(&known.facts, &absent_conj, &mut activity), None);
        assert_eq!(
            activity.exact_fact_work.fallback_comparisons,
            before_comparisons
        );
        assert!(
            exact
                .find(&known.facts, &Proposition::Equal(t2, sum), &mut activity)
                .is_some()
        );

        // Positive twin for falsehood_fact().
        let with_false = [Proposition::Falsehood];
        let known_false =
            Known::prepare(&context, with_false.iter(), &[], &RangeValues(1, 2), None);
        let exact_false = ExactFacts::new(&known_false.facts);
        assert_eq!(exact_false.falsehood_fact(), Some(0));
    }

    #[test]
    fn exact_facts_fallback_methods_match_non_leaf_keys() {
        use super::{ExactFacts, ImplicationConclusions, ProofSearchActivity};
        use crate::known::Known;
        use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, PropositionContext};

        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let v1 = ValueId::new(1).unwrap();
        let v2 = ValueId::new(2).unwrap();
        let t1 = ScalarTerm::value(v1, ScalarType::Integer(u64_ty));
        let t2 = ScalarTerm::value(v2, ScalarType::Integer(u64_ty));
        let lit5 = ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(5)).unwrap();
        let sum = ScalarTerm::exact_integer_add(u64_ty, t1.clone(), lit5.clone()).unwrap();
        let context = PropositionContext::from_value_types([
            (v1, ScalarType::Integer(u64_ty)),
            (v2, ScalarType::Integer(u64_ty)),
        ])
        .unwrap();

        let eq_sum_t2 = Proposition::Equal(sum.clone(), t2.clone());
        let lt_sum_t2 = Proposition::LessThan(sum.clone(), t2.clone());
        let fact_a = Proposition::LessThan(t1.clone(), lit5.clone());
        let fact_b = Proposition::LessThan(t2.clone(), lit5.clone());
        let disj_two = Proposition::Disjunction(vec![fact_a.clone(), fact_b.clone()]);
        let neg_eq = Proposition::Implication {
            premise: Box::new(eq_sum_t2.clone()),
            conclusion: Box::new(Proposition::Falsehood),
        };
        let non_neg_imp = Proposition::Implication {
            premise: Box::new(Proposition::Truth),
            conclusion: Box::new(Proposition::Conjunction(vec![
                fact_a.clone(),
                fact_b.clone(),
            ])),
        };
        let assumptions = [
            eq_sum_t2.clone(),
            lt_sum_t2.clone(),
            disj_two.clone(),
            neg_eq,
            non_neg_imp.clone(),
        ];
        let known = Known::prepare(&context, assumptions.iter(), &[], &RangeValues(1, 2), None);
        let exact = ExactFacts::new(&known.facts);
        let mut activity = ProofSearchActivity::default();

        assert!(
            exact
                .find(&known.facts, &eq_sum_t2, &mut activity)
                .is_some()
        );
        assert!(
            exact
                .find_reversed_equal(&known.facts, &t2, &sum, &mut activity)
                .is_some()
        );
        assert!(
            exact
                .find_reversed_equal(&known.facts, &sum, &t2, &mut activity)
                .is_none()
        );
        assert!(
            exact
                .find_less_than(&known.facts, &sum, &t2, &mut activity)
                .is_some()
        );
        assert!(
            exact
                .find_less_than(&known.facts, &t2, &sum, &mut activity)
                .is_none()
        );
        assert!(exact.has_disjunction_of_len(2));
        assert!(!exact.has_disjunction_of_len(3));
        assert!(exact.find(&known.facts, &disj_two, &mut activity).is_some());
        assert!(exact.has_negation(&known.facts, &eq_sum_t2));
        assert!(exact.has_negation(&known.facts, &Proposition::Equal(t2, sum)));
        assert!(
            exact
                .find(&known.facts, &non_neg_imp, &mut activity)
                .is_some()
        );

        let implications = ImplicationConclusions::new(&known.facts);
        let permuted = Proposition::Conjunction(vec![fact_b.clone(), fact_a.clone()]);
        let duplicated = Proposition::Conjunction(vec![fact_b, fact_a.clone(), fact_a]);
        assert!(!implications.candidates(&permuted).is_empty());
        assert!(!implications.candidates(&duplicated).is_empty());
    }
}
