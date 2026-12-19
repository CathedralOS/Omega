// Bounded recovery of typed structural runtime requirement expressions.
//
// We decode Boolean predicates, structural parameter fields, predicate paths, and runtime
// indices here while delegating mutually recursive scalar expressions to `scalars` and
// closed primitive-type/operator tag tables to `tags`. `boolean_expression`,
// `scalars::scalar_expression`, and `runtime_index` all enter `reader.nested` so mutual
// recursion across expressions and structural paths shares one depth and allocation budget.

// @Volatile: wire tags mirror `encode/values/values.rs` (tag 9 is unassigned in Boolean expressions).

use crate::record::{
    PackageReviewBooleanExpression, PackageReviewIeeeFloatComparisonKind,
    PackageReviewIntegerComparisonKind, PackageReviewRuntimeIndex,
    PackageReviewStructuralParameterField, PackageReviewStructuralPredicatePathSegment,
};
pub(in crate::encoding::recovery) mod scalars;
pub(in crate::encoding::recovery) mod tags;

use super::{Error, reader::Reader};
use scalars::scalar_expression;
use tags::primitive_type;

pub(in crate::encoding::recovery) fn boolean_expression(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewBooleanExpression, Error> {
    reader.nested(|reader| {
        use PackageReviewBooleanExpression as Expression;
        Ok(super::tag!(reader => {
            0 => Expression::Constant(reader.boolean()?),
            1 => Expression::Parameter {
                position: reader.usize()?,
            },
            2 => Expression::Local {
                position: reader.usize()?,
            },
            3 => Expression::StructuralParameterField {
                parameter_position: reader.u32()?,
                path: structural_path(reader)?,
            },
            4 => Expression::Not(reader.boxed(boolean_expression)?),
            5 => Expression::Equal {
                left: reader.boxed(boolean_expression)?,
                right: reader.boxed(boolean_expression)?,
            },
            6 => Expression::IntegerComparison {
                kind: super::tag!(reader => {
                    0 => PackageReviewIntegerComparisonKind::Equal,
                    1 => PackageReviewIntegerComparisonKind::LessThan,
                    2 => PackageReviewIntegerComparisonKind::LessOrEqual,
                }),
                left: reader.boxed(scalar_expression)?,
                right: reader.boxed(scalar_expression)?,
            },
            7 => Expression::IeeeFloatComparison {
                kind: ieee_float_comparison_kind(reader)?,
                primitive_type: primitive_type(reader)?,
                left: structural_field(reader)?,
                right: structural_field(reader)?,
            },
            8 => Expression::ByteSequenceEqual {
                left: structural_field(reader)?,
                right: structural_field(reader)?,
            },
            10 => Expression::StructuralCaseMembership {
                subject: structural_field(reader)?,
                case: reader.string()?,
            },
            11 => Expression::And {
                left: reader.boxed(boolean_expression)?,
                right: reader.boxed(boolean_expression)?,
            },
            12 => Expression::Or {
                left: reader.boxed(boolean_expression)?,
                right: reader.boxed(boolean_expression)?,
            },
            13 => Expression::ScalarIeeeFloatComparison {
                kind: ieee_float_comparison_kind(reader)?,
                left: reader.boxed(scalar_expression)?,
                right: reader.boxed(scalar_expression)?,
            },
            14 => Expression::StructuralIdentity {
                left: structural_field(reader)?,
                right: structural_field(reader)?,
            },
        }))
    })
}

fn ieee_float_comparison_kind(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewIeeeFloatComparisonKind, Error> {
    Ok(super::tag!(reader => {
        0 => PackageReviewIeeeFloatComparisonKind::Equal,
        1 => PackageReviewIeeeFloatComparisonKind::NotEqual,
        2 => PackageReviewIeeeFloatComparisonKind::LessThan,
        3 => PackageReviewIeeeFloatComparisonKind::LessOrEqual,
        4 => PackageReviewIeeeFloatComparisonKind::NotLessThan,
        5 => PackageReviewIeeeFloatComparisonKind::NotLessOrEqual,
    }))
}

pub(in crate::encoding::recovery) fn structural_field(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewStructuralParameterField, Error> {
    Ok(PackageReviewStructuralParameterField {
        parameter_position: reader.u32()?,
        path: structural_path(reader)?,
    })
}

pub(in crate::encoding::recovery) fn structural_path(
    reader: &mut Reader<'_>,
) -> Result<Vec<PackageReviewStructuralPredicatePathSegment>, Error> {
    // `Referent` encodes as a single tag byte (tag 4), so the minimum per-segment wire width is 1.
    reader.sequence(1, |reader| {
        Ok(super::tag!(reader => {
            0 => PackageReviewStructuralPredicatePathSegment::Field(reader.string()?),
            1 => PackageReviewStructuralPredicatePathSegment::Case(reader.string()?),
            2 => PackageReviewStructuralPredicatePathSegment::FixedIndex(reader.u64()?),
            3 => PackageReviewStructuralPredicatePathSegment::RuntimeIndex(runtime_index(reader)?),
            4 => PackageReviewStructuralPredicatePathSegment::Referent,
        }))
    })
}

fn runtime_index(reader: &mut Reader<'_>) -> Result<PackageReviewRuntimeIndex, Error> {
    reader.nested(|reader| {
        Ok(super::tag!(reader => {
            0 => PackageReviewRuntimeIndex::Parameter {
                position: reader.u32()?,
            },
            1 => PackageReviewRuntimeIndex::AssignmentIndex {
                depth: reader.u32()?,
            },
            2 => PackageReviewRuntimeIndex::StructuralField(PackageReviewStructuralParameterField {
                parameter_position: reader.u32()?,
                path: structural_path(reader)?,
            }),
            3 => PackageReviewRuntimeIndex::Local {
                position: reader.u32()?,
            },
        }))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encoding::PackagePolicyRecoveryLimits;
    use crate::encoding::encode::encoder::Encoder;
    use crate::encoding::encode::values::encode_boolean_expression;

    fn nested_runtime_index_expression(depth: usize) -> PackageReviewBooleanExpression {
        let mut path = vec![PackageReviewStructuralPredicatePathSegment::Referent];
        for level in 0..depth {
            path = vec![PackageReviewStructuralPredicatePathSegment::RuntimeIndex(
                PackageReviewRuntimeIndex::StructuralField(PackageReviewStructuralParameterField {
                    parameter_position: level as u32,
                    path,
                }),
            )];
        }
        PackageReviewBooleanExpression::StructuralParameterField {
            parameter_position: 0,
            path,
        }
    }

    #[test]
    fn short_structural_path_segments_round_trip_at_end_of_buffer() {
        for path in [
            vec![PackageReviewStructuralPredicatePathSegment::Referent],
            vec![
                PackageReviewStructuralPredicatePathSegment::Referent,
                PackageReviewStructuralPredicatePathSegment::Referent,
            ],
            vec![PackageReviewStructuralPredicatePathSegment::RuntimeIndex(
                PackageReviewRuntimeIndex::Parameter { position: 2 },
            )],
        ] {
            let expression = PackageReviewBooleanExpression::StructuralParameterField {
                parameter_position: 0,
                path,
            };
            let mut encoder = Encoder::policy_bounded(4096);
            encode_boolean_expression(&mut encoder, &expression).unwrap();
            let bytes = encoder.finish().unwrap();
            let mut reader = Reader::new(&bytes, PackagePolicyRecoveryLimits::default()).unwrap();
            assert_eq!(boolean_expression(&mut reader).unwrap(), expression);
            reader.finish().unwrap();
        }
    }

    #[test]
    fn mutual_structural_path_and_runtime_index_recursion_respects_depth_limits() {
        let within_limit = nested_runtime_index_expression(3);
        let mut encoder = Encoder::policy_bounded(4096);
        encode_boolean_expression(&mut encoder, &within_limit).unwrap();
        let bytes = encoder.finish().unwrap();
        let tight_limits = PackagePolicyRecoveryLimits {
            maximum_depth: 4,
            ..PackagePolicyRecoveryLimits::default()
        };
        let mut reader = Reader::new(&bytes, tight_limits).unwrap();
        assert_eq!(boolean_expression(&mut reader).unwrap(), within_limit);
        reader.finish().unwrap();

        let over_tight_limit = nested_runtime_index_expression(4);
        let mut encoder = Encoder::policy_bounded(4096);
        encode_boolean_expression(&mut encoder, &over_tight_limit).unwrap();
        let over_bytes = encoder.finish().unwrap();
        let mut reader = Reader::new(&over_bytes, tight_limits).unwrap();
        assert_eq!(
            boolean_expression(&mut reader),
            Err(Error::NestingLimitExceeded)
        );

        // Adversarial raw payload exceeding the default 128-frame limit must fail closed
        // without overflowing the stack.
        let deep_levels = PackagePolicyRecoveryLimits::default().maximum_depth + 64;
        let mut raw = Vec::new();
        raw.push(3); // StructuralParameterField
        raw.extend_from_slice(&0u32.to_le_bytes());
        for _ in 0..deep_levels {
            raw.extend_from_slice(&1u64.to_le_bytes()); // path len = 1
            raw.push(3); // RuntimeIndex
            raw.push(2); // StructuralField
            raw.extend_from_slice(&0u32.to_le_bytes());
        }
        raw.extend_from_slice(&1u64.to_le_bytes());
        raw.push(4); // Referent
        let mut reader = Reader::new(&raw, PackagePolicyRecoveryLimits::default()).unwrap();
        assert_eq!(
            boolean_expression(&mut reader),
            Err(Error::NestingLimitExceeded)
        );

        // Policy-bounded encoding must enforce the same depth ceiling symmetrically.
        let too_deep_ast =
            nested_runtime_index_expression(PackagePolicyRecoveryLimits::default().maximum_depth);
        let mut encoder = Encoder::policy_bounded(65_536);
        assert!(encode_boolean_expression(&mut encoder, &too_deep_ast).is_err());
    }
}
