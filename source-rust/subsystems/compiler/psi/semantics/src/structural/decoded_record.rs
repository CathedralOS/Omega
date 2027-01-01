// Support module for `structural`: evaluates a record's declared `requires`
// propositions against scalar literals decoded from its backing bytes.

use crate::substitution::clauses::{ClauseBindings, substitute_clause};
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, ContentPlaceVersion, PlaceId, Proposition, ScalarTerm,
    ScalarType, StructuralCaseId, StructuralFieldId, ValueId,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DecodedRecordError {
    Violated,
    Unsupported(&'static str),
}

impl DecodedRecordError {
    pub fn reason(self) -> &'static str {
        match self {
            Self::Violated => "the decoded fields violate the record requirement",
            Self::Unsupported(reason) => reason,
        }
    }
}

/// Both a byte-window read and an entry lender must discharge the same declaration.
/// Use the caller's decoded rows in place. A record with requirements orders its
/// fields by semantic ID before substitution; byte offsets stay attached to each row.
pub fn check_decoded_record_requirements<Row, Literal: FnMut(&Row) -> Option<ScalarTerm>>(
    requirements: &[Proposition],
    rows: &mut [Row],
    field_id: fn(&Row) -> StructuralFieldId,
    literal: Literal,
) -> Result<(), DecodedRecordError> {
    const LIMIT: DecodedRecordError = DecodedRecordError::Unsupported(
        "decoded record requirement evaluation exceeds the resource limit",
    );
    if requirements.is_empty() {
        return Ok(());
    }
    closed_predicates::check_predicate_evaluation_size(requirements).map_err(|_| LIMIT)?;
    if rows.len() > 1
        && !rows
            .windows(2)
            .all(|pair| field_id(&pair[0]) < field_id(&pair[1]))
    {
        rows.sort_unstable_by_key(field_id);
        if rows
            .windows(2)
            .any(|pair| field_id(&pair[0]) == field_id(&pair[1]))
        {
            return Err(DecodedRecordError::Unsupported(
                "decoded record repeats a field",
            ));
        }
    }
    let mut fields = DecodedFields {
        rows,
        field_id,
        literal,
    };
    let mut integers = closed_predicates::ClosedIntegerEvaluator::default();
    for requirement in requirements {
        let holds = closed_predicates::closed_guard_with(requirement, |leaf| {
            let closed =
                substitute_clause(leaf, &mut fields).map_err(DecodedRecordError::Unsupported)?;
            closed_predicates::closed_guard(&closed, &mut integers).map_err(|_| LIMIT)
        })?;
        match holds {
            Some(true) => {}
            Some(false) => return Err(DecodedRecordError::Violated),
            None => {
                return Err(DecodedRecordError::Unsupported(
                    "the decoded fields do not establish the record requirement",
                ));
            }
        }
    }
    Ok(())
}

struct DecodedFields<'a, Row, Literal> {
    rows: &'a [Row],
    field_id: fn(&Row) -> StructuralFieldId,
    literal: Literal,
}

impl<Row, Literal: FnMut(&Row) -> Option<ScalarTerm>> ClauseBindings
    for DecodedFields<'_, Row, Literal>
{
    type Error = &'static str;

    fn field(
        &mut self,
        version: ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        value_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        let [CanonicalStructuralPathSegment::Field(field)] = path else {
            return Err("the decoded record requirement needs a direct scalar field");
        };
        // Data requirements use place 1 for self and observe its current contents.
        if version != ContentPlaceVersion::Current || root.get() != 1 {
            return Err("the decoded record requirement observes a different subject");
        }
        self.rows
            .binary_search_by_key(field, self.field_id)
            .ok()
            .and_then(|index| (self.literal)(&self.rows[index]))
            .filter(|value| value.scalar_type() == value_type)
            .ok_or("the decoded record requirement names an absent or differently typed field")
    }

    fn value(&mut self, _: ValueId, _: ScalarType) -> Result<ScalarTerm, Self::Error> {
        Err("the decoded record requirement observes an external scalar")
    }

    fn case(
        &mut self,
        _: ContentPlaceVersion,
        _: PlaceId,
        _: &[CanonicalStructuralPathSegment],
        _: StructuralCaseId,
    ) -> Result<crate::substitution::clauses::CaseAnswer, Self::Error> {
        Err("the decoded scalar record has no sum case")
    }

    fn validate_float_meaning_source(&mut self, source: &ScalarTerm) -> Result<(), Self::Error> {
        matches!(source, ScalarTerm::IeeeFloatLiteral(_))
            .then_some(())
            .ok_or("the decoded record requirement needs a decoded float literal")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        FloatIntegerConversion, IeeeFloatComparisonKind, IeeeFloatFormat, IeeeFloatValue,
        IntegerSign, IntegerType, StructuralCaseSubject,
    };

    fn field_id(raw: u64) -> StructuralFieldId {
        StructuralFieldId::new(raw).unwrap()
    }

    fn u32_ty() -> IntegerType {
        IntegerType::new(IntegerSign::Unsigned, 32).unwrap()
    }

    fn u32_lit(value: u128) -> ScalarTerm {
        ScalarTerm::integer(u32_ty(), semantic_vocabulary::IntegerValue::Unsigned(value)).unwrap()
    }

    fn field_term(raw: u64, value_type: IntegerType) -> ScalarTerm {
        ScalarTerm::IntegerField {
            version: ContentPlaceVersion::Current,
            root: PlaceId::new(1).unwrap(),
            path: vec![CanonicalStructuralPathSegment::Field(field_id(raw))],
            scalar_type: value_type,
        }
    }

    #[test]
    fn decoded_record_judges_satisfied_and_violated_scalar_requirements() {
        let requirement = Proposition::LessThan(field_term(1, u32_ty()), field_term(2, u32_ty()));
        let mut valid = [(field_id(2), u32_lit(9)), (field_id(1), u32_lit(3))];
        assert_eq!(
            check_decoded_record_requirements(
                std::slice::from_ref(&requirement),
                &mut valid,
                |(id, _)| *id,
                |(_, value)| Some(value.clone()),
            ),
            Ok(())
        );
        let mut violated = [(field_id(1), u32_lit(9)), (field_id(2), u32_lit(3))];
        assert_eq!(
            check_decoded_record_requirements(
                &[requirement],
                &mut violated,
                |(id, _)| *id,
                |(_, value)| Some(value.clone()),
            ),
            Err(DecodedRecordError::Violated)
        );
    }

    #[test]
    fn decoded_record_judges_float_comparison_and_float_integer_conversion() {
        let float_field = ScalarTerm::IeeeFloatField {
            version: ContentPlaceVersion::Current,
            root: PlaceId::new(1).unwrap(),
            path: vec![CanonicalStructuralPathSegment::Field(field_id(1))],
            format: IeeeFloatFormat::Binary32,
        };
        let comparison = Proposition::ScalarIeeeFloatComparison {
            kind: IeeeFloatComparisonKind::LessThan,
            format: IeeeFloatFormat::Binary32,
            left: float_field.clone(),
            right: ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary32(10.0f32.to_bits())),
        };
        let conversion = Proposition::FloatIntegerConversion(Box::new(
            FloatIntegerConversion::new(
                float_field,
                ScalarTerm::integer(
                    IntegerType::new(IntegerSign::Signed, 32).unwrap(),
                    semantic_vocabulary::IntegerValue::Signed(3),
                )
                .unwrap(),
                numerics::float_semantics::FloatSemanticOperation::from_source_identity(
                    "FloatSemantics",
                    "to_i32",
                    &[numerics::float_semantics::FloatSemanticValueKind::Meaning],
                    numerics::float_semantics::FloatSemanticValueKind::Integer(
                        numerics::integer_carrier::FixedInteger::signed(32),
                    ),
                )
                .unwrap()
                .contract_identity(),
            )
            .unwrap(),
        ));
        let mut good = [(
            field_id(1),
            ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary32(3.5f32.to_bits())),
        )];
        assert_eq!(
            check_decoded_record_requirements(
                &[comparison.clone(), conversion.clone()],
                &mut good,
                |(id, _)| *id,
                |(_, value)| Some(value.clone()),
            ),
            Ok(())
        );
        let mut bad = [(
            field_id(1),
            ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary32(4.5f32.to_bits())),
        )];
        assert_eq!(
            check_decoded_record_requirements(
                &[comparison, conversion],
                &mut bad,
                |(id, _)| *id,
                |(_, value)| Some(value.clone()),
            ),
            Err(DecodedRecordError::Violated)
        );
    }

    #[test]
    fn decoded_record_refuses_duplicate_fields_malformed_subjects_and_undecided_clauses() {
        let requirement = Proposition::Equal(field_term(1, u32_ty()), u32_lit(1));
        let mut duplicate = [(field_id(1), u32_lit(1)), (field_id(1), u32_lit(1))];
        assert_eq!(
            check_decoded_record_requirements(
                std::slice::from_ref(&requirement),
                &mut duplicate,
                |(id, _)| *id,
                |(_, value)| Some(value.clone()),
            ),
            Err(DecodedRecordError::Unsupported(
                "decoded record repeats a field"
            ))
        );

        let mut rows = [(field_id(1), u32_lit(1))];
        let nested = Proposition::Equal(
            ScalarTerm::IntegerField {
                version: ContentPlaceVersion::Current,
                root: PlaceId::new(1).unwrap(),
                path: vec![
                    CanonicalStructuralPathSegment::Field(field_id(1)),
                    CanonicalStructuralPathSegment::Field(field_id(2)),
                ],
                scalar_type: u32_ty(),
            },
            u32_lit(1),
        );
        assert_eq!(
            check_decoded_record_requirements(
                &[nested],
                &mut rows,
                |(id, _)| *id,
                |(_, value)| Some(value.clone()),
            ),
            Err(DecodedRecordError::Unsupported(
                "the decoded record requirement needs a direct scalar field"
            ))
        );

        let external = Proposition::Equal(
            ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(u32_ty())),
            u32_lit(1),
        );
        assert_eq!(
            check_decoded_record_requirements(
                &[external],
                &mut rows,
                |(id, _)| *id,
                |(_, value)| Some(value.clone()),
            ),
            Err(DecodedRecordError::Unsupported(
                "the decoded record requirement observes an external scalar"
            ))
        );

        let sum_case = Proposition::StructuralCaseMembership {
            subject: StructuralCaseSubject::new(PlaceId::new(1).unwrap(), Vec::new()),
            case: StructuralCaseId::new(1).unwrap(),
        };
        assert_eq!(
            check_decoded_record_requirements(
                &[sum_case],
                &mut rows,
                |(id, _)| *id,
                |(_, value)| Some(value.clone()),
            ),
            Err(DecodedRecordError::Unsupported(
                "the decoded scalar record has no sum case"
            ))
        );

        let undecided = Proposition::Atom(semantic_vocabulary::PropositionId::new(1).unwrap());
        assert_eq!(
            check_decoded_record_requirements(
                &[undecided],
                &mut rows,
                |(id, _)| *id,
                |(_, value)| Some(value.clone()),
            ),
            Err(DecodedRecordError::Unsupported(
                "the decoded fields do not establish the record requirement"
            ))
        );
    }
}
