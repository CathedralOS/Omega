use super::check_predicate_denotations;
use semantic_vocabulary::{
    IeeeFloatComparisonKind, IeeeFloatFormat, Proposition, PropositionContext, ScalarTerm,
    ScalarType, ValueId,
};

#[test]
fn predicate_denotation_leaves_an_open_ieee_relation_unchanged() {
    // The denotation conversion is a different owner. An IEEE relation it
    // does not rewrite stays that relation, which is the fact-validity rule
    // for this conversion.
    let value = ValueId::new(1).unwrap();
    let subject = ScalarTerm::value(value, ScalarType::IeeeFloat(IeeeFloatFormat::Binary32));
    let goal = Proposition::ScalarIeeeFloatComparison {
        kind: IeeeFloatComparisonKind::Equal,
        format: IeeeFloatFormat::Binary32,
        left: subject.clone(),
        right: subject,
    };
    let context = PropositionContext::from_value_types([(
        value,
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32),
    )])
    .unwrap();
    assert_eq!(
        check_predicate_denotations(&context, &goal, &[], &[])
            .unwrap()
            .goal(),
        &goal
    );
}
