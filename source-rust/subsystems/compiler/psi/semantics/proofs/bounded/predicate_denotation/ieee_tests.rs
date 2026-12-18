// Unit tests verifying that predicate denotation leaves open IEEE float relations unchanged.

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
    let operand_id = ValueId::new(1).unwrap();
    let operand = ScalarTerm::value(operand_id, ScalarType::IeeeFloat(IeeeFloatFormat::Binary32));
    let goal = Proposition::ScalarIeeeFloatComparison {
        kind: IeeeFloatComparisonKind::Equal,
        format: IeeeFloatFormat::Binary32,
        left: operand.clone(),
        right: operand,
    };
    let context = PropositionContext::from_value_types([(
        operand_id,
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
