//! Equality of exact conversions to core Nat is integer equality once
//! formation is established. Preserve every embedded scalar operation so
//! the lowered checker still judges its own formation and overflow policy.
use super::*;
use crate::source_state::expression::TableCastExpression;
use language_core::core_vocabulary::CoreVocabulary;

impl Program<'_> {
    pub(in crate::read) fn exact_natural_cast(&self, cast: &TableCastExpression) -> bool {
        let types = &self.typed.type_reference_table;
        let natural = |reference| {
            types.contains_type_reference(reference)
                && matches!(types.type_reference(reference), TypeReferenceNode::Named { symbol, .. }
                    if self.typed.core_vocabulary(*symbol) == Some(CoreVocabulary::ProofNatural))
        };
        cast.form == language_core::cast_form::CastForm::Value
            && cast.domain == numerics::arithmetic::ArithmeticDomain::Exact
            && natural(cast.target_type)
            && natural(cast.result_type)
            && cast.semantic_domain.is_empty()
            && cast.semantic_domain_arguments.is_empty()
            && !cast.semantic_domain_symbol.is_valid()
            && cast.semantic_domain_id == semantic_vocabulary::SemanticDomainId::NULL
    }

    pub(in crate::read) fn check_natural_formation(
        id: MachineId,
        term: &IntegerMathTerm,
    ) -> Checked<()> {
        // An equality cannot discharge its own formation, even under negation.
        // Only accept expressions whose carrier and operations imply >= 0.
        let mut pending = vec![term];
        while let Some(part) = pending.pop() {
            match part {
                IntegerMathTerm::IntegerLiteral(literal) if !literal.negative() => {}
                IntegerMathTerm::MathValue { source_type, .. }
                    if source_type.sign() == semantic_vocabulary::IntegerSign::Unsigned => {}
                IntegerMathTerm::Embed(value)
                    if matches!(value.scalar_type(),
                    ScalarType::Integer(integer) if integer.sign() == semantic_vocabulary::IntegerSign::Unsigned) =>
                    {}
                IntegerMathTerm::Add(left, right) | IntegerMathTerm::Multiply(left, right) => {
                    pending.extend([left.as_ref(), right.as_ref()]);
                }
                _ => {
                    return Err(refuse_at(
                        id,
                        Unserved::Contract(
                            "natural conversion requiring a separate nonnegativity proof",
                        ),
                    ));
                }
            }
        }
        Ok(())
    }
}
