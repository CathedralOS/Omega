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

    /// Expand closed Nat equalities against their exact arguments. These
    /// inputs have no running layout. Every formal must occur in the
    /// resulting equation so formation of an actual cannot disappear.
    pub(in crate::read) fn natural_equation(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        definition: &crate::source_state::mathematical::MathematicalDefinition,
        arguments: &[ExpressionHandle],
    ) -> Checked<Option<Proposition>> {
        use crate::source_state::mathematical::{MathematicalBody, MathematicalType};
        use symbols::FixedCoreDeclaration;
        let typed = self.typed;
        if self.mathematical
            || !definition.binders.is_empty()
            || definition.application.is_some()
            || arguments.is_empty()
            || self.predicate_result(definition) != Some(FixedCoreDeclaration::Type)
        {
            return Ok(None);
        }
        let parameters = typed.mathematical_parameters(definition.parameters);
        if !parameters.iter().all(|parameter| {
            typed.mathematical_types.is_valid(parameter.ty)
            && matches!(typed.mathematical_type(parameter.ty), MathematicalType::Ordinary(reference)
                if typed.contains_type_reference(*reference)
                && matches!(typed.type_reference_table.type_reference(*reference), TypeReferenceNode::Named {symbol, ..}
                    if typed.core_vocabulary(*symbol) == Some(CoreVocabulary::ProofNatural)))
        }) {
            return Ok(None);
        }
        let MathematicalBody::Definition(body) = definition.body else {
            return Ok(None);
        };
        let Some(call) = typed.expression_table.call_node(body) else {
            return Ok(None);
        };
        if typed
            .symbols
            .fixed_core_declaration_for_symbol(call.target_symbol)
            != Some(FixedCoreDeclaration::Identity)
        {
            return Ok(None);
        }
        let mut inputs = Vec::with_capacity(arguments.len());
        for (parameter, &argument) in parameters.iter().zip(arguments) {
            let term = self
                .clause_term(id, scope, argument, ClauseUse::Natural)?
                .integer(id)?;
            inputs.push((parameter.symbol, term, false));
        }
        self.applied_propositions.push(AppliedProposition {
            declaration: Some(definition.symbol),
            argument_owner: Some(scope.owner),
            arguments: Vec::new(),
        });
        let read = self.identity_inputs(id, scope, body, call);
        self.applied_propositions.pop();
        let (subject, [left, right], _) = read?;
        if typed.core_vocabulary(subject) != Some(CoreVocabulary::ProofNatural) {
            return Err(refuse_at(
                id,
                Unserved::Contract("natural equation with another carrier"),
            ));
        }
        let left = self
            .clause_term(id, scope, left, ClauseUse::NaturalEquation(&mut inputs))?
            .integer(id)?;
        let right = self
            .clause_term(id, scope, right, ClauseUse::NaturalEquation(&mut inputs))?
            .integer(id)?;
        if inputs.iter().any(|(_, _, used)| !used) {
            return Err(refuse_at(
                id,
                Unserved::Contract("natural equation with an unused input"),
            ));
        }
        mathematical_relation(BinaryOperator::Equal, left, right, id).map(Some)
    }
}
