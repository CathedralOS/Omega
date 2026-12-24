// Support for `bodies`: rejects omitted sum cases in generic specializations
// unless the declaration's `requires` clauses fix the type parameters that make
// the omitted case empty.
use super::*;
use semantic_vocabulary::StructuralTypeId;
use syntax_trees::item::{CapabilityContractKind, ProofFact};
use typed_trees::side_table::TypeKind;

impl BodyLowerer<'_, '_> {
    pub(super) fn check_generic_coverage(
        &self,
        subject: ExpressionHandle,
        lowered_subject: &Expression,
        record: StructuralTypeId,
        written: impl Iterator<Item = usize> + Clone,
        source: SourceOrigin,
    ) -> Checked<()> {
        if self.spec_type_args.is_empty() {
            return Ok(());
        }
        let context = &self.context;
        let Some(data) = context.records.get(record) else {
            return Err(self.index_error());
        };
        let Some((_, missing)) = data.cases().iter().enumerate().find(|(position, _)| {
            !written.clone().any(|case| case == *position)
                && matches!(
                    self.sum_case_exclusion(record, lowered_subject, *position),
                    SumCaseExclusion::DefaultDomain
                )
        }) else {
            return Ok(());
        };
        let pool = &context.typed.type_pool;
        let Some(application) = context
            .effective_expression_type(None, subject)
            .and_then(|value| pool.row(value))
            .filter(|row| row.kind == TypeKind::GenericInstance)
        else {
            return Ok(());
        };
        let machine = context
            .machine_decl(self.source)
            .ok_or_else(|| self.index_error())?;
        let items = &context.syntax.items;
        let state = context
            .machine_state(self.source, self.state_index)
            .ok_or_else(|| self.index_error())?;
        for &argument in pool.arguments_slice(application.data_second, application.data_third) {
            let Some(parameter) = TypeId::new(argument)
                .and_then(|value| pool.row(value))
                .filter(|row| row.kind == TypeKind::GenericParam)
            else {
                continue;
            };
            let fixed = items
                .capability_contracts(machine.contracts)
                .iter()
                .chain(items.capability_contracts(state.contracts))
                .filter(|contract| matches!(contract.kind, CapabilityContractKind::Requires))
                .flat_map(|contract| items.proof_facts(contract.facts))
                .any(|fact| {
                    matches!(fact, ProofFact::Expression(expression)
                    if self.fixes_parameter(*expression, parameter.data_second as usize))
                });
            if !fixed {
                return Err(crate::reject(
                    self.machine_id,
                    source,
                    format!("this dispatch does not cover case `{}`", missing.identity),
                ));
            }
        }
        Ok(())
    }

    fn fixes_parameter(&self, expression: ExpressionHandle, parameter: usize) -> bool {
        let context = &self.context;
        let ExpressionNode::Binary(binary) = context.syntax.expressions.expression(expression)
        else {
            return false;
        };
        match binary.operator {
            BinaryOperator::And => {
                self.fixes_parameter(binary.left, parameter)
                    || self.fixes_parameter(binary.right, parameter)
            }
            BinaryOperator::Equal => [(binary.left, binary.right), (binary.right, binary.left)]
                .into_iter()
                .any(|(subject, value)| {
                    let syntax = context.syntax;
                    let ExpressionNode::Name { members, .. } =
                        syntax.expressions.expression(subject)
                    else {
                        return false;
                    };
                    let [name] = syntax.expressions.identifier_path_members(*members) else {
                        return false;
                    };
                    let parameters = self.effective_type_parameters();
                    let Some(binder) = parameters.get(parameter) else {
                        return false;
                    };
                    if binder.name.as_str(syntax) != name.as_str(syntax) {
                        return false;
                    }
                    let closed = match syntax.expressions.expression(value) {
                        ExpressionNode::Name { members, .. } => {
                            let [name] = syntax.expressions.identifier_path_members(*members)
                            else {
                                return false;
                            };
                            let spelling = name.as_str(syntax);
                            !parameters
                                .iter()
                                .any(|other| other.name.as_str(syntax) == spelling)
                                && (symbols::BuiltinTypeAtom::is_builtin_type_spelling(spelling)
                                    || context
                                        .resolved
                                        .expression_symbol(context.dense_index, value)
                                        .and_then(|symbol| context.data_type_for_symbol(symbol))
                                        .is_some())
                        }
                        ExpressionNode::TypeExpression(reference) => {
                            context.type_reference_type(*reference).is_some_and(|ty| {
                                context.typed.type_pool.kind(ty) != Some(TypeKind::GenericParam)
                            })
                        }
                        _ => false,
                    };
                    closed
                        && self
                            .resolve_type_operand_for_equality(value)
                            .is_some_and(|(ty, _)| {
                                self.spec_type_args.get(parameter) == Some(&ty.raw())
                            })
                }),
            _ => false,
        }
    }
}
