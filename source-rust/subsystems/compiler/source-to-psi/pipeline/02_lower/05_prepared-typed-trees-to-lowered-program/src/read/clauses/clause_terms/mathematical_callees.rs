use super::*;

/// The mathematical integer `magnitude`, negated when `negative`; zero has
/// no sign (`IntegerMathLiteral::new` refuses a negative zero).
pub(super) fn mathematical_literal(negative: bool, magnitude: u64) -> Option<IntegerMathLiteral> {
    IntegerMathLiteral::new(negative && magnitude != 0, u128::from(magnitude)).ok()
}

impl Program<'_> {
    /// The machine a direct call with value arguments only names, when it has
    /// a result and is over data that contains itself. A call names the
    /// machine's entry state.
    pub(super) fn mathematical_function(
        &self,
        call: &crate::source_state::expression::TableCallExpression,
    ) -> Option<SymbolHandle> {
        let typed = self.typed;
        let target = call.target_symbol;
        if call.receiver.is_valid()
            || !call.evidence_arguments.is_empty()
            || !typed.symbols.symbols().nodes().is_valid(target)
        {
            return None;
        }
        let machine = match typed.symbols.get(target).kind {
            SymbolKind::Machine => target,
            SymbolKind::State => typed.symbols.get(target).parent,
            _ => return None,
        };
        typed
            .machine_by_symbol(machine)
            .filter(|declared| {
                // Machine arguments are for a machine generic over machines.
                (call.machine_arguments.is_empty() != self.mathematical_template(declared)
                    || self.open_type_template(declared))
                    && self.proof_machine(declared)
                    && typed
                        .machine_states(declared)
                        .first()
                        .is_some_and(|entry| entry.return_type.is_valid())
            })
            .map(|declared| declared.symbol)
    }

    /// The selected check form supplies the domains and result of a clause
    /// call. Its source declaration can have several applications in this
    /// signature, including ones at different open type parameters.
    pub(super) fn open_mathematical_callee(
        &mut self,
        id: MachineId,
        expression: ExpressionHandle,
        call: &crate::source_state::expression::TableCallExpression,
        target: SymbolHandle,
    ) -> Checked<Option<MachineId>> {
        if !self
            .typed
            .machine_by_symbol(target)
            .is_some_and(|machine| self.open_type_template(machine))
        {
            return Ok(None);
        }
        let invocation = self.static_invocation(
            crate::source_state::references::StaticArgumentCall::Expression(expression, call),
        );
        if call.operational_acknowledgement.acknowledges_suspend
            || call.operational_acknowledgement.acknowledges_block
        {
            return Err(crate::reject(
                id,
                SourceOrigin::of(self.typed.expression_table.source_span(expression)),
                "mathematical application cannot acknowledge suspension or blocking",
            ));
        }
        if invocation.unsupported {
            return Err(crate::publication::identity(
                id,
                "mathematical application has another dispatch or extra call selection",
            ));
        }
        self.direct_selection(
            id,
            call.target_symbol,
            call.authored_call_selection,
            call.authored_call_binding,
        )?;
        self.visible_to(id, target)?;
        let caller = self.machine_symbol(id)?;
        let actual = self.application_arguments(
            id,
            caller,
            target,
            call.authored_machine_application,
            &call.machine_arguments,
        )?;
        self.application(
            id,
            target,
            crate::read::machine::ApplicationTypes::Machine(actual.types, actual.type_sources),
        )
        .map(Some)
    }

    pub(super) fn mathematical_call_result(
        &mut self,
        id: MachineId,
        expression: ExpressionHandle,
        call: &crate::source_state::expression::TableCallExpression,
        target: SymbolHandle,
    ) -> Checked<ValueType> {
        if let Some(selected) = self.open_mathematical_callee(id, expression, call, target)? {
            self.machine_signature(selected)?.result.ok_or_else(|| {
                crate::publication::identity(id, "mathematical function call has no result")
            })
        } else {
            let (_, entry) = self.declaration(id, target)?;
            self.value_type(id, entry.return_type)
        }
    }

    /// Read `expression` as a term of the sort `usage` asks for, with its
    /// names denoting what `scope` gives them.
    /// The type of a clause value whose field is read, when the clause
    /// says it: a formal, a for-every binder, or a call of a mathematical
    /// function.
    pub(super) fn clause_receiver_type(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        receiver: ExpressionHandle,
    ) -> Checked<Option<ValueType>> {
        let typed = self.typed;
        let table = &typed.expression_table;
        Ok(match table.expression(receiver) {
            ExpressionNode::Name(path)
                if !path.static_application.is_valid()
                    && !path.reserved_result_of.is_valid()
                    && table.name_path_members(path.members).len() == 1 =>
            {
                if let Some((position, actual)) = self.proposition_argument(path.symbol) {
                    return self.in_argument_scope(scope, position, |program, scope| {
                        program.clause_receiver_type(id, scope, actual)
                    });
                }
                match self.universal_binder(path.symbol) {
                    Some((_, value_type)) => Some(value_type),
                    None => scope
                        .slots
                        .iter()
                        .find(|slot| slot.symbol == path.symbol)
                        .map(|slot| slot.value_type),
                }
            }
            ExpressionNode::Call(call) if self.mathematical => {
                match self.mathematical_function(call) {
                    Some(target) => {
                        Some(self.mathematical_call_result(id, receiver, call, target)?)
                    }
                    None => None,
                }
            }
            _ => None,
        })
    }

    pub(in crate::read::clauses) fn check_executable_domain_tests(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expression: ExpressionHandle,
    ) -> Checked<()> {
        let typed = self.typed;
        let table = &typed.expression_table;
        for test in table.executable_domain_tests(expression) {
            let definition = if test.application.is_valid() {
                Some(self.domain_theory(
                    id,
                    crate::body::DomainInstance {
                        declaration: test.domain,
                        identity: test.application,
                    },
                )?)
            } else {
                typed.domain_definition(test.domain).filter(|domain| {
                    typed.domain_type_parameters(domain).is_empty()
                        && domain.index_arguments.is_empty()
                })
            };
            let Some(definition) = definition else {
                continue;
            };
            let carrier = self.value_type(id, definition.target_type)?;
            let actual = if let Some((_, _, actual)) = self.projected(id, scope, test.subject)? {
                actual
            } else {
                let landing = self
                    .wholly_anonymous(test.subject)
                    .then_some(carrier.scalar())
                    .flatten();
                self.clause_term(id, scope, test.subject, ClauseUse::Scalar(landing))?
                    .scalar(id)?
                    .1
            };
            let at = SourceOrigin::of(table.source_span(test.subject));
            self.checked_membership_carrier(id, definition, carrier, Some(actual), at)?;
            if test.application.is_valid() {
                self.form_domain(
                    id,
                    crate::body::DomainInstance {
                        declaration: test.domain,
                        identity: test.application,
                    },
                    actual,
                    at,
                    crate::read::types::DomainUse::test(definition.requires_result_membership()),
                )?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_state::data::{TypeParameter, TypeParameterKind};
    use crate::source_state::expression::TableCallExpression;
    use crate::source_state::machine::Machine;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason::{ForeignIdentity, Violation};

    #[test]
    fn open_mathematical_callee_classifies_effect_violation_and_dispatch_identity() {
        let mut builder = SymbolTableBuilder::default();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let machine_symbol = builder
            .insert_children(root, [(SymbolKind::Machine, SymbolNameRef::Static("f"))])
            .handles()
            .next()
            .unwrap();
        let type_param_symbol = builder
            .insert_children(
                machine_symbol,
                [(SymbolKind::TypeParameter, SymbolNameRef::Static("T"))],
            )
            .handles()
            .next()
            .unwrap();
        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let type_parameters = typed.data_type_parameters.insert_many([TypeParameter {
            symbol: type_param_symbol,
            name: "T".into(),
            kind: TypeParameterKind::Type,
            bounds: Default::default(),
        }]);
        typed.push_machine(Machine {
            symbol: machine_symbol,
            type_parameters,
            body_is_present: true,
            ..Default::default()
        });
        let mut suspend_call = TableCallExpression {
            target_symbol: machine_symbol,
            ..Default::default()
        };
        suspend_call
            .operational_acknowledgement
            .acknowledges_suspend = true;
        let suspend_expr = typed
            .expression_table
            .insert(ExpressionNode::Call(Box::new(suspend_call.clone())));

        let extra_dispatch_call = TableCallExpression {
            target_symbol: machine_symbol,
            static_machine_parameter: machine_symbol,
            ..Default::default()
        };
        let extra_dispatch_expr = typed
            .expression_table
            .insert(ExpressionNode::Call(Box::new(extra_dispatch_call.clone())));

        let mut program = Program::new(&typed, false);
        program.mathematical = true;
        let id = MachineId::new(1).unwrap();
        let suspend_err = program
            .open_mathematical_callee(id, suspend_expr, &suspend_call, machine_symbol)
            .unwrap_err();
        assert_eq!(suspend_err.reason, Violation);
        let dispatch_err = program
            .open_mathematical_callee(
                id,
                extra_dispatch_expr,
                &extra_dispatch_call,
                machine_symbol,
            )
            .unwrap_err();
        assert_eq!(dispatch_err.reason, ForeignIdentity);
    }
}
