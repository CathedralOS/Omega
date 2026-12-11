use super::*;

impl Program<'_> {
    // Contract clauses are comparisons of parameters, literals, and Booleans,
    // combined with `&&` and `||`. Parameter `i` maps to value ID `i + 1`.

    /// Resolves built-in operators in an authored contract clause. Source-free
    /// models skip this; data clauses use their record declaration, and callable
    /// clauses use their contract owner regardless of the reserved result ID.
    pub(in crate::read) fn complete_contract_operator(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expression: ExpressionHandle,
        operands: [Option<TypeReferenceHandle>; 2],
    ) -> Checked<()> {
        if self
            .typed
            .expression_table
            .authored_selection_occurrences(expression)
            .next()
            .is_none()
        {
            return Ok(());
        }
        let owner = self.contract_operator_owner(id, scope)?;
        self.complete_builtin_operator(id, owner, expression, &operands)
    }

    pub(in crate::read) fn contract_operator_owner(
        &self,
        id: MachineId,
        scope: &ClauseScope<'_>,
    ) -> Checked<SymbolHandle> {
        Ok(
            if let Some(subject) = scope.subject
                && subject.bare_fields
            {
                let ValueType::Record(record, _, _) = subject.value_type else {
                    return Err(crate::publication::identity(
                        id,
                        "data predicate subject without its record declaration",
                    ));
                };
                terminal_check_tables::row(&self.record_sources, record, id, Construct::Machine)?
                    .declaration
            } else {
                scope.owner
            },
        )
    }

    /// Expands a named proposition in a mathematical machine clause to its
    /// declared formula with arguments substituted for parameters. The name does
    /// not appear in the signature (`int_pair_equivalent(a, b)` expands inline).
    /// Rejects propositions with binders or without a formula.
    pub(in crate::read) fn named_proposition_call(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        call: &crate::source_state::expression::TableCallExpression,
    ) -> Checked<Proposition> {
        let application = crate::source_state::proposition::PropositionApplication {
            name: call.target.clone(),
            proposition: call.target_symbol,
            binder_arguments: Default::default(),
            arguments: call.arguments,
        };
        self.named_proposition(id, scope, &application)
            .map(|(proposition, _)| proposition)
    }

    pub(in crate::read) fn named_proposition(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        application: &crate::source_state::proposition::PropositionApplication,
    ) -> Checked<(Proposition, ClauseText)> {
        use crate::source_state::proposition::PropositionBody;
        let unserved = |what| refuse_at(id, Unserved::Contract(what));
        let typed = self.typed;
        let mut proposition_symbol = application.proposition;
        if typed
            .proposition_definition_by_symbol(proposition_symbol)
            .is_none()
        {
            let mut current = Some(&*self.source_scope);
            while let Some(scope) = current {
                if let Some((_, actual)) = scope
                    .substitutions
                    .iter()
                    .find(|(symbol, _)| *symbol == proposition_symbol)
                {
                    if let crate::source_state::types::TypeReferenceNode::Named { symbol, .. } =
                        typed.type_reference_table.type_reference(*actual)
                    {
                        proposition_symbol = *symbol;
                    }
                    break;
                }
                current = scope.parent.as_deref();
            }
        }
        let arguments = typed
            .expression_table
            .expression_handles(application.arguments);
        let read = if self.mathematical_definition(proposition_symbol).is_some() {
            let machine_arguments = application
                .binder_arguments
                .iter()
                .map(
                    |argument| crate::source_state::expression::StaticMachineArgument {
                        symbol: argument.symbol,
                        path: argument.path.clone(),
                        const_literal: argument.const_literal.clone(),
                        evidence_projection: argument.evidence_projection.clone(),
                        ..Default::default()
                    },
                )
                .collect::<Vec<_>>()
                .into_boxed_slice();
            let call = TableCallExpression {
                target: application.name.clone(),
                target_symbol: proposition_symbol,
                machine_arguments,
                arguments: application.arguments,
                ..TableCallExpression::default()
            };
            match self.applied_definition(id, scope, &call)? {
                terminal_psi::MathematicalPredicateBody::Proposition(body) => Ok(body),
                terminal_psi::MathematicalPredicateBody::TypeParameter(_) => {
                    Err(unserved("relation family returned an open type parameter"))
                }
            }
        } else {
            let definition = typed
                .proposition_definition_by_symbol(proposition_symbol)
                .ok_or_else(|| {
                    crate::publication::identity(id, "named proposition without its declaration")
                })?;
            let parameters = typed
                .state_parameters
                .span(definition.parameters)
                .ok_or_else(|| {
                    crate::publication::identity(id, "named proposition lost its parameters")
                })?;
            if !definition.binders.is_empty() || !application.binder_arguments.is_empty() {
                return Err(unserved("named proposition with a binder"));
            }
            if parameters.len() != arguments.len() {
                return Err(crate::reject(
                    id,
                    self.declared_at(definition.symbol),
                    "named proposition applied to the wrong number of arguments",
                ));
            }
            match &definition.body {
                PropositionBody::Primitive => {
                    use language_core::core_vocabulary::{AssemblyEffect, CoreVocabulary};
                    use semantic_vocabulary::{IntegerSign, IntegerType};
                    match typed.core_vocabulary(definition.symbol) {
                        Some(CoreVocabulary::AssemblyEffect(AssemblyEffect::PortWritten)) => {
                            let u16_ty = ScalarType::Integer(
                                IntegerType::new(IntegerSign::Unsigned, 16)
                                    .expect("u16 is a valid integer carrier"),
                            );
                            let u8_ty = ScalarType::Integer(
                                IntegerType::new(IntegerSign::Unsigned, 8)
                                    .expect("u8 is a valid integer carrier"),
                            );
                            let (prop, formed) = self.with_clause_arguments(id, |program| {
                                let (port, port_ty) = program
                                    .clause_term(
                                        id,
                                        scope,
                                        arguments[0],
                                        ClauseUse::Scalar(Some(u16_ty)),
                                    )?
                                    .scalar(id)?;
                                let (byte, byte_ty) = program
                                    .clause_term(
                                        id,
                                        scope,
                                        arguments[1],
                                        ClauseUse::Scalar(Some(u8_ty)),
                                    )?
                                    .scalar(id)?;
                                if port_ty != ValueType::plain(u16_ty)
                                    || byte_ty != ValueType::plain(u8_ty)
                                {
                                    return Err(crate::reject(
                                        id,
                                        SourceOrigin::of(
                                            typed.expression_table.source_span(arguments[0]),
                                        ),
                                        "port_written requires a u16 port and a u8 byte",
                                    ));
                                }
                                Ok(Proposition::PortWritten { port, byte })
                            })?;
                            self.form_call_arguments(id, prop, formed)
                        }
                        Some(CoreVocabulary::AssemblyEffect(
                            AssemblyEffect::ModelSpecificWritten,
                        )) => {
                            let u32_ty = ScalarType::Integer(
                                IntegerType::new(IntegerSign::Unsigned, 32)
                                    .expect("u32 is a valid integer carrier"),
                            );
                            let u64_ty = ScalarType::Integer(
                                IntegerType::new(IntegerSign::Unsigned, 64)
                                    .expect("u64 is a valid integer carrier"),
                            );
                            let (prop, formed) = self.with_clause_arguments(id, |program| {
                                let (index, index_ty) = program
                                    .clause_term(
                                        id,
                                        scope,
                                        arguments[0],
                                        ClauseUse::Scalar(Some(u32_ty)),
                                    )?
                                    .scalar(id)?;
                                let (value, value_ty) = program
                                    .clause_term(
                                        id,
                                        scope,
                                        arguments[1],
                                        ClauseUse::Scalar(Some(u64_ty)),
                                    )?
                                    .scalar(id)?;
                                if index_ty != ValueType::plain(u32_ty)
                                    || value_ty != ValueType::plain(u64_ty)
                                {
                                    return Err(crate::reject(
                                        id,
                                        SourceOrigin::of(
                                            typed.expression_table.source_span(arguments[0]),
                                        ),
                                        "model_specific_written requires a u32 index and a u64 value",
                                    ));
                                }
                                Ok(Proposition::ModelSpecificWritten { index, value })
                            })?;
                            self.form_call_arguments(id, prop, formed)
                        }
                        _ => return Err(unserved("named proposition declared without a formula")),
                    }
                }
            }
        };
        let read = read?;
        let mut text = ClauseText {
            source: arguments
                .first()
                .map(|&argument| typed.expression_table.source_span(argument)),
            ..Default::default()
        };
        text.push_text(application.name.as_str());
        text.push_text("(");
        for (position, &argument) in arguments.iter().enumerate() {
            if position != 0 {
                text.push_text(", ");
            }
            self.write_clause_text(scope.slots, argument, &mut text);
        }
        text.push_text(")");
        Ok((read, text))
    }

    /// The argument and frame that bind this parameter.
    pub(in crate::read) fn proposition_argument(
        &self,
        parameter: SymbolHandle,
    ) -> Option<(usize, ExpressionHandle)> {
        self.applied_propositions
            .iter()
            .enumerate()
            .find_map(|(position, applied)| {
                applied
                    .arguments
                    .iter()
                    .find(|(bound, _)| *bound == parameter)
                    .map(|(_, argument)| (position, *argument))
            })
    }

    /// Read an actual argument outside the definition that received it. Both
    /// reserved results and authored static selections keep their caller owner;
    /// nested applications can still resolve through earlier caller frames.
    pub(in crate::read) fn in_argument_scope<T>(
        &mut self,
        scope: &ClauseScope<'_>,
        position: usize,
        read: impl FnOnce(&mut Self, &ClauseScope<'_>) -> Checked<T>,
    ) -> Checked<T> {
        let Some(owner) = self.applied_propositions[position].argument_owner else {
            return read(self, scope);
        };
        let inner = self.applied_propositions.split_off(position);
        let scope = ClauseScope { owner, ..*scope };
        let result = read(self, &scope);
        self.applied_propositions.extend(inner);
        result
    }

    /// Extracts an expression fact. Rejects domain memberships and named
    /// propositions (mathematical machines read those via `named_proposition`).
    pub(in crate::read) fn fact(
        &self,
        id: MachineId,
        fact: &ProofFact,
    ) -> Checked<ExpressionHandle> {
        match fact {
            ProofFact::Expression(expression) => Ok(*expression),
            ProofFact::Membership(_) => Err(refuse_at(id, Unserved::Contract("domain membership"))),
            ProofFact::Proposition(_) => {
                Err(refuse_at(id, Unserved::Contract("named proposition")))
            }
        }
    }

    /// Reads a data requirement fact. A field membership contributes its
    /// domain's predicates, or `Truth` when the domain has neither predicates
    /// nor nominal restrictions; a named proposition expands in the data scope.
    pub(in crate::read) fn data_requirement(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        fact: &ProofFact,
    ) -> Checked<Proposition> {
        match fact {
            ProofFact::Membership(membership) => Ok(self
                .runtime_membership_clause(id, scope, membership)?
                .map_or(Proposition::Truth, |(clause, _)| clause)),
            ProofFact::Proposition(application) => self
                .named_proposition(id, scope, application)
                .map(|(clause, _)| clause),
            ProofFact::Expression(expression) => self.clause(id, scope, *expression),
        }
    }

    /// Flattens a binary connective chain into its operands in source order.
    pub(super) fn connective_parts(
        &self,
        expression: ExpressionHandle,
        connective: BinaryOperator,
        out: &mut Vec<ExpressionHandle>,
    ) {
        if expression.is_valid()
            && let ExpressionNode::Binary(binary) =
                self.typed.expression_table.expression(expression)
            && binary.operator == connective
        {
            self.connective_parts(binary.left, connective, out);
            self.connective_parts(binary.right, connective, out);
        } else {
            out.push(expression);
        }
    }

    fn has_guarded_false_disjunct(&self, expression: ExpressionHandle) -> bool {
        if expression.is_valid()
            && let ExpressionNode::Binary(binary) =
                self.typed.expression_table.expression(expression)
            && binary.operator == BinaryOperator::Or
        {
            self.has_guarded_false_disjunct(binary.left)
                || self.has_guarded_false_disjunct(binary.right)
        } else {
            self.guarded_false(expression)
        }
    }

    /// Reads all disjuncts before simplifying so `true` cannot skip arithmetic
    /// that needs a safety check. Reuses the canonical representation for `!=`.
    pub(super) fn disjunctive_clause(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        operands: &[ExpressionHandle],
    ) -> Checked<Proposition> {
        let saved = self.enclosing_requires.len();
        let read = (|| {
            let mut disjuncts = Vec::with_capacity(operands.len());
            for (index, &operand) in operands.iter().enumerate() {
                let mut clause = self.clause(id, scope, operand)?;
                // The next alternative runs only when the left operand is false.
                if index + 1 < operands.len() {
                    self.enclosing_requires.push(negated(clause.clone()));
                }
                match &mut clause {
                    Proposition::Disjunction(inner) => disjuncts.extend(std::mem::take(inner)),
                    _ => disjuncts.push(clause),
                }
            }
            canonical::disjunction(disjuncts, id)
        })();
        self.enclosing_requires.truncate(saved);
        read
    }

    /// Collects helper arguments that still need well-formedness checks inside
    /// the enclosing clause's scope, even if the helper discards their values.
    pub(in crate::read) fn with_clause_arguments<T>(
        &mut self,
        id: MachineId,
        read: impl FnOnce(&mut Self) -> Checked<T>,
    ) -> Checked<(T, Vec<ScalarTerm>)> {
        self.clause_arguments.push(Vec::new());
        let read = read(self);
        let arguments = self.clause_arguments.pop().ok_or_else(|| {
            crate::publication::identity(id, "clause lost its argument formation scope")
        })?;
        read.map(|result| (result, arguments))
    }

    pub(in crate::read) fn retain_term_formation(
        &mut self,
        id: MachineId,
        terms: impl IntoIterator<Item = ScalarTerm>,
    ) -> Checked<()> {
        // Scalar inputs and checked literals are already well-formed; keep
        // projections and computations so they are checked too.
        let mut pending = terms
            .into_iter()
            .filter(needs_call_argument_formation)
            .peekable();
        if pending.peek().is_none() {
            return Ok(());
        }
        let arguments = self.clause_arguments.last_mut().ok_or_else(|| {
            crate::publication::identity(
                id,
                "called machine has no owning clause for argument formation",
            )
        })?;
        arguments.extend(pending);
        Ok(())
    }

    /// Wraps `clause` in reflexive `arg == arg` premises so every argument is
    /// checked for well-formedness before any consequence of `clause` is used.
    pub(in crate::read) fn form_call_arguments(
        &self,
        id: MachineId,
        clause: Proposition,
        arguments: Vec<ScalarTerm>,
    ) -> Checked<Proposition> {
        if arguments.is_empty() {
            return Ok(clause);
        }
        let mut formed = Vec::with_capacity(arguments.len());
        for argument in arguments {
            formed.push(canonical::equal(argument.clone(), argument, id)?);
        }
        // Once all terms are well-formed, the reflexive premise is true, leaving
        // only `clause`. Checking visits the full implication first.
        Ok(Proposition::Implication {
            premise: Box::new(canonical::conjunction(formed, id)?),
            conclusion: Box::new(clause),
        })
    }

    /// Returns true if `expression` is a short-circuit connective or case test.
    pub(super) fn is_clause_predicate(&self, expression: ExpressionHandle) -> bool {
        if !expression.is_valid() {
            return false;
        }
        match self.typed.expression_table.expression(expression) {
            ExpressionNode::Binary(binary) => match binary.operator {
                BinaryOperator::And | BinaryOperator::Or | BinaryOperator::CaseMembership => true,
                BinaryOperator::Equal | BinaryOperator::NotEqual => {
                    (binary.operator == BinaryOperator::Equal
                        && self.named_case(binary.right).is_some())
                        || self.is_clause_predicate(binary.left)
                        || self.is_clause_predicate(binary.right)
                }
                _ => false,
            },
            ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
                self.is_clause_predicate(unary.operand)
            }
            _ => false,
        }
    }

    /*
        `|proof|::Squash::<P>` is the strict proposition that `P` holds, and
        `|proof|::Box::<S>` the relevant type of the strict `S`
        (`wiki/spec/proofs/mathematical_bindings.md#importing-the-mathematical-foundation`).
        Each takes the one static argument it is applied to; a proposition
        written there is read as a clause.
    */
    pub(in crate::read) fn foundation_type_clause(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expression: ExpressionHandle,
        member: &crate::source_state::expression::StaticMachineArgument,
        expected: Option<symbols::FixedCoreDeclaration>,
    ) -> Checked<Proposition> {
        use symbols::FixedCoreDeclaration::{Box as BoxType, Squash, Strict, Type};

        let typed = self.typed;
        let unserved = |what| refuse_at(id, Unserved::Contract(what));
        let constructor = typed
            .symbols
            .fixed_core_declaration_for_symbol(member.symbol);
        if let Some(constructor @ (BoxType | Squash)) = constructor {
            let (domain, result) = if constructor == BoxType {
                (Strict, Type)
            } else {
                (Type, Strict)
            };
            if let Some(expected) = expected {
                self.check_predicate_sort(id, expression, result, expected)?;
            }
            let Some([argument]) = member
                .application
                .as_ref()
                .map(|app| app.arguments.as_ref())
            else {
                return Err(crate::reject(
                    id,
                    SourceOrigin::of(typed.expression_table.source_span(expression)),
                    "foundation type applied to other than one argument",
                ));
            };
            let inner = Box::new(self.foundation_type_clause(
                id,
                scope,
                expression,
                argument,
                Some(domain),
            )?);
            return Ok(if constructor == BoxType {
                Proposition::Boxed(inner)
            } else {
                Proposition::Squash(inner)
            });
        }
        if let Some(expected) = expected
            && member.type_reference.is_valid()
            && let TypeReferenceNode::ConstExpression(operand) = typed
                .type_reference_table
                .type_reference(member.type_reference)
        {
            return match self.predicate_expression(id, scope, *operand, expected)? {
                terminal_psi::MathematicalPredicateBody::Proposition(inner) => Ok(inner),
                _ => Err(unserved(
                    "foundation type argument is an abstract type parameter",
                )),
            };
        }
        Err(crate::reject(
            id,
            SourceOrigin::of(typed.expression_table.source_span(expression)),
            "foundation type argument that is not a proposition",
        ))
    }

    /// `call in S::C` over an abstract call, such as a binder's
    /// `Encode::try_from(value)`: the call's value is a term of the clause
    /// table, and the test of its case is a Boolean of that term, stated
    /// true. Both sides of a citation name the same test, so a law's case
    /// guarantee reaches its caller.
    fn computed_case_test(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        subject: ExpressionHandle,
        case: SymbolHandle,
    ) -> Checked<Proposition> {
        use semantic_vocabulary::{ClauseCarrier, ClauseOperand, ClauseValue, ScalarType};
        let subject_origin = SourceOrigin::of(self.typed.expression_table.source_span(subject));
        let mut values = Vec::new();
        let tested = self
            .clause_term(id, scope, subject, ClauseUse::InferredOperand(&mut values))?
            .operand(id)?;
        let ClauseCarrier::Structural(record) = values[tested as usize].carrier else {
            return Err(crate::reject(
                id,
                subject_origin,
                "case test of something that is not a sum",
            ));
        };
        let position = self
            .source(id, record)?
            .cases
            .iter()
            .position(|(known, _)| *known == case)
            .ok_or_else(|| {
                crate::reject(
                    id,
                    subject_origin,
                    "case of another type than its subject's",
                )
            })?;
        let case = self
            .data_type(id, record)?
            .cases()
            .get(position)
            .map(|known| known.id)
            .ok_or_else(|| crate::publication::identity(id, "case test lost its case"))?;
        let boolean = ClauseCarrier::Scalar(ScalarType::Boolean);
        let left = u32::try_from(values.len())
            .map_err(|_| crate::publication::identity(id, "clause term table overflow"))?;
        values.push(ClauseValue {
            carrier: boolean,
            operand: ClauseOperand::CaseTest {
                case,
                subject: tested,
            },
        });
        values.push(ClauseValue {
            carrier: boolean,
            operand: ClauseOperand::Scalar(ScalarTerm::Boolean(true)),
        });
        Ok(Proposition::DeclarationIdentity(
            semantic_vocabulary::ClauseIdentity {
                values,
                left,
                right: left + 1,
            },
        ))
    }

    /// Reads a block expression in a contract clause (`{ let ...; tail }`),
    /// binding immutable local declarations into a nested clause scope before
    /// reading the tail expression.
    pub(in crate::read) fn read_clause_block<T>(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        block: &crate::source_state::expression::TableBlockExpression,
        expr_origin: SourceOrigin,
        empty_tail_message: &'static str,
        read_tail: impl FnOnce(&mut Self, &ClauseScope<'_>, ExpressionHandle) -> Checked<T>,
    ) -> Checked<T> {
        use crate::source_state::statement::StatementNode;

        if !block.tail.is_valid() {
            return Err(reject(id, expr_origin, empty_tail_message));
        }
        if block.statements.is_empty() {
            return read_tail(self, scope, block.tail);
        }
        let saved_dispatch_subjects = self.clause_dispatch_subjects.len();
        let saved_bound_qualifications = self.clause_bound_qualifications.len();
        let saved_frame = self
            .unfolding_calls
            .last()
            .filter(|frame| frame.matches_owner(self.typed, scope.owner))
            .map(crate::read::clause_calls::Unfolding::checkpoint);
        let outcome = (|| -> Checked<T> {
            let mut bindings = scope.bound.to_vec();
            for statement in self.typed.statement_table.statements(block.statements) {
                let StatementNode::LocalData(local) = statement else {
                    return Err(reject(
                        id,
                        expr_origin,
                        "a contract block may contain only immutable local bindings before its value",
                    ));
                };
                if local.is_mutable {
                    return Err(reject(id, expr_origin, "mutable local in a contract block"));
                }
                if !local.role.has_ordinary_initializer() || !local.initial_value.is_valid() {
                    return Err(reject(
                        id,
                        expr_origin,
                        "local binding in a contract block requires an initializer",
                    ));
                }
                let expected = self.value_type(id, local.type_reference)?;
                self.bind_clause_local(id, scope, local, expected, &mut bindings)?;
            }
            let block_scope = ClauseScope {
                bound: &bindings,
                ..*scope
            };
            read_tail(self, &block_scope, block.tail)
        })();
        self.clause_dispatch_subjects
            .truncate(saved_dispatch_subjects);
        self.clause_bound_qualifications
            .truncate(saved_bound_qualifications);
        if let (Some(frame), Some(saved)) = (
            self.unfolding_calls
                .last_mut()
                .filter(|frame| frame.matches_owner(self.typed, scope.owner)),
            saved_frame,
        ) {
            frame.restore(saved);
        }
        outcome
    }

    pub(super) fn read_clause(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expression: ExpressionHandle,
        operands: &mut [Option<TypeReferenceHandle>; 2],
    ) -> Checked<Proposition> {
        let typed = self.typed;
        if !expression.is_valid() {
            return Err(crate::publication::identity(
                id,
                "missing clause expression",
            ));
        }
        let expr_origin = SourceOrigin::of(typed.expression_table.source_span(expression));
        let binary = match typed.expression_table.expression(expression) {
            ExpressionNode::Match(matched) => {
                return self.contract_match(id, scope, expression, matched, |program, arm| {
                    program.clause(id, scope, arm)
                });
            }
            ExpressionNode::Block(block) => {
                let (clause, arguments) = self.with_clause_arguments(id, |program| {
                    program.read_clause_block(
                        id,
                        scope,
                        block,
                        expr_origin,
                        "a contract predicate must have type bool",
                        |program, block_scope, tail| program.clause(id, block_scope, tail),
                    )
                })?;
                return self.form_call_arguments(id, clause, arguments);
            }
            ExpressionNode::Boolean(value) => {
                return Ok(if *value {
                    Proposition::Truth
                } else {
                    Proposition::Falsehood
                });
            }
            ExpressionNode::Call(call) => {
                if let Some((predicate, argument)) = self.byte_observation_clause_call(id, call)? {
                    return self.byte_predicate_clause(id, scope, predicate, argument);
                }
                if let Some(predicate) = self.numeric_comparison_clause(id, scope, call)? {
                    return Ok(predicate);
                }
                // A machine call in a clause evaluates to its body's proposition (`clause_calls`).
                return match self.clause_term(id, scope, expression, ClauseUse::Proposition)? {
                    ClauseTerm::Proposition(proposition) => Ok(proposition),
                    ClauseTerm::Scalar(..)
                    | ClauseTerm::Constructed(..)
                    | ClauseTerm::Place(..)
                    | ClauseTerm::Integer(_)
                    | ClauseTerm::Operand(_)
                    | ClauseTerm::TypeParameter(_) => Err(crate::reject(
                        id,
                        expr_origin,
                        "value application used as a proposition",
                    )),
                };
            }
            ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
                return Ok(negated(self.clause(id, scope, unary.operand)?));
            }
            ExpressionNode::Name(path)
                if path.static_application.is_valid()
                    && matches!(
                        typed.symbols.fixed_core_declaration_for_symbol(path.symbol),
                        Some(
                            symbols::FixedCoreDeclaration::Box
                                | symbols::FixedCoreDeclaration::Squash
                        )
                    ) =>
            {
                let member = typed
                    .expression_table
                    .static_member(path.static_application)
                    .ok_or_else(|| {
                        crate::publication::identity(id, "foundation type without its member")
                    })?;
                return self.foundation_type_clause(id, scope, expression, member, None);
            }
            // Read a standalone Boolean clause like any operand: `requires $flag`
            // on `flag: @bool` reads the referent, and `clause_term` rejects bare `flag`.
            ExpressionNode::Name(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::SavedSubject(_) => {
                let (term, value_type) = self
                    .clause_term(
                        id,
                        scope,
                        expression,
                        ClauseUse::Scalar(Some(ScalarType::Boolean)),
                    )?
                    .scalar(id)?;
                if self.clause_operand_type(id, value_type)? != ScalarType::Boolean {
                    return Err(reject(
                        id,
                        expr_origin,
                        "a contract predicate must have type bool",
                    ));
                }
                return canonical::equal(term, ScalarTerm::Boolean(true), id);
            }
            ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::Dereference => {
                let (term, value_type) = self
                    .clause_term(
                        id,
                        scope,
                        expression,
                        ClauseUse::Scalar(Some(ScalarType::Boolean)),
                    )?
                    .scalar(id)?;
                if self.clause_operand_type(id, value_type)? != ScalarType::Boolean {
                    return Err(reject(
                        id,
                        expr_origin,
                        "a contract predicate must have type bool",
                    ));
                }
                return canonical::equal(term, ScalarTerm::Boolean(true), id);
            }
            ExpressionNode::Atomic(_) => {
                return Err(reject(
                    id,
                    expr_origin,
                    "an atomic operation cannot appear in a contract predicate",
                ));
            }
            ExpressionNode::Integer(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::String(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::MachineValue(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::Unary(_) => {
                return Err(reject(
                    id,
                    expr_origin,
                    "a contract predicate must have type bool",
                ));
            }
            ExpressionNode::Binary(binary) => binary,
        };
        let operator = binary.operator;
        if operator == BinaryOperator::Equal
            && let (ExpressionNode::TypeExpression(left), ExpressionNode::TypeExpression(right)) = (
                typed.expression_table.expression(binary.left),
                typed.expression_table.expression(binary.right),
            )
            && let Some(equation) = self.structural_type_equation(id, scope, *left, *right)?
        {
            let owner = self.contract_operator_owner(id, scope)?;
            self.complete_type_equation(id, owner, expression)?;
            return Ok(equation);
        }
        // `T == i32` in `data Value<T> requires ...` depends on each application;
        // in the template it becomes an unconstrained Boolean input.
        if operator == BinaryOperator::Equal
            && let (ExpressionNode::TypeExpression(_), ExpressionNode::TypeExpression(_)) = (
                typed.expression_table.expression(binary.left),
                typed.expression_table.expression(binary.right),
            )
            && let Some(next) = self.open_equation_inputs
            && !matches!(self.clause_truth(expression), Some(TypeTruth::Known(_)))
        {
            let input = semantic_vocabulary::ValueId::new(next)
                .ok_or_else(|| crate::publication::identity(id, "input identity"))?;
            self.open_equation_inputs = Some(next + 1);
            return canonical::equal(
                ScalarTerm::value(input, ScalarType::Boolean),
                ScalarTerm::Boolean(true),
                id,
            );
        }
        if matches!(operator, BinaryOperator::And | BinaryOperator::Or) {
            *operands = [self.operator_operand_reference(ValueType::plain(ScalarType::Boolean)); 2];
        }
        // Simplify clauses guarded by known type equations: drop true conjuncts
        // and unread false disjuncts (`guarded_false`); clauses forced false by
        // type equations lower to `Falsehood` after recording vacuous operands.
        if operator == BinaryOperator::And {
            if scope.subject.is_none() && self.guarded_false(expression) {
                let owner = self.contract_operator_owner(id, scope)?;
                self.skip_vacuous_disjuncts(id, owner, expression, &[expression])?;
                return Ok(Proposition::Falsehood);
            }
            let owner = self.contract_operator_owner(id, scope)?;
            // Record operator selections produced while evaluating the folded guard.
            if self.read_static_truth(
                id,
                owner,
                binary.left,
                crate::read::types::Reading::Clause,
            )? == Some(TypeTruth::Known(true))
            {
                return self.clause(id, scope, binary.right);
            }
            if self.read_static_truth(
                id,
                owner,
                binary.right,
                crate::read::types::Reading::Clause,
            )? == Some(TypeTruth::Known(true))
            {
                return self.clause(id, scope, binary.left);
            }
            // In `a && f(x)`, `f(x)` is evaluated only when `a` holds, so
            // left conjuncts are added as premises before reading the right.
            let mut left = self.clause(id, scope, binary.left)?;
            let mut conjuncts = match &mut left {
                Proposition::Conjunction(inner) => std::mem::take(inner),
                _ => {
                    let mut conjuncts = Vec::with_capacity(2);
                    conjuncts.push(left);
                    conjuncts
                }
            };
            let saved = self.enclosing_requires.len();
            self.enclosing_requires.extend(conjuncts.iter().cloned());
            let right = self.clause(id, scope, binary.right);
            self.enclosing_requires.truncate(saved);
            let mut right = right?;
            match &mut right {
                Proposition::Conjunction(inner) => conjuncts.extend(std::mem::take(inner)),
                _ => conjuncts.push(right),
            }
            // Canonical order is safe for data clauses too: `substitute_clause`
            // still lets a case-test conjunct guard payload projections anywhere.
            return canonical::conjunction(conjuncts, id);
        }
        if operator == BinaryOperator::Or {
            if scope.subject.is_none() && self.has_guarded_false_disjunct(expression) {
                let mut disjuncts = Vec::new();
                self.connective_parts(expression, BinaryOperator::Or, &mut disjuncts);
                let (vacuous, open): (Vec<_>, Vec<_>) = disjuncts
                    .into_iter()
                    .partition(|disjunct| self.guarded_false(*disjunct));
                let owner = self.contract_operator_owner(id, scope)?;
                self.skip_vacuous_disjuncts(id, owner, expression, &vacuous)?;
                return match open[..] {
                    [only] => self.clause(id, scope, only),
                    [] => Ok(Proposition::Falsehood),
                    _ => self.disjunctive_clause(id, scope, &open),
                };
            }
            return self.disjunctive_clause(id, scope, &[binary.left, binary.right]);
        }
        match operator {
            BinaryOperator::Equal
            | BinaryOperator::Less
            | BinaryOperator::LessOrEqual
            | BinaryOperator::Greater
            | BinaryOperator::GreaterOrEqual
            | BinaryOperator::NotEqual
            | BinaryOperator::CaseMembership => self.read_comparison_clause(
                id,
                scope,
                operator,
                binary.left,
                binary.right,
                expr_origin,
                operands,
            ),
            BinaryOperator::Add
            | BinaryOperator::Subtract
            | BinaryOperator::Multiply
            | BinaryOperator::Divide
            | BinaryOperator::Modulo
            | BinaryOperator::ShiftLeft
            | BinaryOperator::ShiftRight
            | BinaryOperator::BitwiseAnd
            | BinaryOperator::BitwiseOr
            | BinaryOperator::BitwiseXor => Err(crate::reject(
                id,
                expr_origin,
                "arithmetic expression used as a Boolean clause",
            )),
            BinaryOperator::And | BinaryOperator::Or => unreachable!("handled above"),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn read_comparison_clause(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        operator: BinaryOperator,
        left: ExpressionHandle,
        right: ExpressionHandle,
        expr_origin: SourceOrigin,
        operands: &mut [Option<TypeReferenceHandle>; 2],
    ) -> Checked<Proposition> {
        let typed = self.typed;
        let unserved = |what| Err(refuse_at(id, Unserved::Contract(what)));
        // Distribute any contract comparison over a `match` on either side so
        // sum, record, and scalar matches work identically across typed scalar,
        // case-tag, Boolean, and mathematical comparisons.
        if left.is_valid()
            && let ExpressionNode::Match(matched) = typed.expression_table.expression(left)
        {
            return self.contract_match(id, scope, left, matched, |program, arm| {
                let mut arm_operands = [None, None];
                let prop = program.read_comparison_clause(
                    id,
                    scope,
                    operator,
                    arm,
                    right,
                    expr_origin,
                    &mut arm_operands,
                )?;
                if operands[0].is_none()
                    && operands[1].is_none()
                    && (arm_operands[0].is_some() || arm_operands[1].is_some())
                {
                    *operands = arm_operands;
                }
                Ok(prop)
            });
        }
        if right.is_valid()
            && let ExpressionNode::Match(matched) = typed.expression_table.expression(right)
        {
            return self.contract_match(id, scope, right, matched, |program, arm| {
                let mut arm_operands = [None, None];
                let prop = program.read_comparison_clause(
                    id,
                    scope,
                    operator,
                    left,
                    arm,
                    expr_origin,
                    &mut arm_operands,
                )?;
                if operands[0].is_none()
                    && operands[1].is_none()
                    && (arm_operands[0].is_some() || arm_operands[1].is_some())
                {
                    *operands = arm_operands;
                }
                Ok(prop)
            });
        }
        if left.is_valid()
            && let ExpressionNode::Block(block) = typed.expression_table.expression(left)
        {
            let (clause, arguments) = self.with_clause_arguments(id, |program| {
                program.read_clause_block(
                    id,
                    scope,
                    block,
                    SourceOrigin::of(typed.expression_table.source_span(left)),
                    "a contract block must end with a value expression",
                    |program, block_scope, tail| {
                        program.read_comparison_clause(
                            id,
                            block_scope,
                            operator,
                            tail,
                            right,
                            expr_origin,
                            operands,
                        )
                    },
                )
            })?;
            return self.form_call_arguments(id, clause, arguments);
        }
        if right.is_valid()
            && let ExpressionNode::Block(block) = typed.expression_table.expression(right)
        {
            let (clause, arguments) = self.with_clause_arguments(id, |program| {
                program.read_clause_block(
                    id,
                    scope,
                    block,
                    SourceOrigin::of(typed.expression_table.source_span(right)),
                    "a contract block must end with a value expression",
                    |program, block_scope, tail| {
                        program.read_comparison_clause(
                            id,
                            block_scope,
                            operator,
                            left,
                            tail,
                            expr_origin,
                            operands,
                        )
                    },
                )
            })?;
            return self.form_call_arguments(id, clause, arguments);
        }
        // `x in S::C` tests a projected place's case. `x == S::C`, `x != S::C`,
        // `S::C == x`, `S::C != x`, and constant case comparisons are allowed
        // only on payload-free sums (`require_intrinsic_tag_equality`), unless
        // a user `Equatable` comparison was selected.
        let case_test = if operator == BinaryOperator::CaseMembership {
            self.named_case(right).map(|case| (left, case, false))
        } else if matches!(operator, BinaryOperator::Equal | BinaryOperator::NotEqual) {
            self.named_case(right)
                .map(|case| (left, case, operator == BinaryOperator::NotEqual))
                .or_else(|| {
                    self.named_case(left)
                        .map(|case| (right, case, operator == BinaryOperator::NotEqual))
                })
        } else {
            None
        };
        if let Some((subject, case, negate)) = case_test {
            let finish = |prop| if negate { negated(prop) } else { prop };
            // Both sides name a sum case (`S::A == S::B`, `S::A != S::B`, or `S::A in S::B`).
            if let Some(other_case) = self.named_case(subject) {
                let parent = typed.symbols.get(case).parent;
                if typed.symbols.get(other_case).parent != parent {
                    return Err(crate::reject(
                        id,
                        expr_origin,
                        "sum comparison operands have different types",
                    ));
                }
                if self
                    .data_declaration(parent)
                    .is_some_and(|decl| decl.type_parameters.is_empty())
                {
                    let sum_type = self.record(id, parent)?;
                    let Some(sum) = self.opened(id, Some(sum_type), Access::Read)? else {
                        return Err(crate::reject(
                            id,
                            expr_origin,
                            "case test of something that is not a sum",
                        ));
                    };
                    if matches!(operator, BinaryOperator::Equal | BinaryOperator::NotEqual) {
                        self.require_intrinsic_tag_equality(id, sum)?;
                        *operands = [self.operator_operand_reference(sum_type); 2];
                    }
                    let same = self.case_position(id, sum, other_case)?
                        == self.case_position(id, sum, case)?;
                    return Ok(finish(if same {
                        Proposition::Truth
                    } else {
                        Proposition::Falsehood
                    }));
                }
            }
            // `zero_value::<S>() in S::C` (and `==`/`!=` on payload-free sums)
            // has no place; per data_and_literals.md ("The ordinary zero
            // representation of a sum selects the first declared case"), the
            // first declared case decides it.
            if let ExpressionNode::ZeroValue(zero_type) =
                self.typed.expression_table.expression(subject)
            {
                let zero_type = self.value_type(id, *zero_type)?;
                let Some(sum) = self.opened(id, Some(zero_type), Access::Read)? else {
                    return Err(crate::reject(
                        id,
                        expr_origin,
                        "case test of something that is not a sum",
                    ));
                };
                if matches!(operator, BinaryOperator::Equal | BinaryOperator::NotEqual) {
                    self.require_intrinsic_tag_equality(id, sum)?;
                    *operands = [self.operator_operand_reference(zero_type); 2];
                }
                return Ok(finish(if self.case_position(id, sum, case)? == 0 {
                    Proposition::Truth
                } else {
                    Proposition::Falsehood
                }));
            }
            // A call of a vouched member is the value its body computes, so
            // its case is the case each of its arms builds.
            if let Some((tested, arms)) = self.unfolded_operand_arms(id, scope, subject, None)? {
                let Some(sum) = self.opened(id, Some(tested), Access::Read)? else {
                    return Err(crate::reject(
                        id,
                        expr_origin,
                        "case test of something that is not a sum",
                    ));
                };
                if matches!(operator, BinaryOperator::Equal | BinaryOperator::NotEqual) {
                    self.require_intrinsic_tag_equality(id, sum)?;
                    *operands = [self.operator_operand_reference(tested); 2];
                }
                let position = self.case_position(id, sum, case)?;
                let case = self.data_type(id, sum.record())?.cases()[position].id;
                let mut alternatives = Vec::with_capacity(arms.len());
                for (mut parts, mut values, root) in arms {
                    parts.push(match &values[root as usize].operand {
                        semantic_vocabulary::ClauseOperand::Construction {
                            case: Some(built),
                            ..
                        } => {
                            if (*built == case) != negate {
                                Proposition::Truth
                            } else {
                                Proposition::Falsehood
                            }
                        }
                        semantic_vocabulary::ClauseOperand::Input(subject) => {
                            finish(Proposition::StructuralCaseMembership {
                                subject: subject.clone(),
                                case,
                            })
                        }
                        semantic_vocabulary::ClauseOperand::Application { .. }
                        | semantic_vocabulary::ClauseOperand::MathematicalApplication { .. }
                        | semantic_vocabulary::ClauseOperand::Formal(_)
                        | semantic_vocabulary::ClauseOperand::ProjectedInput(_) => {
                            let boolean =
                                semantic_vocabulary::ClauseCarrier::Scalar(ScalarType::Boolean);
                            let left = u32::try_from(values.len()).map_err(|_| {
                                crate::publication::identity(id, "clause term table overflow")
                            })?;
                            values.push(semantic_vocabulary::ClauseValue {
                                carrier: boolean,
                                operand: semantic_vocabulary::ClauseOperand::CaseTest {
                                    case,
                                    subject: root,
                                },
                            });
                            values.push(semantic_vocabulary::ClauseValue {
                                carrier: boolean,
                                operand: semantic_vocabulary::ClauseOperand::Scalar(
                                    ScalarTerm::Boolean(true),
                                ),
                            });
                            finish(Proposition::DeclarationIdentity(
                                semantic_vocabulary::ClauseIdentity {
                                    values,
                                    left,
                                    right: left + 1,
                                },
                            ))
                        }
                        semantic_vocabulary::ClauseOperand::Construction { case: None, .. }
                        | semantic_vocabulary::ClauseOperand::Scalar(_)
                        | semantic_vocabulary::ClauseOperand::FloatMeaning(_)
                        | semantic_vocabulary::ClauseOperand::CaseTest { .. } => {
                            return Err(crate::publication::identity(
                                id,
                                "unfolded sum arm produced a non-sum operand",
                            ));
                        }
                    });
                    alternatives.push(canonical::conjunction(parts, id)?);
                }
                return canonical::disjunction(alternatives, id);
            }
            let Some((root, path, tested)) = self.projected(id, scope, subject)? else {
                // An abstract call's result has no place: its case is a
                // Boolean of the value, stated true.
                if operator == BinaryOperator::CaseMembership
                    && matches!(
                        typed.expression_table.expression(subject),
                        ExpressionNode::Call(_)
                    )
                {
                    return self.computed_case_test(id, scope, subject, case);
                }
                return Err(crate::reject(
                    id,
                    expr_origin,
                    "case test of something that is not a sum",
                ));
            };
            let Some(sum) = self.opened(id, Some(tested), Access::Read)? else {
                return Err(crate::reject(
                    id,
                    expr_origin,
                    "case test of something that is not a sum",
                ));
            };
            if matches!(operator, BinaryOperator::Equal | BinaryOperator::NotEqual) {
                self.require_intrinsic_tag_equality(id, sum)?;
                *operands = [self.operator_operand_reference(tested); 2];
            }
            let case = self.case_position(id, sum, case)?;
            let case = self.data_type(id, sum.record())?.cases()[case].id;
            return Ok(finish(Proposition::StructuralCaseMembership {
                subject: StructuralCaseSubject::new(root, path),
                case,
            }));
        }
        if operator == BinaryOperator::CaseMembership {
            return Err(crate::reject(
                id,
                expr_origin,
                "case membership requires a sum case on the right-hand side",
            ));
        }
        // Read predicate operands as clauses so short-circuit guards and case
        // tests work identically. Fold static Booleans (like
        // `carrier::<u8>().integer && carrier::<u8>().signed`) directly to truth values.
        if matches!(operator, BinaryOperator::Equal | BinaryOperator::NotEqual)
            && (self.is_clause_predicate(left) || self.is_clause_predicate(right))
        {
            *operands = [self.operator_operand_reference(ValueType::plain(ScalarType::Boolean)); 2];
            let owner = self.contract_operator_owner(id, scope)?;
            let read_side = |program: &mut Self, side| -> Checked<Proposition> {
                match program.read_static_truth(
                    id,
                    owner,
                    side,
                    crate::read::types::Reading::Clause,
                )? {
                    Some(TypeTruth::Known(truth)) => Ok(if truth {
                        Proposition::Truth
                    } else {
                        Proposition::Falsehood
                    }),
                    _ => program.clause(id, scope, side),
                }
            };
            let left = read_side(self, left)?;
            let right = read_side(self, right)?;
            return compare_conditions(id, left, right, operator);
        }
        let comparison = operator;
        // Comparisons with `embed`, mathematical integer/rational operations,
        // or two anonymous exact rationals operate on unbounded mathematical values.
        if self.mathematical(left)
            || self.mathematical(right)
            || (self.wholly_anonymous(left) && self.wholly_anonymous(right))
        {
            *operands = self.mathematical_operator_operands();
            return self.mathematical_comparison(id, scope, comparison, left, right);
        }
        // For records with user-defined equality, `a != b` lowers to
        // `equals(@a, @b) == false` and `a == b` to `true`.
        if matches!(comparison, BinaryOperator::Equal | BinaryOperator::NotEqual)
            && let Some(proposition) =
                self.applied_boolean_comparison(id, scope, comparison, left, right)?
        {
            *operands = [self.operator_operand_reference(ValueType::plain(ScalarType::Boolean)); 2];
            return Ok(proposition);
        }
        // An untyped literal adopts its partner's type; already-typed operands
        // keep theirs (numeric_values.md, "Already-typed operands retain their types").
        let ((left_term, left_type), (right_term, right_type)) = if self.wholly_anonymous(left) {
            let right_term = self
                .clause_term(id, scope, right, ClauseUse::Scalar(None))?
                .scalar(id)?;
            (
                self.clause_term(id, scope, left, ClauseUse::Scalar(right_term.1.scalar()))?
                    .scalar(id)?,
                right_term,
            )
        } else {
            let left_term = self.clause_term(id, scope, left, ClauseUse::Scalar(None))?;
            if let ClauseTerm::Place(subject, left_type) = left_term {
                let right_term = self.clause_term(id, scope, right, ClauseUse::Scalar(None))?;
                let ClauseTerm::Place(other, right_type) = right_term else {
                    return Err(crate::reject(
                        id,
                        expr_origin,
                        "comparison operands have different types",
                    ));
                };
                if !matches!(comparison, BinaryOperator::Equal | BinaryOperator::NotEqual) {
                    return Err(crate::reject(
                        id,
                        expr_origin,
                        "sum or record values cannot be ordered without a selected comparison operator",
                    ));
                }
                if !self.intrinsic_enum_equality(
                    id,
                    Some(left_type),
                    Some(right_type),
                    expr_origin,
                )? {
                    return Err(crate::reject(
                        id,
                        expr_origin,
                        "equality on this structural type requires a selected `Equatable` operator",
                    ));
                }
                *operands = [
                    self.operator_operand_reference(left_type),
                    self.operator_operand_reference(right_type),
                ];
                let ValueType::Record(record, ..) = left_type else {
                    return Err(crate::publication::identity(
                        id,
                        "sum comparison lost its declared case roster",
                    ));
                };
                let mut tests = Vec::new();
                for case in self.data_type(id, record)?.cases() {
                    let [left, right] = [subject.clone(), other.clone()].map(|subject| {
                        Proposition::StructuralCaseMembership {
                            subject,
                            case: case.id,
                        }
                    });
                    tests.push(compare_conditions(id, left, right, BinaryOperator::Equal)?);
                }
                let same = canonical::conjunction(tests, id)?;
                return Ok(if comparison == BinaryOperator::Equal {
                    same
                } else {
                    Proposition::Implication {
                        premise: Box::new(same),
                        conclusion: Box::new(Proposition::Falsehood),
                    }
                });
            }
            let left_term = left_term.scalar(id)?;
            let expected = if self.wholly_anonymous(right) {
                left_term.1.scalar()
            } else {
                None
            };
            let right_term = self
                .clause_term(id, scope, right, ClauseUse::Scalar(expected))?
                .scalar(id)?;
            (left_term, right_term)
        };
        *operands = [left_type, right_type].map(|operand| self.operator_operand_reference(operand));
        // Policy-qualified comparisons follow executable operator rules; plain
        // mixed-type integer comparisons use exact mathematical values below.
        let policy_qualified = |value_type| {
            matches!(value_type,
            ValueType::Scalar(_, qualification) if qualification.policy.is_some())
        };
        if policy_qualified(left_type) || policy_qualified(right_type) {
            crate::read::expressions::binary_selection(
                id,
                comparison,
                Some(left_type),
                Some(right_type),
                (self.wholly_anonymous(left), self.wholly_anonymous(right)),
                None,
                (
                    SourceOrigin::of(typed.expression_table.source_span(left)),
                    SourceOrigin::of(typed.expression_table.source_span(right)),
                ),
            )?;
        }
        let left_type = self.clause_operand_type(id, left_type)?;
        let right_type = self.clause_operand_type(id, right_type)?;
        // Integers of different widths or signs compare by exact value via
        // `embed` (e.g., `i32 <= 4096u64` becomes `embed(x) <= 4096`).
        if left_type != right_type
            && let (Some(_), Some(_)) = (left_type.as_integer(), right_type.as_integer())
        {
            let embedded = |term| {
                IntegerMathTerm::embed(term).ok_or_else(|| {
                    crate::publication::identity(id, "embed of a value that is not an integer")
                })
            };
            return mathematical_relation(
                comparison,
                embedded(left_term)?,
                embedded(right_term)?,
                id,
            );
        }
        if left_type != right_type {
            return Err(crate::reject(
                id,
                expr_origin,
                "clause operand types differ",
            ));
        }
        if matches!(left_type, ScalarType::IeeeFloat(_)) {
            return unserved("IEEE comparison without its selected declaration");
        }
        let ordered = matches!(left_type, ScalarType::Integer(_));
        match comparison {
            BinaryOperator::Equal => canonical::equal(left_term, right_term, id),
            // Encode Boolean `a != b` as `!(a == b)` since Booleans have no `<` order.
            BinaryOperator::NotEqual if !ordered => Ok(Proposition::Implication {
                premise: Box::new(canonical::equal(left_term, right_term, id)?),
                conclusion: Box::new(Proposition::Falsehood),
            }),
            _ if !ordered => Err(crate::reject(id, expr_origin, "ordering of Booleans")),
            BinaryOperator::Less => Ok(Proposition::LessThan(left_term, right_term)),
            BinaryOperator::LessOrEqual => Ok(Proposition::LessOrEqual(left_term, right_term)),
            BinaryOperator::Greater => Ok(Proposition::LessThan(right_term, left_term)),
            BinaryOperator::GreaterOrEqual => Ok(Proposition::LessOrEqual(right_term, left_term)),
            // Encode integer `a != b` as `a < b || b < a` (`predicate_denotation`)
            // so requirements and guards produce the same fact.
            BinaryOperator::NotEqual => canonical::disjunction(
                vec![
                    Proposition::LessThan(left_term.clone(), right_term.clone()),
                    Proposition::LessThan(right_term, left_term),
                ],
                id,
            ),
            _ => unreachable!("read_comparison_clause handles only comparison operators"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_state::expression::TableBinaryExpression;
    use crate::source_state::proposition::PropositionApplication;
    use terminal_check_tables::RefusalReason::{ForeignIdentity, Violation};

    #[test]
    fn clause_reader_classifies_handoff_defects_and_clause_violations() {
        let mut typed = TypedTrees::default();
        let bool_true = typed.expression_table.insert(ExpressionNode::Boolean(true));
        let bool_false = typed
            .expression_table
            .insert(ExpressionNode::Boolean(false));
        let bool_less =
            typed
                .expression_table
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    operator: BinaryOperator::Less,
                    left: bool_true,
                    right: bool_false,
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    policy_operands: None,
                    negation: false,
                }));
        let arith_expr =
            typed
                .expression_table
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    operator: BinaryOperator::Add,
                    left: bool_true,
                    right: bool_false,
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    policy_operands: None,
                    negation: false,
                }));

        let int_lit = typed.expression_table.insert(ExpressionNode::Integer(
            numeric_literals::IntegerLiteral::from_value(42),
        ));
        let bad_case_mem =
            typed
                .expression_table
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    operator: BinaryOperator::CaseMembership,
                    left: bool_true,
                    right: int_lit,
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    policy_operands: None,
                    negation: false,
                }));

        let id = MachineId::new(1).expect("1 is nonzero");
        let mut program = Program::new(&typed, false);
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &[],
            owner: SymbolHandle::invalid(),
            result: ResultTerm::Absent("no result"),
            subject: None,
            formal_fields: false,
            logical: None,
        };

        // Missing clause expression -> ForeignIdentity.
        let mut operands = [None, None];
        assert_eq!(
            program
                .read_clause(id, &scope, ExpressionHandle::invalid(), &mut operands)
                .unwrap_err()
                .reason,
            ForeignIdentity
        );

        // Missing proposition declaration -> ForeignIdentity.
        let missing_prop = PropositionApplication {
            name: "missing".into(),
            proposition: SymbolHandle::invalid(),
            binder_arguments: Default::default(),
            arguments: Default::default(),
        };
        assert_eq!(
            program
                .named_proposition(id, &scope, &missing_prop)
                .unwrap_err()
                .reason,
            ForeignIdentity
        );

        // Arithmetic expression used as a Boolean clause -> Violation.
        assert_eq!(
            program
                .read_clause(id, &scope, arith_expr, &mut operands)
                .unwrap_err()
                .reason,
            Violation
        );

        // Ordering of Booleans -> Violation.
        assert_eq!(
            program
                .read_clause(id, &scope, bool_less, &mut operands)
                .unwrap_err()
                .reason,
            Violation
        );

        // Non-Boolean literal used as a clause -> Violation.
        assert_eq!(
            program
                .read_clause(id, &scope, int_lit, &mut operands)
                .unwrap_err()
                .reason,
            Violation
        );

        // Case membership with non-case right-hand side -> Violation.
        assert_eq!(
            program
                .read_clause(id, &scope, bad_case_mem, &mut operands)
                .unwrap_err()
                .reason,
            Violation
        );
    }

    #[test]
    fn named_proposition_forwards_static_binders_and_rejects_invalid_structural_comparisons() {
        use crate::source_state::data::{
            DataDefinition, DataField, DataMember, TypeParameter, TypeParameterKind,
        };
        use crate::source_state::expression::NamePath;
        use crate::source_state::mathematical::{
            MathematicalBody, MathematicalDefinition, MathematicalParameter, MathematicalType,
        };
        use crate::source_state::name::Identifier;
        use crate::source_state::proposition::{
            PropositionBinderArgument, PropositionBinderArgumentKind,
        };
        use crate::source_symbols::{
            SymbolTableBuilder, builtin_function_symbols, builtin_type_symbols,
            fixed_core_declaration_symbols,
        };
        use numerics::integer_carrier::FixedInteger;
        use semantic_vocabulary::{IntegerSign, IntegerType, ValueId};
        use symbols::{
            BuiltinFunction, BuiltinTypeAtom, FixedCoreDeclaration, SymbolKind, SymbolNameRef,
        };

        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = builder.insert_children(
            root,
            builtin_type_symbols()
                .into_iter()
                .chain(builtin_function_symbols())
                .chain(fixed_core_declaration_symbols())
                .chain([
                    (SymbolKind::Data, SymbolNameRef::Static("Pair")),
                    (SymbolKind::Field, SymbolNameRef::Static("x")),
                    (
                        SymbolKind::MathematicalDefinition,
                        SymbolNameRef::Static("eq_typed"),
                    ),
                    (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
                    (SymbolKind::Parameter, SymbolNameRef::Static("a")),
                    (SymbolKind::Parameter, SymbolNameRef::Static("b")),
                    (SymbolKind::Parameter, SymbolNameRef::Static("witness")),
                    (SymbolKind::Parameter, SymbolNameRef::Static("lhs")),
                    (SymbolKind::Parameter, SymbolNameRef::Static("rhs")),
                    (SymbolKind::Parameter, SymbolNameRef::Static("p")),
                    (SymbolKind::Parameter, SymbolNameRef::Static("q")),
                ]),
        );
        let handles: Vec<_> = children.handles().collect();
        let base =
            symbols::BUILTIN_TYPE_COUNT + BuiltinFunction::COUNT + FixedCoreDeclaration::COUNT;
        let pair_sym = handles[base];
        let pair_x = handles[base + 1];
        let eq_sym = handles[base + 2];
        let type_t = handles[base + 3];
        let param_a = handles[base + 4];
        let param_b = handles[base + 5];
        let param_w = handles[base + 6];
        let caller_lhs = handles[base + 7];
        let caller_rhs = handles[base + 8];
        let caller_p = handles[base + 9];
        let caller_q = handles[base + 10];

        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let u32_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(32)))
            .unwrap();
        let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u32_symbol,
            name: Identifier::generated("u32"),
        });
        let pair_members = typed
            .data_members
            .insert_many([DataMember::Field(DataField {
                symbol: pair_x,
                name: Identifier::generated("x"),
                type_reference: u32_ref,
                relevance: language_core::BindingRelevance::Relevant,
                ..Default::default()
            })]);
        typed.push_data_definition(DataDefinition {
            symbol: pair_sym,
            name: Identifier::generated("Pair"),
            members: pair_members,
            ..Default::default()
        });
        let pair_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: pair_sym,
            name: Identifier::generated("Pair"),
        });

        let zero = typed.expression_table.insert(ExpressionNode::Integer(
            numeric_literals::IntegerLiteral::from_value(0),
        ));
        let zero_type = typed
            .type_reference_table
            .insert(TypeReferenceNode::ConstExpression(zero));
        let zero_args = typed
            .type_reference_table
            .insert_type_reference_handles([zero_type]);
        let strict_symbol = typed
            .symbols
            .fixed_core_declaration_symbol(FixedCoreDeclaration::Strict)
            .unwrap();
        let strict_ref = typed
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: strict_symbol,
                base_name: Identifier::generated("core::Strict"),
                lifetime_arguments: Vec::new(),
                arguments: zero_args,
            });
        let strict_math = typed
            .mathematical_types
            .insert(MathematicalType::Ordinary(strict_ref));
        let u32_math = typed
            .mathematical_types
            .insert(MathematicalType::Ordinary(u32_ref));
        let t_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: type_t,
            name: Identifier::generated("T"),
        });
        let t_math = typed
            .mathematical_types
            .insert(MathematicalType::Ordinary(t_ref));

        let name_expr = |typed: &mut TypedTrees, symbol, text: &str| {
            typed.expression_table.insert_name_path(&NamePath::resolved(
                vec![Identifier::generated(text)],
                symbol,
                symbol,
            ))
        };
        let a_expr = name_expr(&mut typed, param_a, "a");
        let b_expr = name_expr(&mut typed, param_b, "b");
        let body = typed
            .expression_table
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                operator: BinaryOperator::Equal,
                left: a_expr,
                right: b_expr,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                policy_operands: None,
                negation: false,
            }));
        let binders = typed.data_type_parameters.insert_many([TypeParameter {
            symbol: type_t,
            name: Identifier::generated("T"),
            kind: TypeParameterKind::Type,
            ..Default::default()
        }]);
        let params = typed.mathematical_parameters.insert_many([
            MathematicalParameter {
                symbol: param_a,
                name: Identifier::generated("a"),
                relevance: language_core::BindingRelevance::Relevant,
                ty: u32_math,
            },
            MathematicalParameter {
                symbol: param_b,
                name: Identifier::generated("b"),
                relevance: language_core::BindingRelevance::Relevant,
                ty: u32_math,
            },
            MathematicalParameter {
                symbol: param_w,
                name: Identifier::generated("witness"),
                relevance: language_core::BindingRelevance::Relevant,
                ty: t_math,
            },
        ]);
        typed.push_mathematical_definition(MathematicalDefinition {
            symbol: eq_sym,
            name: Identifier::generated("eq_typed"),
            binders,
            parameters: params,
            result: strict_math,
            body: MathematicalBody::Definition(body),
            ..Default::default()
        });

        let lhs_expr = name_expr(&mut typed, caller_lhs, "lhs");
        let rhs_expr = name_expr(&mut typed, caller_rhs, "rhs");
        let p_expr = name_expr(&mut typed, caller_p, "p");
        let q_expr = name_expr(&mut typed, caller_q, "q");
        let call_args = typed
            .expression_table
            .insert_expression_handles([lhs_expr, rhs_expr, lhs_expr]);
        let place_vs_scalar =
            typed
                .expression_table
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    operator: BinaryOperator::Equal,
                    left: p_expr,
                    right: lhs_expr,
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    policy_operands: None,
                    negation: false,
                }));
        let place_order =
            typed
                .expression_table
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    operator: BinaryOperator::Less,
                    left: p_expr,
                    right: q_expr,
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    policy_operands: None,
                    negation: false,
                }));

        let id = MachineId::new(1).unwrap();
        let mut program = Program::new(&typed, false);
        let pair_ty = program.value_type(id, pair_ref).unwrap();
        let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let slots = [
            Slot {
                symbol: caller_p,
                value_type: pair_ty,
                assignable: false,
                homed: false,
                erased: false,
                borrowed: None,
                borrowed_regions: crate::body::Regions::NONE,
            },
            Slot {
                symbol: caller_q,
                value_type: pair_ty,
                assignable: false,
                homed: false,
                erased: false,
                borrowed: None,
                borrowed_regions: crate::body::Regions::NONE,
            },
        ];
        let bound = [
            (
                caller_lhs,
                ScalarTerm::value(ValueId::new(1).unwrap(), u32_scalar),
            ),
            (
                caller_rhs,
                ScalarTerm::value(ValueId::new(2).unwrap(), u32_scalar),
            ),
        ];
        let scope = ClauseScope {
            slots: &slots,
            values: &[],
            bound: &bound,
            owner: root,
            result: ResultTerm::Absent("unused"),
            subject: None,
            formal_fields: true,
            logical: None,
        };

        // Positive twin: `named_proposition` forwards `binder_arguments` to `applied_definition`.
        let app = PropositionApplication {
            name: Identifier::generated("eq_typed"),
            proposition: eq_sym,
            binder_arguments: Box::new([PropositionBinderArgument {
                kind: PropositionBinderArgumentKind::Type,
                path: Box::new([Identifier::generated("u32")]),
                const_literal: None,
                evidence_projection: None,
                symbol: u32_symbol,
            }]),
            arguments: call_args,
        };
        let (prop, _) = program
            .named_proposition(id, &scope, &app)
            .expect("named_proposition with static binder argument must unfold cleanly");
        assert!(matches!(prop, Proposition::Equal(_, _)));

        // Negative twin 1: missing binder argument rejects as Violation.
        let missing_binder_app = PropositionApplication {
            binder_arguments: Box::new([]),
            ..app
        };
        assert_eq!(
            program
                .named_proposition(id, &scope, &missing_binder_app)
                .unwrap_err()
                .reason,
            Violation
        );

        // Negative twin 2: structural place compared to scalar -> Violation.
        let mut operands = [None, None];
        assert_eq!(
            program
                .read_clause(id, &scope, place_vs_scalar, &mut operands)
                .unwrap_err()
                .reason,
            Violation
        );

        // Negative twin 3: ordering two structural places without a comparison operator -> Violation.
        assert_eq!(
            program
                .read_clause(id, &scope, place_order, &mut operands)
                .unwrap_err()
                .reason,
            Violation
        );

        // Negative twin 4: foundation type argument that is a value type rather than a proposition -> Violation.
        let non_prop_member = crate::source_state::expression::StaticMachineArgument {
            symbol: u32_symbol,
            type_reference: u32_ref,
            ..Default::default()
        };
        let foundation_err = program
            .foundation_type_clause(
                id,
                &scope,
                zero,
                &non_prop_member,
                Some(symbols::FixedCoreDeclaration::Strict),
            )
            .unwrap_err();
        assert_eq!(foundation_err.reason, Violation);
        assert_eq!(
            foundation_err.detail,
            "foundation type argument that is not a proposition"
        );
    }
}
