use super::*;

impl Program<'_> {
    // Contract clauses: a comparison of formals, literals and Booleans, or a
    // conjunction or disjunction of those. Terms name formal `i` as value `i + 1`.

    /// Source-free models have no authored operator to complete. An authored
    /// data clause keeps its record declaration; callable clauses keep the
    /// exact contract owner, independently of the reserved result identity.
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
                    return Err(refuse_at(
                        id,
                        Unserved::Contract("data predicate subject without its record declaration"),
                    ));
                };
                terminal_check_tables::row(&self.record_sources, record, id, Construct::Machine)?
                    .declaration
            } else {
                scope.owner
            },
        )
    }

    /// A named proposition applied in a clause of a mathematical machine is
    /// the formula it is declared as, with each parameter standing for the
    /// argument written for it. Nothing of the name reaches the signature:
    /// `int_pair_equivalent(a, b)` and the Identity it abbreviates are one
    /// clause. A proposition declared without a formula, or with a binder,
    /// has no such reading and is refused.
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
        use crate::source_state::proposition::{PropositionBody, PropositionFormula};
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
        let definition = typed
            .proposition_definition_by_symbol(proposition_symbol)
            .ok_or_else(|| unserved("named proposition without its declaration"))?;
        let parameters = typed
            .state_parameters
            .span(definition.parameters)
            .ok_or_else(|| unserved("named proposition lost its parameters"))?;
        let arguments = typed
            .expression_table
            .expression_handles(application.arguments);
        if !definition.binders.is_empty() || !application.binder_arguments.is_empty() {
            return Err(unserved("named proposition with a binder"));
        }
        if parameters.len() != arguments.len() {
            return Err(unserved(
                "named proposition applied to the wrong number of arguments",
            ));
        }
        let read = match &definition.body {
            PropositionBody::Transparent { proposition } => {
                // A proposition's formula may apply another, never itself.
                if self
                    .applied_propositions
                    .iter()
                    .any(|applied| applied.declaration == Some(definition.symbol))
                {
                    return Err(unserved("recursive named proposition"));
                }
                self.applied_propositions.push(AppliedProposition {
                    argument_owner: scope.owner,
                    declaration: Some(definition.symbol),
                    arguments: parameters
                        .iter()
                        .zip(arguments)
                        .map(|(parameter, &argument)| (parameter.symbol, argument))
                        .collect(),
                });
                let read = match proposition {
                    PropositionFormula::BooleanExpression(formula) => {
                        self.clause(id, scope, *formula)
                    }
                    PropositionFormula::Application(inner) => self
                        .named_proposition(id, scope, inner)
                        .map(|(clause, _)| clause),
                };
                self.applied_propositions.pop();
                read
            }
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
                            if port_ty.scalar() != Some(u16_ty) || byte_ty.scalar() != Some(u8_ty) {
                                return Err(unserved(
                                    "port_written requires a u16 port and a u8 byte",
                                ));
                            }
                            Ok(Proposition::PortWritten { port, byte })
                        })?;
                        self.form_call_arguments(id, prop, formed)
                    }
                    Some(CoreVocabulary::AssemblyEffect(AssemblyEffect::ModelSpecificWritten)) => {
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
                            if index_ty.scalar() != Some(u32_ty)
                                || value_ty.scalar() != Some(u64_ty)
                            {
                                return Err(unserved(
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
            PropositionBody::Witness { .. } => {
                return Err(unserved("named proposition declared without a formula"));
            }
        };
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
        Ok((read?, text))
    }

    /// The argument a clause being read through a named proposition has for
    /// one of that proposition's parameters.
    pub(in crate::read) fn proposition_argument(
        &self,
        parameter: SymbolHandle,
    ) -> Option<(ExpressionHandle, SymbolHandle)> {
        self.applied_propositions.iter().find_map(|applied| {
            applied
                .arguments
                .iter()
                .find(|(bound, _)| *bound == parameter)
                .map(|(_, argument)| (*argument, applied.argument_owner))
        })
    }

    /// A contract fact that is an expression. Memberships are outside the
    /// subset, and so is a named proposition outside a mathematical machine
    /// (`named_proposition` reads it there).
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

    /// A field membership in a data requirement contributes the selected
    /// domain's predicates at that field. A domain with no predicates contributes
    /// truth only after the reader rules out any separate nominal evidence.
    pub(in crate::read) fn data_requirement(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        fact: &ProofFact,
    ) -> Checked<Proposition> {
        if let ProofFact::Membership(membership) = fact {
            return Ok(self
                .runtime_membership_clause(id, scope, membership)?
                .map_or(Proposition::Truth, |(clause, _)| clause));
        }
        self.clause(id, scope, self.fact(id, fact)?)
    }

    /// The operands of one connective chain, in authored order.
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

    /// Read every remaining alternative before simplifying. Otherwise `true`
    /// could hide arithmetic that still needs a safety proof. Reuse the
    /// existing representation for `!=`.
    pub(super) fn disjunctive_clause(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        operands: &[ExpressionHandle],
    ) -> Checked<Proposition> {
        let saved = self.enclosing_requires.len();
        let read = (|| {
            let mut disjuncts = Vec::new();
            for &operand in operands {
                let mut clause = self.clause(id, scope, operand)?;
                // Only a false left operand reaches the next alternative.
                self.enclosing_requires.push(negated(clause.clone()));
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

    /// Read one authored callable predicate at the observation its contract
    /// chooses. Both ordinary and projected refinement signatures use this
    /// owner; naming a logical membership never introduces its own evidence.
    pub(in crate::read) fn contract_clause(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        fact: &ProofFact,
        requirement: bool,
    ) -> Checked<Option<(Proposition, ClauseText)>> {
        if let ProofFact::Membership(membership) = fact {
            return match scope.logical {
                Some(logical) => {
                    let ((clause, text), arguments) = self
                        .with_clause_arguments(id, |program| {
                            logical.membership_clause(program, scope, membership)
                        })?;
                    Ok(Some((
                        self.form_call_arguments(id, clause, arguments)?,
                        text,
                    )))
                }
                None => self.runtime_membership_clause(id, scope, membership),
            };
        }
        if let ProofFact::Proposition(application) = fact {
            return self.named_proposition(id, scope, application).map(Some);
        }
        let expression = self.fact(id, fact)?;
        if self.states_nothing(id, expression, requirement)? {
            let owner = self.contract_operator_owner(id, scope)?;
            let _ =
                self.read_static_truth(id, owner, expression, crate::read::types::Reading::Clause)?;
            return Ok(None);
        }
        Ok(Some((
            self.clause(id, scope, expression)?,
            self.clause_text(scope.slots, expression),
        )))
    }

    pub(in crate::read) fn clause(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expression: ExpressionHandle,
    ) -> Checked<Proposition> {
        let (clause, arguments) = self.with_clause_arguments(id, |program| {
            program.check_executable_domain_tests(id, scope, expression)?;
            let mut operands = [None, None];
            let clause = program.read_clause(id, scope, expression, &mut operands)?;
            program.complete_contract_operator(id, scope, expression, operands)?;
            Ok(clause)
        })?;
        self.form_call_arguments(id, clause, arguments)
    }

    /// Reading a helper can discard an argument's value, but must still form
    /// that argument. Keep this work in the enclosing clause's own scope.
    pub(in crate::read) fn with_clause_arguments<T>(
        &mut self,
        id: MachineId,
        read: impl FnOnce(&mut Self) -> Checked<T>,
    ) -> Checked<(T, Vec<ScalarTerm>)> {
        self.clause_arguments.push(Vec::new());
        let read = read(self);
        let arguments = self.clause_arguments.pop().ok_or_else(|| {
            refuse_at(
                id,
                Unserved::Contract("clause lost its argument formation scope"),
            )
        })?;
        read.map(|result| (result, arguments))
    }

    pub(in crate::read) fn retain_term_formation(
        &mut self,
        id: MachineId,
        terms: impl IntoIterator<Item = ScalarTerm>,
    ) -> Checked<()> {
        // Declared scalar inputs and validated literals are already formed.
        // Projections and computations still need their own formation check.
        let mut pending = terms
            .into_iter()
            .filter(needs_call_argument_formation)
            .peekable();
        if pending.peek().is_none() {
            return Ok(());
        }
        let arguments = self.clause_arguments.last_mut().ok_or_else(|| {
            refuse_at(
                id,
                Unserved::Contract("called machine has no owning clause for argument formation"),
            )
        })?;
        arguments.extend(pending);
        Ok(())
    }

    /// Reflexivity keeps each argument in ordinary formation. Keep the result
    /// in the same clause: a false result must not become an independent
    /// premise that excuses its own argument's partial computations.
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
        // Once its terms form, the reflexive premise is true, so this retains
        // exactly the helper's result. Formation visits the whole implication
        // before publishing any consequence of the result.
        Ok(Proposition::Implication {
            premise: Box::new(canonical::conjunction(formed, id)?),
            conclusion: Box::new(clause),
        })
    }

    /// A short-circuit connective or case test denotes a proposition in a clause.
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
    pub(super) fn foundation_type_clause(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        member: &crate::source_state::expression::StaticMachineArgument,
    ) -> Checked<Proposition> {
        let typed = self.typed;
        let unserved = |what| refuse_at(id, Unserved::Contract(what));
        let fixed = typed
            .symbols
            .fixed_core_declaration_for_symbol(member.symbol);
        if let Some(
            fixed @ (symbols::FixedCoreDeclaration::Box | symbols::FixedCoreDeclaration::Squash),
        ) = fixed
        {
            let Some([argument]) = member
                .application
                .as_ref()
                .map(|application| application.arguments.as_ref())
            else {
                return Err(unserved(
                    "foundation type applied to other than one argument",
                ));
            };
            let inner = Box::new(self.foundation_type_clause(id, scope, argument)?);
            return Ok(match fixed {
                symbols::FixedCoreDeclaration::Box => Proposition::Boxed(inner),
                _ => Proposition::Squash(inner),
            });
        }
        if member.type_reference.is_valid()
            && let TypeReferenceNode::ConstExpression(expression) = typed
                .type_reference_table
                .type_reference(member.type_reference)
        {
            if let ExpressionNode::Call(call) = typed.expression_table.expression(*expression)
                && typed
                    .proposition_definition_by_symbol(call.target_symbol)
                    .is_some()
            {
                return self.named_proposition_call(id, scope, call);
            }
            return self.clause(id, scope, *expression);
        }
        Err(unserved(
            "foundation type argument that is not a proposition",
        ))
    }

    pub(super) fn read_clause(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expression: ExpressionHandle,
        operands: &mut [Option<TypeReferenceHandle>; 2],
    ) -> Checked<Proposition> {
        let typed = self.typed;
        let unserved = |what| Err(refuse_at(id, Unserved::Contract(what)));
        if !expression.is_valid() {
            return unserved("missing clause expression");
        }
        if let ExpressionNode::Call(call) = typed.expression_table.expression(expression)
            && let Some((predicate, argument)) = self.byte_observation_clause_call(id, call)?
        {
            return self.byte_predicate_clause(id, scope, predicate, argument);
        }
        match typed.expression_table.expression(expression) {
            ExpressionNode::Match(matched) => {
                return self.contract_case_match(id, scope, expression, matched);
            }
            ExpressionNode::Boolean(value) => {
                return Ok(if *value {
                    Proposition::Truth
                } else {
                    Proposition::Falsehood
                });
            }
            ExpressionNode::Call(call) => {
                if let Some(predicate) = self.numeric_comparison_clause(id, scope, call)? {
                    return Ok(predicate);
                }
                // A call of a declared machine states what its body computes
                // for the arguments (`clause_calls`).
                return match self.clause_term(id, scope, expression, ClauseUse::Proposition)? {
                    ClauseTerm::Proposition(proposition) => Ok(proposition),
                    ClauseTerm::Scalar(..)
                    | ClauseTerm::Constructed(..)
                    | ClauseTerm::Place(..)
                    | ClauseTerm::Integer(_)
                    | ClauseTerm::Operand(_)
                    | ClauseTerm::TypeParameter(_) => {
                        unserved("value application used as a proposition")
                    }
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
                        refuse_at(id, Unserved::Contract("foundation type without its member"))
                    })?;
                return self.foundation_type_clause(id, scope, member);
            }
            // A clause that is one Boolean value reads it as an operand is
            // read: `requires $flag` over `flag: @bool` reads the referent,
            // and `clause_term` refuses a bare `flag`.
            node @ (ExpressionNode::Name(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Unary(_))
                if match node {
                    ExpressionNode::Unary(unary) => unary.operator == UnaryOperator::Dereference,
                    _ => true,
                } =>
            {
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
                        SourceOrigin::of(typed.expression_table.source_span(expression)),
                        "a contract predicate must have type bool",
                    ));
                }
                return canonical::equal(term, ScalarTerm::Boolean(true), id);
            }
            _ => {}
        }
        let ExpressionNode::Binary(binary) = typed.expression_table.expression(expression) else {
            return unserved("clause that is not a comparison or conjunction");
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
        // `T == i32` in `data Value<T> requires ...` is decided by each
        // application. The template is formed for every `T`, so there the
        // equation is a Boolean input whose value nothing states.
        if operator == BinaryOperator::Equal
            && let (ExpressionNode::TypeExpression(_), ExpressionNode::TypeExpression(_)) = (
                typed.expression_table.expression(binary.left),
                typed.expression_table.expression(binary.right),
            )
            && let Some(next) = self.open_equation_inputs
            && !matches!(self.clause_truth(expression), Some(TypeTruth::Known(_)))
        {
            let input = semantic_vocabulary::ValueId::new(next)
                .ok_or_else(|| refuse_at(id, Unserved::Contract("input identity")))?;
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
        // A machine clause over a type equation the machine being read
        // decides: a conjunct decided true states nothing and the rest is
        // the clause, and a disjunct decided false contributes nothing and
        // is not read (`guarded_false`). What is left must still be a clause
        // this reader serves; a clause decided false outright is refused.
        if operator == BinaryOperator::And {
            if scope.subject.is_none() && self.guarded_false(expression) {
                return unserved("conjunction that type equations decide false");
            }
            let owner = self.contract_operator_owner(id, scope)?;
            // A folded type guard still owns the operator answers produced
            // while evaluating it. Keep them before retaining its sibling.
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
        }
        if scope.subject.is_none() && operator == BinaryOperator::Or {
            let mut disjuncts = Vec::new();
            self.connective_parts(expression, BinaryOperator::Or, &mut disjuncts);
            if disjuncts
                .iter()
                .any(|disjunct| self.guarded_false(*disjunct))
            {
                let (vacuous, open): (Vec<_>, Vec<_>) = disjuncts
                    .into_iter()
                    .partition(|disjunct| self.guarded_false(*disjunct));
                let owner = self.contract_operator_owner(id, scope)?;
                self.skip_vacuous_disjuncts(id, owner, expression, &vacuous)?;
                return match open[..] {
                    [only] => self.clause(id, scope, only),
                    [] => unserved("disjunction that type equations decide false"),
                    _ => self.disjunctive_clause(id, scope, &open),
                };
            }
        }
        // `x in S::C`: in a data clause `x` is the value the clause is about
        // or a part of it, and in a machine clause a formal or the result,
        // wherever `projected` can name its place. `self == S::C` is the
        // same test only on a payload-free sum
        // (`require_intrinsic_tag_equality`).
        if matches!(
            operator,
            BinaryOperator::CaseMembership | BinaryOperator::Equal
        ) && let Some(case) = self.named_case(binary.right)
        {
            let Some((root, path, tested)) = self.projected(id, scope, binary.left)? else {
                return unserved("case test of something that is not a sum");
            };
            let Some(sum) = self.opened(id, Some(tested), Access::Read)? else {
                return unserved("case test of something that is not a sum");
            };
            if operator == BinaryOperator::Equal {
                self.require_intrinsic_tag_equality(id, sum)?;
            }
            let case = self.case_position(id, sum, case)?;
            let case = self.data_type(id, sum.record())?.cases()[case].id;
            return Ok(Proposition::StructuralCaseMembership {
                subject: StructuralCaseSubject::new(root, path),
                case,
            });
        }
        // Reading each operand as a clause keeps the same short-circuit
        // guards and case tests it has as a standalone predicate.
        // A static Boolean operand (such as `carrier::<u8>().integer && carrier::<u8>().signed`)
        // evaluates directly to its truth value instead of being refused as a false guard.
        if matches!(operator, BinaryOperator::Equal | BinaryOperator::NotEqual)
            && (self.is_clause_predicate(binary.left) || self.is_clause_predicate(binary.right))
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
            let left = read_side(self, binary.left)?;
            let right = read_side(self, binary.right)?;
            return compare_conditions(id, left, right, operator);
        }
        let comparison = match operator {
            BinaryOperator::And => {
                // `a && f(x)` reads `f(x)` only where `a` holds, so a
                // precondition of a called machine on the right may be
                // taken from the left, as from an earlier `requires` clause.
                // The left side is read first and never relies on the right.
                let mut conjuncts = Vec::new();
                let mut left = self.clause(id, scope, binary.left)?;
                match &mut left {
                    Proposition::Conjunction(inner) => conjuncts.extend(std::mem::take(inner)),
                    _ => conjuncts.push(left),
                }
                let saved = self.enclosing_requires.len();
                self.enclosing_requires.extend(conjuncts.iter().cloned());
                let right = self.clause(id, scope, binary.right);
                self.enclosing_requires.truncate(saved);
                let mut right = right?;
                match &mut right {
                    Proposition::Conjunction(inner) => conjuncts.extend(std::mem::take(inner)),
                    _ => conjuncts.push(right),
                }
                // A data clause is published with its type, so it takes the
                // canonical order too. A conjunct that tests the case still
                // guards the conjuncts that project its payload wherever it
                // stands: substitution decides a connective by any one part
                // (`substitute_clause`).
                return canonical::conjunction(conjuncts, id);
            }
            BinaryOperator::Or => {
                return self.disjunctive_clause(id, scope, &[binary.left, binary.right]);
            }
            BinaryOperator::Equal
            | BinaryOperator::Less
            | BinaryOperator::LessOrEqual
            | BinaryOperator::Greater
            | BinaryOperator::GreaterOrEqual
            | BinaryOperator::NotEqual => operator,
            BinaryOperator::Add
            | BinaryOperator::Subtract
            | BinaryOperator::Multiply
            | BinaryOperator::Divide
            | BinaryOperator::Modulo
            | BinaryOperator::ShiftLeft
            | BinaryOperator::ShiftRight
            | BinaryOperator::BitwiseAnd
            | BinaryOperator::BitwiseOr
            | BinaryOperator::BitwiseXor => return unserved("arithmetic clause"),
            BinaryOperator::CaseMembership => return unserved("case membership"),
        };
        // A comparison with an `embed` or mathematical integer/rational
        // operation on either side (or two wholly anonymous exact rationals)
        // is between mathematical values, which no carrier bounds.
        if self.mathematical(binary.left)
            || self.mathematical(binary.right)
            || (self.wholly_anonymous(binary.left) && self.wholly_anonymous(binary.right))
        {
            *operands = self.mathematical_operator_operands();
            return self.mathematical_comparison(id, scope, comparison, binary.left, binary.right);
        }
        // `a != b` over data whose selected comparison is a user row is
        // `equals(@a, @b) == false`: the applied comparison over records
        // has no scalar term, so state its result as the Boolean the
        // comparison with a literal asks for, as a lone `a == b` states
        // `true`.
        if matches!(comparison, BinaryOperator::Equal | BinaryOperator::NotEqual)
            && let Some(proposition) =
                self.applied_boolean_comparison(id, scope, comparison, binary.left, binary.right)?
        {
            *operands = [self.operator_operand_reference(ValueType::plain(ScalarType::Boolean)); 2];
            return Ok(proposition);
        }
        // A wholly anonymous operand lands in its partner's type; an
        // operand that already has a type keeps it (numeric_values.md,
        // "Integer equality and order": "Already-typed operands retain their
        // types").
        let ((left, left_type), (right, right_type)) = if self.wholly_anonymous(binary.left) {
            let right = self
                .clause_term(id, scope, binary.right, ClauseUse::Scalar(None))?
                .scalar(id)?;
            (
                self.clause_term(id, scope, binary.left, ClauseUse::Scalar(right.1.scalar()))?
                    .scalar(id)?,
                right,
            )
        } else {
            let left = self.clause_term(id, scope, binary.left, ClauseUse::Scalar(None))?;
            if let ClauseTerm::Place(subject, left_type) = left {
                let right = self.clause_term(id, scope, binary.right, ClauseUse::Scalar(None))?;
                let ClauseTerm::Place(other, right_type) = right else {
                    return unserved("sum comparison needs two operands of the same type");
                };
                if !matches!(comparison, BinaryOperator::Equal | BinaryOperator::NotEqual)
                    || !self.intrinsic_enum_equality(
                        id,
                        Some(left_type),
                        Some(right_type),
                        SourceOrigin::of(typed.expression_table.source_span(expression)),
                    )?
                {
                    return unserved("sum comparison needs intrinsic tag equality");
                }
                *operands = [
                    self.operator_operand_reference(left_type),
                    self.operator_operand_reference(right_type),
                ];
                let ValueType::Record(record, ..) = left_type else {
                    return unserved("sum comparison lost its declared case roster");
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
            let left = left.scalar(id)?;
            let expected = if self.wholly_anonymous(binary.right) {
                left.1.scalar()
            } else {
                None
            };
            let right = self
                .clause_term(id, scope, binary.right, ClauseUse::Scalar(expected))?
                .scalar(id)?;
            (left, right)
        };
        *operands = [left_type, right_type].map(|operand| self.operator_operand_reference(operand));
        // Core policy comparisons have the same exact declared signatures
        // as executable comparisons. Plain cross-carrier comparisons keep
        // their separately specified mathematical-value relation below.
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
                (
                    self.wholly_anonymous(binary.left),
                    self.wholly_anonymous(binary.right),
                ),
                None,
                (
                    SourceOrigin::of(typed.expression_table.source_span(binary.left)),
                    SourceOrigin::of(typed.expression_table.source_span(binary.right)),
                ),
            )?;
        }
        let left_type = self.clause_operand_type(id, left_type)?;
        let right_type = self.clause_operand_type(id, right_type)?;
        // Integers of different types compare by their exact values ("The
        // operands may differ in width, signedness, or both"), which is the
        // comparison of their embeddings: `characters <= 4096u64` with an
        // `i32` formal is `embed(characters) <= 4096`.
        if left_type != right_type
            && let (Some(_), Some(_)) = (left_type.as_integer(), right_type.as_integer())
        {
            let embedded = |term| {
                IntegerMathTerm::embed(term).ok_or_else(|| {
                    refuse_at(
                        id,
                        Unserved::Contract("embed of a value that is not an integer"),
                    )
                })
            };
            return mathematical_relation(comparison, embedded(left)?, embedded(right)?, id);
        }
        if left_type != right_type {
            return Err(refuse_at(
                id,
                Unserved::Typing("clause operand types differ"),
            ));
        }
        if matches!(left_type, ScalarType::IeeeFloat(_)) {
            return unserved("IEEE comparison without its selected declaration");
        }
        let ordered = matches!(left_type, ScalarType::Integer(_));
        match comparison {
            BinaryOperator::Equal => canonical::equal(left, right, id),
            // Booleans have no order to split a disequality on. `a != b` is
            // the clause `!(a == b)`, read as the negation above reads it.
            BinaryOperator::NotEqual if !ordered => Ok(Proposition::Implication {
                premise: Box::new(canonical::equal(left, right, id)?),
                conclusion: Box::new(Proposition::Falsehood),
            }),
            _ if !ordered => unserved("ordering of Booleans"),
            BinaryOperator::Less => Ok(Proposition::LessThan(left, right)),
            BinaryOperator::LessOrEqual => Ok(Proposition::LessOrEqual(left, right)),
            BinaryOperator::Greater => Ok(Proposition::LessThan(right, left)),
            BinaryOperator::GreaterOrEqual => Ok(Proposition::LessOrEqual(right, left)),
            // There is no negated proposition. An integer `a != b` is the
            // disjunction the kernel denotes a false integer equality by
            // (`predicate_denotation`: `a < b or b < a`), so a requirement
            // and a guard of the same disequality state the same fact.
            BinaryOperator::NotEqual => canonical::disjunction(
                vec![
                    Proposition::LessThan(left.clone(), right.clone()),
                    Proposition::LessThan(right, left),
                ],
                id,
            ),
            _ => unserved("comparison"),
        }
    }
}
