/*
    Static alias selections enter the same type-use expansion as annotations.
    Projection retains the authored tuple without evaluating values or selecting
    code. The alias declaration and its receiving slots still own admission.
*/

use super::{Expansion, Identifier, SyntaxTrees, TypeReferenceHandle, TypeReferenceNode};
use crate::declarations::generic_data::{
    collect_expression_handles, collect_statement_expression_handles, visit_expression_type_inputs,
};
use diagnostics::Diagnostic;
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, StaticMachineArgument,
};
use syntax_trees::identifier::JoinedSyntaxPath;
use syntax_trees::statement::{StatementHandle, StatementNode};

impl Expansion<'_, '_> {
    pub(super) fn statement_static_operands(
        &mut self,
        syntax: &mut SyntaxTrees,
        statement: StatementHandle,
        bound: &[String],
    ) -> Result<(), Diagnostic> {
        let mut expressions = crate::tables::HandleSet::new();
        collect_statement_expression_handles(syntax, statement, &mut expressions);
        if let StatementNode::Transition(transition) = syntax.statements.statement(statement) {
            let transition = *transition;
            if !transition.patterns.is_empty()
                && syntax
                    .statements
                    .transition_patterns(transition.patterns)
                    .iter()
                    .any(|row| row.pattern.application_type.is_valid())
            {
                let patterns = syntax
                    .statements
                    .transition_patterns(transition.patterns)
                    .iter()
                    .map(|row| row.pattern)
                    .filter(|pattern| pattern.application_type.is_valid())
                    .collect::<Vec<_>>();
                for pattern in patterns {
                    self.reference(syntax, pattern.application_type, bound)?;
                    super::super::constructor_aliases::expand_pattern_head(
                        syntax,
                        self.selection,
                        &pattern,
                    );
                }
            }
            let selectors = syntax
                .statements
                .outcome_proof_selectors(transition.proof_selectors);
            if !selectors.is_empty() {
                let mut target_expressions = crate::tables::HandleSet::new();
                let mut target_bound = Vec::with_capacity(bound.len() + selectors.len());
                target_bound.extend_from_slice(bound);
                target_bound.extend(
                    selectors
                        .iter()
                        .map(|selector| selector.binding.as_str(syntax).to_owned()),
                );
                for target in transition.targets() {
                    if let Some(value) = syntax.statements.transition_target(target).expression() {
                        collect_expression_handles(syntax, value, &mut target_expressions);
                    }
                }
                expressions.retain(|expression| !target_expressions.contains(expression));
                self.static_expression_inputs(syntax, target_expressions, &target_bound)?;
            }
        }
        self.static_expression_inputs(syntax, expressions, bound)
    }

    pub(super) fn expression_static_operands(
        &mut self,
        syntax: &mut SyntaxTrees,
        expression: ExpressionHandle,
        bound: &[String],
    ) -> Result<(), Diagnostic> {
        let mut expressions = crate::tables::HandleSet::new();
        collect_expression_handles(syntax, expression, &mut expressions);
        self.static_expression_inputs(syntax, expressions, bound)
    }

    fn static_expression_inputs(
        &mut self,
        syntax: &mut SyntaxTrees,
        expressions: crate::tables::HandleSet<ExpressionNode>,
        bound: &[String],
    ) -> Result<(), Diagnostic> {
        if expressions.is_empty() {
            return Ok(());
        }
        let proof_scopes = proof_bindings(syntax, &expressions);
        // An applied case path may also be written as a value. Preserve the path
        // when the enclosing call will describe its declaration and application.
        let declaration_operands = expressions
            .iter()
            .filter_map(|expression| {
                let ExpressionNode::Call(call) = syntax.expressions.expression(*expression) else {
                    return None;
                };
                let [operand] = syntax.expressions.expression_handles(call.arguments) else {
                    return None;
                };
                (call.target_is_static
                    && matches!(
                        syntax.expressions.expression(*operand),
                        ExpressionNode::Name {
                            application: Some(_),
                            ..
                        }
                    )
                    && self.selection.describes_declaration(syntax, call.callee))
                .then_some(*operand)
            })
            .collect::<crate::tables::HandleSet<ExpressionNode>>();
        let mut expressions = expressions.into_iter().collect::<Vec<_>>();
        if expressions.len() > 1
            && !expressions
                .is_sorted_by_key(|expression| (expression.arena_index(), expression.generation()))
        {
            expressions.sort_unstable_by_key(|expression| {
                (expression.arena_index(), expression.generation())
            });
        }
        let mut references = Vec::new();
        let mut scoped_bound = Vec::new();
        for expression in expressions {
            let bound = if !proof_scopes.is_empty()
                && let Some(proofs) = proof_scopes.get(&expression)
            {
                scoped_bound.clear();
                scoped_bound.reserve(bound.len() + proofs.len());
                scoped_bound.extend_from_slice(bound);
                scoped_bound.extend(proofs.iter().cloned());
                scoped_bound.as_slice()
            } else {
                bound
            };
            if declaration_operands.is_empty() || !declaration_operands.contains(&expression) {
                self.applied_case_value(syntax, expression, bound)?;
            }
            let equal_operands = match syntax.expressions.expression(expression) {
                ExpressionNode::Binary(binary)
                    if matches!(
                        binary.operator,
                        BinaryOperator::Equal | BinaryOperator::NotEqual
                    ) =>
                {
                    Some((binary.left, binary.right))
                }
                _ => None,
            };
            if let Some((left, right)) = equal_operands {
                self.predicate_type_operand(syntax, left, bound)?;
                self.predicate_type_operand(syntax, right, bound)?;
            }
            if let ExpressionNode::Call(call) = syntax.expressions.expression(expression)
                && !call.machine_arguments.is_empty()
            {
                if call
                    .machine_arguments
                    .iter()
                    .all(|argument| argument.type_reference.is_valid())
                {
                    references.clear();
                    references.extend(
                        call.machine_arguments
                            .iter()
                            .map(|argument| argument.type_reference),
                    );
                    for &reference in &references {
                        self.reference(syntax, reference, bound)?;
                    }
                } else {
                    let mut call = call.clone();
                    if self.static_arguments_tracked(syntax, &mut call.machine_arguments, bound)? {
                        syntax
                            .expressions
                            .replace_expression(expression, ExpressionNode::Call(call));
                    }
                }
            }
            references.clear();
            visit_expression_type_inputs(syntax, expression, &mut |reference| {
                references.push(reference)
            });
            for &reference in &references {
                self.reference(syntax, reference, bound)?;
            }
            if let ExpressionNode::Match(dispatch) = syntax.expressions.expression(expression)
                && !dispatch.arms.is_empty()
                && syntax
                    .expressions
                    .match_arms(dispatch.arms)
                    .iter()
                    .flat_map(|arm| syntax.expressions.match_patterns(arm.patterns))
                    .any(|component| {
                        matches!(
                            component,
                            syntax_trees::expression::MatchPattern::Destructure(pattern)
                                if pattern.application_type.is_valid()
                        )
                    })
            {
                let patterns = syntax
                    .expressions
                    .match_arms(dispatch.arms)
                    .iter()
                    .flat_map(|arm| syntax.expressions.match_patterns(arm.patterns))
                    .filter_map(|&component| match component {
                        syntax_trees::expression::MatchPattern::Destructure(pattern)
                            if pattern.application_type.is_valid() =>
                        {
                            Some(pattern)
                        }
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                for pattern in patterns {
                    super::super::constructor_aliases::expand_pattern_head(
                        syntax,
                        self.selection,
                        &pattern,
                    );
                }
            }
            if let ExpressionNode::StructLiteral(literal) =
                syntax.expressions.expression(expression)
                && let Some(name) = super::super::constructor_aliases::expanded_literal_name(
                    syntax,
                    self.selection,
                    literal,
                )
            {
                let mut literal = literal.clone();
                literal.constructor_name = name;
                syntax
                    .expressions
                    .replace_expression(expression, ExpressionNode::StructLiteral(literal));
            }
        }
        Ok(())
    }

    /// A fully selected payload-free variant denotes a value even without braces.
    /// Keep the same carrier and declaration selection as an empty literal.
    fn applied_case_value(
        &mut self,
        syntax: &mut SyntaxTrees,
        expression: ExpressionHandle,
        bound: &[String],
    ) -> Result<(), Diagnostic> {
        let Some(path) = syntax.expressions.applied_name(expression) else {
            return Ok(());
        };
        if !path
            .application
            .as_ref()
            .is_some_and(|app| app.member.is_valid())
            || path.path.first().is_none_or(|root| {
                let root_str = root.as_str(syntax);
                bound.iter().any(|name| name == root_str)
            })
        {
            return Ok(());
        }
        let Some(name) = path.selected_name(syntax) else {
            return Ok(());
        };
        let selection = self.selection;
        let payload_free = |syntax: &SyntaxTrees, name: &Identifier| {
            selection
                .qualified_payload_free_case(syntax, name)
                .ok()
                .flatten()
                .is_some()
        };
        let direct = payload_free(syntax, &name);
        if !direct {
            let Some((prefix, _)) = name.as_str(syntax).rsplit_once("::") else {
                return Ok(());
            };
            let prefix = Identifier::new(prefix, name.source_span());
            if self.selection.type_alias_source(syntax, &prefix).is_none() {
                return Ok(());
            }
        }
        // Alias expansion can rewrite existing argument nodes. Commit those
        // changes only when the selected member actually denotes a case value.
        let mut through_alias = if direct {
            None
        } else {
            syntax.share_pages();
            Some(syntax.clone())
        };
        let formed = through_alias.as_mut().unwrap_or(syntax);
        let reference = formed
            .type_references
            .insert(TypeReferenceNode::ConstructorCarrier(Box::new(path)));
        let mut literal = syntax_trees::expression::TableStructLiteral {
            constructor_name: name,
            fields: Default::default(),
            application_type: reference,
            zero_omitted_fields: false,
        };
        if !direct {
            self.reference(formed, reference, bound)?;
            let expanded = super::super::constructor_aliases::expanded_literal_name(
                formed,
                self.selection,
                &literal,
            );
            let Some(case) = expanded.filter(|case| payload_free(formed, case)) else {
                return Ok(());
            };
            literal.constructor_name = case;
        }
        formed
            .expressions
            .replace_expression(expression, ExpressionNode::StructLiteral(literal));
        if let Some(formed) = through_alias {
            *syntax = formed;
        }
        Ok(())
    }

    /*
        A selected alias in a type comparison takes the ordinary source-use
        expansion, retaining its original application and formation obligations.
        Lexical binders remain values/types in their own scope, never aliases
        selected merely because a declaration has the same spelling.
    */
    fn predicate_type_operand(
        &mut self,
        syntax: &mut SyntaxTrees,
        expression: ExpressionHandle,
        bound: &[String],
    ) -> Result<(), Diagnostic> {
        if !self.selection.has_aliases() {
            return Ok(());
        }
        enum Action {
            Name(
                arena::HandleSpan<Identifier>,
                Option<Box<syntax_trees::expression::StaticSymbolApplication>>,
            ),
            Recurse(ExpressionHandle),
            None,
        }
        let action = match syntax.expressions.expression(expression) {
            ExpressionNode::Name {
                members,
                application,
            } => {
                let members_slice = syntax.expressions.identifier_path_members(*members);
                if members_slice.is_empty() {
                    return Ok(());
                }
                let name = borrowed_path_name(syntax, members_slice)?;
                let name_str = name.as_str(syntax);
                if bound.iter().any(|parameter| parameter == name_str)
                    || self.selection.type_alias_source(syntax, &name).is_none()
                {
                    return Ok(());
                }
                Action::Name(*members, application.clone())
            }
            ExpressionNode::Borrow(borrow) => Action::Recurse(borrow.target),
            ExpressionNode::ArrayLiteral(elements) => {
                if let [element] = syntax.expressions.expression_handles(*elements) {
                    Action::Recurse(*element)
                } else {
                    Action::None
                }
            }
            ExpressionNode::Indexed(indexed)
                if matches!(
                    syntax.expressions.expression(indexed.index),
                    ExpressionNode::Range(_)
                ) =>
            {
                Action::Recurse(indexed.collection)
            }
            _ => Action::None,
        };
        match action {
            Action::Name(members, path_application) => {
                let path = syntax.expressions.identifier_path_members(members).to_vec();
                let argument = StaticMachineArgument {
                    path: path.into_boxed_slice(),
                    application: path_application,
                    ..Default::default()
                };
                let reference = argument_reference(syntax, &argument)?;
                self.reference(syntax, reference, bound)?;
                syntax
                    .expressions
                    .replace_expression(expression, ExpressionNode::TypeExpression(reference));
            }
            Action::Recurse(target) => {
                self.predicate_type_operand(syntax, target, bound)?;
            }
            Action::None => {}
        }
        Ok(())
    }

    pub(super) fn retain_contract_bindings(
        syntax: &SyntaxTrees,
        contracts: arena::HandleSpan<syntax_trees::item::CapabilityContract>,
        bound: &mut Vec<String>,
    ) {
        if contracts.is_empty() {
            return;
        }
        bound.extend(
            syntax
                .items
                .capability_contracts(contracts)
                .iter()
                .filter_map(|contract| contract.binding.as_ref())
                .map(|binding| binding.as_str(syntax).to_owned()),
        );
    }

    pub(super) fn retain_opening_names(
        syntax: &SyntaxTrees,
        mut reference: TypeReferenceHandle,
        bound: &mut Vec<String>,
    ) {
        while reference.is_valid() {
            match syntax.type_references.type_reference(reference) {
                TypeReferenceNode::Reference { referee, .. } => reference = *referee,
                TypeReferenceNode::Constrained { base_type, .. } => reference = *base_type,
                TypeReferenceNode::Generic { arguments, .. } => {
                    bound.extend(
                        syntax
                            .type_references
                            .type_reference_handles(*arguments)
                            .iter()
                            .filter_map(|handle| {
                                match syntax.type_references.type_reference(*handle) {
                                    TypeReferenceNode::SomeOpening(name) => {
                                        Some(name.as_str(syntax).to_owned())
                                    }
                                    _ => None,
                                }
                            }),
                    );
                    return;
                }
                _ => return,
            }
        }
    }

    pub(super) fn retain_statement_bindings(
        syntax: &SyntaxTrees,
        statement: StatementHandle,
        bound: &mut Vec<String>,
    ) {
        match syntax.statements.statement(statement) {
            StatementNode::LocalData(local) => {
                bound.push(local.name.as_str(syntax).to_owned());
                Self::retain_opening_names(syntax, local.type_reference, bound);
            }
            StatementNode::ProofOutputBindingStatement(output) => bound.extend(
                output
                    .bindings
                    .iter()
                    .map(|selector| selector.binding.as_str(syntax).to_owned()),
            ),
            _ => {}
        }
    }

    pub(super) fn contract_static_operands(
        &mut self,
        syntax: &mut SyntaxTrees,
        contracts: arena::HandleSpan<syntax_trees::item::CapabilityContract>,
        bound: &[String],
    ) -> Result<(), Diagnostic> {
        if contracts.is_empty() {
            return Ok(());
        }
        for contract_index in 0..contracts.count() as usize {
            let facts_span = syntax.items.capability_contracts(contracts)[contract_index].facts;
            if facts_span.is_empty() {
                continue;
            }
            for fact_index in 0..facts_span.count() as usize {
                match syntax.items.proof_facts(facts_span)[fact_index] {
                    syntax_trees::item::ProofFact::Expression(expression) => {
                        self.expression_static_operands(syntax, expression, bound)?;
                    }
                    syntax_trees::item::ProofFact::Membership(membership) => {
                        let value = membership.value;
                        let domain_arguments = membership.domain_arguments;
                        self.expression_static_operands(syntax, value, bound)?;
                        for arg_index in 0..domain_arguments.count() as usize {
                            let reference = syntax
                                .type_references
                                .type_reference_handles(domain_arguments)[arg_index];
                            self.reference(syntax, reference, bound)?;
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn static_arguments(
        &mut self,
        syntax: &mut SyntaxTrees,
        arguments: &mut [StaticMachineArgument],
        bound: &[String],
    ) -> Result<(), Diagnostic> {
        self.static_arguments_tracked(syntax, arguments, bound)?;
        Ok(())
    }

    fn static_arguments_tracked(
        &mut self,
        syntax: &mut SyntaxTrees,
        arguments: &mut [StaticMachineArgument],
        bound: &[String],
    ) -> Result<bool, Diagnostic> {
        let mut changed = false;
        for argument in arguments {
            if argument.type_reference.is_valid() {
                self.reference(syntax, argument.type_reference, bound)?;
                continue;
            }
            if let Some(application) = &mut argument.application {
                changed |=
                    self.static_arguments_tracked(syntax, &mut application.arguments, bound)?;
                if application.member.is_valid() {
                    let mut member = syntax
                        .expressions
                        .static_member(application.member)
                        .ok_or_else(|| {
                            Diagnostic::error(
                                "static alias operand has no retained qualified member",
                            )
                            .with_refusal_kind(
                                diagnostics::ResolutionRefusalKind::TypeAliasExpansionInvalid,
                            )
                        })?
                        .clone();
                    if self.static_arguments_tracked(
                        syntax,
                        std::slice::from_mut(&mut member),
                        bound,
                    )? {
                        let target = syntax
                            .expressions
                            .static_member_mut(application.member)
                            .ok_or_else(|| {
                                Diagnostic::error("static alias operand lost its qualified member")
                                    .with_refusal_kind(
                                    diagnostics::ResolutionRefusalKind::TypeAliasExpansionInvalid,
                                )
                            })?;
                        *target = member;
                    }
                    continue;
                }
            }
            if argument.path.is_empty() {
                continue;
            }
            let name = borrowed_path_name(syntax, &argument.path)?;
            let name_str = name.as_str(syntax);
            if bound.iter().any(|parameter| parameter == name_str)
                || self.selection.type_alias_source(syntax, &name).is_none()
            {
                continue;
            }
            let reference = argument_reference(syntax, argument)?;
            self.reference(syntax, reference, bound)?;
            *argument = StaticMachineArgument {
                type_reference: reference,
                ..Default::default()
            };
            changed = true;
        }
        Ok(changed)
    }
}

/*
    Transport a supplied operand into ordinary type-application syntax. The
    receiving telescope decides Type/Const/Value/Machine/Implementation roles;
    this projection neither normalizes its value nor expands a code selection.
*/
fn argument_reference(
    syntax: &mut SyntaxTrees,
    argument: &StaticMachineArgument,
) -> Result<TypeReferenceHandle, Diagnostic> {
    if argument.type_reference.is_valid() {
        return Ok(argument.type_reference);
    }
    if let Some(literal) = &argument.const_literal {
        let expression = syntax
            .expressions
            .insert(ExpressionNode::Integer(literal.clone()));
        return Ok(syntax
            .type_references
            .insert(TypeReferenceNode::ConstExpression(expression)));
    }
    if let Some(projection) = &argument.evidence_projection {
        let term_span = projection.term.source_span();
        let member_span = projection.member.source_span();
        if term_span.source_id != member_span.source_id {
            return Err(
                Diagnostic::error("static alias projection mixes supplying sources")
                    .with_source_span(term_span)
                    .with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::TypeAliasExpansionInvalid,
                    ),
            );
        }
        let head = syntax
            .expressions
            .append_identifier_path_member(projection.term.clone());
        let receiver = syntax.expressions.insert(ExpressionNode::Name {
            members: arena::HandleSpan::from_parts(head, 1),
            application: None,
        });
        syntax.expressions.set_source_span(receiver, term_span);
        let expression = syntax.expressions.insert(ExpressionNode::Member(
            syntax_trees::expression::TableMemberExpression {
                receiver,
                access_source_span: source_text::SourceSpan::new(
                    term_span.source_id,
                    source_text::Span::new(term_span.span.end, member_span.span.end),
                ),
                qualifier: None,
                member: projection.member.clone(),
                position: None,
                case_variant: None,
            },
        ));
        syntax.expressions.set_source_span(
            expression,
            source_text::SourceSpan::new(
                term_span.source_id,
                source_text::Span::new(term_span.span.start, member_span.span.end),
            ),
        );
        return Ok(syntax
            .type_references
            .insert(TypeReferenceNode::ConstExpression(expression)));
    }
    let first = argument.path.first().ok_or_else(|| {
        Diagnostic::error("static alias argument has no retained operand")
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::TypeAliasExpansionInvalid)
    })?;
    let name = borrowed_path_name(syntax, &argument.path)?.into_owned();
    let node = if let Some(application) = &argument.application {
        if application.member.is_valid() {
            return Err(Diagnostic::error("qualified static member requires its exact applied owner before type materialization")
                .with_source_span(first.source_span())
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::TypeAliasExpansionInvalid));
        }
        let arguments = application
            .arguments
            .iter()
            .map(|argument| argument_reference(syntax, argument))
            .collect::<Result<Vec<_>, _>>()?;
        TypeReferenceNode::Generic {
            base_name: name,
            lifetime_arguments: application.lifetime_arguments.to_vec(),
            arguments: syntax
                .type_references
                .insert_type_reference_handles(arguments),
        }
    } else {
        TypeReferenceNode::Named(name)
    };
    Ok(syntax.type_references.insert(node))
}

fn borrowed_path_name<'a>(
    syntax: &SyntaxTrees,
    path: &'a [Identifier],
) -> Result<std::borrow::Cow<'a, Identifier>, Diagnostic> {
    let first = &path[0];
    if path.len() == 1 {
        return Ok(std::borrow::Cow::Borrowed(first));
    }
    let mut span = first.source_span();
    for member in &path[1..] {
        let member_span = member.source_span();
        if member_span.source_id != span.source_id {
            return Err(
                Diagnostic::error("static alias path mixes supplying sources")
                    .with_source_span(span)
                    .with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::TypeAliasExpansionInvalid,
                    ),
            );
        }
        span.span.end = member_span.span.end;
    }
    Ok(std::borrow::Cow::Owned(Identifier::new(
        path.joined_path_in(syntax),
        span,
    )))
}

/*
    Proof selectors own only their guard and result expression subtrees. Both
    alias selection and alias-formal substitution must respect that lexical scope.
*/
pub(super) fn proof_bindings(
    syntax: &SyntaxTrees,
    expressions: &crate::tables::HandleSet<ExpressionNode>,
) -> crate::tables::HandleMap<ExpressionNode, Vec<String>> {
    let mut proof_scopes: crate::tables::HandleMap<ExpressionNode, Vec<String>> =
        crate::tables::HandleMap::new();
    for &expression in expressions {
        if let ExpressionNode::Match(dispatch) = syntax.expressions.expression(expression) {
            for arm in syntax.expressions.match_arms(dispatch.arms) {
                for component in syntax.expressions.match_patterns(arm.patterns) {
                    let syntax_trees::expression::MatchPattern::Destructure(pattern) = component
                    else {
                        continue;
                    };
                    let selectors = syntax
                        .statements
                        .outcome_proof_selectors(pattern.proof_selectors);
                    if selectors.is_empty() {
                        continue;
                    }
                    let mut scoped = crate::tables::HandleSet::new();
                    collect_expression_handles(syntax, arm.value, &mut scoped);
                    collect_expression_handles(syntax, arm.guard, &mut scoped);
                    for expression in scoped {
                        proof_scopes.entry_or_default(expression).extend(
                            selectors
                                .iter()
                                .map(|selector| selector.binding.as_str(syntax).to_owned()),
                        );
                    }
                }
            }
        }
    }
    proof_scopes
}
