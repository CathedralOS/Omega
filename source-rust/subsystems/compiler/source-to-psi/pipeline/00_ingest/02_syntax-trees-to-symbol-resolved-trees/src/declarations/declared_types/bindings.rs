//! Occurrence-specific substitutions for one transparent alias application.
use super::{
    Diagnostic, Identifier, SignatureInputs, SourceSpan, SyntaxTrees, TypeAliasDefinition,
    TypeParameterKind, TypeReferenceHandle, TypeReferenceNode,
};
use crate::declarations::generic_data::{collect_expression_handles, visit_expression_type_inputs};
use arena::HandleSpan;
use syntax_trees::expression::{ExpressionHandle, ExpressionNode, StaticMachineArgument};

pub(super) struct Expansion {
    pub(super) expanded: TypeReferenceHandle,
    pub(super) supplied_copies: Vec<TypeReferenceHandle>,
    pub(super) declaration_references: Vec<SourceSpan>,
}

pub(super) fn instantiate(
    syntax: &mut SyntaxTrees,
    forest: &SyntaxTrees,
    alias: &TypeAliasDefinition,
    arguments: &[TypeReferenceHandle],
    lifetimes: &[Identifier],
    application: SourceSpan,
) -> Result<Expansion, Diagnostic> {
    let bindings = Bindings::collect(forest, alias, arguments, lifetimes);
    // lifetimes.md: named applications "use binders declared in the
    // lexical owner. Duplicate binders and undeclared tags reject."
    // The alias is the lexical owner of every lifetime its expansion
    // writes. A tag it does not declare is rejected here, before
    // substitution copies the spelling into the use site, where the
    // receiving declaration's own binders would otherwise answer it.
    if let Some(tag) = bindings.undeclared_lifetimes.first() {
        return Err(Diagnostic::error(format!(
            "type alias `{}` names the lifetime `'{}`, which it does not declare: \
                     undeclared lifetime tags reject",
            alias.name.as_str(forest),
            tag.as_str(forest).trim_start_matches('\''),
        ))
        .with_source_span(tag.source_span())
        .with_refusal_kind(diagnostics::ResolutionRefusalKind::TypeAliasExpansionInvalid));
    }
    if let Some(operand) = bindings.unresolved.first() {
        return Err(Diagnostic::error("transparent alias expansion cannot yet retain the declaration and supplying scopes of this expression operand")
            .with_source_span(forest.expressions.source_span(*operand))
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::TypeAliasExpansionInvalid));
    }
    let supplied_expressions = supplied_expressions(syntax, arguments, &bindings.uses)
        .map_err(|diagnostic| diagnostic.with_source_span(application))?;
    let (expanded, supplied_copies) = syntax.instantiate_type_reference_from(
        forest,
        alias.authored_expansion,
        &bindings.types,
        &supplied_expressions,
        &bindings.lifetime_uses,
        &bindings.static_name_uses,
    );
    Ok(Expansion {
        expanded,
        supplied_copies,
        declaration_references: bindings.declaration_references,
    })
}

struct Bindings<'a> {
    templates: &'a SyntaxTrees,
    alias: &'a TypeAliasDefinition,
    arguments: &'a [TypeReferenceHandle],
    lifetimes: &'a [Identifier],
    types: Vec<(TypeReferenceHandle, TypeReferenceHandle)>,
    uses: Vec<(ExpressionHandle, usize)>,
    lifetime_uses: Vec<(SourceSpan, String, Identifier)>,
    static_name_uses: Vec<(SourceSpan, String, TypeReferenceHandle)>,
    declaration_references: Vec<SourceSpan>,
    unresolved: Vec<ExpressionHandle>,
    undeclared_lifetimes: Vec<Identifier>,
}

impl<'a> Bindings<'a> {
    fn collect(
        templates: &'a SyntaxTrees,
        alias: &'a TypeAliasDefinition,
        arguments: &'a [TypeReferenceHandle],
        lifetimes: &'a [Identifier],
    ) -> Self {
        let mut bindings = Self {
            templates,
            alias,
            arguments,
            lifetimes,
            types: Vec::new(),
            uses: Vec::new(),
            lifetime_uses: Vec::new(),
            static_name_uses: Vec::new(),
            declaration_references: Vec::new(),
            unresolved: Vec::new(),
            undeclared_lifetimes: Vec::new(),
        };
        bindings.reference(alias.authored_expansion, None);
        bindings
    }

    fn lifetime(&mut self, name: &Identifier, callable_scope: Option<(&SignatureInputs, usize)>) {
        let templates = self.templates;
        let name_str = name.as_str(templates);
        if callable_scope.is_some_and(|(inputs, scope)| inputs.hides_lifetime(scope, name_str)) {
            return;
        }
        if let Some(position) = self
            .alias
            .lifetime_parameters
            .iter()
            .position(|parameter| parameter.as_str(templates) == name_str)
        {
            self.lifetime_uses.push((
                name.source_span(),
                name_str.to_owned(),
                self.lifetimes[position].clone(),
            ));
        } else {
            self.undeclared_lifetimes.push(name.clone());
        }
    }

    fn static_operand(
        &mut self,
        part: &StaticMachineArgument,
        operand: bool,
        proof_bindings: &[String],
        callable_scope: Option<(&SignatureInputs, usize)>,
        children: &mut Vec<TypeReferenceHandle>,
    ) {
        let templates = self.templates;
        let mut pending = vec![(part, operand)];
        while let Some((part, operand)) = pending.pop() {
            if part.type_reference.is_valid() {
                children.push(part.type_reference);
            } else if operand
                && part.application.is_none()
                && part.evidence_projection.is_none()
                && !self.alias.type_parameters.is_empty()
                && let [name] = part.path.as_ref()
            {
                let name_str = name.as_str(templates);
                if !proof_bindings.iter().any(|proof| proof == name_str)
                    && !callable_scope
                        .is_some_and(|(inputs, scope)| inputs.hides_type(scope, name_str))
                    && let Some(position) = templates
                        .items
                        .type_parameters(self.alias.type_parameters)
                        .iter()
                        .position(|parameter| parameter.name.as_str(templates) == name_str)
                {
                    self.static_name_uses.push((
                        name.source_span(),
                        name_str.to_owned(),
                        self.arguments[position],
                    ));
                }
            }
            if let Some(application) = &part.application {
                for region in &application.lifetime_arguments {
                    self.lifetime(region, callable_scope);
                }
                pending.extend(
                    application
                        .arguments
                        .iter()
                        .map(|argument| (argument, true)),
                );
                if let Some(member) = templates.expressions.static_member(application.member) {
                    pending.push((member, false));
                }
            }
        }
    }

    fn expression(
        &mut self,
        root: ExpressionHandle,
        callable_scope: Option<(&SignatureInputs, usize)>,
    ) -> Vec<TypeReferenceHandle> {
        let templates = self.templates;
        let mut expressions = crate::tables::HandleSet::new();
        collect_expression_handles(templates, root, &mut expressions);
        if expressions.is_empty() {
            return Vec::new();
        }
        let proofs = super::static_operands::proof_bindings(templates, &expressions);
        let mut expressions = expressions.into_iter().collect::<Vec<_>>();
        if expressions.len() > 1
            && !expressions.is_sorted_by_key(|handle| (handle.arena_index(), handle.generation()))
        {
            expressions.sort_unstable_by_key(|handle| (handle.arena_index(), handle.generation()));
        }
        let parameters = templates.items.type_parameters(self.alias.type_parameters);
        let mut children = Vec::new();
        for expression in expressions {
            let node = templates.expressions.expression(expression);
            let proof_bindings = if proofs.is_empty() {
                &[]
            } else {
                proofs
                    .get(&expression)
                    .map(Vec::as_slice)
                    .unwrap_or_default()
            };
            if let ExpressionNode::Call(call) = node {
                for argument in &call.machine_arguments {
                    self.static_operand(
                        argument,
                        true,
                        proof_bindings,
                        callable_scope,
                        &mut children,
                    );
                }
            } else {
                visit_expression_type_inputs(templates, expression, &mut |reference| {
                    children.push(reference)
                });
            }
            let path = match node {
                ExpressionNode::Name {
                    members,
                    application: None,
                } => *members,
                ExpressionNode::Call(call)
                    if call.target_is_static
                        && call.callee.is_valid()
                        && call.evidence_arguments.is_empty() =>
                {
                    let ExpressionNode::Name {
                        members,
                        application: None,
                    } = templates.expressions.expression(call.callee)
                    else {
                        self.unresolved.push(expression);
                        continue;
                    };
                    *members
                }
                ExpressionNode::Name { .. } | ExpressionNode::Call(_) => {
                    self.unresolved.push(expression);
                    continue;
                }
                _ => continue,
            };
            let members = templates.expressions.identifier_path_members(path);
            let Some(head) = members.first() else {
                self.unresolved.push(expression);
                continue;
            };
            let name = head.as_str(templates);
            let proof = proof_bindings.iter().any(|binding| binding == name);
            if callable_scope.is_some_and(|(inputs, scope)| {
                proof || name == "result" || inputs.hides_value(scope, name)
            }) {
                continue;
            }
            if let Some(position) = parameters
                .iter()
                .position(|parameter| parameter.name.as_str(templates) == name)
            {
                if !proof
                    && members.len() == 1
                    && matches!(node, ExpressionNode::Name { .. })
                    && matches!(parameters[position].kind, TypeParameterKind::Const { .. })
                {
                    self.uses.push((expression, position));
                } else {
                    self.unresolved.push(expression);
                }
            } else if proof {
                self.unresolved.push(expression);
            } else {
                // The call or name was written in the alias. Selecting it in that
                // source scope leaves ordinary resolution and evaluation in charge
                // of visibility, argument contracts and whether it denotes a value.
                self.declaration_references
                    .push(templates.expressions.source_span(expression));
            }
        }
        children
    }

    fn reference(
        &mut self,
        reference: TypeReferenceHandle,
        callable_scope: Option<(&SignatureInputs, usize)>,
    ) {
        let templates = self.templates;
        for application in templates.type_references.type_alias_applications(reference) {
            self.reference(application.application, callable_scope);
        }
        match templates.type_references.type_reference(reference) {
            TypeReferenceNode::Named(name) => {
                if !self.alias.type_parameters.is_empty() {
                    let name_str = name.as_str(templates);
                    if !callable_scope
                        .is_some_and(|(inputs, scope)| inputs.hides_type(scope, name_str))
                        && let Some(position) = templates
                            .items
                            .type_parameters(self.alias.type_parameters)
                            .iter()
                            .position(|parameter| parameter.name.as_str(templates) == name_str)
                    {
                        self.types.push((reference, self.arguments[position]));
                    }
                }
            }
            TypeReferenceNode::Reference {
                referee,
                lifetime: region,
                ..
            } => {
                if let Some(region) = region {
                    self.lifetime(region, callable_scope);
                }
                self.reference(*referee, callable_scope);
            }
            TypeReferenceNode::Generic {
                lifetime_arguments,
                arguments,
                ..
            } => {
                for region in lifetime_arguments {
                    self.lifetime(region, callable_scope);
                }
                for &child in templates.type_references.type_reference_handles(*arguments) {
                    self.reference(child, callable_scope);
                }
            }
            TypeReferenceNode::StaticSelection(path) => {
                let mut children = Vec::new();
                self.static_operand(path, false, &[], callable_scope, &mut children);
                for child in children {
                    self.reference(child, callable_scope);
                }
            }
            TypeReferenceNode::ConstExpression(expression) => {
                for child in self.expression(*expression, callable_scope) {
                    self.reference(child, callable_scope);
                }
            }
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                self.reference(*base_type, callable_scope);
                for constraint in templates.type_references.constraints(*constraints) {
                    if let syntax_trees::types::TypeConstraintNode::Domain(domain) = constraint {
                        for &child in templates
                            .type_references
                            .type_reference_handles(domain.arguments)
                        {
                            self.reference(child, callable_scope);
                        }
                    }
                }
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                self.reference(*element_type, callable_scope);
                match length {
                    syntax_trees::types::FixedArrayLength::Expression(reference) => {
                        self.reference(*reference, callable_scope);
                    }
                    syntax_trees::types::FixedArrayLength::ConstParameter(name)
                        if !self.alias.type_parameters.is_empty() =>
                    {
                        let name_str = name.as_str(templates);
                        if !callable_scope
                            .is_some_and(|(inputs, scope)| inputs.hides_value(scope, name_str))
                            && let Some(position) = templates
                                .items
                                .type_parameters(self.alias.type_parameters)
                                .iter()
                                .position(|parameter| parameter.name.as_str(templates) == name_str)
                        {
                            self.static_name_uses.push((
                                name.source_span(),
                                name_str.to_owned(),
                                self.arguments[position],
                            ));
                        }
                    }
                    _ => {}
                }
            }
            TypeReferenceNode::Callable { signature } => {
                let inputs =
                    SignatureInputs::of(templates, templates.items.state_signature(*signature));
                for &(scope, child) in &inputs.types {
                    self.reference(child, Some((&inputs, scope)));
                }
                for &(scope, expression) in &inputs.expressions {
                    let prior_unresolved = self.unresolved.len();
                    let references = self.expression(expression, Some((&inputs, scope)));
                    // A fact may call a predicate or select a qualified declaration.
                    // Retain its authored scope for ordinary signature resolution.
                    for reference in self.unresolved.drain(prior_unresolved..) {
                        self.declaration_references
                            .push(templates.expressions.source_span(reference));
                    }
                    for child in references {
                        self.reference(child, Some((&inputs, scope)));
                    }
                }
            }
            TypeReferenceNode::Slice { element_type } => {
                self.reference(*element_type, callable_scope);
            }
            _ => {}
        }
    }
}
fn supplied_expressions(
    syntax: &mut SyntaxTrees,
    arguments: &[TypeReferenceHandle],
    uses: &[(ExpressionHandle, usize)],
) -> Result<Vec<(ExpressionHandle, ExpressionHandle)>, Diagnostic> {
    if uses.is_empty() {
        return Ok(Vec::new());
    }
    let mut actuals = vec![None; arguments.len()];
    let mut substitutions = Vec::with_capacity(uses.len());
    for &(source, position) in uses {
        let argument = arguments[position];
        let actual = if let Some(actual) = actuals[position] {
            actual
        } else {
            let owner = syntax
                .type_references
                .supplied_operand_owner(argument)
                .map_err(|reason| {
                    Diagnostic::error(reason).with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::TypeAliasExpansionInvalid,
                    )
                })?;
            if owner.is_valid() {
                return Err(Diagnostic::error(
                    "transparent alias RHS expression cannot yet preserve explicitly supplied declaration custody",
                )
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::TypeAliasExpansionInvalid));
            }
            let expression = match syntax.type_references.type_reference(argument) {
                TypeReferenceNode::ConstExpression(expression) => *expression,
                TypeReferenceNode::Named(name) => {
                    let span = name.source_span();
                    let members = name
                        .as_str(syntax)
                        .split("::")
                        .map(|member| Identifier::new(member, span))
                        .collect::<Vec<_>>();
                    let mut path = HandleSpan::empty();
                    for member in members {
                        syntax
                            .expressions
                            .append_identifier_path_member_to_span(&mut path, member);
                    }
                    let expression = syntax.expressions.insert(ExpressionNode::Name {
                        members: path,
                        application: None,
                    });
                    syntax.expressions.set_source_span(expression, span);
                    expression
                }
                _ => {
                    return Err(Diagnostic::error(
                        "transparent alias Const expression requires a value argument",
                    )
                    .with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::TypeAliasExpansionInvalid,
                    ));
                }
            };
            actuals[position] = Some(expression);
            expression
        };
        substitutions.push((source, actual));
    }
    Ok(substitutions)
}
