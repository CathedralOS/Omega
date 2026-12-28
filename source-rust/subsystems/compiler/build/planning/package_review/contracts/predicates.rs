// Fact and predicate projection for reviewed package contracts.
use super::*;

impl<'a> Scope<'a> {
    pub(super) fn fact(
        &self,
        declarations: &PackageDeclarations,
        fact: &ProofFact,
    ) -> Result<Fact, Vec<Diagnostic>> {
        let syntax = &declarations.syntax;
        let ast = &syntax.ast;
        match fact {
            ProofFact::Membership(membership) => {
                let (files, public_owner, owner_parameters, type_parameters) = match self.kind {
                    ScopeKind::Callable(
                        _,
                        _,
                        files,
                        public_owner,
                        owner_params,
                        type_params,
                        _,
                        _,
                    ) => (files, public_owner, owner_params, type_params),
                    ScopeKind::Domain(domain, files) => (
                        files,
                        domain.is_public.then_some(domain.name.as_str(ast)),
                        &[][..],
                        ast.items.type_parameters(domain.type_parameters),
                    ),
                    ScopeKind::Data(identity, data, _, files) => (
                        files,
                        data.is_public.then_some(identity.path.as_str()),
                        &[][..],
                        ast.items.type_parameters(data.type_parameters),
                    ),
                    ScopeKind::MathematicalDefinition(_, owner, files) => {
                        (files, Some(owner), &[][..], &[][..])
                    }
                };
                let is_bare_self = matches!(
                    ast.expressions.expression(membership.value),
                    ExpressionNode::Name { members, application: None }
                        if matches!(
                            ast.expressions.identifier_path_members(*members),
                            [ident] if ident.as_str(ast) == "self"
                        )
                );
                let (value, subject_type) = if matches!(self.kind, ScopeKind::Data(..))
                    && is_bare_self
                {
                    (Expression::DomainSubject, None)
                } else if matches!(
                    ast.expressions.expression(membership.value),
                    ExpressionNode::Call(_)
                ) {
                    let value = self.contract_argument(declarations, files, membership.value, 0)?;
                    let subject_type = syntax
                        .expression_type(membership.value)
                        .map(|ty| syntax.typed.type_pool.peel_references(ty));
                    (value, subject_type)
                } else {
                    let (value, reference) =
                        self.place_expression(declarations, membership.value)?;
                    let mut subject_base = reference;
                    for _ in 0..8 {
                        match ast.type_references.type_reference(subject_base) {
                            TypeReferenceNode::Constrained { base_type, .. } => {
                                subject_base = *base_type;
                            }
                            TypeReferenceNode::Reference { referee, .. } => {
                                subject_base = *referee;
                            }
                            TypeReferenceNode::FixedArray { .. }
                            | TypeReferenceNode::Slice { .. }
                            | TypeReferenceNode::Generic { .. }
                            | TypeReferenceNode::StaticSelection(_)
                            | TypeReferenceNode::ConstructorCarrier(_)
                            | TypeReferenceNode::Callable { .. }
                            | TypeReferenceNode::ConstExpression(_)
                            | TypeReferenceNode::Named(_)
                            | TypeReferenceNode::SomeOpening(_)
                            | TypeReferenceNode::Unit => break,
                        }
                    }
                    let subject_type = syntax
                        .type_reference_type(subject_base)
                        .or_else(|| syntax.type_reference_type(reference))
                        .map(|ty| syntax.typed.type_pool.peel_references(ty))
                        .ok_or_else(|| unavailable("the exact predicate membership"))?;
                    (value, Some(subject_type))
                };
                let domain_idents = ast.items.identifier_path_members(membership.domain);
                let last_ident = domain_idents
                    .last()
                    .ok_or_else(|| unavailable("the exact predicate membership"))?;
                let last_span = last_ident.source_span();
                let mut matches = syntax
                    .resolved
                    .proof_memberships
                    .iter()
                    .filter_map(|&(span, symbol)| (span == last_span).then_some(symbol));
                let resolved_symbol = match (matches.next(), matches.next()) {
                    (Some(symbol), None) => Some(symbol),
                    _ => None,
                };
                if let Some(symbol) = resolved_symbol
                    && membership.domain_arguments.is_empty()
                    && let Some((parent, ordinal)) = syntax.resolved.variant_owner(symbol)
                {
                    let mut owners = ast.root_item_handles().iter().copied().filter(|&item| {
                        syntax.resolved.item_symbol(&syntax.dense_index, item) == Some(parent)
                    });
                    let (Some(data_handle), None) = (owners.next(), owners.next()) else {
                        return Err(unavailable("the exact predicate membership"));
                    };
                    let syntax_trees::item::Item::Data(data) = ast.root_item(data_handle) else {
                        return Err(unavailable("the exact predicate membership"));
                    };
                    let data_file = files
                        .file_at(data.name.source_span())
                        .filter(|file| files.source_is_selected(file.source_id))
                        .ok_or_else(|| unavailable("the exact predicate membership"))?;
                    if public_owner.is_some() && !data.is_public && !data_file.origin.is_toolchain()
                    {
                        return Err(unavailable("the exact predicate membership"));
                    }
                    let variant = ast
                        .items
                        .data_members(data.members)
                        .iter()
                        .filter_map(|member| match member {
                            DataMember::Variant(variant) => Some(variant),
                            DataMember::Field(_) | DataMember::Retired(_) => None,
                        })
                        .nth(ordinal as usize)
                        .ok_or_else(|| unavailable("the exact predicate membership"))?;
                    let data_path = format!(
                        "{}::{}",
                        data_file.logical_filename().map_err(unavailable)?,
                        data.name.as_str(ast)
                    );
                    let mut case = super::super::declarations::nominal_identity_from_parts(
                        data_file,
                        &data_path,
                        files.toolchain_source_identities().map_err(unavailable)?,
                    )?;
                    case.path.push_str("::");
                    case.path.push_str(variant.name.as_str(ast));
                    return Ok(Fact::Expression(Expression::CaseMembership {
                        subject: Box::new(value),
                        case,
                    }));
                }
                let subject_matches_target_exact = |subject, target| -> bool {
                    let peeled = syntax.typed.type_pool.peel_references(subject);
                    subject == target
                        || peeled == target
                        || declarations.authenticated_layout_subject(files, peeled) == Some(target)
                };
                let subject_matches_target = |subject, target| -> bool {
                    let peeled = syntax.typed.type_pool.peel_references(subject);
                    subject == target
                        || peeled == target
                        || declarations.authenticated_layout_subject(files, peeled) == Some(target)
                        || syntax.typed.type_pool.array_matches_slice(peeled, target)
                };
                let symbol = if let Some(symbol) = resolved_symbol
                    && ast.root_item_handles().iter().any(|&handle| {
                        syntax.resolved.item_symbol(&syntax.dense_index, handle) == Some(symbol)
                            && matches!(
                                ast.root_item(handle),
                                syntax_trees::item::Item::Domain(candidate)
                                    if subject_type.is_none()
                                        || subject_type.zip(syntax.type_reference_type(candidate.target_type))
                                            .is_some_and(|(subject, target)| subject_matches_target(subject, target))
                            )
                    }) {
                    symbol
                } else {
                    let Some(subject_type) = subject_type else {
                        return Err(unavailable("the exact predicate membership"));
                    };
                    let raw_lookup_name = last_ident.as_str(ast);
                    let lookup_name = raw_lookup_name
                        .rsplit("::")
                        .next()
                        .unwrap_or(raw_lookup_name);
                    let find_matches = |exact_only: bool| {
                        let mut matches = ast.root_item_handles().iter().copied().filter_map(|handle| {
                            let syntax_trees::item::Item::Domain(candidate) =
                                ast.root_item(handle)
                            else {
                                return None;
                            };
                            let sym =
                                syntax.resolved.item_symbol(&syntax.dense_index, handle)?;
                            if candidate.name.as_str(ast) != lookup_name
                                && !syntax.resolved.domain_named(sym.raw(), lookup_name)
                            {
                                return None;
                            }
                            let matched = syntax
                                .type_reference_type(candidate.target_type)
                                .is_some_and(|target| {
                                    if exact_only {
                                        subject_matches_target_exact(subject_type, target)
                                    } else {
                                        subject_matches_target(subject_type, target)
                                    }
                                });
                            matched.then_some(sym)
                        });
                        match (matches.next(), matches.next()) {
                            (Some(symbol), None) => Some(symbol),
                            _ => None,
                        }
                    };
                    if let Some(symbol) = find_matches(true).or_else(|| find_matches(false)) {
                        symbol
                    } else {
                        return Err(unavailable("the exact predicate membership"));
                    }
                };
                let mut owners = ast.root_item_handles().iter().copied().filter(|&handle| {
                    syntax.resolved.item_symbol(&syntax.dense_index, handle) == Some(symbol)
                });
                let (Some(owner), None) = (owners.next(), owners.next()) else {
                    return Err(unavailable("the exact predicate membership"));
                };
                let syntax_trees::item::Item::Domain(domain) = ast.root_item(owner) else {
                    return Err(unavailable("the exact predicate membership"));
                };
                if domain.alias.is_some() {
                    return Err(unavailable("the exact predicate membership"));
                }
                let domain_arg_handles = ast
                    .type_references
                    .type_reference_handles(membership.domain_arguments);
                let expected_arity = if !domain.index_arguments.is_empty() {
                    ast.type_references
                        .type_reference_handles(domain.index_arguments)
                        .len()
                } else {
                    ast.items.type_parameters(domain.type_parameters).len()
                };
                if domain_arg_handles.len() != expected_arity {
                    return Err(unavailable("the exact predicate membership"));
                }
                let file = files
                    .file_at(domain.name.source_span())
                    .filter(|file| files.source_is_selected(file.source_id))
                    .ok_or_else(|| unavailable("the exact predicate membership"))?;
                if public_owner.is_some() && !domain.is_public && !file.origin.is_toolchain() {
                    return Err(unavailable("the exact predicate membership"));
                }
                if let Some(subject_type) = subject_type {
                    let target_type = syntax
                        .type_reference_type(domain.target_type)
                        .ok_or_else(|| unavailable("the exact predicate membership"))?;
                    if !subject_matches_target(subject_type, target_type) {
                        return Err(unavailable("the exact predicate membership"));
                    }
                }
                let path =
                    super::super::declarations::domain_path(declarations, files, file, domain)?;
                let domain_identity = super::super::declarations::nominal_identity_from_parts(
                    file,
                    &path,
                    files.toolchain_source_identities().map_err(unavailable)?,
                )?;
                let application = if domain_arg_handles.is_empty() {
                    domain_identity.path.clone()
                } else {
                    let mut rendered_args = Vec::with_capacity(domain_arg_handles.len());
                    let mut regions = super::super::traits::TraitRegions {
                        names: &[],
                        count: 0,
                    };
                    for &arg_ref in domain_arg_handles {
                        let rendered =
                            if !owner_parameters.is_empty() || !type_parameters.is_empty() {
                                super::super::traits::trait_member_type(
                                    super::super::traits::TraitMemberTypeContext {
                                        declarations,
                                        files,
                                        owner_parameters,
                                        signature_parameters: type_parameters,
                                        owner_path: public_owner.unwrap_or(""),
                                    },
                                    arg_ref,
                                    &mut regions,
                                    false,
                                    0,
                                )?
                            } else {
                                super::super::callables::declared_type(
                                    declarations,
                                    files,
                                    arg_ref,
                                    public_owner,
                                )?
                            };
                        rendered_args.push(rendered);
                    }
                    format!("{}<{}>", domain_identity.path, rendered_args.join(", "))
                };
                Ok(Fact::Membership {
                    value,
                    domain: domain_identity,
                    application,
                })
            }
            ProofFact::Expression(handle) => {
                if let (ScopeKind::Data(_, _, _, files), ExpressionNode::Call(call)) =
                    (self.kind, ast.expressions.expression(*handle))
                {
                    if let Some(expr) = self.proof_or_callback_predicate_call(
                        declarations,
                        files,
                        *handle,
                        call,
                        0,
                    )? {
                        return Ok(Fact::Expression(expr));
                    }
                    return self
                        .mathematical_predicate_call(declarations, files, true, *handle, call)?
                        .map(Fact::Expression)
                        .ok_or_else(|| unavailable("a complete public contract-call signature"));
                }
                self.predicate(declarations, *handle, 0)
                    .map(Fact::Expression)
            }
        }
    }

    pub(super) fn predicate(
        &self,
        declarations: &PackageDeclarations,
        handle: ExpressionHandle,
        depth: usize,
    ) -> Result<Expression, Vec<Diagnostic>> {
        if depth > 64 {
            return Err(unavailable("the complete predicate tree"));
        }
        let syntax = &declarations.syntax;
        if let (
            ScopeKind::Data(identity, data, owner, _),
            ExpressionNode::Membership(test_handle),
        ) = (self.kind, syntax.ast.expressions.expression(handle))
        {
            let incomplete = || unavailable("the resolved case of the invariant subject");
            let ast = &syntax.ast;
            let test = ast.expressions.membership(*test_handle);
            let ExpressionNode::Name {
                members,
                application: None,
            } = ast.expressions.expression(test.value)
            else {
                return Err(incomplete());
            };
            if !matches!(ast.expressions.identifier_path_members(*members), [subject] if subject.as_str(ast) == "self")
                || !test.domain_arguments.is_empty()
            {
                return Err(incomplete());
            }
            let (parent, ordinal) = syntax
                .resolved
                .expression_symbol(&syntax.dense_index, handle)
                .and_then(|symbol| syntax.resolved.variant_owner(symbol))
                .ok_or_else(incomplete)?;
            if syntax.resolved.item_symbol(&syntax.dense_index, owner) != Some(parent) {
                return Err(incomplete());
            }
            let variant = ast
                .items
                .data_members(data.members)
                .iter()
                .filter_map(|member| match member {
                    DataMember::Variant(variant) => Some(variant),
                    DataMember::Field(_) | DataMember::Retired(_) => None,
                })
                .nth(ordinal as usize)
                .ok_or_else(incomplete)?;
            let mut case = identity.clone();
            case.path.push_str("::");
            case.path.push_str(variant.name.as_str(ast));
            return Ok(Expression::CaseMembership {
                subject: Box::new(Expression::DomainSubject),
                case,
            });
        }
        if let (
            ScopeKind::Callable(_, _, files, public_owner, _, _, _, _),
            ExpressionNode::Membership(test_handle),
        ) = (self.kind, syntax.ast.expressions.expression(handle))
        {
            let incomplete = || unavailable("the resolved case of a contract membership test");
            let ast = &syntax.ast;
            let test = ast.expressions.membership(*test_handle);
            if !test.domain_arguments.is_empty() {
                return Err(incomplete());
            }
            let (parent, ordinal) = syntax
                .resolved
                .expression_symbol(&syntax.dense_index, handle)
                .and_then(|symbol| syntax.resolved.variant_owner(symbol))
                .ok_or_else(incomplete)?;
            let mut owners = ast.root_item_handles().iter().copied().filter(|&item| {
                syntax.resolved.item_symbol(&syntax.dense_index, item) == Some(parent)
            });
            let (Some(data_handle), None) = (owners.next(), owners.next()) else {
                return Err(incomplete());
            };
            let syntax_trees::item::Item::Data(data) = ast.root_item(data_handle) else {
                return Err(incomplete());
            };
            let data_file = files
                .file_at(data.name.source_span())
                .filter(|file| files.source_is_selected(file.source_id))
                .ok_or_else(incomplete)?;
            if let Some(owner_name) = public_owner
                && !data.is_public
                && !data_file.origin.is_toolchain()
            {
                return Err(unavailable(format!(
                    "private declaration `{}` in the public contract of `{owner_name}`",
                    data.name.as_str(ast)
                )));
            }
            let variant = ast
                .items
                .data_members(data.members)
                .iter()
                .filter_map(|member| match member {
                    DataMember::Variant(variant) => Some(variant),
                    DataMember::Field(_) | DataMember::Retired(_) => None,
                })
                .nth(ordinal as usize)
                .ok_or_else(incomplete)?;
            let subject = if matches!(
                ast.expressions.expression(test.value),
                ExpressionNode::Call(_)
            ) {
                self.contract_argument(declarations, files, test.value, depth + 1)?
            } else {
                self.place_expression(declarations, test.value)?.0
            };
            let data_path = format!(
                "{}::{}",
                data_file.logical_filename().map_err(unavailable)?,
                data.name.as_str(ast)
            );
            let mut case = super::super::declarations::nominal_identity_from_parts(
                data_file,
                &data_path,
                files.toolchain_source_identities().map_err(unavailable)?,
            )?;
            case.path.push_str("::");
            case.path.push_str(variant.name.as_str(ast));
            return Ok(Expression::CaseMembership {
                subject: Box::new(subject),
                case,
            });
        }
        if let ExpressionNode::Unary(unary) = syntax.ast.expressions.expression(handle)
            && unary.operator == UnaryOperator::LogicalNot
        {
            return Ok(Expression::Unary {
                operator: PackageReviewContractUnaryOperator::LogicalNot,
                operand: Box::new(self.predicate(declarations, unary.operand, depth + 1)?),
            });
        }
        let ExpressionNode::Binary(binary) = syntax.ast.expressions.expression(handle) else {
            if let (
                ScopeKind::Callable(
                    state,
                    kind,
                    files,
                    public_owner,
                    owner_parameters,
                    type_parameters,
                    arm_bindings,
                    owner_trait_arguments,
                ),
                ExpressionNode::Match(match_expr),
            ) = (self.kind, syntax.ast.expressions.expression(handle))
            {
                use review_evidence::record::{
                    PackageReviewMatchArm, PackageReviewMatchField, PackageReviewMatchFieldAction,
                    PackageReviewMatchPattern,
                };
                use syntax_trees::expression::{MatchFieldAction, MatchPattern};
                let ast = &syntax.ast;
                let incomplete = || unavailable("a contract match expression");
                let subject_handles = ast.expressions.match_subject_values(*match_expr);
                let mut subjects = Vec::new();
                for subject_handle in subject_handles {
                    let (subject_expression, _) =
                        self.place_expression(declarations, subject_handle)?;
                    subjects.push(subject_expression);
                }
                let captures = ast.expressions.match_captures(*match_expr);
                let mut arms = Vec::new();
                for arm in ast.expressions.match_arms(match_expr.arms) {
                    if arm.guard.is_valid() {
                        return Err(incomplete());
                    }
                    let mut local_bindings: Vec<MatchArmCaptureBinding> = arm_bindings.to_vec();
                    let mut patterns = Vec::new();
                    for (subject_depth, pattern) in ast
                        .expressions
                        .match_patterns(arm.patterns)
                        .iter()
                        .enumerate()
                    {
                        match pattern {
                            MatchPattern::Wildcard => {
                                patterns.push(PackageReviewMatchPattern::Wildcard);
                            }
                            MatchPattern::Destructure(dest) => {
                                if dest.subject_binding.is_valid()
                                    || dest.application_type.is_valid()
                                    || dest.guard.is_valid()
                                    || !dest.proof_selectors.is_empty()
                                    || !dest.head.is_valid()
                                {
                                    return Err(incomplete());
                                }
                                let (parent, ordinal) = syntax
                                    .resolved
                                    .expression_symbol(&syntax.dense_index, dest.head)
                                    .and_then(|sym| syntax.resolved.variant_owner(sym))
                                    .ok_or_else(incomplete)?;
                                let mut owners =
                                    ast.root_item_handles().iter().copied().filter(|&item| {
                                        syntax.resolved.item_symbol(&syntax.dense_index, item)
                                            == Some(parent)
                                    });
                                let (Some(data_handle), None) = (owners.next(), owners.next())
                                else {
                                    return Err(incomplete());
                                };
                                let syntax_trees::item::Item::Data(data) =
                                    ast.root_item(data_handle)
                                else {
                                    return Err(incomplete());
                                };
                                let data_file = files
                                    .file_at(data.name.source_span())
                                    .filter(|file| files.source_is_selected(file.source_id))
                                    .ok_or_else(incomplete)?;
                                if let Some(owner_name) = public_owner
                                    && !data.is_public
                                    && !data_file.origin.is_toolchain()
                                {
                                    return Err(unavailable(format!(
                                        "private declaration `{}` in the public contract of `{owner_name}`",
                                        data.name.as_str(ast)
                                    )));
                                }
                                let variant = ast
                                    .items
                                    .data_members(data.members)
                                    .iter()
                                    .filter_map(|member| match member {
                                        DataMember::Variant(variant) => Some(variant),
                                        DataMember::Field(_) | DataMember::Retired(_) => None,
                                    })
                                    .nth(ordinal as usize)
                                    .ok_or_else(incomplete)?;
                                let data_path = format!(
                                    "{}::{}",
                                    data_file.logical_filename().map_err(unavailable)?,
                                    data.name.as_str(ast)
                                );
                                let mut case_identity =
                                    super::super::declarations::nominal_identity_from_parts(
                                        data_file,
                                        &data_path,
                                        files.toolchain_source_identities().map_err(unavailable)?,
                                    )?;
                                case_identity.path.push_str("::");
                                case_identity.path.push_str(variant.name.as_str(ast));
                                let capture =
                                    *captures.get(subject_depth).ok_or_else(incomplete)?;
                                local_bindings.push(MatchArmCaptureBinding {
                                    capture,
                                    depth: subject_depth as u32,
                                    case_identity: case_identity.clone(),
                                    payload: variant.payload,
                                });
                                let payload_fields = ast.items.data_payload_fields(variant.payload);
                                let mut fields = Vec::new();
                                for match_field in ast.expressions.match_fields(dest.fields) {
                                    let field_name = match_field.member.as_str(ast);
                                    let _payload_field = payload_fields
                                        .iter()
                                        .find(|field| field.name.as_str(ast) == field_name)
                                        .ok_or_else(incomplete)?;
                                    let mut field_identity = case_identity.clone();
                                    field_identity.path.push_str("::");
                                    field_identity.path.push_str(field_name);
                                    let action = match &match_field.action {
                                        MatchFieldAction::Waive => {
                                            PackageReviewMatchFieldAction::Waive
                                        }
                                        MatchFieldAction::Bind(_) => {
                                            PackageReviewMatchFieldAction::Bind
                                        }
                                        MatchFieldAction::Equal(_) => return Err(incomplete()),
                                    };
                                    fields.push(PackageReviewMatchField {
                                        field: field_identity,
                                        case_component: true,
                                        action,
                                    });
                                }
                                patterns.push(PackageReviewMatchPattern::Destructure {
                                    head: Some(case_identity),
                                    application_type: None,
                                    fields,
                                    has_rest: dest.has_rest,
                                    guard: None,
                                });
                            }
                            MatchPattern::Value(_) => return Err(incomplete()),
                        }
                    }
                    let child_scope = Scope {
                        kind: ScopeKind::Callable(
                            state,
                            kind,
                            files,
                            public_owner,
                            owner_parameters,
                            type_parameters,
                            &local_bindings,
                            owner_trait_arguments,
                        ),
                        case_guards: self.case_guards,
                    };
                    let value = child_scope.predicate(declarations, arm.value, depth + 1)?;
                    arms.push(PackageReviewMatchArm {
                        patterns,
                        guard: None,
                        value,
                    });
                }
                return Ok(Expression::Match { subjects, arms });
            }
            if let ExpressionNode::Call(call) = syntax.ast.expressions.expression(handle) {
                match self.kind {
                    ScopeKind::Callable(_, _, files, public_owner, _, _, _, _) => {
                        if let Some(expr) = self.proof_or_callback_predicate_call(
                            declarations,
                            files,
                            handle,
                            call,
                            depth,
                        )? {
                            return Ok(expr);
                        }
                        if let Some(expr) = self.mathematical_predicate_call(
                            declarations,
                            files,
                            public_owner.is_some(),
                            handle,
                            call,
                        )? {
                            return Ok(expr);
                        }
                        return self.machine_predicate_call(
                            declarations,
                            files,
                            public_owner.is_some(),
                            handle,
                            call,
                        );
                    }
                    ScopeKind::Domain(_, files)
                    | ScopeKind::MathematicalDefinition(_, _, files)
                    | ScopeKind::Data(_, _, _, files) => {
                        if let Some(expr) = self.proof_or_callback_predicate_call(
                            declarations,
                            files,
                            handle,
                            call,
                            depth,
                        )? {
                            return Ok(expr);
                        }
                        if let Some(expr) = self.mathematical_predicate_call(
                            declarations,
                            files,
                            true,
                            handle,
                            call,
                        )? {
                            return Ok(expr);
                        }
                        return self.machine_predicate_call(
                            declarations,
                            files,
                            true,
                            handle,
                            call,
                        );
                    }
                }
            }
            if matches!(
                syntax.ast.expressions.expression(handle),
                ExpressionNode::Name { .. }
                    | ExpressionNode::Member(_)
                    | ExpressionNode::Boolean(_)
            ) {
                let (expression, carrier) = self.operand(declarations, handle)?;
                return if carrier == OperandType::Boolean {
                    Ok(expression)
                } else {
                    Err(unavailable("a boolean predicate"))
                };
            }
            return Err(unavailable(match self.kind {
                ScopeKind::Data(..) => "a complete public contract-call signature",
                ScopeKind::Domain(..) => "a complete public domain predicate",
                ScopeKind::Callable(..) => "the checked named target of a contract call",
                ScopeKind::MathematicalDefinition(..) => {
                    "a complete public mathematical definition"
                }
            }));
        };
        if binary.negation
            || syntax
                .resolved
                .call_route_for_expression(&syntax.dense_index, handle)
                .is_some()
        {
            return Err(unavailable("the declared comparison operation"));
        }
        let operator = match binary.operator {
            BinaryOperator::And => {
                let left = self.predicate(declarations, binary.left, depth + 1)?;
                let mut right_guards = self.case_guards.to_vec();
                collect_case_guards(&left, &mut right_guards);
                let right_scope = self.with_case_guards(&right_guards);
                let right = right_scope.predicate(declarations, binary.right, depth + 1)?;
                return Ok(Expression::Binary {
                    meaning: PackageReviewContractOperatorMeaning::Builtin,
                    operator: Comparison::And,
                    left: Box::new(left),
                    right: Box::new(right),
                });
            }
            BinaryOperator::Or => {
                return Ok(Expression::Binary {
                    meaning: PackageReviewContractOperatorMeaning::Builtin,
                    operator: Comparison::Or,
                    left: Box::new(self.predicate(declarations, binary.left, depth + 1)?),
                    right: Box::new(self.predicate(declarations, binary.right, depth + 1)?),
                });
            }
            BinaryOperator::Equal => Comparison::Equal,
            BinaryOperator::NotEqual => Comparison::NotEqual,
            BinaryOperator::Less => Comparison::Less,
            BinaryOperator::LessOrEqual => Comparison::LessOrEqual,
            BinaryOperator::Greater => Comparison::Greater,
            BinaryOperator::GreaterOrEqual => Comparison::GreaterOrEqual,
            BinaryOperator::Add
            | BinaryOperator::BitwiseAnd
            | BinaryOperator::BitwiseOr
            | BinaryOperator::BitwiseXor
            | BinaryOperator::Divide
            | BinaryOperator::Modulo
            | BinaryOperator::Multiply
            | BinaryOperator::ShiftLeft
            | BinaryOperator::ShiftRight
            | BinaryOperator::Subtract => return Err(unavailable("the predicate operation")),
        };
        let operand = |handle, expected| {
            use numeric_literals::FloatFormat;
            use review_evidence::record::PackageReviewFloatLiteral;
            let expression_node = syntax.ast.expressions.expression(handle);
            let ExpressionNode::Float(spelling) = expression_node else {
                if matches!(operator, Comparison::Equal | Comparison::NotEqual)
                    && match expression_node {
                        ExpressionNode::Unary(unary) => unary.operator == UnaryOperator::LogicalNot,
                        ExpressionNode::Binary(nested) => matches!(
                            nested.operator,
                            BinaryOperator::And
                                | BinaryOperator::Or
                                | BinaryOperator::Equal
                                | BinaryOperator::NotEqual
                                | BinaryOperator::Less
                                | BinaryOperator::LessOrEqual
                                | BinaryOperator::Greater
                                | BinaryOperator::GreaterOrEqual
                        ),
                        ExpressionNode::Match(_)
                        | ExpressionNode::Block(_)
                        | ExpressionNode::SavedSubject(_)
                        | ExpressionNode::ArrayLiteral(_)
                        | ExpressionNode::Atomic(_)
                        | ExpressionNode::Boolean(_)
                        | ExpressionNode::Cast(_)
                        | ExpressionNode::Call(_)
                        | ExpressionNode::Float(_)
                        | ExpressionNode::UndeterminedNaN(_)
                        | ExpressionNode::Indexed(_)
                        | ExpressionNode::Integer(_)
                        | ExpressionNode::Membership(_)
                        | ExpressionNode::Member(_)
                        | ExpressionNode::Borrow(_)
                        | ExpressionNode::Name { .. }
                        | ExpressionNode::Range(_)
                        | ExpressionNode::RequirementBinding(_)
                        | ExpressionNode::StructLiteral(_)
                        | ExpressionNode::String(_)
                        | ExpressionNode::TypeExpression(_)
                        | ExpressionNode::ZeroValue(_) => false,
                    }
                {
                    return Ok((
                        self.predicate(declarations, handle, depth + 1)?,
                        OperandType::Boolean,
                    ));
                }
                return self.arithmetic_operand(declarations, handle, depth + 1);
            };
            let literal = spelling
                .literal(&syntax.ast)
                .ok_or_else(|| unavailable("the floating comparison literal"))?;
            let format = literal
                .landing()
                .or(expected)
                .ok_or_else(|| unavailable("the checked floating comparison width"))?;
            let value = match format {
                FloatFormat::F32 => PackageReviewFloatLiteral::F32(literal.f32_bits()),
                FloatFormat::F64 => PackageReviewFloatLiteral::F64(literal.value_f64().to_bits()),
            };
            Ok((Expression::Float(value), OperandType::Float(format)))
        };
        // Evaluate the non-literal side first when the left operand is an unsuffixed
        // float literal so we can infer its f32/f64 width from the peer operand.
        let (left, right) = if matches!(
            syntax.ast.expressions.expression(binary.left),
            ExpressionNode::Float(_)
        ) {
            let right = operand(binary.right, None)?;
            (operand(binary.left, right.1.float_format())?, right)
        } else {
            let left = operand(binary.left, None)?;
            let right = operand(binary.right, left.1.float_format())?;
            (left, right)
        };
        if !left.1.comparable(right.1) {
            return Err(unavailable(
                "a comparison whose clause operand types differ",
            ));
        }
        if left.1 == OperandType::Boolean
            && !matches!(operator, Comparison::Equal | Comparison::NotEqual)
        {
            return Err(unavailable("an ordered Boolean comparison"));
        }
        Ok(Expression::Binary {
            meaning: PackageReviewContractOperatorMeaning::Builtin,
            operator,
            left: Box::new(left.0),
            right: Box::new(right.0),
        })
    }

    pub(super) fn mathematical_predicate_call(
        &self,
        declarations: &PackageDeclarations,
        files: &SourceMap,
        public_contract: bool,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
    ) -> Result<Option<Expression>, Vec<Diagnostic>> {
        use review_evidence::record::{
            PackageReviewContractCallTarget, PackageReviewContractStaticArgument,
            PackageReviewTypeIdentity,
        };
        use syntax_trees::item::{
            MathematicalDefinitionBody, MathematicalTypeNode, TypeParameterKind,
        };
        let syntax = &declarations.syntax;
        let ast = &syntax.ast;
        let incomplete = || {
            unavailable(match self.kind {
                ScopeKind::Data(..) => "a complete public contract-call signature",
                ScopeKind::Domain(..) => "a complete public domain predicate",
                ScopeKind::Callable(..) => "the checked named target of a contract call",
                ScopeKind::MathematicalDefinition(..) => {
                    "a complete public mathematical definition"
                }
            })
        };
        let Some(symbol) = syntax
            .resolved
            .expression_symbol(&syntax.dense_index, handle)
            .or_else(|| {
                syntax
                    .resolved
                    .expression_symbol(&syntax.dense_index, call.callee)
            })
        else {
            return Ok(None);
        };
        let mut matches = syntax
            .resolved
            .mathematical_definitions
            .iter()
            .filter_map(|&(candidate, definition)| (candidate == symbol).then_some(definition));
        let Some(definition_handle) = matches.next() else {
            return Ok(None);
        };
        if matches.next().is_some() {
            return Err(incomplete());
        }
        if call.receiver.is_valid()
            || !call.lifetime_arguments.is_empty()
            || !call.evidence_arguments.is_empty()
        {
            return Err(incomplete());
        }
        let definition = ast.root_mathematical_definition(definition_handle);
        let file = files
            .file_at(definition.name.source_span())
            .filter(|file| {
                files.source_is_selected(file.source_id)
                    && (file.origin.is_toolchain() || file.package_identity.is_some())
            })
            .ok_or_else(incomplete)?;
        if (public_contract && !definition.is_public && !file.origin.is_toolchain())
            || !matches!(definition.body, MathematicalDefinitionBody::Definition(_))
        {
            return Err(incomplete());
        }
        let MathematicalTypeNode::Ordinary(result) = ast.items.mathematical_type(definition.result)
        else {
            return Err(incomplete());
        };
        let is_proof_type = syntax.resolved.is_strict_type(&syntax.dense_index, *result)
            || match ast.type_references.type_reference(*result) {
                TypeReferenceNode::Generic { base_name, .. } => {
                    let members = std::slice::from_ref(base_name);
                    super::super::domains::library_member(
                        declarations,
                        files,
                        members,
                        &["language", "core", "proof", "foundation"],
                        "Type",
                    ) || super::super::domains::library_member(
                        declarations,
                        files,
                        members,
                        &["language", "core", "proof", "foundation"],
                        "Strict",
                    )
                }
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::Constrained { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_)
                | TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::Named(_)
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::Unit => false,
            };
        if !matches!(
            ast.type_references.type_reference(*result),
            TypeReferenceNode::Generic { .. }
        ) || !is_proof_type
        {
            return Err(incomplete());
        }
        let type_parameters = ast.items.type_parameters(definition.type_parameters);
        let call_static_arguments: &[syntax_trees::expression::StaticMachineArgument] =
            if call.machine_arguments.is_empty()
                && call.callee.is_valid()
                && let ExpressionNode::Name {
                    application: Some(application),
                    ..
                } = ast.expressions.expression(call.callee)
            {
                &application.arguments
            } else {
                &call.machine_arguments
            };
        if call_static_arguments.len() != type_parameters.len() {
            return Err(incomplete());
        }
        let mut static_arguments = Vec::with_capacity(type_parameters.len());
        for (parameter, argument) in type_parameters.iter().zip(call_static_arguments.iter()) {
            match parameter.kind {
                TypeParameterKind::Type => {
                    let canonical = if argument.type_reference.is_valid() {
                        super::super::callables::declared_type(
                            declarations,
                            files,
                            argument.type_reference,
                            self.public_owner(),
                        )?
                    } else if argument.application.is_none()
                        && argument.const_literal.is_none()
                        && argument.evidence_projection.is_none()
                        && let [ident] = argument.path.as_ref()
                        && let Some(scalar) = primitive_operand_type(ident.as_str(ast))
                    {
                        let _ = scalar;
                        application_identity::type_identity::compiler_type_identity(
                            ident.as_str(ast),
                        )
                    } else {
                        return Err(incomplete());
                    };
                    static_arguments.push(PackageReviewContractStaticArgument::Type(
                        PackageReviewTypeIdentity { canonical },
                    ));
                }
                TypeParameterKind::Const { .. } => {
                    if let Some(literal) = &argument.const_literal {
                        let decimal = literal.value_bignum().ok_or_else(incomplete)?.to_string();
                        static_arguments
                            .push(PackageReviewContractStaticArgument::ConstInteger(decimal));
                    } else if let [ident] = argument.path.as_ref() {
                        match ident.as_str(ast) {
                            "true" => static_arguments
                                .push(PackageReviewContractStaticArgument::ConstBoolean(true)),
                            "false" => static_arguments
                                .push(PackageReviewContractStaticArgument::ConstBoolean(false)),
                            _ => return Err(incomplete()),
                        }
                    } else {
                        return Err(incomplete());
                    }
                }
                TypeParameterKind::Implementation
                | TypeParameterKind::Value { .. }
                | TypeParameterKind::Proof { .. }
                | TypeParameterKind::Machine { .. }
                | TypeParameterKind::Proposition { .. }
                | TypeParameterKind::SomeType => return Err(incomplete()),
            }
        }
        let parameters = ast.items.mathematical_parameters(definition.parameters);
        let actual = ast.expressions.expression_handles(call.arguments);
        if actual.len() != parameters.len() {
            return Err(incomplete());
        }
        let mut arguments = Vec::with_capacity(actual.len());
        for (&argument, &parameter) in actual.iter().zip(parameters) {
            let parameter = ast.items.mathematical_parameter(parameter);
            let MathematicalTypeNode::Ordinary(reference) =
                ast.items.mathematical_type(parameter.ty)
            else {
                return Err(incomplete());
            };
            let expected_scalar = match ast.type_references.type_reference(*reference) {
                TypeReferenceNode::Named(name) => {
                    if let Some(type_param_index) = type_parameters.iter().position(|tp| {
                        matches!(tp.kind, TypeParameterKind::Type)
                            && tp.name.as_str(ast) == name.as_str(ast)
                    }) {
                        let static_argument = &call_static_arguments[type_param_index];
                        if static_argument.type_reference.is_valid() {
                            comparison_scalar(declarations, static_argument.type_reference).ok()
                        } else if let [ident] = static_argument.path.as_ref() {
                            primitive_operand_type(ident.as_str(ast))
                        } else {
                            None
                        }
                    } else {
                        comparison_scalar(declarations, *reference).ok()
                    }
                }
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::Constrained { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::Generic { .. }
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_)
                | TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::Unit => comparison_scalar(declarations, *reference).ok(),
            };
            if let Some(expected) = expected_scalar {
                let (value, carrier) = self.operand(declarations, argument)?;
                if !carrier.compatible(expected) {
                    return Err(unavailable("a predicate whose clause operand types differ"));
                }
                arguments.push(value);
            } else {
                let value = self.contract_argument(declarations, files, argument, 0)?;
                arguments.push(value);
            }
        }
        let path = format!(
            "{}::{}",
            file.logical_filename().map_err(unavailable)?,
            definition.name.as_str(ast)
        );
        let identity = super::super::declarations::nominal_identity_from_parts(
            file,
            &path,
            files.toolchain_source_identities().map_err(unavailable)?,
        )?;
        Ok(Some(Expression::Call {
            receiver: None,
            target: PackageReviewContractCallTarget::Nominal(identity),
            static_arguments,
            evidence_arguments: Vec::new(),
            arguments,
        }))
    }

    /// A callable clause may state a premise as a call to a checked Boolean
    /// machine in the same package (`requires premise(kept)`). Review keeps
    /// the call by the callee's nominal identity; the callee's own record
    /// carries its contract and effects. Every other call target, any
    /// static or evidence argument, and a private callee named by a public
    /// contract remain incomplete.
    pub(super) fn machine_predicate_call(
        &self,
        declarations: &PackageDeclarations,
        files: &SourceMap,
        public_contract: bool,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
    ) -> Result<Expression, Vec<Diagnostic>> {
        let (expression, carrier) =
            self.machine_value_call(declarations, files, public_contract, handle, call, 0)?;
        if carrier != OperandType::Boolean {
            return Err(unavailable("a boolean predicate"));
        }
        Ok(expression)
    }

    pub(super) fn proof_or_callback_predicate_call(
        &self,
        declarations: &PackageDeclarations,
        files: &SourceMap,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
        depth: usize,
    ) -> Result<Option<Expression>, Vec<Diagnostic>> {
        use review_evidence::record::{
            PackageReviewContractCallTarget, PackageReviewContractStaticArgument,
        };
        use syntax_trees::item::TypeParameterKind;
        let syntax = &declarations.syntax;
        let ast = &syntax.ast;
        let incomplete = || unavailable("the checked named target of a contract call");

        // 1. Callback result relation: `Read::ensures(args...)` where `Read` is a const machine binder.
        if let ScopeKind::Callable(_, _, _, _, owner_parameters, type_parameters, _, _) = self.kind
            && syntax
                .resolved
                .call_route_for_expression(&syntax.dense_index, handle)
                .is_some()
        {
            let binder_name = if call.target_is_static
                && call.target.as_str(ast) == "ensures"
                && call.receiver.is_valid()
                && let ExpressionNode::Name {
                    members,
                    application: None,
                } = ast.expressions.expression(call.receiver)
                && let [binder_ident] = ast.expressions.identifier_path_members(*members)
            {
                Some(binder_ident.as_str(ast))
            } else if !call.receiver.is_valid()
                && call.callee.is_valid()
                && let ExpressionNode::Name {
                    members,
                    application: None,
                } = ast.expressions.expression(call.callee)
                && let [binder_ident, method_ident] =
                    ast.expressions.identifier_path_members(*members)
                && method_ident.as_str(ast) == "ensures"
            {
                Some(binder_ident.as_str(ast))
            } else {
                None
            };
            if let Some(binder_name) = binder_name {
                if !call.lifetime_arguments.is_empty()
                    || !call.machine_arguments.is_empty()
                    || !call.evidence_arguments.is_empty()
                {
                    return Err(incomplete());
                }
                let binder_ordinal = owner_parameters
                    .iter()
                    .chain(type_parameters.iter())
                    .position(|param| {
                        matches!(param.kind, TypeParameterKind::Const { .. })
                            && param.name.as_str(ast) == binder_name
                    })
                    .ok_or_else(incomplete)?;
                let mut arguments = Vec::new();
                for &arg in ast.expressions.expression_handles(call.arguments) {
                    arguments.push(self.contract_argument(declarations, files, arg, depth + 1)?);
                }
                return Ok(Some(Expression::CallbackResultRelation {
                    binder: u32::try_from(binder_ordinal).map_err(|_| incomplete())?,
                    arguments,
                }));
            }
        }

        // 2. Compiler-owned proof kernel atoms: `|proof|::Identity::<T>(lhs, rhs)` and `|relation|::IsMere(prop)`.
        if call.callee.is_valid()
            && let ExpressionNode::Name {
                members,
                application,
            } = ast.expressions.expression(call.callee)
        {
            let path = ast.expressions.identifier_path_members(*members);
            if super::super::domains::library_member(
                declarations,
                files,
                path,
                &["language", "core", "proof", "foundation"],
                "Identity",
            ) {
                if call.receiver.is_valid()
                    || !call.lifetime_arguments.is_empty()
                    || !call.evidence_arguments.is_empty()
                {
                    return Err(incomplete());
                }
                let static_args_slice: &[syntax_trees::expression::StaticMachineArgument] =
                    if call.machine_arguments.is_empty()
                        && let Some(app) = application
                    {
                        &app.arguments
                    } else {
                        &call.machine_arguments
                    };
                let [type_arg] = static_args_slice else {
                    return Err(incomplete());
                };
                let canonical = self.render_contract_static_type(declarations, files, type_arg)?;
                let actual = ast.expressions.expression_handles(call.arguments);
                if actual.len() != 2 {
                    return Err(incomplete());
                }
                let left_operand =
                    self.contract_argument(declarations, files, actual[0], depth + 1)?;
                let right_operand =
                    self.contract_argument(declarations, files, actual[1], depth + 1)?;
                return Ok(Some(Expression::Call {
                    receiver: None,
                    target: PackageReviewContractCallTarget::ProofView {
                        name: "proof::Identity".to_owned(),
                    },
                    static_arguments: vec![PackageReviewContractStaticArgument::Type(
                        PackageReviewTypeIdentity { canonical },
                    )],
                    evidence_arguments: Vec::new(),
                    arguments: vec![left_operand, right_operand],
                }));
            }
            if super::super::domains::library_member(
                declarations,
                files,
                path,
                &["language", "core", "proof", "relation"],
                "IsMere",
            ) {
                if call.receiver.is_valid()
                    || !call.lifetime_arguments.is_empty()
                    || !call.machine_arguments.is_empty()
                    || !call.evidence_arguments.is_empty()
                {
                    return Err(incomplete());
                }
                let [inner] = ast.expressions.expression_handles(call.arguments) else {
                    return Err(incomplete());
                };
                let inner_expression = self.predicate(declarations, *inner, depth + 1)?;
                return Ok(Some(Expression::Call {
                    receiver: None,
                    target: PackageReviewContractCallTarget::ProofView {
                        name: "relation::IsMere".to_owned(),
                    },
                    static_arguments: Vec::new(),
                    evidence_arguments: Vec::new(),
                    arguments: vec![inner_expression],
                }));
            }
        }
        Ok(None)
    }
}
