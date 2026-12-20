// Checks conformance-member domain compatibility, simple parameter-bound `requires` strengthening, callback-binder canonicalization, and `const` callable `ensures` guarantees.

use super::*;

impl<'input> SideTableTyper<'input> {
    pub(super) fn domain_definition(&self, symbol: SymbolId) -> Option<&DomainDefinition> {
        self.ast.roots.items.iter().find_map(|&item| {
            if let Item::Domain(domain) = self.ast.items.item(item)
                && self.resolved.item_symbol(self.dense_index, item) == Some(symbol)
            {
                return Some(domain);
            }
            None
        })
    }

    pub(super) fn is_pure_nominal_domain(&self, domain_sym: SymbolId) -> bool {
        self.domain_definition(domain_sym)
            .is_some_and(|domain| self.ast.items.proof_facts(domain.facts).is_empty())
    }

    pub(super) fn collect_simple_param_bounds(
        &self,
        contracts: arena::HandleSpan<CapabilityContract>,
        param_names: &[String],
    ) -> Vec<(usize, bool, u64)> {
        // Returns `(param_index, is_upper_bound, bound_value)` for `param <= K` / `param >= K`.
        let mut out = Vec::new();
        let mut stack: Vec<ExpressionHandle> = Vec::new();
        for contract in self.ast.items.capability_contracts(contracts) {
            if !matches!(contract.kind, CapabilityContractKind::Requires) {
                continue;
            }
            for fact in self.ast.items.proof_facts(contract.facts) {
                if let ProofFact::Expression(expr) = fact
                    && expr.is_valid()
                {
                    stack.push(*expr);
                }
            }
        }
        while let Some(expr) = stack.pop() {
            match self.ast.expressions.expression(expr) {
                ExpressionNode::Binary(bin) if bin.operator == BinaryOperator::And => {
                    stack.push(bin.left);
                    stack.push(bin.right);
                }
                ExpressionNode::Binary(bin)
                    if matches!(
                        bin.operator,
                        BinaryOperator::LessOrEqual | BinaryOperator::GreaterOrEqual
                    ) =>
                {
                    let is_upper = bin.operator == BinaryOperator::LessOrEqual;
                    if let ExpressionNode::Name { members, .. } =
                        self.ast.expressions.expression(bin.left)
                        && let [ident] = self.ast.expressions.identifier_path_members(*members)
                        && let Some(pos) = param_names
                            .iter()
                            .position(|name| name == ident.as_str(self.ast))
                        && let ExpressionNode::Integer(lit) =
                            self.ast.expressions.expression(bin.right)
                        && let Some(bound) = lit.value_u64()
                    {
                        out.push((pos, is_upper, bound));
                    }
                }
                ExpressionNode::Match(_)
                | ExpressionNode::Block(_)
                | ExpressionNode::SavedSubject(_)
                | ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::Atomic(_)
                | ExpressionNode::Binary(_)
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
                | ExpressionNode::Unary(_)
                | ExpressionNode::TypeExpression(_)
                | ExpressionNode::ZeroValue(_) => {}
            }
        }
        out
    }

    pub(super) fn conformance_member_domains_compatible(
        &mut self,
        trait_sig_handle: syntax_trees::item::StateSignatureHandle,
        member_machine: &Machine,
        trait_bindings: &[(u32, TypeId)],
    ) -> bool {
        let trait_sig = self.ast.items.state_signature(trait_sig_handle);
        let Some(&first_state_handle) = self.ast.items.state_handles(member_machine.states).first()
        else {
            return true;
        };
        let first_state = self.ast.items.state(first_state_handle);
        let exp_params = self.ast.items.state_parameters(trait_sig.parameters);
        let act_params = self.ast.items.state_parameters(first_state.parameters);
        if exp_params.len() != act_params.len() {
            return true;
        }
        let span = member_machine.name.source_span();
        for (&exp_param, &act_param) in exp_params.iter().zip(act_params.iter()) {
            let exp_ref = self.ast.items.state_parameter(exp_param).type_reference;
            let act_ref = self.ast.items.state_parameter(act_param).type_reference;
            if !self.type_ref_domains_compatible(exp_ref, act_ref, trait_bindings, span, 0) {
                return false;
            }
        }
        self.type_ref_domains_compatible(
            trait_sig.return_type,
            first_state.return_type,
            trait_bindings,
            span,
            0,
        )
    }

    pub(super) fn type_ref_domains_compatible(
        &mut self,
        expected_ref: TypeReferenceHandle,
        actual_ref: TypeReferenceHandle,
        trait_bindings: &[(u32, TypeId)],
        fallback_span: SourceSpan,
        depth: u8,
    ) -> bool {
        if depth > 12 {
            return false;
        }
        match (expected_ref.is_valid(), actual_ref.is_valid()) {
            (false, false) => return true,
            (false, true) => return !self.type_ref_has_domain_constraint(actual_ref, depth + 1),
            (true, false) => return !self.type_ref_has_domain_constraint(expected_ref, depth + 1),
            (true, true) => {}
        }
        match (
            self.ast.type_references.type_reference(expected_ref),
            self.ast.type_references.type_reference(actual_ref),
        ) {
            (
                TypeReferenceNode::Constrained {
                    base_type: exp_base,
                    constraints: exp_constraints,
                },
                TypeReferenceNode::Constrained {
                    base_type: act_base,
                    constraints: act_constraints,
                },
            ) => {
                let exp_list = self.ast.type_references.constraints(*exp_constraints);
                let act_list = self.ast.type_references.constraints(*act_constraints);
                if exp_list.len() != act_list.len() {
                    return false;
                }
                for (ordinal, (exp_c, act_c)) in exp_list.iter().zip(act_list.iter()).enumerate() {
                    let expected_domain =
                        self.resolved
                            .constraint_domain(self.dense_index, expected_ref, ordinal);
                    let actual_domain =
                        self.resolved
                            .constraint_domain(self.dense_index, actual_ref, ordinal);
                    if expected_domain.is_none() || expected_domain != actual_domain {
                        return false;
                    }
                    let exp_args: Vec<TypeReferenceHandle> = self
                        .ast
                        .type_references
                        .type_reference_handles(exp_c.arguments)
                        .to_vec();
                    let act_args: Vec<TypeReferenceHandle> = self
                        .ast
                        .type_references
                        .type_reference_handles(act_c.arguments)
                        .to_vec();
                    if exp_args.len() != act_args.len() {
                        return false;
                    }
                    for (ea, aa) in exp_args.into_iter().zip(act_args) {
                        let exp_ty = self.lower_type_reference(ea, fallback_span).map(|ty| {
                            substitute_type(&mut self.typed.type_pool, ty, trait_bindings)
                        });
                        let act_ty = self.lower_type_reference(aa, fallback_span);
                        let Some(e) = exp_ty else {
                            return false;
                        };
                        let Some(a) = act_ty else {
                            return false;
                        };
                        if !self.types_compatible_for_conformance(e, a, 0) {
                            return false;
                        }
                    }
                }
                self.type_ref_domains_compatible(
                    *exp_base,
                    *act_base,
                    trait_bindings,
                    fallback_span,
                    depth + 1,
                )
            }
            (TypeReferenceNode::Constrained { .. }, _)
            | (_, TypeReferenceNode::Constrained { .. }) => false,
            (
                TypeReferenceNode::Generic {
                    arguments: exp_args,
                    ..
                },
                TypeReferenceNode::Generic {
                    arguments: act_args,
                    ..
                },
            ) => {
                let exp_vec: Vec<TypeReferenceHandle> = self
                    .ast
                    .type_references
                    .type_reference_handles(*exp_args)
                    .to_vec();
                let act_vec: Vec<TypeReferenceHandle> = self
                    .ast
                    .type_references
                    .type_reference_handles(*act_args)
                    .to_vec();
                if exp_vec.len() != act_vec.len() {
                    return false;
                }
                exp_vec.into_iter().zip(act_vec).all(|(e, a)| {
                    self.type_ref_domains_compatible(e, a, trait_bindings, fallback_span, depth + 1)
                })
            }
            (
                TypeReferenceNode::Reference {
                    referee: exp_inner, ..
                },
                TypeReferenceNode::Reference {
                    referee: act_inner, ..
                },
            ) => self.type_ref_domains_compatible(
                *exp_inner,
                *act_inner,
                trait_bindings,
                fallback_span,
                depth + 1,
            ),
            (
                TypeReferenceNode::Slice {
                    element_type: exp_inner,
                },
                TypeReferenceNode::Slice {
                    element_type: act_inner,
                },
            )
            | (
                TypeReferenceNode::FixedArray {
                    element_type: exp_inner,
                    ..
                },
                TypeReferenceNode::FixedArray {
                    element_type: act_inner,
                    ..
                },
            ) => self.type_ref_domains_compatible(
                *exp_inner,
                *act_inner,
                trait_bindings,
                fallback_span,
                depth + 1,
            ),
            (
                TypeReferenceNode::Named(_)
                | TypeReferenceNode::Unit
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_),
                TypeReferenceNode::Named(_)
                | TypeReferenceNode::Unit
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_),
            ) => true,
            (
                TypeReferenceNode::Named(_)
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_),
                _,
            ) => !self.type_ref_has_domain_constraint(actual_ref, depth + 1),
            (
                _,
                TypeReferenceNode::Named(_)
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_),
            ) => !self.type_ref_has_domain_constraint(expected_ref, depth + 1),
            (TypeReferenceNode::Callable { .. }, TypeReferenceNode::Callable { .. }) => {
                !self.type_ref_has_domain_constraint(expected_ref, depth + 1)
                    && !self.type_ref_has_domain_constraint(actual_ref, depth + 1)
            }
            (
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Generic { .. }
                | TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::Unit
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::ConstExpression(_),
                _,
            ) => false,
        }
    }

    fn type_ref_has_domain_constraint(&self, type_ref: TypeReferenceHandle, depth: u8) -> bool {
        if depth > 12 || !type_ref.is_valid() {
            return true;
        }
        match self.ast.type_references.type_reference(type_ref) {
            TypeReferenceNode::Constrained { .. } => true,
            TypeReferenceNode::Reference { referee, .. } => {
                self.type_ref_has_domain_constraint(*referee, depth + 1)
            }
            TypeReferenceNode::Slice { element_type }
            | TypeReferenceNode::FixedArray { element_type, .. } => {
                self.type_ref_has_domain_constraint(*element_type, depth + 1)
            }
            TypeReferenceNode::Generic { arguments, .. } => self
                .ast
                .type_references
                .type_reference_handles(*arguments)
                .iter()
                .any(|&arg| self.type_ref_has_domain_constraint(arg, depth + 1)),
            TypeReferenceNode::Callable { signature } => {
                let sig = self.ast.items.state_signature(*signature);
                let param_has_constraint = self
                    .ast
                    .items
                    .state_parameters(sig.parameters)
                    .iter()
                    .any(|&param| {
                        let parameter = self.ast.items.state_parameter(param);
                        self.type_ref_has_domain_constraint(parameter.type_reference, depth + 1)
                    });
                param_has_constraint
                    || (sig.return_type.is_valid()
                        && self.type_ref_has_domain_constraint(sig.return_type, depth + 1))
            }
            TypeReferenceNode::Named(_)
            | TypeReferenceNode::Unit
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_) => false,
        }
    }

    pub(super) fn conformance_member_requires_violation(
        &self,
        trait_sig_handle: syntax_trees::item::StateSignatureHandle,
        member_machine: &Machine,
    ) -> Option<String> {
        let trait_sig = self.ast.items.state_signature(trait_sig_handle);
        let trait_params: Vec<String> = self
            .ast
            .items
            .state_parameters(trait_sig.parameters)
            .iter()
            .map(|&parameter_handle| {
                self.ast
                    .items
                    .state_parameter(parameter_handle)
                    .name
                    .as_str(self.ast)
                    .to_owned()
            })
            .collect();
        let trait_bounds = self.collect_simple_param_bounds(trait_sig.contracts, &trait_params);
        let &first_state_handle = self
            .ast
            .items
            .state_handles(member_machine.states)
            .first()?;
        let first_state = self.ast.items.state(first_state_handle);
        let member_params: Vec<String> = self
            .ast
            .items
            .state_parameters(first_state.parameters)
            .iter()
            .map(|&parameter_handle| {
                self.ast
                    .items
                    .state_parameter(parameter_handle)
                    .name
                    .as_str(self.ast)
                    .to_owned()
            })
            .collect();
        let mut member_bounds =
            self.collect_simple_param_bounds(member_machine.contracts, &member_params);
        member_bounds
            .extend(self.collect_simple_param_bounds(first_state.contracts, &member_params));
        for &(parameter_index, is_upper, member_bound) in &member_bounds {
            if let Some(&(_, _, trait_bound)) =
                trait_bounds.iter().find(|&&(trait_index, trait_upper, _)| {
                    trait_index == parameter_index && trait_upper == is_upper
                })
            {
                if is_upper && member_bound < trait_bound {
                    let parameter_name = member_params
                        .get(parameter_index)
                        .map(String::as_str)
                        .unwrap_or("parameter");
                    return Some(format!("{parameter_name} <= {member_bound}"));
                }
                if !is_upper && member_bound > trait_bound {
                    let parameter_name = member_params
                        .get(parameter_index)
                        .map(String::as_str)
                        .unwrap_or("parameter");
                    return Some(format!("{parameter_name} >= {member_bound}"));
                }
            }
        }
        None
    }

    pub(super) fn check_conformance_member_callback_binders(
        &mut self,
        trait_sig_handle: syntax_trees::item::StateSignatureHandle,
        member_machine: &Machine,
        trait_bindings: &[(u32, TypeId)],
        implementation_label: &str,
        method_name: &str,
        substituted_expected: TypeId,
        member_signature_type: TypeId,
    ) {
        let trait_sig = self.ast.items.state_signature(trait_sig_handle);
        let trait_outer_lifetimes: Vec<&str> = trait_sig
            .lifetime_parameters
            .iter()
            .map(|lifetime| lifetime.as_str(self.ast))
            .collect();
        let trait_type_params: Vec<_> = self
            .ast
            .items
            .type_parameters(trait_sig.type_parameters)
            .to_vec();
        let trait_outer_types: Vec<&str> = trait_type_params
            .iter()
            .map(|parameter| parameter.name.as_str(self.ast))
            .collect();

        let member_outer_lifetimes: Vec<&str> = member_machine
            .lifetime_parameters
            .iter()
            .map(|lifetime| lifetime.as_str(self.ast))
            .collect();
        let member_type_params: Vec<_> = self
            .ast
            .items
            .type_parameters(member_machine.type_parameters)
            .to_vec();
        let member_outer_types: Vec<&str> = member_type_params
            .iter()
            .map(|parameter| parameter.name.as_str(self.ast))
            .collect();

        for (trait_parameter, member_parameter) in
            trait_type_params.iter().zip(member_type_params.iter())
        {
            let (
                TypeParameterKind::Const {
                    type_reference: trait_binder_reference,
                },
                TypeParameterKind::Const {
                    type_reference: member_binder_reference,
                },
            ) = (&trait_parameter.kind, &member_parameter.kind)
            else {
                continue;
            };
            let Some(expected_binder) = self.canonicalize_callback_binder(
                *trait_binder_reference,
                &trait_outer_lifetimes,
                &trait_outer_types,
                trait_bindings,
                member_machine.name.source_span(),
            ) else {
                continue;
            };
            let Some(member_binder) = self.canonicalize_callback_binder(
                *member_binder_reference,
                &member_outer_lifetimes,
                &member_outer_types,
                &[],
                member_machine.name.source_span(),
            ) else {
                continue;
            };
            let member_binder_name = member_parameter.name.as_str(self.ast);
            if expected_binder.return_type != member_binder.return_type {
                self.record_diagnostic(
                    TypeRefusalKind::ContractMismatch,
                    member_machine.name.source_span(),
                    Some(substituted_expected),
                    Some(member_signature_type),
                    format!(
                        "requirement callback binder of `{method_name}` does not satisfy the callback binder of `{implementation_label}::{member_binder_name}`: its result type is not the binder's"
                    ),
                );
            } else if expected_binder.binder_lifetime_count != member_binder.binder_lifetime_count
                || expected_binder.parameters != member_binder.parameters
            {
                self.record_diagnostic(
                    TypeRefusalKind::ContractMismatch,
                    member_machine.name.source_span(),
                    Some(substituted_expected),
                    Some(member_signature_type),
                    format!(
                        "requirement callback binder of `{method_name}` does not satisfy the callback binder of `{implementation_label}::{member_binder_name}`: its parameter signature is not the binder's"
                    ),
                );
            }
        }
    }

    pub(super) fn canonicalize_callback_binder(
        &mut self,
        binder_reference: TypeReferenceHandle,
        outer_lifetimes: &[&str],
        outer_types: &[&str],
        trait_bindings: &[(u32, TypeId)],
        fallback_span: SourceSpan,
    ) -> Option<CanonicalCallableBinder> {
        if !binder_reference.is_valid() {
            return None;
        }
        let (callable_sig_handle, alias_lifetime_subst, alias_type_subst) =
            match self.ast.type_references.type_reference(binder_reference) {
                TypeReferenceNode::Callable { signature } => (*signature, Vec::new(), Vec::new()),
                TypeReferenceNode::Named(_) | TypeReferenceNode::Generic { .. } => {
                    let alias_symbol = self
                        .resolved
                        .type_symbol(self.dense_index, binder_reference)?;
                    let alias = self.ast.roots.items.iter().find_map(|&item_handle| {
                        if let Item::TypeAlias(alias) = self.ast.items.item(item_handle)
                            && self.resolved.item_symbol(self.dense_index, item_handle)
                                == Some(alias_symbol)
                        {
                            Some(alias)
                        } else {
                            None
                        }
                    })?;
                    if !alias.expansion.is_valid() {
                        return None;
                    }
                    let TypeReferenceNode::Callable { signature } =
                        self.ast.type_references.type_reference(alias.expansion)
                    else {
                        return None;
                    };
                    let (supplied_lifetimes, supplied_arguments) =
                        match self.ast.type_references.type_reference(binder_reference) {
                            TypeReferenceNode::Generic {
                                lifetime_arguments,
                                arguments,
                                ..
                            } => (
                                lifetime_arguments.as_slice(),
                                self.ast.type_references.type_reference_handles(*arguments),
                            ),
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
                            | TypeReferenceNode::Unit => (&[][..], &[][..]),
                        };
                    let lifetime_subst: Vec<(String, CanonicalLifetime)> = alias
                        .lifetime_parameters
                        .iter()
                        .zip(supplied_lifetimes.iter())
                        .map(|(alias_lifetime, supplied_lifetime)| {
                            let supplied_name = supplied_lifetime.as_str(self.ast);
                            let canonical = outer_lifetimes
                                .iter()
                                .position(|&outer| outer == supplied_name)
                                .map(CanonicalLifetime::Outer)
                                .unwrap_or_else(|| {
                                    CanonicalLifetime::Named(supplied_name.to_owned())
                                });
                            (alias_lifetime.as_str(self.ast).to_owned(), canonical)
                        })
                        .collect();
                    let alias_type_params: Vec<_> = self
                        .ast
                        .items
                        .type_parameters(alias.type_parameters)
                        .to_vec();
                    let supplied_args_vec: Vec<TypeReferenceHandle> = supplied_arguments.to_vec();
                    let mut type_subst: Vec<(String, CanonicalBinderType)> = Vec::new();
                    for (alias_param, supplied_arg) in
                        alias_type_params.iter().zip(supplied_args_vec.iter())
                    {
                        let canonical = self.canonicalize_binder_type(
                            *supplied_arg,
                            outer_lifetimes,
                            outer_types,
                            &[],
                            &[],
                            &[],
                            trait_bindings,
                            fallback_span,
                            0,
                        );
                        type_subst.push((alias_param.name.as_str(self.ast).to_owned(), canonical));
                    }
                    (*signature, lifetime_subst, type_subst)
                }
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::Constrained { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_)
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::Unit => return None,
            };

        let callable_sig = self.ast.items.state_signature(callable_sig_handle);
        let binder_lifetimes: Vec<&str> = callable_sig
            .lifetime_parameters
            .iter()
            .map(|lifetime| lifetime.as_str(self.ast))
            .collect();
        let parameter_handles: Vec<_> = self
            .ast
            .items
            .state_parameters(callable_sig.parameters)
            .to_vec();
        let mut parameters = Vec::with_capacity(parameter_handles.len());
        for parameter_handle in parameter_handles {
            let parameter_type_ref = self
                .ast
                .items
                .state_parameter(parameter_handle)
                .type_reference;
            parameters.push(self.canonicalize_binder_type(
                parameter_type_ref,
                outer_lifetimes,
                outer_types,
                &binder_lifetimes,
                &alias_lifetime_subst,
                &alias_type_subst,
                trait_bindings,
                fallback_span,
                0,
            ));
        }
        let return_type = if callable_sig.return_type.is_valid() {
            self.canonicalize_binder_type(
                callable_sig.return_type,
                outer_lifetimes,
                outer_types,
                &binder_lifetimes,
                &alias_lifetime_subst,
                &alias_type_subst,
                trait_bindings,
                fallback_span,
                0,
            )
        } else {
            CanonicalBinderType::Unit
        };

        Some(CanonicalCallableBinder {
            binder_lifetime_count: binder_lifetimes.len(),
            parameters,
            return_type,
        })
    }

    pub(super) fn canonicalize_binder_type(
        &mut self,
        type_ref: TypeReferenceHandle,
        outer_lifetimes: &[&str],
        outer_types: &[&str],
        binder_lifetimes: &[&str],
        alias_lifetime_subst: &[(String, CanonicalLifetime)],
        alias_type_subst: &[(String, CanonicalBinderType)],
        trait_bindings: &[(u32, TypeId)],
        fallback_span: SourceSpan,
        depth: usize,
    ) -> CanonicalBinderType {
        if !type_ref.is_valid() || depth > 16 {
            return CanonicalBinderType::Other;
        }
        match self.ast.type_references.type_reference(type_ref) {
            TypeReferenceNode::Unit => CanonicalBinderType::Unit,
            TypeReferenceNode::Constrained { base_type, .. } => self.canonicalize_binder_type(
                *base_type,
                outer_lifetimes,
                outer_types,
                binder_lifetimes,
                alias_lifetime_subst,
                alias_type_subst,
                trait_bindings,
                fallback_span,
                depth + 1,
            ),
            TypeReferenceNode::Reference {
                referee,
                access,
                lifetime,
            } => {
                let canonical_lifetime = match lifetime {
                    None => CanonicalLifetime::Elided,
                    Some(lifetime_ident) => {
                        let lifetime_name = lifetime_ident.as_str(self.ast);
                        if let Some(index) = binder_lifetimes
                            .iter()
                            .position(|&candidate| candidate == lifetime_name)
                        {
                            CanonicalLifetime::Binder(index)
                        } else if let Some((_, substituted)) = alias_lifetime_subst
                            .iter()
                            .find(|(alias_name, _)| alias_name == lifetime_name)
                        {
                            substituted.clone()
                        } else if let Some(index) = outer_lifetimes
                            .iter()
                            .position(|&candidate| candidate == lifetime_name)
                        {
                            CanonicalLifetime::Outer(index)
                        } else {
                            CanonicalLifetime::Named(lifetime_name.to_owned())
                        }
                    }
                };
                let canonical_referee = self.canonicalize_binder_type(
                    *referee,
                    outer_lifetimes,
                    outer_types,
                    binder_lifetimes,
                    alias_lifetime_subst,
                    alias_type_subst,
                    trait_bindings,
                    fallback_span,
                    depth + 1,
                );
                CanonicalBinderType::Reference {
                    access: *access,
                    lifetime: canonical_lifetime,
                    referee: Box::new(canonical_referee),
                }
            }
            TypeReferenceNode::Slice { element_type } => {
                let canonical_element = self.canonicalize_binder_type(
                    *element_type,
                    outer_lifetimes,
                    outer_types,
                    binder_lifetimes,
                    alias_lifetime_subst,
                    alias_type_subst,
                    trait_bindings,
                    fallback_span,
                    depth + 1,
                );
                CanonicalBinderType::Slice(Box::new(canonical_element))
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                let canonical_element = self.canonicalize_binder_type(
                    *element_type,
                    outer_lifetimes,
                    outer_types,
                    binder_lifetimes,
                    alias_lifetime_subst,
                    alias_type_subst,
                    trait_bindings,
                    fallback_span,
                    depth + 1,
                );
                let canonical_length = match length {
                    FixedArrayLength::Literal(count) => Some(*count),
                    FixedArrayLength::ConstParameter(_)
                    | FixedArrayLength::ConstCall(_)
                    | FixedArrayLength::Expression(_) => None,
                };
                CanonicalBinderType::FixedArray {
                    element: Box::new(canonical_element),
                    length: canonical_length,
                }
            }
            TypeReferenceNode::Named(ident) => {
                let name = ident.as_str(self.ast);
                if let Some((_, substituted)) = alias_type_subst
                    .iter()
                    .find(|(alias_name, _)| alias_name == name)
                {
                    return substituted.clone();
                }
                if let Some(index) = outer_types.iter().position(|&candidate| candidate == name) {
                    return CanonicalBinderType::OuterTypeParam(index);
                }
                if let Some(symbol) = self.resolved.type_symbol(self.dense_index, type_ref)
                    && let Some(&(_, bound_type)) = trait_bindings
                        .iter()
                        .find(|&&(param_symbol, _)| param_symbol == symbol.raw())
                {
                    return CanonicalBinderType::Lowered(bound_type);
                }
                if let Some(lowered) = self.lower_type_reference(type_ref, fallback_span) {
                    return CanonicalBinderType::Lowered(lowered);
                }
                CanonicalBinderType::Named(name.to_owned())
            }
            TypeReferenceNode::Generic {
                base_name,
                lifetime_arguments,
                arguments,
            } => {
                let base = base_name.as_str(self.ast).to_owned();
                let canonical_lifetimes: Vec<CanonicalLifetime> = lifetime_arguments
                    .iter()
                    .map(|lifetime_ident| {
                        let lifetime_name = lifetime_ident.as_str(self.ast);
                        if let Some(index) = binder_lifetimes
                            .iter()
                            .position(|&candidate| candidate == lifetime_name)
                        {
                            CanonicalLifetime::Binder(index)
                        } else if let Some((_, substituted)) = alias_lifetime_subst
                            .iter()
                            .find(|(alias_name, _)| alias_name == lifetime_name)
                        {
                            substituted.clone()
                        } else if let Some(index) = outer_lifetimes
                            .iter()
                            .position(|&candidate| candidate == lifetime_name)
                        {
                            CanonicalLifetime::Outer(index)
                        } else {
                            CanonicalLifetime::Named(lifetime_name.to_owned())
                        }
                    })
                    .collect();
                let argument_handles: Vec<TypeReferenceHandle> = self
                    .ast
                    .type_references
                    .type_reference_handles(*arguments)
                    .to_vec();
                let canonical_arguments = argument_handles
                    .into_iter()
                    .map(|argument| {
                        self.canonicalize_binder_type(
                            argument,
                            outer_lifetimes,
                            outer_types,
                            binder_lifetimes,
                            alias_lifetime_subst,
                            alias_type_subst,
                            trait_bindings,
                            fallback_span,
                            depth + 1,
                        )
                    })
                    .collect();
                CanonicalBinderType::Generic {
                    base,
                    lifetimes: canonical_lifetimes,
                    arguments: canonical_arguments,
                }
            }
            TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::SomeOpening(_) => CanonicalBinderType::Other,
        }
    }

    pub(super) fn collect_normalized_ensures_conjuncts(
        &self,
        contracts: arena::HandleSpan<CapabilityContract>,
        param_names: &[String],
    ) -> Vec<String> {
        fn normalize_expr(
            ast: &SyntaxTrees,
            expr: ExpressionHandle,
            param_names: &[String],
        ) -> String {
            match ast.expressions.expression(expr) {
                ExpressionNode::Name { members, .. } => {
                    let path = ast.expressions.identifier_path_members(*members);
                    if path.len() == 1 {
                        let name = path[0].as_str(ast);
                        if let Some(pos) = param_names.iter().position(|p| p == name) {
                            return format!("$p{pos}");
                        }
                        return name.to_owned();
                    }
                    path.iter()
                        .map(|i| i.as_str(ast))
                        .collect::<Vec<_>>()
                        .join("::")
                }
                ExpressionNode::Integer(lit) => lit
                    .value_u64()
                    .map(|v| v.to_string())
                    .unwrap_or_else(|| "int".to_owned()),
                ExpressionNode::Binary(bin) => format!(
                    "({:?} {} {})",
                    bin.operator,
                    normalize_expr(ast, bin.left, param_names),
                    normalize_expr(ast, bin.right, param_names)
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
                | ExpressionNode::Membership(_)
                | ExpressionNode::Member(_)
                | ExpressionNode::Borrow(_)
                | ExpressionNode::Range(_)
                | ExpressionNode::RequirementBinding(_)
                | ExpressionNode::StructLiteral(_)
                | ExpressionNode::String(_)
                | ExpressionNode::Unary(_)
                | ExpressionNode::TypeExpression(_)
                | ExpressionNode::ZeroValue(_) => format!("?{expr:?}"),
            }
        }
        let mut out = Vec::new();
        let mut stack: Vec<ExpressionHandle> = Vec::new();
        for contract in self.ast.items.capability_contracts(contracts) {
            if !matches!(contract.kind, CapabilityContractKind::Ensures) {
                continue;
            }
            for fact in self.ast.items.proof_facts(contract.facts) {
                if let ProofFact::Expression(expr) = fact
                    && expr.is_valid()
                {
                    stack.push(*expr);
                }
            }
        }
        while let Some(expr) = stack.pop() {
            if let ExpressionNode::Binary(bin) = self.ast.expressions.expression(expr)
                && bin.operator == BinaryOperator::And
            {
                stack.push(bin.left);
                stack.push(bin.right);
            } else {
                out.push(normalize_expr(self.ast, expr, param_names));
            }
        }
        out
    }

    pub(super) fn check_const_callable_ensures_for_signature(
        &mut self,
        sig_handle: syntax_trees::item::StateSignatureHandle,
        static_args: &[StaticMachineArgument],
        span: SourceSpan,
    ) {
        let sig = self.ast.items.state_signature(sig_handle);
        let type_params = self.ast.items.type_parameters(sig.type_parameters).to_vec();
        for (idx, tp) in type_params.iter().enumerate() {
            let syntax_trees::item::TypeParameterKind::Const { type_reference } = tp.kind else {
                continue;
            };
            let Some(static_arg) = static_args.get(idx) else {
                continue;
            };
            let Some(supplied) = self
                .resolved
                .static_argument_symbol(self.dense_index, static_arg)
            else {
                continue;
            };
            let Some(alias_symbol) = self.resolved.type_symbol(self.dense_index, type_reference)
            else {
                continue;
            };
            let expected_callable_sig = self.ast.roots.items.iter().find_map(|&item_handle| {
                if let Item::TypeAlias(alias) = self.ast.items.item(item_handle)
                    && self.resolved.item_symbol(self.dense_index, item_handle)
                        == Some(alias_symbol)
                    && alias.expansion.is_valid()
                    && let TypeReferenceNode::Callable { signature } =
                        self.ast.type_references.type_reference(alias.expansion)
                {
                    Some(*signature)
                } else {
                    None
                }
            });
            let Some(expected_sig_handle) = expected_callable_sig else {
                continue;
            };
            let expected_sig = self.ast.items.state_signature(expected_sig_handle);
            let expected_params: Vec<String> = self
                .ast
                .items
                .state_parameters(expected_sig.parameters)
                .iter()
                .map(|&h| {
                    self.ast
                        .items
                        .state_parameter(h)
                        .name
                        .as_str(self.ast)
                        .to_owned()
                })
                .collect();
            let expected_conjuncts =
                self.collect_normalized_ensures_conjuncts(expected_sig.contracts, &expected_params);
            if expected_conjuncts.is_empty() {
                continue;
            }
            let supplied_machine = self.ast.roots.items.iter().find_map(|&item_handle| {
                if let Item::Machine(m) = self.ast.items.item(item_handle)
                    && self.resolved.item_symbol(self.dense_index, item_handle) == Some(supplied)
                {
                    Some(m)
                } else {
                    None
                }
            });
            let Some(machine) = supplied_machine else {
                continue;
            };
            let Some(&first_state_handle) = self.ast.items.state_handles(machine.states).first()
            else {
                continue;
            };
            let first_state = self.ast.items.state(first_state_handle);
            let supplied_params: Vec<String> = self
                .ast
                .items
                .state_parameters(first_state.parameters)
                .iter()
                .map(|&h| {
                    self.ast
                        .items
                        .state_parameter(h)
                        .name
                        .as_str(self.ast)
                        .to_owned()
                })
                .collect();
            let mut supplied_conjuncts =
                self.collect_normalized_ensures_conjuncts(machine.contracts, &supplied_params);
            supplied_conjuncts.extend(
                self.collect_normalized_ensures_conjuncts(first_state.contracts, &supplied_params),
            );
            if expected_conjuncts
                .iter()
                .any(|req| !supplied_conjuncts.contains(req))
            {
                self.record_diagnostic(
                    TypeRefusalKind::ContractMismatch,
                    span,
                    None,
                    None,
                    format!(
                        "cannot prove the normal return guarantee of `{}`",
                        machine.name.as_str(self.ast)
                    ),
                );
            }
        }
    }
}
