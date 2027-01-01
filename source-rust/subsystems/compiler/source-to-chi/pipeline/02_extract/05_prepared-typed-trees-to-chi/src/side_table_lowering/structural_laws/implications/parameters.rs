// The kernel substitutes levels. Types and propositions are ordinary
// binders with distinct sort domains, applied in written order.
use super::*;
use syntax_trees::expression::StaticMachineArgument;
use syntax_trees::item::{TypeParameter, TypeParameterKind};

#[derive(Clone, Copy)]
pub(super) enum Parameter {
    Level,
    SortBinder(Option<u32>),
    TermBinder,
    ImplicitTypeLevel,
}

pub(super) struct Definition {
    pub(super) index: u32,
    pub(super) layout: std::ops::Range<usize>,
}

pub(in crate::side_table_lowering::structural_laws) fn has_sort_or_level_parameter(
    context: &SideTableContext<'_>,
    parameters: &[TypeParameter],
) -> bool {
    parameters.iter().any(|parameter| match &parameter.kind {
        TypeParameterKind::Value { type_reference } => matches!(
            context
                .resolved
                .type_symbol(context.dense_index, *type_reference)
                .and_then(|symbol| context.resolved.intrinsic(symbol.raw())),
            Some(
                IntrinsicDeclaration::UniverseLevel
                    | IntrinsicDeclaration::TypeWitness
                    | IntrinsicDeclaration::Strict
            )
        ),
        TypeParameterKind::Proposition {
            contract: Some(prop_sig),
        } => matches!(
            context
                .resolved
                .type_symbol(context.dense_index, prop_sig.result)
                .and_then(|symbol| context.resolved.intrinsic(symbol.raw())),
            Some(IntrinsicDeclaration::TypeWitness | IntrinsicDeclaration::Strict)
        ),
        _ => false,
    })
}

impl<'syntax> Reader<'_, 'syntax> {
    pub(super) fn proposition_signature_ty(
        &mut self,
        binders: &mut Vec<Binder<'syntax>>,
        prop_sig: &syntax_trees::item::PropositionParameterSignature,
    ) -> Option<TermHandle> {
        let syntax = self.context.syntax;
        let saved_len = binders.len();
        let saved_scope = self.scope;
        let mut param_domains = Vec::new();
        for &handle in syntax.items.state_parameters(prop_sig.parameters) {
            let param = syntax.items.state_parameter(handle);
            let Some(domain) = self.reference_ty(binders, param.type_reference) else {
                binders.truncate(saved_len);
                self.scope = saved_scope;
                return None;
            };
            let param_sym = self
                .context
                .resolved
                .parameter_symbol(param.name.source_span());
            binders.push(Binder {
                symbol: param_sym,
                pattern_name: Some(param.name.as_str(syntax)),
                ty: domain,
                kind: BinderKind::Parameter,
            });
            self.bind_name(domain, Some(param.name.as_str(syntax)));
            param_domains.push(domain);
        }
        let codomain = self.reference_ty(binders, prop_sig.result);
        binders.truncate(saved_len);
        self.scope = saved_scope;
        let mut result = codomain?;
        for domain in param_domains.into_iter().rev() {
            result = self.signature.arena.insert(Term::Pi {
                domain,
                codomain: result,
            });
        }
        Some(result)
    }

    pub(super) fn parameters(
        &mut self,
        binders: &mut Vec<Binder<'syntax>>,
        domains: &mut Vec<TermHandle>,
        parameters: &[TypeParameter],
    ) -> Option<std::ops::Range<usize>> {
        let start = self.layouts.len();
        let resolved = self.context.resolved;
        for parameter in parameters {
            let symbol = resolved.parameter_symbol(parameter.name.source_span())?;
            match &parameter.kind {
                TypeParameterKind::Value { type_reference } => {
                    let domain = resolved.type_symbol(self.context.dense_index, *type_reference);
                    match domain.and_then(|sym| resolved.intrinsic(sym.raw())) {
                        Some(IntrinsicDeclaration::UniverseLevel) => {
                            self.levels.push(symbol);
                            self.layouts.push(Parameter::Level);
                        }
                        Some(
                            intrinsic @ (IntrinsicDeclaration::TypeWitness
                            | IntrinsicDeclaration::Strict),
                        ) => {
                            let sort = self.sort(*type_reference, intrinsic)?;
                            let level_index = match sort.level_ref() {
                                Level::Parameter(index) => Some(*index),
                                _ => None,
                            };
                            self.sort_binders.push((symbol, sort.level()));
                            let sort_term = self.signature.arena.insert(Term::Sort(sort));
                            domains.push(sort_term);
                            binders.push(Binder {
                                symbol: Some(symbol),
                                pattern_name: None,
                                ty: sort_term,
                                kind: BinderKind::Parameter,
                            });
                            self.bind_name(
                                sort_term,
                                Some(parameter.name.as_str(self.context.syntax)),
                            );
                            self.layouts.push(Parameter::SortBinder(level_index));
                        }
                        _ => {
                            let ty = self.reference_ty(binders, *type_reference)?;
                            domains.push(ty);
                            binders.push(Binder {
                                symbol: Some(symbol),
                                pattern_name: None,
                                ty,
                                kind: BinderKind::Parameter,
                            });
                            self.bind_name(ty, Some(parameter.name.as_str(self.context.syntax)));
                            self.layouts.push(Parameter::TermBinder);
                        }
                    }
                }
                TypeParameterKind::Proposition {
                    contract: Some(prop_sig),
                } => {
                    let prop_ty = self.proposition_signature_ty(binders, prop_sig)?;
                    domains.push(prop_ty);
                    binders.push(Binder {
                        symbol: Some(symbol),
                        pattern_name: None,
                        ty: prop_ty,
                        kind: BinderKind::Parameter,
                    });
                    self.bind_name(prop_ty, Some(parameter.name.as_str(self.context.syntax)));
                    self.layouts.push(Parameter::TermBinder);
                }
                _ => return None,
            }
        }
        Some(start..self.layouts.len())
    }

    fn level_parameter(&self, symbol: SymbolId) -> Option<Level> {
        let position = self.levels.iter().position(|&level| level == symbol)?;
        Some(Level::Parameter(u32::try_from(position).ok()?))
    }

    fn expression_level(&self, expression: ExpressionHandle) -> Option<Level> {
        let context = self.context;
        match context.syntax.expressions.expression(expression) {
            ExpressionNode::Integer(literal) => {
                Some(Level::Constant(u32::try_from(literal.value_u64()?).ok()?))
            }
            ExpressionNode::Name {
                application: None, ..
            } => self.level_parameter(
                context
                    .resolved
                    .expression_symbol(context.dense_index, expression)?,
            ),
            ExpressionNode::Binary(binary) => {
                if binary.operator != syntax_trees::expression::BinaryOperator::Add {
                    return None;
                }
                let base = self.expression_level(binary.left)?;
                let ExpressionNode::Integer(offset) =
                    context.syntax.expressions.expression(binary.right)
                else {
                    return None;
                };
                let steps = u32::try_from(offset.value_u64()?).ok()?;
                let mut level = base;
                for _ in 0..steps {
                    level = Level::Successor(Box::new(level));
                }
                Some(level)
            }
            ExpressionNode::Call(_) => {
                let call = context.syntax.expressions.call(expression);
                if !call.callee.is_valid()
                    || call.receiver.is_valid()
                    || call.is_runtime_invoke
                    || !call.machine_arguments.is_empty()
                    || !call.lifetime_arguments.is_empty()
                    || !call.evidence_arguments.is_empty()
                    || call
                        .operational_acknowledgement
                        .has_waiting_acknowledgement()
                {
                    return None;
                }
                let ExpressionNode::Name {
                    application: None, ..
                } = context.syntax.expressions.expression(call.callee)
                else {
                    return None;
                };
                let callee_symbol = context
                    .resolved
                    .expression_symbol(context.dense_index, call.callee)?;
                if context.resolved.intrinsic(callee_symbol.raw())
                    != Some(IntrinsicDeclaration::ProofMaximumLevel)
                {
                    return None;
                }
                let [left_expr, right_expr] = context
                    .syntax
                    .expressions
                    .expression_handles(call.arguments)
                else {
                    return None;
                };
                let left = self.expression_level(*left_expr)?;
                let right = self.expression_level(*right_expr)?;
                Some(Level::Maximum(Box::new(left), Box::new(right)))
            }
            _ => None,
        }
    }

    pub(super) fn reference_level(&self, handle: TypeReferenceHandle) -> Option<Level> {
        let context = self.context;
        match context.syntax.type_references.type_reference(handle) {
            TypeReferenceNode::ConstExpression(expr) => self.expression_level(*expr),
            TypeReferenceNode::Named(_) => {
                self.level_parameter(context.resolved.type_symbol(context.dense_index, handle)?)
            }
            _ => None,
        }
    }

    pub(super) fn static_level(&self, argument: &StaticMachineArgument) -> Option<Level> {
        if argument.application.is_some() || argument.evidence_projection.is_some() {
            return None;
        }
        if let Some(literal) = &argument.const_literal {
            return Some(Level::Constant(u32::try_from(literal.value_u64()?).ok()?));
        }
        if argument.type_reference.is_valid() {
            return self.reference_level(argument.type_reference);
        }
        self.level_parameter(
            self.context
                .resolved
                .static_argument_symbol(self.context.dense_index, argument)?,
        )
    }

    pub(super) fn static_carrier_type(
        &mut self,
        binders: &[Binder<'syntax>],
        argument: &StaticMachineArgument,
    ) -> Option<TermHandle> {
        if let Some(projection) = &argument.evidence_projection {
            return self.project_static_evidence_argument(binders, argument, projection);
        }
        if argument.const_literal.is_some() {
            return None;
        }
        if argument.type_reference.is_valid() {
            return self.reference_ty(binders, argument.type_reference);
        }
        if let Some(application) = &argument.application {
            if !application.lifetime_arguments.is_empty() || application.member.is_valid() {
                return None;
            }
            if let Some(wrapper) = foundation_wrapper(self.context, &argument.path) {
                let [inner] = application.arguments.as_ref() else {
                    return None;
                };
                let ty = self.static_carrier_type(binders, inner)?;
                return Some(match wrapper {
                    FoundationWrapper::Squash => self.signature.arena.insert(Term::Squash { ty }),
                    FoundationWrapper::Box => self.signature.arena.insert(Term::Box { ty }),
                });
            }
            let symbol = self
                .context
                .resolved
                .static_argument_symbol(self.context.dense_index, argument)?;
            if is_boolean_symbol(self.context, symbol) {
                return Some(self.signature.arena.insert(Term::Two));
            }
            return self.apply_static_type(binders, &argument.path, symbol, &application.arguments);
        }
        let symbol = self
            .context
            .resolved
            .static_argument_symbol(self.context.dense_index, argument)?;
        self.named_type_or_variable(binders, symbol)
    }

    pub(super) fn instantiate_layout(
        &mut self,
        binders: &[Binder<'syntax>],
        layout_range: std::ops::Range<usize>,
        arguments: &[StaticMachineArgument],
    ) -> Option<(Vec<Level>, Vec<TermHandle>)> {
        let layout: Vec<Parameter> = self.layouts[layout_range].to_vec();
        // Only leading levels can be omitted. Recover them from
        // declared sort levels, without consulting the definition body.
        let omitted = layout.len().checked_sub(arguments.len())?;
        if !layout[..omitted]
            .iter()
            .all(|p| matches!(p, Parameter::Level))
        {
            return None;
        }
        let mut levels = vec![None; omitted];
        let mut argument_terms = Vec::new();
        for (&slot, argument) in layout[omitted..].iter().zip(arguments) {
            match slot {
                Parameter::Level => levels.push(Some(self.static_level(argument)?)),
                Parameter::SortBinder(parameter) => {
                    let argument_term = self.static_carrier_type(binders, argument)?;
                    if let Some(index) = parameter
                        && let Some(inferred) = levels[..omitted].get_mut(index as usize)
                    {
                        let level = if !argument.type_reference.is_valid()
                            && let Some(symbol) = self
                                .context
                                .resolved
                                .static_argument_symbol(self.context.dense_index, argument)
                            && let Some((_, declared)) =
                                self.sort_binders.iter().find(|(id, _)| *id == symbol)
                        {
                            declared.clone()
                        } else {
                            let kernel_context = self.kernel_context(binders)?;
                            mathematical_kernel::infer_sort(
                                &mut self.signature.arena,
                                &kernel_context,
                                argument_term,
                                &mut Default::default(),
                            )
                            .ok()?
                            .level()
                        };
                        if inferred.as_ref().is_some_and(|previous| *previous != level) {
                            return None;
                        }
                        *inferred = Some(level);
                    }
                    argument_terms.push(argument_term);
                }
                Parameter::TermBinder => {
                    let argument_term = self.static_carrier_type(binders, argument)?;
                    argument_terms.push(argument_term);
                }
                Parameter::ImplicitTypeLevel => {
                    let argument_term = self.static_carrier_type(binders, argument)?;
                    let kernel_context = self.kernel_context(binders)?;
                    let Sort::Type(level) = mathematical_kernel::infer_sort(
                        &mut self.signature.arena,
                        &kernel_context,
                        argument_term,
                        &mut Default::default(),
                    )
                    .ok()?
                    else {
                        return None;
                    };
                    levels.push(Some(level));
                    argument_terms.push(argument_term);
                }
            }
        }
        let levels = levels.into_iter().collect::<Option<Vec<_>>>()?;
        Some((levels, argument_terms))
    }

    pub(super) fn instantiate_layout_type_references(
        &mut self,
        binders: &[Binder<'syntax>],
        layout_range: std::ops::Range<usize>,
        arguments: &[TypeReferenceHandle],
    ) -> Option<(Vec<Level>, Vec<TermHandle>)> {
        let layout: Vec<Parameter> = self.layouts[layout_range].to_vec();
        let omitted = layout.len().checked_sub(arguments.len())?;
        if !layout[..omitted]
            .iter()
            .all(|p| matches!(p, Parameter::Level))
        {
            return None;
        }
        let mut levels = vec![None; omitted];
        let mut argument_terms = Vec::new();
        for (&slot, &argument_ref) in layout[omitted..].iter().zip(arguments) {
            match slot {
                Parameter::Level => levels.push(Some(self.reference_level(argument_ref)?)),
                Parameter::SortBinder(parameter) => {
                    let argument_term = self.reference_ty(binders, argument_ref)?;
                    if let Some(index) = parameter
                        && let Some(inferred) = levels[..omitted].get_mut(index as usize)
                    {
                        let kernel_context = self.kernel_context(binders)?;
                        let level = mathematical_kernel::infer_sort(
                            &mut self.signature.arena,
                            &kernel_context,
                            argument_term,
                            &mut Default::default(),
                        )
                        .ok()?
                        .level();
                        if inferred.as_ref().is_some_and(|previous| *previous != level) {
                            return None;
                        }
                        *inferred = Some(level);
                    }
                    argument_terms.push(argument_term);
                }
                Parameter::TermBinder => {
                    let argument_term = self.reference_ty(binders, argument_ref)?;
                    argument_terms.push(argument_term);
                }
                Parameter::ImplicitTypeLevel => {
                    let argument_term = self.reference_ty(binders, argument_ref)?;
                    let kernel_context = self.kernel_context(binders)?;
                    let Sort::Type(level) = mathematical_kernel::infer_sort(
                        &mut self.signature.arena,
                        &kernel_context,
                        argument_term,
                        &mut Default::default(),
                    )
                    .ok()?
                    else {
                        return None;
                    };
                    levels.push(Some(level));
                    argument_terms.push(argument_term);
                }
            }
        }
        let levels = levels.into_iter().collect::<Option<Vec<_>>>()?;
        Some((levels, argument_terms))
    }

    pub(super) fn instantiate_type_references(
        &mut self,
        binders: &[Binder<'syntax>],
        symbol: SymbolId,
        arguments: &[TypeReferenceHandle],
    ) -> Option<TermHandle> {
        let position = self.lookup_definition(symbol)?;
        let definition = self.definitions[position].1.as_ref()?;
        let declaration = definition.index;
        let layout_range = definition.layout.clone();
        let (levels, argument_terms) =
            self.instantiate_layout_type_references(binders, layout_range, arguments)?;
        let function = self.signature.arena.insert(Term::Constant {
            declaration,
            levels,
        });
        Some(
            self.signature
                .arena
                .apply_arguments(function, &argument_terms),
        )
    }

    pub(super) fn instantiate(
        &mut self,
        binders: &[Binder<'syntax>],
        symbol: SymbolId,
        arguments: &[StaticMachineArgument],
    ) -> Option<TermHandle> {
        let position = self.lookup_definition(symbol)?;
        let definition = self.definitions[position].1.as_ref()?;
        let declaration = definition.index;
        let layout_range = definition.layout.clone();
        let (levels, argument_terms) = self.instantiate_layout(binders, layout_range, arguments)?;
        let function = self.signature.arena.insert(Term::Constant {
            declaration,
            levels,
        });
        Some(
            self.signature
                .arena
                .apply_arguments(function, &argument_terms),
        )
    }
}
