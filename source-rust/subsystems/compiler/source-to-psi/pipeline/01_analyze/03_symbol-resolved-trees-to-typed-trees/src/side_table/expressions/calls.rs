// Types call and binary expressions in Stage 03, including receiver-method dispatch, free-machine overload disambiguation, static/const-trait argument checks, and generic signature instantiation.

use super::*;

// Only a freshly produced truth value can take its width from the
// selected formal. A stored value or an operator machine has a fixed type.
#[derive(Clone, Copy)]
enum OverloadArgument {
    Truth,
    Fixed(TypeId),
}

impl OverloadArgument {
    fn inferred_type(self) -> TypeId {
        match self {
            Self::Truth => TypeId::BOOL,
            Self::Fixed(ty) => ty,
        }
    }
}

#[derive(Clone, Copy)]
enum ArgumentUse {
    OverloadCandidate,
    ComparisonOperand,
    InferredConstant,
}

enum MissingOperator {
    QualifiedComparison,
    QualifiedArithmetic,
    Builtin(TypeRefusalKind),
}

impl<'input> SideTableTyper<'input> {
    // A callback binder may rename its own generic parameters. Compare
    // their positions under identical reference modes, preserving all
    // concrete types exactly (including array lengths and Never).
    fn callback_type_matches(&self, mut formal: TypeId, mut supplied: TypeId) -> bool {
        while formal != supplied {
            let pool = &self.typed.type_pool;
            let (Some(expected), Some(actual)) = (pool.row(formal), pool.row(supplied)) else {
                return false;
            };
            if expected.kind != actual.kind || expected.data_second != actual.data_second {
                return false;
            }
            if expected.kind == TypeKind::GenericParam {
                return true;
            }
            if expected.kind != TypeKind::Reference {
                return false;
            }
            let (Some(left), Some(right)) = (
                TypeId::new(expected.data_first),
                TypeId::new(actual.data_first),
            ) else {
                return false;
            };
            formal = left;
            supplied = right;
        }
        true
    }

    /// A static value must match its instantiated carrier even if the body never reads it.
    pub(super) fn check_const_trait_arguments(
        &mut self,
        owner: u32,
        static_args: &[StaticMachineArgument],
        call_bindings: &[(u32, TypeId)],
        span: SourceSpan,
    ) {
        let const_entries: Vec<(u32, Option<TypeId>, bool)> = self
            .generic_params
            .for_owner(owner)
            .filter(|entry| entry.is_const)
            .map(|entry| (entry.param_index, entry.const_type, entry.is_value_param))
            .collect();
        if const_entries.is_empty() {
            return;
        }
        let total_entries = self.generic_params.owner_count(owner);
        let align_const =
            static_args.len() < total_entries && static_args.len() == const_entries.len();
        let mut effective_call_bindings = call_bindings.to_vec();
        for (const_idx, &(param_index, _, _)) in const_entries.iter().enumerate() {
            let Some(param_symbol) = self
                .generic_params
                .param_by_index(owner, param_index)
                .and_then(|entry| entry.param_symbol)
            else {
                continue;
            };
            if effective_call_bindings
                .iter()
                .any(|&(bound_symbol, _)| bound_symbol == param_symbol.raw())
            {
                continue;
            }
            let arg_pos = if align_const {
                const_idx
            } else {
                param_index as usize
            };
            let Some(argument) = static_args.get(arg_pos) else {
                continue;
            };
            let Some(supplied) = self
                .resolved
                .static_argument_symbol(self.dense_index, argument)
            else {
                continue;
            };
            if self.resolved.conformance_trait(supplied).is_none() {
                continue;
            }
            let lowered_conf_args = self
                .lower_conformance_application_arguments(supplied, argument, span)
                .unwrap_or_default();
            let supplied_type = if lowered_conf_args.is_empty() {
                self.typed.type_pool.intern_data(supplied.raw())
            } else {
                self.typed
                    .type_pool
                    .intern_generic_instance(supplied.raw(), &lowered_conf_args)
            };
            effective_call_bindings.push((param_symbol.raw(), supplied_type));
        }
        for (const_idx, (param_index, const_ty_opt, is_value_param)) in
            const_entries.into_iter().enumerate()
        {
            let Some(const_ty) = const_ty_opt else {
                continue;
            };
            let Some(trait_row) = self.typed.type_pool.row(const_ty) else {
                continue;
            };
            if trait_row.kind == TypeKind::Machine && !is_value_param {
                let arg_pos = if align_const {
                    const_idx
                } else {
                    param_index as usize
                };
                let Some(argument) = static_args.get(arg_pos) else {
                    continue;
                };
                let Some(supplied) = self
                    .resolved
                    .static_argument_symbol(self.dense_index, argument)
                else {
                    continue;
                };
                let expected_sig = substitute_type(
                    &mut self.typed.type_pool,
                    const_ty,
                    &effective_call_bindings,
                );
                let Some(actual_sig) = self.symbol_type(supplied) else {
                    continue;
                };
                let Some(arguments) =
                    self.lower_conformance_application_arguments(supplied, argument, span)
                else {
                    self.record_refusal(
                        TypeRefusalKind::ContractMismatch,
                        span,
                        Some(expected_sig),
                        Some(actual_sig),
                    );
                    continue;
                };
                let supplied_bindings =
                    generic_bindings_for_owner(&self.generic_params, supplied.raw(), &arguments);
                let actual_sig =
                    substitute_type(&mut self.typed.type_pool, actual_sig, &supplied_bindings);
                let (Some(exp_row), Some(act_row)) = (
                    self.typed.type_pool.row(expected_sig),
                    self.typed.type_pool.row(actual_sig),
                ) else {
                    continue;
                };
                if exp_row.kind != TypeKind::Machine || act_row.kind != TypeKind::Machine {
                    continue;
                }
                let callback_name = argument
                    .selected_members(self.ast)
                    .last()
                    .map(|ident| ident.as_str(self.ast))
                    .unwrap_or("callback");
                let param_name = self
                    .generic_params
                    .param_by_index(owner, param_index)
                    .map(|entry| entry.param_name.as_ref())
                    .unwrap_or("callback");
                let owner_name = if let Some(Item::Machine(machine)) =
                    SymbolId::new(owner).and_then(|sym| self.root_declaration(sym))
                {
                    machine.name.as_str(self.ast)
                } else {
                    "machine"
                };
                let exp_ret = TypeId::new(exp_row.data_third).unwrap_or(TypeId::UNIT);
                let act_ret = TypeId::new(act_row.data_third).unwrap_or(TypeId::UNIT);
                if !self.callback_type_matches(exp_ret, act_ret) {
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        span,
                        Some(exp_ret),
                        Some(act_ret),
                        format!(
                            "`{callback_name}` does not satisfy the callback binder of `{owner_name}::{param_name}`: its result type is not the binder's"
                        ),
                    );
                } else {
                    let exp_params = self
                        .typed
                        .type_pool
                        .arguments_slice(exp_row.data_first, exp_row.data_second);
                    let act_params = self
                        .typed
                        .type_pool
                        .arguments_slice(act_row.data_first, act_row.data_second);
                    let params_match = exp_params.len() == act_params.len()
                        && exp_params.iter().zip(act_params).all(|(expected, actual)| {
                            TypeId::new(*expected)
                                .zip(TypeId::new(*actual))
                                .is_some_and(|(formal, supplied)| {
                                    self.callback_type_matches(formal, supplied)
                                })
                        });
                    if !params_match {
                        self.record_diagnostic(
                            TypeRefusalKind::ContractMismatch,
                            span,
                            Some(expected_sig),
                            Some(actual_sig),
                            format!(
                                "`{callback_name}` does not satisfy the callback binder of `{owner_name}::{param_name}`: its parameter signature is not the binder's"
                            ),
                        );
                    }
                }
                continue;
            }
            if !matches!(trait_row.kind, TypeKind::Data | TypeKind::GenericInstance) {
                continue;
            }
            let required_trait_raw = trait_row.data_first;
            let Some(required_trait) = SymbolId::new(required_trait_raw) else {
                continue;
            };
            let Some(required_name) = self
                .find_trait_schema(required_trait_raw)
                .map(|schema| schema.name.clone())
            else {
                continue;
            };
            let arg_pos = if align_const {
                const_idx
            } else {
                param_index as usize
            };
            let Some(argument) = static_args.get(arg_pos) else {
                continue;
            };
            let Some(supplied) = self
                .resolved
                .static_argument_symbol(self.dense_index, argument)
            else {
                continue;
            };
            let Some(implemented) = self.resolved.conformance_trait(supplied) else {
                // Forwarded `const O: Trait<...>` generic parameter from the enclosing machine.
                let arg_span = argument
                    .selected_members(self.ast)
                    .last()
                    .map(|ident| ident.source_span())
                    .unwrap_or(span);
                let supplied_leaf = argument
                    .selected_members(self.ast)
                    .last()
                    .map(|ident| ident.as_str(self.ast))
                    .unwrap_or("");
                let forwarded_const_ty = self
                    .active_generic_params
                    .iter()
                    .rev()
                    .find(|param| {
                        param.param_symbol == Some(supplied)
                            || param.param_name.as_ref() == supplied_leaf
                    })
                    .and_then(|param| param.const_type);
                if let Some(param_const_ty) = forwarded_const_ty
                    && let Some(param_row) = self.typed.type_pool.row(param_const_ty)
                    && matches!(param_row.kind, TypeKind::Data | TypeKind::GenericInstance)
                    && let Some(supplied_trait) = SymbolId::new(param_row.data_first)
                    && let Some(supplied_trait_name) = self
                        .find_trait_schema(supplied_trait.raw())
                        .map(|schema| schema.name.clone())
                {
                    if !self.trait_inherits_or_equals(supplied_trait, required_trait) {
                        self.record_diagnostic(
                            TypeRefusalKind::ContractMismatch,
                            arg_span,
                            None,
                            None,
                            format!(
                                "`{supplied_leaf}` implements `{supplied_trait_name}`, which belongs to another declared schema than `{required_name}` (ConformanceMismatch)"
                            ),
                        );
                    } else if trait_row.kind == TypeKind::GenericInstance
                        && param_row.kind == TypeKind::GenericInstance
                        && supplied_trait == required_trait
                    {
                        let required_args: Vec<TypeId> = self
                            .typed
                            .type_pool
                            .arguments_slice(trait_row.data_second, trait_row.data_third)
                            .to_vec()
                            .into_iter()
                            .filter_map(TypeId::new)
                            .map(|arg| {
                                substitute_type(
                                    &mut self.typed.type_pool,
                                    arg,
                                    &effective_call_bindings,
                                )
                            })
                            .collect();
                        let supplied_args: Vec<TypeId> = self
                            .typed
                            .type_pool
                            .arguments_slice(param_row.data_second, param_row.data_third)
                            .to_vec()
                            .into_iter()
                            .filter_map(TypeId::new)
                            .collect();
                        let args_ok = required_args.len() == supplied_args.len()
                            && required_args
                                .iter()
                                .zip(supplied_args.iter())
                                .all(|(&req, &act)| self.const_arguments_compatible(req, act));
                        if !args_ok {
                            self.record_diagnostic(
                                TypeRefusalKind::ContractMismatch,
                                arg_span,
                                None,
                                None,
                                format!(
                                    "cannot prove same-family record indices are equal for `{supplied_leaf}` (ConformanceMismatch)"
                                ),
                            );
                        }
                    }
                }
                continue;
            };
            let arg_span = argument
                .selected_members(self.ast)
                .last()
                .map(|ident| ident.source_span())
                .unwrap_or(span);
            let supplied_leaf = argument
                .selected_members(self.ast)
                .last()
                .map(|ident| ident.as_str(self.ast))
                .unwrap_or("");
            let target = self
                .typed
                .qualifications
                .static_argument_target(implemented.raw(), required_trait_raw)
                .and_then(SymbolId::new);
            let inherits_required = target == Some(required_trait);
            let refined_parent = target.filter(|&parent| parent != required_trait);
            if target.is_none() {
                let implemented_name = self
                    .find_trait_schema(implemented.raw())
                    .map_or("", |schema| schema.name.as_ref());
                self.record_diagnostic(
                    TypeRefusalKind::ContractMismatch,
                    arg_span,
                    None,
                    None,
                    format!(
                        "`{supplied_leaf}` implements `{implemented_name}`, which neither is nor inherits `{required_name}` (ConformanceMismatch)"
                    ),
                );
                continue;
            }
            self.check_operational_refinements(supplied, required_trait, arg_span);
            if trait_row.kind == TypeKind::GenericInstance {
                let required_args: Vec<TypeId> = self
                    .typed
                    .type_pool
                    .arguments_slice(trait_row.data_second, trait_row.data_third)
                    .to_vec()
                    .into_iter()
                    .filter_map(TypeId::new)
                    .map(|arg| {
                        substitute_type(&mut self.typed.type_pool, arg, &effective_call_bindings)
                    })
                    .collect();
                let mut supplied_args = self
                    .conformance_keys
                    .iter()
                    .find(|key| key.alias_symbol == Some(supplied))
                    .map(|key| key.argument_types.clone());
                if let Some(actual_args) = supplied_args.as_mut()
                    && let Some(conf_arg_raws) =
                        self.lower_conformance_application_arguments(supplied, argument, span)
                    && !conf_arg_raws.is_empty()
                {
                    let conf_bindings = generic_bindings_for_owner(
                        &self.generic_params,
                        supplied.raw(),
                        &conf_arg_raws,
                    );
                    if !conf_bindings.is_empty() {
                        for supplied_arg in actual_args.iter_mut() {
                            *supplied_arg = substitute_type(
                                &mut self.typed.type_pool,
                                *supplied_arg,
                                &conf_bindings,
                            );
                        }
                    }
                }
                let matches = if let Some(actual_args) = supplied_args.as_deref() {
                    if inherits_required {
                        self.project_trait_arguments(implemented, actual_args, required_trait)
                            .is_some_and(|projected_supplied| {
                                self.trait_arguments_match(
                                    required_trait,
                                    &required_args,
                                    &projected_supplied,
                                )
                            })
                    } else if let Some(common_parent) = refined_parent {
                        match (
                            self.project_trait_arguments(
                                required_trait,
                                &required_args,
                                common_parent,
                            ),
                            self.project_trait_arguments(implemented, actual_args, common_parent),
                        ) {
                            (Some(projected_required), Some(projected_supplied)) => self
                                .trait_arguments_match(
                                    common_parent,
                                    &projected_required,
                                    &projected_supplied,
                                ),
                            _ => false,
                        }
                    } else {
                        false
                    }
                } else {
                    false
                };
                if !matches {
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        arg_span,
                        None,
                        None,
                        format!(
                            "`{supplied_leaf}` does not satisfy `{required_name}` with the required type arguments (belongs to another declared schema)"
                        ),
                    );
                }
            }
        }
    }

    pub(super) fn lower_conformance_application_arguments(
        &mut self,
        conformance_symbol: SymbolId,
        argument: &StaticMachineArgument,
        span: SourceSpan,
    ) -> Option<Vec<u32>> {
        if argument.type_reference.is_valid() {
            match self
                .ast
                .type_references
                .type_reference(argument.type_reference)
            {
                TypeReferenceNode::Generic { arguments, .. } => {
                    let arg_handles = self
                        .ast
                        .type_references
                        .type_reference_handles(*arguments)
                        .to_vec();
                    let mut lowered_arguments = Vec::with_capacity(arg_handles.len());
                    for arg_handle in arg_handles {
                        self.type_argument_depth += 1;
                        let lowered = self.lower_type_reference(arg_handle, span);
                        self.type_argument_depth -= 1;
                        lowered_arguments.push(lowered?.raw());
                    }
                    return Some(lowered_arguments);
                }
                TypeReferenceNode::StaticSelection(inner)
                | TypeReferenceNode::ConstructorCarrier(inner) => {
                    let inner = inner.clone();
                    return self.lower_conformance_application_arguments(
                        conformance_symbol,
                        &inner,
                        span,
                    );
                }
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::Constrained { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::Named(_)
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::Unit => {}
            }
        }
        let Some(application) = &argument.application else {
            return Some(Vec::new());
        };
        if application.arguments.is_empty() {
            return Some(Vec::new());
        }
        let mut lowered_arguments = Vec::with_capacity(application.arguments.len());
        for (argument_index, nested_argument) in application.arguments.iter().enumerate() {
            let expected_param = self
                .generic_params
                .param_by_index(conformance_symbol.raw(), argument_index as u32)
                .filter(|entry| entry.is_const)
                .map(|entry| (entry.const_type, entry.is_value_param));
            let expected_const_type = expected_param.and_then(|(ty, _)| ty);
            let is_value_param = expected_param.is_some_and(|(_, value)| value);
            self.type_argument_depth += 1;
            let lowered = self.lower_static_machine_argument_with_expected(
                nested_argument,
                expected_const_type,
                is_value_param,
                span,
            );
            self.type_argument_depth -= 1;
            lowered_arguments.push(lowered?.raw());
        }
        Some(lowered_arguments)
    }

    pub(super) fn project_trait_arguments(
        &mut self,
        from_trait: SymbolId,
        from_arguments: &[TypeId],
        target_trait: SymbolId,
    ) -> Option<Vec<TypeId>> {
        if from_trait == target_trait {
            return Some(from_arguments.to_vec());
        }
        let mut pending = vec![(from_trait, from_arguments.to_vec())];
        let mut seen = Vec::new();
        while let Some((current_trait, current_arguments)) = pending.pop() {
            if seen.contains(&current_trait) {
                continue;
            }
            if seen.len() >= self.trait_schemas.len() {
                return None;
            }
            seen.push(current_trait);
            let Some(schema) = self.find_trait_schema(current_trait.raw()) else {
                continue;
            };
            let mut parent_applications = schema.parent_applications.clone();
            if let Some(refined_application) = schema.refined_application {
                parent_applications.push(refined_application);
            }
            let current_raw: Vec<u32> = current_arguments.iter().map(|ty| ty.raw()).collect();
            let bindings =
                generic_bindings_for_owner(&self.generic_params, current_trait.raw(), &current_raw);
            for parent_application in parent_applications {
                let instantiated =
                    substitute_type(&mut self.typed.type_pool, parent_application, &bindings);
                let Some(row) = self.typed.type_pool.row(instantiated) else {
                    continue;
                };
                let (parent_symbol, parent_arguments) = match row.kind {
                    TypeKind::Data => {
                        let Some(symbol) = SymbolId::new(row.data_first) else {
                            continue;
                        };
                        (symbol, Vec::new())
                    }
                    TypeKind::GenericInstance => {
                        let Some(symbol) = SymbolId::new(row.data_first) else {
                            continue;
                        };
                        let arguments = self
                            .typed
                            .type_pool
                            .arguments_slice(row.data_second, row.data_third)
                            .iter()
                            .copied()
                            .filter_map(TypeId::new)
                            .collect();
                        (symbol, arguments)
                    }
                    TypeKind::Unit
                    | TypeKind::Bool
                    | TypeKind::Never
                    | TypeKind::Str
                    | TypeKind::Int
                    | TypeKind::Float
                    | TypeKind::UntypedInt
                    | TypeKind::UntypedFloat
                    | TypeKind::GenericParam
                    | TypeKind::Reference
                    | TypeKind::Slice
                    | TypeKind::Array
                    | TypeKind::Tuple
                    | TypeKind::Machine
                    | TypeKind::MathematicalSort
                    | TypeKind::MathematicalInteger
                    | TypeKind::PolicyInteger
                    | TypeKind::ConstInteger => continue,
                };
                if parent_symbol == target_trait {
                    return Some(parent_arguments);
                }
                pending.push((parent_symbol, parent_arguments));
            }
        }
        None
    }

    pub(super) fn trait_arguments_match(
        &self,
        trait_symbol: SymbolId,
        required_arguments: &[TypeId],
        supplied_arguments: &[TypeId],
    ) -> bool {
        supplied_arguments.len() == required_arguments.len()
            && supplied_arguments
                .iter()
                .zip(required_arguments.iter())
                .enumerate()
                .all(|(argument_index, (&supplied_arg, &required_arg))| {
                    let is_const_param = self
                        .generic_params
                        .is_const_param(trait_symbol.raw(), argument_index as u32);
                    if is_const_param {
                        self.const_arguments_compatible(required_arg, supplied_arg)
                    } else {
                        self.types_compatible_for_conformance(required_arg, supplied_arg, 0)
                    }
                })
    }

    pub(super) fn check_boolean_arguments(
        &mut self,
        owner: u32,
        arguments: &[StaticMachineArgument],
        bindings: &[(u32, TypeId)],
        span: SourceSpan,
    ) {
        for (ordinal, argument) in arguments.iter().enumerate() {
            let Some(parameter) = self.generic_params.param_by_index(owner, ordinal as u32) else {
                continue;
            };
            let expected = parameter
                .const_type
                .map(|carrier| substitute_type(&mut self.typed.type_pool, carrier, bindings));
            if argument.type_reference.is_valid()
                && let TypeReferenceNode::ConstExpression(expression) = self
                    .ast
                    .type_references
                    .type_reference(argument.type_reference)
                && matches!(
                    self.ast.expressions.expression(*expression),
                    ExpressionNode::Boolean(_)
                )
            {
                let literal_type = self.truth_type(expected);
                if !parameter.is_const
                    || expected.is_some_and(|carrier| {
                        !self.types_compatible_with_generic_expected(carrier, literal_type, 0)
                    })
                {
                    self.record_refusal(
                        TypeRefusalKind::TypeMismatch,
                        self.ast.expressions.source_span(*expression),
                        expected,
                        Some(literal_type),
                    );
                }
            } else if expected.is_some_and(|ty| self.is_boolean_carrier(ty))
                && (argument.const_literal.is_some()
                    || matches!(argument.path.as_ref(), [name] if !self
                        .active_generic_params
                        .iter()
                        .any(|param| param.param_name.as_ref() == name.as_str(self.ast))
                        && builtin_type_from_name(&mut self.typed.type_pool, name.as_str(self.ast)).is_some()))
            {
                self.record_refusal(TypeRefusalKind::TypeMismatch, span, expected, None);
            }
        }
    }

    pub(super) fn lower_explicit_call_type_arguments(
        &mut self,
        handle: ExpressionHandle,
        call: &TableCallExpression,
        generic_owner: Option<u32>,
        span: SourceSpan,
    ) -> Vec<u32> {
        let arguments = if call.machine_arguments.is_empty()
            && call.callee.is_valid()
            && let ExpressionNode::Name {
                application: Some(app),
                ..
            } = self.ast.expressions.expression(call.callee)
        {
            &app.arguments[..]
        } else {
            &call.machine_arguments[..]
        };
        if arguments.is_empty() {
            return Vec::new();
        }
        let (public_count, const_count) = generic_owner.map_or((0, 0), |owner| {
            let mut public_count = 0usize;
            let mut const_count = 0usize;
            for entry in self.generic_params.for_owner(owner) {
                if entry.public_index.is_some() {
                    public_count += 1;
                    const_count += usize::from(entry.is_const);
                }
            }
            (public_count, const_count)
        });
        let const_only = arguments.len() < public_count && arguments.len() == const_count;
        let expected_param_for = |params: &super::generics::GenericParameters,
                                  arg_index: usize|
         -> Option<(Option<TypeId>, bool)> {
            let owner = generic_owner?;
            if const_only {
                params
                    .for_owner(owner)
                    .filter(|entry| entry.public_index.is_some() && entry.is_const)
                    .nth(arg_index)
                    .map(|entry| (entry.const_type, entry.is_value_param))
            } else {
                params
                    .for_owner(owner)
                    .find(|entry| entry.param_index == arg_index as u32 && entry.is_const)
                    .map(|entry| (entry.const_type, entry.is_value_param))
            }
        };
        let mut explicit_args = Vec::with_capacity(arguments.len());
        for (ordinal, argument) in arguments.iter().enumerate() {
            let expected_param = expected_param_for(&self.generic_params, ordinal);
            let expected_const = expected_param.and_then(|(ty, _)| ty);
            let is_value_param = expected_param.is_some_and(|(_, value)| value);
            // Validate static enum/data-carrier arguments (e.g. `Other::Fixed` passed to
            // `const Plan: Storage`, or forwarded `const Plan: OtherStorage` passed to
            // `const Plan: ActivationStorage`) against the parameter's declared carrier.
            if let Some(expected_ty) = expected_const
                && let Some(exp_row) = self.typed.type_pool.row(expected_ty)
                && exp_row.kind == TypeKind::Data
                && self.data_names.contains_key(exp_row.data_first)
            {
                let expected_owner = exp_row.data_first;
                let actual_owner = if let Some(sym) = self
                    .resolved
                    .static_argument_symbol(self.dense_index, argument)
                {
                    if let Some((variant_owner, _)) = self.resolved.variant_owner(sym) {
                        Some(variant_owner.raw())
                    } else if let Some(active) = self.const_parameter(sym)
                        && let Some(actual_ty) = active.const_type
                        && let Some(act_row) = self.typed.type_pool.row(actual_ty)
                        && act_row.kind == TypeKind::Data
                    {
                        Some(act_row.data_first)
                    } else {
                        None
                    }
                } else if let [single] = argument.path.as_ref()
                    && argument.application.is_none()
                    && let Some(active) =
                        self.active_generic_params.iter().rev().find(|p| {
                            p.is_const && p.param_name.as_ref() == single.as_str(self.ast)
                        })
                    && let Some(actual_ty) = active.const_type
                    && let Some(act_row) = self.typed.type_pool.row(actual_ty)
                    && act_row.kind == TypeKind::Data
                {
                    Some(act_row.data_first)
                } else {
                    None
                };
                if let Some(actual_owner) = actual_owner
                    && actual_owner != expected_owner
                {
                    let exp_name = self
                        .data_names
                        .get(expected_owner)
                        .copied()
                        .unwrap_or("data");
                    let act_name = self.data_names.get(actual_owner).copied().unwrap_or("data");
                    let arg_span = argument
                        .selected_members(self.ast)
                        .last()
                        .map(|ident| ident.source_span())
                        .unwrap_or(span);
                    self.record_diagnostic(
                        TypeRefusalKind::TypeMismatch,
                        arg_span,
                        Some(expected_ty),
                        None,
                        format!(
                            "static argument carrier `{act_name}` does not match expected carrier `{exp_name}`"
                        ),
                    );
                }
            }
            if let Some(argument_type) = self.lower_static_machine_argument_with_expected(
                argument,
                expected_const,
                is_value_param,
                span,
            ) {
                if !argument.type_reference.is_valid()
                    && ((argument.application.is_some()
                        && self.typed.type_pool.kind(argument_type)
                            == Some(TypeKind::GenericInstance))
                        || (expected_const.is_none()
                            && matches!(
                                self.typed.type_pool.kind(argument_type),
                                Some(TypeKind::Bool | TypeKind::Int | TypeKind::Float)
                            )))
                    && let Some(slot) = self.dense_index.expression_slot(handle)
                {
                    self.write_applied_call_argument(slot, ordinal as u32, argument_type);
                }
                if let Some(owner) = generic_owner
                    && let Some(owner_sym) = SymbolId::new(owner)
                {
                    let owner_tparams = self
                        .find_machine_for_symbol(owner_sym)
                        .map(|machine| self.ast.items.type_parameters(machine.type_parameters));
                    if let Some(param) = owner_tparams.and_then(|params| params.get(ordinal))
                        && param.bounds.multiplicity != language_core::Multiplicity::Affine
                        && let Some(row) = self.typed.type_pool.row(argument_type)
                        && matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                        && let Some(arg_sym) = SymbolId::new(row.data_first)
                        && let Some(arg_data) = self.data_definition_by_symbol(arg_sym)
                        && arg_data.properties.multiplicity != param.bounds.multiplicity
                    {
                        use language_core::Multiplicity;
                        let actual = match arg_data.properties.multiplicity {
                            Multiplicity::Linear => "`[linear]`",
                            Multiplicity::Affine => "neither `[copy]` nor `[linear]`",
                            Multiplicity::Unrestricted => "`[copy]`",
                        };
                        let required = match param.bounds.multiplicity {
                            Multiplicity::Linear => "linear",
                            Multiplicity::Unrestricted => "copy",
                            Multiplicity::Affine => unreachable!("unconstrained binder"),
                        };
                        let arg_name = arg_data.name.as_str(self.ast);
                        let param_name = param.name.as_str(self.ast);
                        self.record_diagnostic(
                            TypeRefusalKind::ContractMismatch,
                            span,
                            None,
                            Some(argument_type),
                            format!(
                                "type argument `{arg_name}` for `{param_name}` has {actual} but the binder requires `[{required}]`"
                            ),
                        );
                    }
                }
                explicit_args.push(argument_type.raw());
            }
        }
        let callee_name = if !call.target.as_str(self.ast).is_empty() {
            call.target.as_str(self.ast)
        } else if call.callee.is_valid()
            && let ExpressionNode::Name { members, .. } =
                self.ast.expressions.expression(call.callee)
        {
            self.ast
                .expressions
                .identifier_path_members(*members)
                .last()
                .map_or("", |ident| ident.as_str(self.ast))
        } else {
            ""
        };
        if let [accessor_raw, value_raw] = explicit_args.as_slice()
            && let (Some(accessor_ty), Some(value_ty)) =
                (TypeId::new(*accessor_raw), TypeId::new(*value_raw))
            && matches!(
                callee_name.rsplit("::").next().unwrap_or(callee_name),
                "read" | "write" | "take" | "swap"
            )
            && let Some(acc_row) = self.typed.type_pool.row(accessor_ty)
            && acc_row.kind == TypeKind::GenericInstance
            && acc_row.data_third == 1
            && self.resolved.intrinsic(acc_row.data_first) == Some(IntrinsicDeclaration::Accessor)
            && let Some(&elem_raw) = self
                .typed
                .type_pool
                .arguments_slice(acc_row.data_second, 1)
                .first()
            && let Some(elem_ty) = TypeId::new(elem_raw)
            && !self.is_generic_parameter_type(elem_ty)
            && !self.is_generic_parameter_type(value_ty)
            && !self.typed.type_pool.types_compatible(elem_ty, value_ty)
        {
            self.record_diagnostic(
                TypeRefusalKind::TypeMismatch,
                span,
                Some(elem_ty),
                Some(value_ty),
                "placed accessor requires Accessor<Value> and its exact value type".to_owned(),
            );
        }
        explicit_args
    }

    fn lower_applied_integer_width_static_argument(
        &mut self,
        argument: &StaticMachineArgument,
        constructor_name: &str,
        application: &syntax_trees::expression::StaticSymbolApplication,
        span: SourceSpan,
    ) -> Option<TypeId> {
        if application.arguments.len() != 1 {
            self.record_refusal(TypeRefusalKind::ArityMismatch, span, None, None);
            return None;
        }
        let signed = u32::from(constructor_name == "i");
        let expected_intrinsic = if signed == 0 {
            IntrinsicDeclaration::Unsigned
        } else {
            IntrinsicDeclaration::Signed
        };
        let owner_symbol_id = self
            .resolved
            .static_argument_symbol(self.dense_index, argument)
            .map(SymbolId::raw)
            .or_else(|| {
                self.resolved
                    .intrinsics
                    .iter()
                    .find_map(|&(sym, kind)| (kind == expected_intrinsic).then_some(sym.raw()))
            });
        if let Some(owner) = owner_symbol_id
            && !self.data_names.contains_key(owner)
        {
            self.record_data_name(owner, if signed == 0 { "u" } else { "i" }, None);
        }

        let intern_concrete_width = |typer: &mut Self, width: u64| -> Option<TypeId> {
            if width == 0 {
                typer.record_diagnostic(
                    TypeRefusalKind::TypeMismatch,
                    span,
                    None,
                    None,
                    format!(
                        "`{constructor_name}<0>` has a zero width: an integer width must be positive (TypeMismatch)"
                    ),
                );
                None
            } else if let Ok(bits) = u32::try_from(width) {
                Some(typer.typed.type_pool.intern(TypeKind::Int, signed, bits, 0))
            } else {
                typer.record_diagnostic(
                    TypeRefusalKind::TypeMismatch,
                    span,
                    None,
                    None,
                    "the integer width exceeds the type table's capacity (TypeMismatch)".into(),
                );
                None
            }
        };

        let width_arg = &application.arguments[0];
        if let Some(literal) = &width_arg.const_literal {
            if let Some(landing) = literal.landing() {
                let actual =
                    type_id_from_landed_integer(&mut self.typed.type_pool, landing.landed_type);
                if actual != TypeId::U64 {
                    self.record_diagnostic(
                        TypeRefusalKind::TypeMismatch,
                        span,
                        Some(TypeId::U64),
                        Some(actual),
                        "an integer width requires a value of type u64".into(),
                    );
                    return None;
                }
            }
            let Some(width) = literal.value_u64() else {
                self.record_diagnostic(
                    TypeRefusalKind::TypeMismatch,
                    span,
                    Some(TypeId::U64),
                    None,
                    "an integer width requires a value of type u64".into(),
                );
                return None;
            };
            return intern_concrete_width(self, width);
        }

        if width_arg.type_reference.is_valid() {
            if let TypeReferenceNode::ConstExpression(expr) = self
                .ast
                .type_references
                .type_reference(width_arg.type_reference)
            {
                let expr = *expr;
                if let Some(actual) = self.type_expression(expr, Some(TypeId::U64))
                    && actual != TypeId::U64
                    && actual != TypeId::UNTYPED_INT
                {
                    self.record_diagnostic(
                        TypeRefusalKind::TypeMismatch,
                        span,
                        Some(TypeId::U64),
                        Some(actual),
                        "an integer width requires a value of type u64".into(),
                    );
                    return None;
                }
                if let Some(width) = self.eval_const_u64(expr, 0) {
                    return intern_concrete_width(self, width);
                }
                if let Some(symbol) = self.resolved.expression_symbol(self.dense_index, expr)
                    && let Some(owner) = owner_symbol_id
                {
                    if let Some(active) = self.const_parameter(symbol).cloned() {
                        if active.const_type.is_some_and(|ty| ty != TypeId::U64) {
                            self.record_diagnostic(
                                TypeRefusalKind::TypeMismatch,
                                span,
                                Some(TypeId::U64),
                                active.const_type,
                                "an integer width requires a value of type u64".into(),
                            );
                            return None;
                        }
                        let param_ty = self.typed.type_pool.intern(
                            TypeKind::GenericParam,
                            symbol.raw(),
                            active.param_index,
                            0,
                        );
                        return Some(
                            self.typed
                                .type_pool
                                .intern_generic_instance(owner, &[param_ty.raw()]),
                        );
                    }
                    if self.const_symbols[symbol.zero_based_index()] {
                        if let Some(actual) = self.symbol_type(symbol)
                            && actual != TypeId::U64
                        {
                            self.record_diagnostic(
                                TypeRefusalKind::TypeMismatch,
                                span,
                                Some(TypeId::U64),
                                Some(actual),
                                "an integer width requires a value of type u64".into(),
                            );
                            return None;
                        }
                        let const_ty = self.typed.type_pool.intern_data(symbol.raw());
                        return Some(
                            self.typed
                                .type_pool
                                .intern_generic_instance(owner, &[const_ty.raw()]),
                        );
                    }
                }
            }
            self.record_diagnostic(
                TypeRefusalKind::TypeMismatch,
                span,
                Some(TypeId::U64),
                None,
                "an integer width requires a value of type u64".into(),
            );
            return None;
        }

        if let Some(width_ident) = width_arg.path.last() {
            let width_text = width_ident.as_str(self.ast);
            if let Some(active) = self
                .active_generic_params
                .iter()
                .rev()
                .find(|param| param.param_name.as_ref() == width_text)
                .cloned()
            {
                if !active.is_const || active.const_type.is_some_and(|ty| ty != TypeId::U64) {
                    self.record_diagnostic(
                        TypeRefusalKind::TypeMismatch,
                        span,
                        Some(TypeId::U64),
                        active.const_type,
                        "an integer width requires a value of type u64".into(),
                    );
                    return None;
                }
                let param_sym = if let Some(existing) = self
                    .generic_params
                    .param_by_index(active.owner_symbol, active.param_index)
                    .and_then(|entry| entry.param_symbol)
                {
                    existing.raw()
                } else {
                    let synthetic = active
                        .owner_symbol
                        .wrapping_mul(1024)
                        .wrapping_add(active.param_index + 1)
                        | 0x4000_0000;
                    if let Some(symbol) = SymbolId::new(synthetic) {
                        self.generic_params.backfill_param_symbol(
                            active.owner_symbol,
                            active.param_index,
                            symbol,
                        );
                    }
                    synthetic
                };
                let param_ty = self.typed.type_pool.intern(
                    TypeKind::GenericParam,
                    param_sym,
                    active.param_index,
                    0,
                );
                let owner = owner_symbol_id?;
                return Some(
                    self.typed
                        .type_pool
                        .intern_generic_instance(owner, &[param_ty.raw()]),
                );
            }
            if let Some(symbol) = self
                .resolved
                .static_argument_symbol(self.dense_index, width_arg)
            {
                if let Some(actual) = self.symbol_type(symbol)
                    && actual != TypeId::U64
                {
                    self.record_diagnostic(
                        TypeRefusalKind::TypeMismatch,
                        span,
                        Some(TypeId::U64),
                        Some(actual),
                        "an integer width requires a value of type u64".into(),
                    );
                    return None;
                }
                if !self.const_symbols[symbol.zero_based_index()] {
                    self.record_diagnostic(
                        TypeRefusalKind::TypeMismatch,
                        span,
                        Some(TypeId::U64),
                        self.symbol_type(symbol),
                        "an integer width requires a value of type u64".into(),
                    );
                    return None;
                }
                if let Some(value) = self.const_value_for_symbol(symbol) {
                    return intern_concrete_width(self, value);
                }
                let owner = owner_symbol_id?;
                let const_ty = self.typed.type_pool.intern_data(symbol.raw());
                return Some(
                    self.typed
                        .type_pool
                        .intern_generic_instance(owner, &[const_ty.raw()]),
                );
            }
        }

        self.record_diagnostic(
            TypeRefusalKind::TypeMismatch,
            span,
            Some(TypeId::U64),
            None,
            "an integer width requires a value of type u64".into(),
        );
        None
    }

    pub(super) fn lower_static_machine_argument(
        &mut self,
        argument: &StaticMachineArgument,
        span: SourceSpan,
    ) -> Option<TypeId> {
        self.lower_static_machine_argument_with_expected(argument, None, false, span)
    }

    pub(super) fn lower_static_machine_argument_with_expected(
        &mut self,
        argument: &StaticMachineArgument,
        expected_const_type: Option<TypeId>,
        is_value_param: bool,
        span: SourceSpan,
    ) -> Option<TypeId> {
        if let Some(literal) = &argument.const_literal
            && let Some(value) = literal.value_u64()
        {
            return Some(self.typed.type_pool.intern_const_u64(value));
        }
        if argument.type_reference.is_valid() {
            if let TypeReferenceNode::ConstExpression(expr) = self
                .ast
                .type_references
                .type_reference(argument.type_reference)
            {
                if let ExpressionNode::Boolean(flag) = self.ast.expressions.expression(*expr) {
                    let _ = self.type_expression(*expr, Some(self.truth_type(expected_const_type)));
                    return Some(self.typed.type_pool.intern_const_bool(*flag));
                }
                if self.is_array_const_expression(*expr) {
                    return self.validate_const_array_expression(*expr, expected_const_type, span);
                }
            }
            return self.lower_type_reference(argument.type_reference, span);
        }
        if let Some(ident) = argument.path.last() {
            let text = ident.as_str(self.ast);
            if argument.path.len() == 1 && matches!(text, "true" | "false") {
                return Some(self.typed.type_pool.intern_const_bool(text == "true"));
            }
            if let Some(active) = self
                .active_generic_params
                .iter()
                .rev()
                .find(|param| param.param_name.as_ref() == text)
                .cloned()
            {
                let param_sym = if let Some(existing) = self
                    .generic_params
                    .param_by_index(active.owner_symbol, active.param_index)
                    .and_then(|entry| entry.param_symbol)
                {
                    existing.raw()
                } else {
                    let synthetic = active
                        .owner_symbol
                        .wrapping_mul(1024)
                        .wrapping_add(active.param_index + 1)
                        | 0x4000_0000;
                    if let Some(symbol) = SymbolId::new(synthetic) {
                        self.generic_params.backfill_param_symbol(
                            active.owner_symbol,
                            active.param_index,
                            symbol,
                        );
                    }
                    synthetic
                };
                return Some(self.typed.type_pool.intern(
                    TypeKind::GenericParam,
                    param_sym,
                    active.param_index,
                    0,
                ));
            }
            let shadowed_by_user = argument.path.len() == 1
                && self
                    .resolved
                    .static_argument_symbol(self.dense_index, argument)
                    .is_some_and(|symbol| self.data_names.contains_key(symbol.raw()));
            if !shadowed_by_user
                && argument.path.len() == 1
                && matches!(text, "u" | "i")
                && let Some(app) = &argument.application
            {
                return self.lower_applied_integer_width_static_argument(argument, text, app, span);
            }
            if !shadowed_by_user
                && argument.application.is_none()
                && let Some(builtin) = builtin_type_from_name(&mut self.typed.type_pool, text)
            {
                return Some(builtin);
            }
            if let Some(symbol) = self
                .resolved
                .static_argument_symbol(self.dense_index, argument)
                && let Some(value) = self.const_value_for_symbol(symbol)
            {
                return Some(self.typed.type_pool.intern_const_u64(value));
            }
            if let Some(symbol) = self
                .resolved
                .static_argument_symbol(self.dense_index, argument)
                && self.resolved.conformance_trait(symbol).is_some()
            {
                // Keep the applied evidence in its original argument slot. Dropping
                // it would shift sibling type arguments into const-only bindings.
                let arguments =
                    self.lower_conformance_application_arguments(symbol, argument, span)?;
                return Some(if arguments.is_empty() {
                    self.typed.type_pool.intern_data(symbol.raw())
                } else {
                    self.typed
                        .type_pool
                        .intern_generic_instance(symbol.raw(), &arguments)
                });
            }
            // A qualified argument can name a different type with the same leaf
            // as a local declaration. Use only the declaration selected in Stage 02.
            let data_symbol = self
                .resolved
                .static_argument_symbol(self.dense_index, argument)
                .and_then(|symbol| {
                    self.data_names
                        .contains_key(symbol.raw())
                        .then_some(symbol.raw())
                });
            if let Some(data_sym) = data_symbol {
                if let Some(&expected_lt_count) = self.owner_lifetime_counts.get(data_sym)
                    && expected_lt_count > 0
                    && argument
                        .application
                        .as_ref()
                        .is_none_or(|app| app.lifetime_arguments.is_empty())
                {
                    let lt_params: Vec<String> = SymbolId::new(data_sym)
                        .and_then(|symbol| self.root_declaration(symbol))
                        .and_then(|item| {
                            if let Item::Data(data) = item {
                                Some(
                                    data.lifetime_parameters
                                        .iter()
                                        .map(|lt| format!("'{}", lt.as_str(self.ast)))
                                        .collect(),
                                )
                            } else {
                                None
                            }
                        })
                        .unwrap_or_else(|| vec!["'a".to_owned()]);
                    let noun = if expected_lt_count == 1 {
                        "argument"
                    } else {
                        "arguments"
                    };
                    let example_params = lt_params.join(", ");
                    self.record_diagnostic(
                        TypeRefusalKind::InvalidLifetimeArgument,
                        ident.source_span(),
                        None,
                        None,
                        format!(
                            "type argument `{text}` supplies no lifetime arguments, but `{text}` takes {expected_lt_count} lifetime {noun}; write `{text}<{example_params}>` with a lifetime binder declared by the enclosing machine"
                        ),
                    );
                    return None;
                }
                if let Some(app) = &argument.application
                    && !app.arguments.is_empty()
                {
                    let mut nested_args = Vec::with_capacity(app.arguments.len());
                    for sub_arg in &app.arguments {
                        self.type_argument_depth += 1;
                        let nested = self.lower_static_machine_argument(sub_arg, span);
                        self.type_argument_depth -= 1;
                        if let Some(sub_ty) = nested {
                            nested_args.push(sub_ty.raw());
                        }
                    }
                    if nested_args.len() == app.arguments.len() {
                        return Some(
                            self.typed
                                .type_pool
                                .intern_generic_instance(data_sym, &nested_args),
                        );
                    }
                }
                return Some(self.typed.type_pool.intern_data(data_sym));
            }
            if let Some(alias_sym) = self
                .resolved
                .static_argument_symbol(self.dense_index, argument)
                .filter(|sym| self.find_alias(sym.raw()).is_some())
            {
                let mut nested_args = Vec::new();
                if let Some(app) = &argument.application {
                    nested_args.reserve(app.arguments.len());
                    for sub_arg in &app.arguments {
                        self.type_argument_depth += 1;
                        let nested = self.lower_static_machine_argument(sub_arg, span);
                        self.type_argument_depth -= 1;
                        if let Some(sub_ty) = nested {
                            nested_args.push(sub_ty.raw());
                        }
                    }
                }
                if let Some(expanded) =
                    self.resolve_applied_alias_type(alias_sym.raw(), &nested_args, span)
                {
                    return Some(expanded);
                }
            }
            if is_value_param
                && argument.application.is_none()
                && let Some(symbol) = self
                    .resolved
                    .static_argument_symbol(self.dense_index, argument)
            {
                let actual_type = self.symbol_type(symbol).or_else(|| {
                    self.local_bindings
                        .iter()
                        .rev()
                        .find(|binding| binding.symbol_id == Some(symbol))
                        .map(|binding| binding.type_id)
                });
                if let (Some(expected_type), Some(actual_type)) = (expected_const_type, actual_type)
                    && !self.types_compatible_with_generic_expected(expected_type, actual_type, 0)
                {
                    self.record_refusal(
                        TypeRefusalKind::TypeMismatch,
                        ident.source_span(),
                        Some(expected_type),
                        Some(actual_type),
                    );
                }
                return Some(self.typed.type_pool.intern_data(symbol.raw()));
            }
            if self.type_argument_depth > 0
                && argument.application.is_none()
                && let Some(symbol) = self
                    .resolved
                    .static_argument_symbol(self.dense_index, argument)
                && self
                    .const_symbols
                    .get(symbol.zero_based_index())
                    .copied()
                    .unwrap_or(false)
            {
                return Some(self.typed.type_pool.intern_data(symbol.raw()));
            }
            let selected_machine = self
                .resolved
                .static_machine_argument(ident.source_span())
                .and_then(|symbol| {
                    self.symbol_type(symbol)
                        .map(|signature| (Some(symbol), signature))
                });
            if let Some((machine_sym, sig)) = selected_machine {
                if let Some(owner_sym) = machine_sym
                    && let Some(app) = &argument.application
                    && !app.arguments.is_empty()
                {
                    let mut nested_args = Vec::with_capacity(app.arguments.len());
                    for sub_arg in &app.arguments {
                        if let Some(sub_ty) = self.lower_static_machine_argument(sub_arg, span) {
                            nested_args.push(sub_ty.raw());
                        }
                    }
                    if nested_args.len() == app.arguments.len() {
                        let sub_bindings = generic_bindings_for_owner(
                            &self.generic_params,
                            owner_sym.raw(),
                            &nested_args,
                        );
                        if !sub_bindings.is_empty() {
                            return Some(substitute_type(
                                &mut self.typed.type_pool,
                                sig,
                                &sub_bindings,
                            ));
                        }
                    }
                }
                return Some(sig);
            }
            if let Some(app) = &argument.application
                && !app.arguments.is_empty()
            {
                for sub_arg in &app.arguments {
                    self.type_argument_depth += 1;
                    let _ = self.lower_static_machine_argument(sub_arg, span);
                    self.type_argument_depth -= 1;
                }
            }
        }
        None
    }

    fn lookup_trait_method_for_call(
        &mut self,
        trait_sym: u32,
        callee_name: &str,
        argument_handles: &[ExpressionHandle],
        receiver_type_args: &[TypeId],
    ) -> Option<(
        typed_trees::side_table::TraitMethodId,
        TypeId,
        syntax_trees::item::StateSignatureHandle,
        u32,
    )> {
        let candidates: Vec<(
            typed_trees::side_table::TraitMethodId,
            TypeId,
            syntax_trees::item::StateSignatureHandle,
            u32,
        )> = self
            .find_trait_schema(trait_sym)?
            .methods
            .iter()
            .filter(|method| method.name.as_ref() == callee_name)
            .map(|method| {
                (
                    method.id,
                    method.signature_type,
                    method.signature_handle,
                    method.method_generic_owner,
                )
            })
            .collect();
        if candidates.len() <= 1 {
            return candidates.into_iter().next();
        }
        let same_arity: Vec<_> = candidates
            .into_iter()
            .filter(|&(_, sig, _, _)| {
                self.typed.type_pool.row(sig).is_some_and(|row| {
                    row.kind == TypeKind::Machine
                        && row.data_second as usize == argument_handles.len()
                })
            })
            .collect();
        if same_arity.len() <= 1 {
            return same_arity.into_iter().next();
        }
        let arg_types: Vec<Option<TypeId>> = argument_handles
            .iter()
            .map(|&arg| self.type_expression(arg, None))
            .collect();
        let bindings = if !receiver_type_args.is_empty() {
            let raw_args: Vec<u32> = receiver_type_args.iter().map(|ty| ty.raw()).collect();
            generic_bindings_for_owner(&self.generic_params, trait_sym, &raw_args)
        } else {
            Vec::new()
        };
        let mut compatible = Vec::new();
        for cand in same_arity {
            let sig = if bindings.is_empty() {
                cand.1
            } else {
                substitute_type(&mut self.typed.type_pool, cand.1, &bindings)
            };
            let Some(row) = self.typed.type_pool.row(sig) else {
                continue;
            };
            let params = self
                .typed
                .type_pool
                .arguments_slice(row.data_first, row.data_second)
                .to_vec();
            let matches = params.iter().zip(arg_types.iter()).all(|(&p_raw, &a_opt)| {
                let Some(formal) = TypeId::new(p_raw) else {
                    return false;
                };
                let Some(actual) = a_opt else {
                    return false;
                };
                if self.typed.type_pool.row(formal).is_some_and(|r| {
                    r.kind == TypeKind::GenericParam
                        && (r.data_first == cand.3
                            || self
                                .generic_params
                                .is_owner_param_symbol(cand.3, r.data_first))
                }) {
                    return true;
                }
                self.overload_argument_compatible(formal, actual, 0)
            });
            if matches {
                compatible.push(cand);
            }
        }
        if compatible.len() > 1 {
            let concrete: Vec<_> = compatible
                .iter()
                .copied()
                .filter(|&(_, _, sig_handle, _)| {
                    self.ast
                        .items
                        .state_signature(sig_handle)
                        .type_parameters
                        .is_empty()
                })
                .collect();
            if concrete.len() == 1 {
                return Some(concrete[0]);
            }
        }
        compatible.into_iter().next()
    }

    pub(super) fn overload_argument_compatible(
        &self,
        formal: TypeId,
        actual: TypeId,
        depth: u8,
    ) -> bool {
        if depth > 8 {
            return false;
        }
        if formal == actual
            || self.is_generic_parameter_type(formal)
            || self.typed.type_pool.types_compatible(formal, actual)
            || self.same_atomic_carrier(formal, actual)
        {
            return true;
        }
        if actual == TypeId::STR
            && (self.is_shared_u8_slice(formal)
                || self.typed.type_pool.row(formal).is_some_and(|row| {
                    row.kind == TypeKind::Array && TypeId::new(row.data_first) == Some(TypeId::U8)
                }))
        {
            return true;
        }
        let (Some(formal_row), Some(actual_row)) = (
            self.typed.type_pool.row(formal),
            self.typed.type_pool.row(actual),
        ) else {
            return false;
        };
        match (formal_row.kind, actual_row.kind) {
            (TypeKind::Reference, TypeKind::Reference) => {
                let access_ok = formal_row.data_second == actual_row.data_second
                    || (formal_row.data_second == REFERENCE_ACCESS_SHARED
                        && actual_row.data_second == REFERENCE_ACCESS_MUTABLE);
                access_ok
                    && TypeId::new(formal_row.data_first).is_some_and(|fi| {
                        TypeId::new(actual_row.data_first)
                            .is_some_and(|ai| self.overload_argument_compatible(fi, ai, depth + 1))
                    })
            }
            (TypeKind::Slice, TypeKind::Slice | TypeKind::Array) => {
                let empty_untyped = actual_row.kind == TypeKind::Array
                    && self.typed.type_pool.array_extent(actual) == FixedArrayExtent::Literal(0)
                    && TypeId::new(actual_row.data_first) == Some(TypeId::UNIT);
                empty_untyped
                    || TypeId::new(formal_row.data_first).is_some_and(|fe| {
                        TypeId::new(actual_row.data_first)
                            .is_some_and(|ae| self.overload_argument_compatible(fe, ae, depth + 1))
                    })
            }
            (TypeKind::Array, TypeKind::Array) => {
                TypeId::new(formal_row.data_first).is_some_and(|fe| {
                    TypeId::new(actual_row.data_first)
                        .is_some_and(|ae| self.overload_argument_compatible(fe, ae, depth + 1))
                })
            }
            (
                TypeKind::Data | TypeKind::GenericInstance,
                TypeKind::Data | TypeKind::GenericInstance,
            ) => formal_row.data_first == actual_row.data_first,
            _ => false,
        }
    }

    // Both lift and define may return ordinary observations or a class
    // whose declared carrier is exactly the operation's result.
    fn quotient_operation_result(&self, result: TypeId, expected: Option<TypeId>) -> TypeId {
        if let Some(class) = expected
            && let Some(row) = self.typed.type_pool.row(class)
            && row.kind == TypeKind::Data
            && let Some(Item::Data(data)) =
                SymbolId::new(row.data_first).and_then(|sym| self.root_declaration(sym))
            && let Some(carrier) = data.quotient.as_ref().map(|quotient| quotient.carrier)
            && let Some(slot) = self.dense_index.type_reference_slot(carrier)
            && self.read_type_reference_type(slot) == Some(result)
        {
            return class;
        }
        result
    }

    fn overloads_for_arity(
        &self,
        group: SymbolId,
        arity: usize,
    ) -> impl Iterator<Item = (SymbolId, &[u32])> {
        let pool = &self.typed.type_pool;
        self.resolved
            .machine_overloads
            .iter()
            .filter(move |entry| entry.group == group)
            .filter_map(move |entry| {
                let symbol = entry.machine_symbol;
                let row = pool.row(self.symbol_type(symbol)?)?;
                if row.kind != TypeKind::Machine || row.data_second as usize != arity {
                    return None;
                }
                Some((
                    symbol,
                    pool.arguments_slice(row.data_first, row.data_second),
                ))
            })
    }

    fn overload_parameters_match(
        &self,
        parameters: &[u32],
        arguments: &[OverloadArgument],
    ) -> bool {
        parameters.iter().zip(arguments).all(|(&raw, &argument)| {
            let Some(formal) = TypeId::new(raw) else {
                return false;
            };
            match argument {
                OverloadArgument::Truth => {
                    self.is_boolean_carrier(formal) || self.is_generic_parameter_type(formal)
                }
                OverloadArgument::Fixed(actual) => {
                    self.overload_argument_compatible(formal, actual, 0)
                }
            }
        })
    }

    fn overload_result_domain(&self, symbol: SymbolId) -> Option<SymbolId> {
        // A call inside a declaration can precede signature registration.
        let machine = self
            .registered_machine(symbol)
            .map(|entry| entry.declaration)
            .or_else(|| self.find_machine_for_symbol(symbol))?;
        let &entry = self.ast.items.state_handles(machine.states).first()?;
        self.binding_domain(self.ast.items.state(entry).return_type)
    }

    fn expected_result_domain(&self, destination: Destination) -> Option<SymbolId> {
        match destination {
            Destination::Result => self.binding_domain(self.state_return_type_ref),
            Destination::Local(reference) => self.binding_domain(reference),
            Destination::RemovedDomain(domain) => Some(domain),
            Destination::Value
            | Destination::ArrayElement
            | Destination::Field { .. }
            | Destination::Assignment
            | Destination::Argument
            | Destination::Pattern
            | Destination::RecordPattern
            | Destination::Arm(_)
            | Destination::DomainMembership => None,
        }
    }

    fn select_direct_call(
        &mut self,
        target: SymbolId,
        argument_handles: &[ExpressionHandle],
        destination: Destination,
        span: SourceSpan,
    ) -> Option<SymbolId> {
        let Some(entry) = self.resolved.machine_overload(target) else {
            return Some(target);
        };
        let arity = argument_handles.len();
        {
            let mut candidates = self.overloads_for_arity(entry.group, arity);
            let Some((first, _)) = candidates.next() else {
                // Keep the resolved target for the ordinary arity diagnostic.
                return Some(target);
            };
            if candidates.next().is_none() {
                return Some(first);
            }
        }

        // Type each argument once. Fresh truth values take their width from the winner.
        let arguments: Vec<_> = argument_handles
            .iter()
            .map(|&handle| self.type_argument(handle, ArgumentUse::OverloadCandidate))
            .collect::<Option<_>>()?;
        let contextual = arguments
            .iter()
            .any(|argument| matches!(argument, OverloadArgument::Truth));
        let (first, second) = {
            let mut compatible = self
                .overloads_for_arity(entry.group, arity)
                .filter(|(_, parameters)| self.overload_parameters_match(parameters, &arguments))
                .map(|(symbol, _)| symbol)
                .peekable();
            if compatible.peek().is_none() && !contextual {
                // Let ordinary argument checking report the mismatched parameter.
                return Some(target);
            }

            // No domain expectation selects the empty key, even for fixed arguments.
            let required_domain = self.expected_result_domain(destination);
            let mut exact =
                compatible.filter(|&symbol| self.overload_result_domain(symbol) == required_domain);
            (exact.next(), exact.next())
        };
        let message = match (first, second) {
            (None, _) if contextual => "no matching overload accepts this truth argument",
            (None, _) => "no matching overload has the expected result domain",
            (Some(_), Some(_)) if contextual => {
                "ambiguous call: multiple overloads accept this truth argument"
            }
            (Some(selected), _) => return Some(selected),
        };
        self.record_diagnostic(
            TypeRefusalKind::UnresolvedSymbol,
            span,
            None,
            None,
            message.to_owned(),
        );
        None
    }

    pub(super) fn type_call_expression(
        &mut self,
        handle: ExpressionHandle,
        call: &TableCallExpression,
        span: SourceSpan,
        expected: Option<TypeId>,
        destination: Destination,
    ) -> Option<TypeId> {
        let argument_handles = self.ast.expressions.expression_handles(call.arguments);

        if let Some(route) = self
            .resolved
            .call_route_for_expression(self.dense_index, handle)
            && matches!(
                route.kind,
                CallRouteKind::Requires | CallRouteKind::Ensures | CallRouteKind::Holds
            )
        {
            if matches!(route.kind, CallRouteKind::Requires | CallRouteKind::Ensures)
                && !self.in_contract
            {
                self.record_diagnostic(
                    TypeRefusalKind::ContractMismatch,
                    span,
                    None,
                    None,
                    "callback contract projection is proof-only and cannot be used in runtime code"
                        .to_owned(),
                );
            } else if route.kind == CallRouteKind::Requires {
                let target_symbol = self
                    .resolved
                    .expression_symbol(self.dense_index, handle)
                    .or_else(|| {
                        call.callee
                            .is_valid()
                            .then(|| {
                                self.resolved
                                    .expression_symbol(self.dense_index, call.callee)
                            })
                            .flatten()
                    })
                    .or_else(|| {
                        call.receiver
                            .is_valid()
                            .then(|| {
                                self.resolved
                                    .expression_symbol(self.dense_index, call.receiver)
                            })
                            .flatten()
                    });
                let is_generic_const_binder = target_symbol.is_some_and(|sym| {
                    self.active_generic_params.iter().any(|active| {
                        self.generic_params
                            .for_owner(active.owner_symbol)
                            .any(|entry| {
                                entry.param_index == active.param_index
                                    && entry.param_symbol == Some(sym)
                                    && entry.is_const
                            })
                    })
                });
                if is_generic_const_binder {
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        span,
                        None,
                        None,
                        "static callback binder supports `::ensures`, not `::requires`".to_owned(),
                    );
                }
            }
            for &argument in argument_handles {
                self.type_expression(argument, None);
            }
            return Some(TypeId::BOOL);
        }

        if !self.state_opened_packages.is_empty() {
            if call.callee.is_valid()
                && let ExpressionNode::Name { members, .. } =
                    self.ast.expressions.expression(call.callee)
            {
                let path = self.ast.expressions.identifier_path_members(*members);
                if path.len() == 1 {
                    let name_text = path[0].as_str(self.ast);
                    if self
                        .state_opened_packages
                        .iter()
                        .any(|pkg| pkg.invalidated && pkg.dependent_locals.contains(&name_text))
                    {
                        self.record_diagnostic(
                            TypeRefusalKind::ContractMismatch,
                            self.ast.expressions.source_span(call.callee),
                            None,
                            None,
                            "replacing the whole package invalidates a live dependent projection"
                                .to_owned(),
                        );
                    }
                }
            }
            if !call.callee.is_valid() {
                let target_name = call.target.as_str(self.ast);
                if self
                    .state_opened_packages
                    .iter()
                    .any(|pkg| pkg.invalidated && pkg.dependent_locals.contains(&target_name))
                {
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        span,
                        None,
                        None,
                        "replacing the whole package invalidates a live dependent projection"
                            .to_owned(),
                    );
                }
            }
        }
        let has_resolved_direct_callee = call.callee.is_valid()
            && self
                .resolved
                .expression_symbol(self.dense_index, handle)
                .or_else(|| {
                    self.resolved
                        .expression_symbol(self.dense_index, call.callee)
                })
                .is_some();

        // 1. Receiver method call (`receiver.method(args...)`).
        // Static qualified calls (e.g. `FloatSemantics::add(...)`, `F64::is_finite(...)`,
        // `Identity::<Value>::identity(...)`) carry `target_is_static` or a resolved
        // `call.callee`; route those directly to branch 2.
        if call.receiver.is_valid() && !has_resolved_direct_callee && !call.target_is_static {
            // Build selection calls (`root.file(...)`, `product.executable(...)`)
            if self
                .resolved
                .call_route_for_expression(self.dense_index, handle)
                .is_some_and(|route| route.is_selection())
            {
                if call.is_runtime_invoke {
                    self.record_diagnostic(
                        TypeRefusalKind::NotCallable,
                        span,
                        None,
                        None,
                        "`invoke` requires a runtime machine value; call Build selection operations directly without `invoke`".to_owned(),
                    );
                    return None;
                }
                let _ = self.type_expression(call.receiver, None);
                for &arg in argument_handles {
                    let _ = self.type_expression(arg, None);
                }
                return Some(TypeId::UNIT);
            }

            let receiver_type = self.type_expression(call.receiver, None)?;
            let carrier = self.typed.type_pool.peel_references(receiver_type);
            let method_name = call.target.as_str(self.ast);
            let origin = if call.callee.is_valid()
                && let ExpressionNode::Member(member_handle) =
                    self.ast.expressions.expression(call.callee)
            {
                self.ast
                    .expressions
                    .member(*member_handle)
                    .qualifier
                    .as_ref()
                    .map(|name| name.as_str(self.ast))
            } else {
                None
            };

            // Builtin `Atomic*` methods (`.load`, `.store`, `.swap`, `.fetch_*`, `.compare_exchange*`).
            if let Some(element_ty) = self.atomic_element_type(carrier) {
                if call.is_runtime_invoke {
                    self.record_diagnostic(
                        TypeRefusalKind::NotCallable,
                        span,
                        None,
                        None,
                        "`invoke` requires a runtime machine value; call atomic operations directly without `invoke`".to_owned(),
                    );
                    return None;
                }
                let is_u128_carrier = self.typed.type_pool.row(element_ty).is_some_and(|row| {
                    row.kind == TypeKind::Int
                        && row.data_first == 0
                        && row.data_second == 128
                        && row.data_third == 0
                });
                if is_u128_carrier && method_name != "compare_exchange" {
                    self.record_diagnostic(
                        TypeRefusalKind::NotCallable,
                        span,
                        None,
                        None,
                        format!(
                            "AtomicU128 admits only decisive `compare_exchange`, not `{method_name}`"
                        ),
                    );
                    return None;
                }
                use language_core::atomic::AtomicCellMember;
                let value_count = match AtomicCellMember::from_name(method_name) {
                    Some(AtomicCellMember::Load) => 0,
                    Some(AtomicCellMember::Exchange(_)) => 2,
                    Some(_) => 1,
                    None if method_name == "compare_exchange_weak" => 2,
                    None => 0,
                };
                for (position, &argument) in argument_handles.iter().enumerate() {
                    let expected = (position < value_count).then_some(element_ty);
                    self.type_at_destination(argument, expected, Destination::Argument);
                }
                let parse_memory_ordering = |handle: ExpressionHandle| {
                    let ExpressionNode::Name { members, .. } =
                        self.ast.expressions.expression(handle)
                    else {
                        return None;
                    };
                    let idents = self.ast.expressions.identifier_path_members(*members);
                    let last = idents.last()?.as_str(self.ast);
                    language_core::atomic::MemoryOrdering::from_name(last)
                };
                match method_name {
                    "load" if !argument_handles.is_empty() => {
                        if let Some(ordering) = parse_memory_ordering(argument_handles[0])
                            && !ordering.valid_for_load()
                        {
                            self.record_diagnostic(
                                TypeRefusalKind::InvalidAtomicOrdering,
                                self.ast.expressions.source_span(argument_handles[0]),
                                None,
                                None,
                                format!("atomic load cannot use `{}` ordering", ordering.name()),
                            );
                        }
                    }
                    "store" if argument_handles.len() >= 2 => {
                        if let Some(ordering) = parse_memory_ordering(argument_handles[1])
                            && !ordering.valid_for_store()
                        {
                            self.record_diagnostic(
                                TypeRefusalKind::InvalidAtomicOrdering,
                                self.ast.expressions.source_span(argument_handles[1]),
                                None,
                                None,
                                format!("atomic store cannot use `{}` ordering", ordering.name()),
                            );
                        }
                    }
                    "compare_exchange"
                    | "compare_exchange_weak"
                    | "compare_exchange_once"
                    | "try_exchange"
                    | "try_exchange_once"
                        if argument_handles.len() >= 4 =>
                    {
                        if let (Some(success), Some(failure)) = (
                            parse_memory_ordering(argument_handles[2]),
                            parse_memory_ordering(argument_handles[3]),
                        ) && !failure.valid_compare_exchange_failure(success)
                        {
                            self.record_diagnostic(
                                TypeRefusalKind::InvalidAtomicOrdering,
                                self.ast.expressions.source_span(argument_handles[3]),
                                None,
                                None,
                                format!(
                                    "atomic `{method_name}` failure ordering `{}` is invalid for success ordering `{}`: failure cannot publish or be stronger than success",
                                    failure.name(),
                                    success.name()
                                ),
                            );
                        }
                    }
                    _ => {}
                }
                let atomic_domain = match self.ast.expressions.expression(call.receiver) {
                    ExpressionNode::Name { .. } => self
                        .named_binding(call.receiver)
                        .and_then(|binding| binding.domain),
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
                    | ExpressionNode::Range(_)
                    | ExpressionNode::RequirementBinding(_)
                    | ExpressionNode::StructLiteral(_)
                    | ExpressionNode::String(_)
                    | ExpressionNode::Unary(_)
                    | ExpressionNode::TypeExpression(_)
                    | ExpressionNode::ZeroValue(_) => None,
                };
                if atomic_domain.is_some() {
                    let check_atomic_operand_domain =
                        |this: &mut Self, operand: ExpressionHandle| {
                            if matches!(
                                this.typed.type_pool.kind(element_ty),
                                Some(TypeKind::Int | TypeKind::Bool | TypeKind::Float)
                            ) && let Some(supplied) = this.known_supplied_domain(operand)
                                && supplied != atomic_domain
                            {
                                this.record_diagnostic(
                                    TypeRefusalKind::DomainConstraint,
                                    this.ast.expressions.source_span(operand),
                                    Some(element_ty),
                                    Some(element_ty),
                                    "atomic operand must have the cell's exact resident type, including its domains".to_owned(),
                                );
                            }
                        };
                    match method_name {
                        "store" | "swap" if !argument_handles.is_empty() => {
                            check_atomic_operand_domain(self, argument_handles[0]);
                        }
                        "compare_exchange"
                        | "compare_exchange_weak"
                        | "compare_exchange_once"
                        | "try_exchange"
                        | "try_exchange_once"
                            if argument_handles.len() >= 2 =>
                        {
                            check_atomic_operand_domain(self, argument_handles[0]);
                            check_atomic_operand_domain(self, argument_handles[1]);
                        }
                        _ => {}
                    }
                }
                use language_core::atomic::AtomicCompareExchangeOutcomeIdentity as Outcome;
                let outcome = match method_name {
                    "compare_exchange_weak" => Some(Outcome::AtomicCompareExchangeOutcome),
                    name => Outcome::from_member(name),
                };
                if let Some(outcome) = outcome {
                    let Some(symbol) = self.installed_data(
                        IntrinsicDeclaration::AtomicOutcome(outcome),
                        Some(span.source_id),
                    ) else {
                        self.record_refusal(TypeRefusalKind::UndeclaredType, span, None, None);
                        return None;
                    };
                    return Some(
                        self.typed
                            .type_pool
                            .intern_generic_instance(symbol.raw(), &[element_ty.raw()]),
                    );
                }
                return match method_name {
                    "store" => Some(TypeId::UNIT),
                    "load" | "swap" | "fetch_add" | "fetch_sub" | "fetch_and" | "fetch_or"
                    | "fetch_xor" | "fetch_min" | "fetch_max" => Some(element_ty),
                    _ => {
                        self.record_refusal(
                            TypeRefusalKind::NotCallable,
                            span,
                            None,
                            Some(receiver_type),
                        );
                        None
                    }
                };
            }

            let owner_symbol = self
                .typed
                .type_pool
                .row(carrier)
                .filter(|row| matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance))
                .map(|row| row.data_first);

            if let Some(owner) = owner_symbol
                && origin.is_none()
                && let Some(method) = self
                    .attached_methods
                    .find_by_owner_and_name(owner, method_name)
            {
                if call.is_runtime_invoke {
                    self.record_diagnostic(
                        TypeRefusalKind::NotCallable,
                        span,
                        None,
                        None,
                        "`invoke` requires a runtime machine value; call static machines directly without `invoke`".to_owned(),
                    );
                    return None;
                }
                let method_symbol = method.method_symbol;
                let signature_type = method.signature_type;
                let generic_owner_symbol = method.generic_owner_symbol;
                if let (Some(expr_slot), Some(method_sym)) =
                    (self.dense_index.expression_slot(handle), method_symbol)
                {
                    self.write_call_target(expr_slot, method_sym.raw());
                }
                let mut bindings = Vec::new();
                if let Some(carrier_row) = self.typed.type_pool.row(carrier)
                    && carrier_row.kind == TypeKind::GenericInstance
                {
                    let carrier_args = self
                        .typed
                        .type_pool
                        .arguments_slice(carrier_row.data_second, carrier_row.data_third)
                        .to_vec();
                    bindings.extend(generic_bindings_for_owner(
                        &self.generic_params,
                        owner,
                        &carrier_args,
                    ));
                }
                let explicit_args = self.lower_explicit_call_type_arguments(
                    handle,
                    call,
                    generic_owner_symbol,
                    span,
                );
                if let Some(gen_owner) = generic_owner_symbol
                    && !explicit_args.is_empty()
                {
                    bindings.extend(generic_bindings_for_owner(
                        &self.generic_params,
                        gen_owner,
                        &explicit_args,
                    ));
                }
                return self.check_signature_call(
                    handle,
                    signature_type,
                    generic_owner_symbol,
                    Some((call.receiver, receiver_type)),
                    argument_handles,
                    &mut bindings,
                    span,
                );
            }

            if let Some(owner) = owner_symbol
                && let Some(field_ty) =
                    self.operation_field(owner, method_name, origin)
                        .or_else(|| {
                            origin
                                .is_none()
                                .then(|| self.lookup_data_field_by_name(owner, method_name))
                                .flatten()
                                .map(|(_, field_type)| field_type)
                        })
            {
                if !call.is_runtime_invoke {
                    self.record_diagnostic(
                        TypeRefusalKind::NotCallable,
                        span,
                        None,
                        Some(field_ty),
                        format!(
                            "runtime machine-value field `{method_name}` must be called with `invoke`"
                        ),
                    );
                    return None;
                }
                let mut bindings = Vec::new();
                if let Some(carrier_row) = self.typed.type_pool.row(carrier)
                    && carrier_row.kind == TypeKind::GenericInstance
                {
                    let carrier_args = self
                        .typed
                        .type_pool
                        .arguments_slice(carrier_row.data_second, carrier_row.data_third)
                        .to_vec();
                    bindings.extend(generic_bindings_for_owner(
                        &self.generic_params,
                        owner,
                        &carrier_args,
                    ));
                }
                return self.check_signature_call(
                    handle,
                    field_ty,
                    None,
                    None,
                    argument_handles,
                    &mut bindings,
                    span,
                );
            }

            if let Some(owner) = owner_symbol
                && let Some(result_ty) = self.type_build_facet_method_call(
                    owner,
                    method_name,
                    (call.receiver, receiver_type),
                    call.machine_arguments.len(),
                    argument_handles,
                    handle,
                    span,
                )
            {
                if call.is_runtime_invoke {
                    self.record_diagnostic(
                        TypeRefusalKind::NotCallable,
                        span,
                        None,
                        None,
                        "`invoke` requires a runtime machine value; call Build operations directly without `invoke`".to_owned(),
                    );
                    return None;
                }
                return Some(result_ty);
            }

            self.record_diagnostic(
                TypeRefusalKind::NotCallable,
                span,
                None,
                Some(receiver_type),
                format!("this call has no visible declaration in its source scope for member `{method_name}` (NotCallable)"),
            );
            return None;
        }

        // 2. Direct / qualified / overloaded / generic / sibling-state call.
        let mut target_symbol = self
            .resolved
            .expression_symbol(self.dense_index, handle)
            .or_else(|| {
                call.callee
                    .is_valid()
                    .then(|| {
                        self.resolved
                            .expression_symbol(self.dense_index, call.callee)
                    })
                    .flatten()
            });

        if target_symbol.is_some_and(|symbol| self.resolved.variant_owner(symbol).is_some()) {
            self.record_diagnostic(
                TypeRefusalKind::NotCallable,
                span,
                None,
                None,
                "this call names a case of a sum, and a case is not a machine".to_owned(),
            );
            return None;
        }

        if let Some(target) = target_symbol {
            target_symbol =
                Some(self.select_direct_call(target, argument_handles, destination, span)?);
        }

        if let (Some(expression_slot), Some(symbol)) =
            (self.dense_index.expression_slot(handle), target_symbol)
        {
            self.write_call_target(expression_slot, symbol.raw());
        }

        let target_spelling = call.target.as_str(self.ast);
        let quotient_call = matches!(target_spelling, "Quotient::lift" | "Quotient::define")
            || (call.callee.is_valid()
                && matches!(
                    self.ast.expressions.expression(call.callee),
                    ExpressionNode::Name { members, .. } if match self.ast.expressions.identifier_path_members(*members) {
                        [.., owner, member] => matches!(member.as_str(self.ast), "lift" | "define") && owner.as_str(self.ast) == "Quotient",
                        [joined] => matches!(joined.as_str(self.ast), "Quotient::lift" | "Quotient::define"),
                        _ => false,
                    }
                ))
            || (call.target_is_static
                && call.receiver.is_valid()
                && matches!(target_spelling, "lift" | "define")
                && matches!(self.ast.expressions.expression(call.receiver), ExpressionNode::Name { members, .. }
                    if matches!(self.ast.expressions.identifier_path_members(*members), [owner] if owner.as_str(self.ast) == "Quotient")));
        if quotient_call {
            for &argument in argument_handles {
                self.type_expression(argument, None);
            }
            let static_args: &[syntax_trees::expression::StaticMachineArgument] =
                if !call.machine_arguments.is_empty() {
                    &call.machine_arguments
                } else if call.callee.is_valid()
                    && let ExpressionNode::Name {
                        application: Some(application),
                        ..
                    } = self.ast.expressions.expression(call.callee)
                {
                    &application.arguments
                } else {
                    &[]
                };
            if let Some(operation) = static_args.first()
                && let Some(symbol) = self
                    .resolved
                    .static_argument_symbol(self.dense_index, operation)
                && let Some(signature) = self.symbol_type(symbol)
                && let Some(row) = self.typed.type_pool.row(signature)
                && row.kind == TypeKind::Machine
            {
                let result = TypeId::new(row.data_third).unwrap_or(TypeId::UNIT);
                return Some(self.quotient_operation_result(result, expected));
            }
            self.record_refusal(TypeRefusalKind::NotCallable, span, None, None);
            return None;
        }

        let description = match (call.target_is_static
            && !call.receiver.is_valid()
            && argument_handles.len() == 1)
            .then(|| {
                self.resolved
                    .build_operation_for_expression(self.dense_index, handle)
            })
            .flatten()
        {
            Some(BuildOperation::ParameterDescription) => {
                Some(ReflectionDeclaration::ParameterInfo)
            }
            Some(BuildOperation::FieldDescription) => Some(ReflectionDeclaration::FieldInfo),
            Some(BuildOperation::CaseDescription) => Some(ReflectionDeclaration::CaseInfo),
            _ => None,
        };
        if let Some(expected) = description {
            let result =
                target_symbol.and_then(|target| self.product_description_result(target, expected));
            if result.is_none() {
                self.record_refusal(TypeRefusalKind::NotCallable, span, None, None);
            }
            return result;
        }

        let callee_name = if !call.target.as_str(self.ast).is_empty() {
            call.target.as_str(self.ast)
        } else if call.callee.is_valid()
            && let ExpressionNode::Name { members, .. } =
                self.ast.expressions.expression(call.callee)
        {
            self.ast
                .expressions
                .identifier_path_members(*members)
                .last()
                .map_or("", |ident| ident.as_str(self.ast))
        } else {
            ""
        };
        if call.callee.is_valid() {
            self.check_visitor_binders(handle, call);
        }
        let qualified = (call.target_is_static && call.receiver.is_valid())
            || (call.callee.is_valid()
                && matches!(self.ast.expressions.expression(call.callee), ExpressionNode::Name { members, .. } if members.len() >= 2));
        let owner_symbol = if qualified {
            let receiver = call
                .receiver
                .is_valid()
                .then(|| {
                    self.resolved
                        .expression_symbol(self.dense_index, call.receiver)
                })
                .flatten();
            receiver
                .or(target_symbol)
                .map(|selected| self.method_owner(selected))
        } else {
            None
        };
        let mut receiver_type_args = Vec::new();
        if call.target_is_static && call.receiver.is_valid() {
            let arguments = match self.ast.expressions.expression(call.receiver) {
                ExpressionNode::Name {
                    application: Some(application),
                    ..
                } => {
                    for argument in &application.arguments {
                        if let Some(value) = self.lower_static_machine_argument(argument, span) {
                            receiver_type_args.push(value);
                        }
                    }
                    None
                }
                ExpressionNode::RequirementBinding(binding) => Some(binding.trait_arguments),
                ExpressionNode::TypeExpression(reference) => {
                    match self.ast.type_references.type_reference(*reference) {
                        TypeReferenceNode::Generic { arguments, .. } => Some(*arguments),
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
                        | TypeReferenceNode::Unit => None,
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
                | ExpressionNode::StructLiteral(_)
                | ExpressionNode::String(_)
                | ExpressionNode::Unary(_)
                | ExpressionNode::ZeroValue(_) => None,
            };
            if let Some(arguments) = arguments {
                for &argument in self.ast.type_references.type_reference_handles(arguments) {
                    if let Some(value) = self.lower_type_reference(argument, span) {
                        receiver_type_args.push(value);
                    }
                }
            }
        }

        if argument_handles.len() == 3
            && syntax_trees::root_bindings::is_root_binding_candidate(self.ast, call)
        {
            let _ = self.type_expression(argument_handles[0], None);
            if self
                .resolved
                .expression_symbol(self.dense_index, argument_handles[1])
                .is_some()
            {
                let _ = self.type_expression(argument_handles[1], None);
            }
            if self
                .resolved
                .expression_symbol(self.dense_index, argument_handles[2])
                .is_some()
            {
                let _ = self.type_expression(argument_handles[2], None);
            }
            return Some(TypeId::UNIT);
        }

        // Designated compiler-owned `Build::service::<Service>(builder)` always returns
        // `BoundaryServiceReference` even when another module defines a machine named `service`.
        let build_service = self
            .resolved
            .call_route_for_expression(self.dense_index, handle)
            .is_some_and(|route| {
                matches!(
                    route.kind,
                    CallRouteKind::DesignatedBuild(BuildCall::Service)
                )
            });
        if build_service && argument_handles.len() == 1 {
            for &arg_handle in argument_handles {
                let _ = self.type_expression(arg_handle, None);
            }
            let ref_ty = self
                .lookup_data_symbol_by_name("BoundaryServiceReference")
                .map(|sym| self.typed.type_pool.intern_data(sym))
                .unwrap_or(TypeId::UNIT);
            return Some(ref_ty);
        }

        // Built-in contract measure terms `separate(left, right, ...)` and `remainder(whole, kept)`
        // always take precedence inside contract clauses even when another module defines a user
        // machine with the same name.
        if self.in_contract
            && !call.receiver.is_valid()
            && !qualified
            && ((callee_name == "separate" && argument_handles.len() >= 2)
                || (callee_name == "remainder" && argument_handles.len() == 2))
        {
            let mut first_arg_type = None;
            for (idx, &arg_handle) in argument_handles.iter().enumerate() {
                let arg_ty = self.type_expression(arg_handle, None);
                if idx == 0 {
                    first_arg_type = arg_ty;
                }
            }
            return first_arg_type.or(Some(TypeId::UNIT));
        }

        let mut trait_call_bindings: Vec<(u32, TypeId)> = Vec::new();
        let mut inherited_method = None;
        let mut trait_method_generic_owner: Option<u32> = None;
        let mut selected_trait_method = None;
        let overloaded_trait_choice = if qualified
            && let Some(owner) = owner_symbol
            && self.find_trait_schema(owner.raw()).is_some_and(|schema| {
                schema
                    .methods
                    .iter()
                    .filter(|method| method.name.as_ref() == callee_name)
                    .count()
                    > 1
            }) {
            self.lookup_trait_method_for_call(
                owner.raw(),
                callee_name,
                argument_handles,
                &receiver_type_args,
            )
        } else {
            None
        };
        let callee_is_name = !call.callee.is_valid()
            || matches!(
                self.ast.expressions.expression(call.callee),
                ExpressionNode::Name { .. }
            );
        let callee_type = if let Some((method_id, sig, sig_handle, method_gen_owner)) =
            overloaded_trait_choice
        {
            if call.is_runtime_invoke {
                self.record_diagnostic(
                    TypeRefusalKind::NotCallable,
                    span,
                    None,
                    None,
                    format!(
                        "`invoke` requires a runtime machine value; call `{callee_name}` directly without `invoke`"
                    ),
                );
                return None;
            }
            selected_trait_method = Some(method_id);
            trait_method_generic_owner = Some(method_gen_owner);
            if let Some(member_sym) = self.resolved.boundary_member(sig_handle) {
                target_symbol = Some(member_sym);
                if let Some(slot) = self.dense_index.expression_slot(handle) {
                    self.write_call_target(slot, member_sym.raw());
                }
            }
            if !receiver_type_args.is_empty() {
                let raw_args: Vec<u32> = receiver_type_args.iter().map(|ty| ty.raw()).collect();
                trait_call_bindings = generic_bindings_for_owner(
                    &self.generic_params,
                    method_id.trait_symbol,
                    &raw_args,
                );
            }
            Some(sig)
        } else if callee_is_name && let Some(symbol) = target_symbol {
            // A qualified call cannot select a local merely because the leaf matches.
            let local_name = if qualified { "" } else { callee_name };
            if call.is_runtime_invoke {
                if qualified {
                    self.record_diagnostic(
                        TypeRefusalKind::NotCallable,
                        span,
                        None,
                        None,
                        format!(
                            "`invoke` requires a runtime machine value; call static machine `{callee_name}` directly without `invoke`"
                        ),
                    );
                    return None;
                }
                let Some(local_entry) = self.lookup_local(Some(symbol), local_name) else {
                    self.record_diagnostic(
                        TypeRefusalKind::NotCallable,
                        span,
                        None,
                        None,
                        format!(
                            "`invoke` requires a runtime machine value; call static machine `{callee_name}` directly without `invoke`"
                        ),
                    );
                    return None;
                };
                Some(local_entry.type_id)
            } else {
                let static_sig = (!qualified)
                    .then(|| {
                        self.active_machine_states
                            .iter()
                            .rev()
                            .find(|(name, _)| *name == callee_name)
                            .map(|(_, sig)| *sig)
                    })
                    .flatten()
                    .or_else(|| {
                        let is_local_sym = self
                            .local_bindings
                            .iter()
                            .any(|binding| binding.symbol_id == Some(symbol));
                        (!is_local_sym).then(|| self.symbol_type(symbol)).flatten()
                    })
                    .or_else(|| {
                        // Alias and data declarations can precede machine signature
                        // registration, including for calls nested inside another
                        // static argument.
                        let machine = self.find_machine_for_symbol(symbol)?;
                        Some(self.lower_machine_signature(machine, symbol.raw()))
                    })
                    .or_else(|| {
                        // `const` generic callable parameter (e.g. `machine apply<const F: Step>(...) { F(x) }`).
                        self.active_generic_params
                            .iter()
                            .rev()
                            .find(|param| param.is_const && param.param_name.as_ref() == local_name)
                            .and_then(|param| param.const_type)
                    })
                    .or_else(|| {
                        // Named conformance member call (e.g. `SelectedCombine::probe(...)`).
                        let owner = owner_symbol?;
                        let entry = self.conformance_method_entry(owner, callee_name)?;
                        let sig = entry.signature;
                        let conf_sym = entry.conformance_symbol;
                        inherited_method = entry.inherited.map(|method| (conf_sym, method));
                        if !receiver_type_args.is_empty() {
                            let raw_args: Vec<u32> =
                                receiver_type_args.iter().map(|ty| ty.raw()).collect();
                            trait_call_bindings = generic_bindings_for_owner(
                                &self.generic_params,
                                conf_sym,
                                &raw_args,
                            );
                        }
                        Some(sig)
                    })
                    .or_else(|| {
                        // Trait / boundary-trait static call (e.g. `Mark::read()`, `Identity::<Value>::identity(...)`,
                        // or `const Implementation: Reading<Minimum>` -> `Implementation::read()`).
                        let owner = owner_symbol?;
                        let resolved_trait =
                            self.lookup_trait_method_by_symbol(owner.raw(), callee_name);
                        if let Some(method) = resolved_trait {
                            let trait_sym = method.id.trait_symbol;
                            let sig = method.signature_type;
                            let method_gen_owner = method.method_generic_owner;
                            selected_trait_method = Some(method.id);
                            trait_method_generic_owner = Some(method_gen_owner);
                            if !receiver_type_args.is_empty() {
                                let raw_args: Vec<u32> =
                                    receiver_type_args.iter().map(|ty| ty.raw()).collect();
                                trait_call_bindings = generic_bindings_for_owner(
                                    &self.generic_params,
                                    trait_sym,
                                    &raw_args,
                                );
                            }
                            return Some(sig);
                        }
                        if let Some(sig) = self.operation_field(owner.raw(), callee_name, None) {
                            if !receiver_type_args.is_empty() {
                                let raw_args: Vec<u32> =
                                    receiver_type_args.iter().map(|ty| ty.raw()).collect();
                                trait_call_bindings = generic_bindings_for_owner(
                                    &self.generic_params,
                                    owner.raw(),
                                    &raw_args,
                                );
                            }
                            return Some(sig);
                        }
                        let const_param_ty = self
                            .generic_params
                            .by_param_symbol(owner)
                            .filter(|param| param.is_const)
                            .and_then(|param| param.const_type)?;
                        let trait_row = self.typed.type_pool.row(const_param_ty)?;
                        if !matches!(trait_row.kind, TypeKind::Data | TypeKind::GenericInstance) {
                            return None;
                        }
                        let trait_sym = trait_row.data_first;
                        if trait_row.kind == TypeKind::GenericInstance {
                            let raw_args = self
                                .typed
                                .type_pool
                                .arguments_slice(trait_row.data_second, trait_row.data_third)
                                .to_vec();
                            trait_call_bindings = generic_bindings_for_owner(
                                &self.generic_params,
                                trait_sym,
                                &raw_args,
                            );
                        }
                        if let Some(method) =
                            self.lookup_trait_method_by_symbol(trait_sym, callee_name)
                        {
                            selected_trait_method = Some(method.id);
                            let sig = method.signature_type;
                            let method_gen_owner = method.method_generic_owner;
                            trait_method_generic_owner = Some(method_gen_owner);
                            return Some(sig);
                        }
                        self.operation_field(trait_sym, callee_name, None)
                    });
                if static_sig.is_none()
                    && !qualified
                    && let Some(local_entry) = self.lookup_local(Some(symbol), local_name)
                    && self
                        .typed
                        .type_pool
                        .kind(self.typed.type_pool.peel_references(local_entry.type_id))
                        == Some(TypeKind::Machine)
                {
                    self.record_diagnostic(
                        TypeRefusalKind::NotCallable,
                        span,
                        None,
                        Some(local_entry.type_id),
                        format!(
                            "runtime machine value `{callee_name}` must be called with `invoke`: `invoke {callee_name}(...)`"
                        ),
                    );
                    return None;
                }
                static_sig
            }
        } else if call.target_is_static
            && let Some(owner) = owner_symbol
        {
            if call.is_runtime_invoke {
                self.record_diagnostic(
                    TypeRefusalKind::NotCallable,
                    span,
                    None,
                    None,
                    format!(
                        "`invoke` requires a runtime machine value; call `{callee_name}` directly without `invoke`"
                    ),
                );
                return None;
            }
            self.conformance_method_entry(owner, callee_name)
                .map(|entry| {
                    let sig = entry.signature;
                    let conf_sym = entry.conformance_symbol;
                    inherited_method = entry.inherited.map(|method| (conf_sym, method));
                    if !receiver_type_args.is_empty() {
                        let raw_args: Vec<u32> =
                            receiver_type_args.iter().map(|ty| ty.raw()).collect();
                        trait_call_bindings =
                            generic_bindings_for_owner(&self.generic_params, conf_sym, &raw_args);
                    }
                    sig
                })
                .or_else(|| {
                    if let Some(method) =
                        self.lookup_trait_method_by_symbol(owner.raw(), callee_name)
                    {
                        selected_trait_method = Some(method.id);
                        let trait_sym = method.id.trait_symbol;
                        let sig = method.signature_type;
                        trait_method_generic_owner = Some(method.method_generic_owner);
                        if !receiver_type_args.is_empty() {
                            let raw_args: Vec<u32> =
                                receiver_type_args.iter().map(|ty| ty.raw()).collect();
                            trait_call_bindings = generic_bindings_for_owner(
                                &self.generic_params,
                                trait_sym,
                                &raw_args,
                            );
                        }
                        return Some(sig);
                    }
                    self.operation_field(owner.raw(), callee_name, None)
                })
        } else if call.callee.is_valid() {
            let expr_ty = self.type_expression(call.callee, None);
            if !call.is_runtime_invoke
                && !self.in_contract
                && let Some(ty) = expr_ty
                && self
                    .typed
                    .type_pool
                    .kind(self.typed.type_pool.peel_references(ty))
                    == Some(TypeKind::Machine)
            {
                self.record_diagnostic(
                    TypeRefusalKind::NotCallable,
                    span,
                    None,
                    Some(ty),
                    "runtime machine values must be called with `invoke`".to_owned(),
                );
                return None;
            }
            expr_ty
        } else {
            if call.is_runtime_invoke {
                self.record_diagnostic(
                    TypeRefusalKind::NotCallable,
                    span,
                    None,
                    None,
                    "`invoke` requires a runtime machine value; call static machines directly without `invoke`".to_owned(),
                );
                return None;
            }
            let state_name = call.target.as_str(self.ast);
            self.active_machine_states
                .iter()
                .rev()
                .find(|(name, _)| *name == state_name)
                .map(|(_, sig)| *sig)
        };

        let Some(signature_type) = callee_type else {
            // If Stage 02 resolved the call to a builtin / proof-kernel symbol (not a user Machine),
            // type its arguments cleanly without emitting a spurious NotCallable refusal.
            if let Some(target) = target_symbol {
                for &arg in argument_handles {
                    let _ = self.type_expression(arg, None);
                }
                if matches!(
                    self.resolved
                        .call_route_for_expression(self.dense_index, handle)
                        .map(|route| route.kind),
                    Some(CallRouteKind::DataLayout(_))
                ) {
                    let arguments = if call.machine_arguments.is_empty()
                        && call.callee.is_valid()
                        && let ExpressionNode::Name {
                            application: Some(application),
                            ..
                        } = self.ast.expressions.expression(call.callee)
                    {
                        &application.arguments[..]
                    } else {
                        &call.machine_arguments[..]
                    };
                    for (ordinal, argument) in arguments.iter().enumerate() {
                        if argument.type_reference.is_valid() {
                            let _ = self.lower_type_reference(argument.type_reference, span);
                        } else if let Some(ty) = self.lower_static_machine_argument(argument, span)
                        {
                            if let Some(slot) = self.dense_index.expression_slot(handle) {
                                self.write_applied_call_argument(slot, ordinal as u32, ty);
                            }
                            if let Some(slot) = self.dense_index.expression_slot(call.callee) {
                                self.write_expression_type(slot, ty);
                            }
                        }
                    }
                    return Some(TypeId::U64);
                }
                return match self.resolved.intrinsic(target.raw()) {
                    Some(IntrinsicDeclaration::CodeLayout) => {
                        if call.callee.is_valid()
                            && let ExpressionNode::Name {
                                application: Some(application),
                                ..
                            } = self.ast.expressions.expression(call.callee)
                        {
                            for static_arg in &application.arguments {
                                if static_arg.type_reference.is_valid() {
                                    let _ =
                                        self.lower_type_reference(static_arg.type_reference, span);
                                }
                            }
                        }
                        for static_arg in &call.machine_arguments {
                            if static_arg.type_reference.is_valid() {
                                let _ = self.lower_type_reference(static_arg.type_reference, span);
                            }
                        }
                        let layout_symbol = self
                            .resolved
                            .intrinsics
                            .iter()
                            .find_map(|&(sym, kind)| {
                                (kind == IntrinsicDeclaration::CodeLayoutRecord)
                                    .then_some(sym.raw())
                            })
                            .or_else(|| {
                                self.lookup_data_symbol_by_name_in("CodeLayout", span.source_id)
                            });
                        let layout_ty = layout_symbol
                            .map(|sym| self.typed.type_pool.intern_data(sym))
                            .unwrap_or(TypeId::UNIT);
                        Some(layout_ty)
                    }
                    _ if build_service => {
                        let ref_ty = self
                            .lookup_data_symbol_by_name("BoundaryServiceReference")
                            .map(|sym| self.typed.type_pool.intern_data(sym))
                            .unwrap_or(TypeId::UNIT);
                        Some(ref_ty)
                    }
                    Some(IntrinsicDeclaration::Identity | IntrinsicDeclaration::Predicate) => {
                        Some(TypeId::BOOL)
                    }
                    Some(
                        IntrinsicDeclaration::Snapshot
                        | IntrinsicDeclaration::Old
                        | IntrinsicDeclaration::Remainder,
                    ) => argument_handles
                        .first()
                        .and_then(|&arg| self.dense_index.expression_slot(arg))
                        .and_then(|slot| self.read_expression_type(slot))
                        .or(Some(TypeId::UNIT)),
                    Some(IntrinsicDeclaration::Embed) => Some(TypeId::UNTYPED_INT),
                    Some(IntrinsicDeclaration::Extent) => Some(TypeId::U64),
                    Some(IntrinsicDeclaration::Address) => Some(TypeId::ADDRESS),
                    _ if let Some(&(_, math_handle)) = self
                        .resolved
                        .mathematical_definitions
                        .iter()
                        .find(|(symbol, _)| *symbol == target) =>
                    {
                        let math_def = self.ast.root_mathematical_definition(math_handle);
                        let math_owner = target.raw();
                        let saved_generics =
                            self.push_generic_parameters(math_owner, math_def.type_parameters);
                        let result_ty = if math_def.result.is_valid()
                            && let syntax_trees::item::MathematicalTypeNode::Ordinary(type_ref) =
                                self.ast.items.mathematical_type(math_def.result)
                            && type_ref.is_valid()
                        {
                            let is_prop_sort = matches!(
                                self.resolved
                                    .type_symbol(self.dense_index, *type_ref)
                                    .and_then(|symbol| self.resolved.intrinsic(symbol.raw())),
                                Some(
                                    IntrinsicDeclaration::Strict
                                        | IntrinsicDeclaration::Proposition
                                        | IntrinsicDeclaration::Identity
                                        | IntrinsicDeclaration::TypeWitness
                                )
                            );
                            if is_prop_sort {
                                TypeId::BOOL
                            } else {
                                self.lower_type_reference(*type_ref, span)
                                    .unwrap_or(TypeId::BOOL)
                            }
                        } else {
                            TypeId::BOOL
                        };
                        let math_params =
                            self.ast.items.mathematical_parameters(math_def.parameters);
                        let final_ty = if argument_handles.len() < math_params.len() {
                            let mut remaining_param_types =
                                Vec::with_capacity(math_params.len() - argument_handles.len());
                            for &param_handle in &math_params[argument_handles.len()..] {
                                let param = self.ast.items.mathematical_parameter(param_handle);
                                let param_ty = if param.ty.is_valid()
                                    && let syntax_trees::item::MathematicalTypeNode::Ordinary(
                                        type_ref,
                                    ) = self.ast.items.mathematical_type(param.ty)
                                    && type_ref.is_valid()
                                {
                                    self.lower_type_reference(*type_ref, span)
                                        .unwrap_or(TypeId::UNIT)
                                } else {
                                    TypeId::UNIT
                                };
                                remaining_param_types.push(param_ty);
                            }
                            self.typed
                                .type_pool
                                .intern_machine(&remaining_param_types, result_ty)
                        } else {
                            result_ty
                        };
                        self.active_generic_params.truncate(saved_generics);
                        Some(final_ty)
                    }
                    _ => Some(TypeId::UNIT),
                };
            }
            self.record_refusal(TypeRefusalKind::NotCallable, span, None, None);
            return None;
        };

        if let Some(method) = selected_trait_method
            && method.trait_symbol != 0
            && let Some(slot) = self.dense_index.expression_slot(handle)
        {
            self.write_trait_method(slot, method);
        }

        // Reflection primitives `|reflect|::callable(decl)`, `|reflect|::field(decl)`, and
        // `|reflect|::parameter(decl)` declare a placeholder `declaration: ()` parameter while
        // accepting any declaration path.
        if target_symbol.is_some_and(|symbol| {
            self.resolved.intrinsic(symbol.raw()) == Some(IntrinsicDeclaration::Reflection)
                || self
                    .product_description_result(symbol, ReflectionDeclaration::FieldCollection)
                    .is_some()
                || self
                    .product_description_result(symbol, ReflectionDeclaration::CaseInfo)
                    .is_some()
        }) && argument_handles.len() == 1
            && let Some(sig_row) = self.typed.type_pool.row(signature_type)
            && sig_row.kind == TypeKind::Machine
            && sig_row.data_second == 1
            && self
                .typed
                .type_pool
                .arguments_slice(sig_row.data_first, sig_row.data_second)
                .first()
                .copied()
                == Some(TypeId::UNIT.raw())
        {
            return TypeId::new(sig_row.data_third);
        }

        if let Some((conformance_symbol, method)) = inherited_method
            && let Some(expression_slot) = self.dense_index.expression_slot(handle)
        {
            // Close the supplier in its defining scope, before the method can shadow it.
            let trait_application =
                self.substitute_and_expand_aliases(method.application, &trait_call_bindings, span);
            self.write_trait_default_call(typed_trees::side_table::TraitDefaultCall {
                expression_slot,
                conformance_symbol,
                trait_application,
                signature_index: method.signature_index,
                member_index: method.member_index,
            });
            trait_method_generic_owner = Some(method.method_owner);
        }
        let callback = target_symbol.and_then(|target| {
            self.active_generic_params
                .iter()
                .rev()
                .find(|parameter| parameter.is_const && parameter.param_symbol == Some(target))
                .map(|parameter| (parameter.owner_symbol, parameter.param_index))
        });
        let callback_owner =
            callback.and_then(|slot| self.callback_generic_owners.get(slot).copied());
        let generic_owner = trait_method_generic_owner
            .or(callback_owner)
            .or_else(|| target_symbol.map(SymbolId::raw));
        let explicit_args =
            self.lower_explicit_call_type_arguments(handle, call, generic_owner, span);
        let static_args: &[StaticMachineArgument] = if !call.machine_arguments.is_empty() {
            &call.machine_arguments
        } else if call.callee.is_valid()
            && let ExpressionNode::Name {
                application: Some(app),
                ..
            } = self.ast.expressions.expression(call.callee)
        {
            &app.arguments
        } else {
            &[]
        };
        if callback.is_some()
            && self.typed.type_pool.kind(signature_type) == Some(TypeKind::Machine)
        {
            let expected_static_count =
                callback_owner.map_or(0, |owner| self.generic_params.owner_count(owner));
            let received_static_count = static_args.len();
            if received_static_count != expected_static_count {
                self.record_diagnostic(
                    TypeRefusalKind::ArityMismatch,
                    span,
                    None,
                    None,
                    format!(
                        "callable `{callee_name}` requires {expected_static_count} static argument(s) and received {received_static_count}"
                    ),
                );
            }
        }
        if let Some(owner) = generic_owner
            && !static_args.is_empty()
        {
            let call_bindings =
                generic_bindings_for_owner(&self.generic_params, owner, &explicit_args);
            {
                self.check_boolean_arguments(owner, static_args, &call_bindings, span);
                let has_const_callable_param = self.generic_params.for_owner(owner).any(|entry| {
                    entry.is_const
                        && entry.const_type.is_some_and(|ty| {
                            self.typed.type_pool.kind(ty) == Some(TypeKind::Machine)
                        })
                });
                let owner_const_callable_params: Vec<(u32, std::sync::Arc<str>, TypeId)> =
                    if has_const_callable_param {
                        self.generic_params
                            .for_owner(owner)
                            .filter(|entry| entry.is_const)
                            .filter_map(|entry| {
                                let const_ty = entry.const_type?;
                                (self.typed.type_pool.kind(const_ty) == Some(TypeKind::Machine))
                                    .then_some((
                                        entry.param_index,
                                        entry.param_name.clone(),
                                        const_ty,
                                    ))
                            })
                            .collect()
                    } else {
                        Vec::new()
                    };
                for (param_index, param_name, expected_machine_ty) in owner_const_callable_params {
                    let Some(argument) = static_args.get(param_index as usize) else {
                        continue;
                    };
                    if argument.application.is_some() {
                        continue;
                    }
                    let Some(selected) = self
                        .resolved
                        .static_argument_symbol(self.dense_index, argument)
                    else {
                        continue;
                    };
                    if !self
                        .top_level_machine_by_symbol
                        .contains_key(selected.raw())
                    {
                        continue;
                    }
                    let expected_param_count = self
                        .callback_generic_owners
                        .get((owner, param_index))
                        .map_or(0, |&sig_owner| self.generic_params.owner_count(sig_owner));
                    let actual_param_count = self.generic_params.owner_count(selected.raw());
                    if expected_param_count != actual_param_count {
                        let supplied_name = argument
                            .path
                            .last()
                            .map_or("callable", |ident| ident.as_str(self.ast));
                        self.record_diagnostic(
                            TypeRefusalKind::ContractMismatch,
                            span,
                            Some(expected_machine_ty),
                            self.symbol_type(selected),
                            format!(
                                "machine `{supplied_name}` cannot satisfy `{param_name}`: its static parameters do not match"
                            ),
                        );
                    }
                }
                let requirements: Vec<_> = if self.const_param_callable_requirements.is_empty() {
                    Vec::new()
                } else {
                    self.const_param_callable_requirements
                        .iter()
                        .filter(|(candidate, ..)| *candidate == owner)
                        .cloned()
                        .collect()
                };
                for (_, position, required, arguments) in requirements {
                    let Some(argument) = static_args.get(position as usize) else {
                        continue;
                    };
                    let Some(selected) = self
                        .resolved
                        .static_argument_symbol(self.dense_index, argument)
                    else {
                        continue;
                    };
                    let Some(name) = argument.selected_members(self.ast).last() else {
                        continue;
                    };
                    let Some(required_owner) = SymbolId::new(required.trait_symbol) else {
                        continue;
                    };
                    let Some(required_method) = self
                        .find_trait_schema(required.trait_symbol)
                        .and_then(|schema| schema.methods.get(required.signature_index as usize))
                        .map(|member| member.name.clone())
                    else {
                        self.record_refusal(
                            TypeRefusalKind::ContractMismatch,
                            name.source_span(),
                            None,
                            None,
                        );
                        continue;
                    };
                    let expected: Vec<TypeId> = arguments
                        .iter()
                        .map(|&argument| {
                            substitute_type(&mut self.typed.type_pool, argument, &call_bindings)
                        })
                        .collect();
                    let matches_arguments = |actual: &[TypeId]| {
                        actual.len() == expected.len()
                            && actual.iter().zip(&expected).all(|(&supplied, &required)| {
                                self.types_compatible_for_conformance(required, supplied, 0)
                            })
                    };
                    if let Some(implementation) = self.resolved.conformance_member_owner(selected) {
                        let supplied = self.read_projected_method(selected.raw());
                        let application = self
                            .conformance_keys
                            .iter()
                            .find(|key| key.alias_symbol == Some(implementation));
                        if application.is_some_and(|key| {
                            !self.callback_lifetimes_match(
                                &key.lifetimes,
                                argument,
                                &arguments,
                                static_args,
                            )
                        }) {
                            let parameter = self
                                .generic_params
                                .param_by_index(owner, position)
                                .map(|parameter| parameter.param_name.as_ref())
                                .expect("registered callback parameter");
                            self.record_diagnostic(TypeRefusalKind::ContractMismatch, name.source_span(), None, None,
                                format!("callback must satisfy the exact requirement of `{parameter}` including lifetime arguments"));
                        } else if supplied != Some(required)
                            || !application
                                .is_some_and(|key| matches_arguments(&key.argument_types))
                        {
                            let binding = supplied
                                .and_then(|method| {
                                    let schema = self.find_trait_schema(method.trait_symbol)?;
                                    let member =
                                        schema.methods.get(method.signature_index as usize)?;
                                    Some(format!("{}::{}", schema.name, member.name))
                                })
                                .unwrap_or_else(|| "unresolved requirement".to_owned());
                            self.record_diagnostic(TypeRefusalKind::ContractMismatch, name.source_span(), None, None,
                                format!("callback is bound to `{binding}` with a different requirement or application"));
                        }
                    } else if self
                        .top_level_machine_by_symbol
                        .contains_key(selected.raw())
                    {
                        let satisfies = self.machine_satisfies.iter().any(
                            |(machine, contract, method, actual, lifetimes)| {
                                *machine == selected
                                    && self.trait_inherits_or_equals(*contract, required_owner)
                                    && (method.is_empty() || *method == required_method)
                                    && matches_arguments(actual)
                                    && self.callback_lifetimes_match(
                                        lifetimes,
                                        argument,
                                        &arguments,
                                        static_args,
                                    )
                            },
                        );
                        if !satisfies {
                            let parameter = self
                                .generic_params
                                .param_by_index(owner, position)
                                .map(|parameter| parameter.param_name.as_ref())
                                .expect("registered callback parameter");
                            self.record_diagnostic(
                            TypeRefusalKind::ContractMismatch,
                            name.source_span(),
                            None,
                            None,
                            format!(
                                "callback `{}` must satisfy the exact requirement of `{parameter}`",
                                name.as_str(self.ast)
                            ),
                        );
                        }
                    }
                }
            }
        }
        let mut bindings = trait_call_bindings;
        if let (Some(owner), false) = (generic_owner, explicit_args.is_empty()) {
            bindings.extend(generic_bindings_for_owner(
                &self.generic_params,
                owner,
                &explicit_args,
            ));
            let const_entries: Vec<(u32, Option<TypeId>)> = self
                .generic_params
                .for_owner(owner)
                .filter(|entry| entry.is_const)
                .map(|entry| (entry.param_index, entry.const_type))
                .collect();
            let total_entries = self.generic_params.owner_count(owner);
            let align_const =
                explicit_args.len() < total_entries && explicit_args.len() == const_entries.len();
            for (const_idx, (param_index, const_ty_opt)) in const_entries.into_iter().enumerate() {
                let arg_pos = if align_const {
                    const_idx
                } else {
                    param_index as usize
                };
                if let (Some(formal_const_ty), Some(&arg_raw)) =
                    (const_ty_opt, explicit_args.get(arg_pos))
                    && let Some(actual_arg_ty) = TypeId::new(arg_raw)
                {
                    infer_generic_bindings(
                        &mut self.typed.type_pool,
                        &self.generic_params,
                        owner,
                        formal_const_ty,
                        actual_arg_ty,
                        &mut bindings,
                    );
                }
            }
        }

        if let Some(method_owner) = trait_method_generic_owner {
            let matched_method = if let Some(selected) = selected_trait_method {
                self.find_trait_schema(selected.trait_symbol)
                    .and_then(|schema| schema.methods.get(selected.signature_index as usize))
                    .filter(|method| method.id == selected)
                    .map(|method| (method.signature_handle, method.parameter_domains.clone()))
            } else {
                self.trait_schemas
                    .iter()
                    .rev()
                    .flat_map(|schema| schema.methods.iter())
                    .find(|method| method.method_generic_owner == method_owner)
                    .map(|method| (method.signature_handle, method.parameter_domains.clone()))
            };
            if let Some((sig_handle, param_domains)) = matched_method {
                for (index, &arg_handle) in argument_handles.iter().enumerate() {
                    if let Some(Some(expected_domain)) = param_domains.get(index)
                        && self.is_pure_nominal_domain(*expected_domain)
                        && let Some(supplied) = self.known_supplied_domain(arg_handle)
                        && supplied != Some(*expected_domain)
                    {
                        let message = self.domain_constraint_message(
                            Some(*expected_domain),
                            supplied,
                            Destination::Argument,
                        );
                        self.record_diagnostic(
                            TypeRefusalKind::DomainConstraint,
                            self.ast.expressions.source_span(arg_handle),
                            None,
                            None,
                            message,
                        );
                    }
                }
                if !static_args.is_empty() {
                    self.check_const_callable_ensures_for_signature(sig_handle, static_args, span);
                }
            }
        }
        let result = self.check_signature_call(
            handle,
            signature_type,
            generic_owner,
            None,
            argument_handles,
            &mut bindings,
            span,
        );
        // Value arguments can infer parameters used inside a callback binder.
        // Compare both signatures only after those substitutions are known.
        if let Some(owner) = generic_owner
            && !static_args.is_empty()
        {
            self.check_const_trait_arguments(owner, static_args, &bindings, span);
        }
        result
    }

    pub(super) fn check_signature_call(
        &mut self,
        handle: ExpressionHandle,
        signature_type: TypeId,
        generic_owner: Option<u32>,
        receiver: Option<(ExpressionHandle, TypeId)>,
        argument_handles: &[ExpressionHandle],
        bindings: &mut Vec<(u32, TypeId)>,
        span: SourceSpan,
    ) -> Option<TypeId> {
        // Unwrap callable type aliases (e.g. `data StepFn<S> = machine(...)`)
        // when calling a field/value of that alias type like `(s.step)(s.state)`.
        let mut signature_type = self.typed.type_pool.peel_references(signature_type);
        if let Some(row) = self.typed.type_pool.row(signature_type)
            && matches!(row.kind, TypeKind::GenericInstance | TypeKind::Data)
            && let Some(alias_sym) = SymbolId::new(row.data_first)
            && let Some(expanded) = self.symbol_type(alias_sym)
            && self.typed.type_pool.kind(expanded) == Some(TypeKind::Machine)
        {
            if row.kind == TypeKind::GenericInstance {
                let alias_args = self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third);
                let alias_bindings =
                    generic_bindings_for_owner(&self.generic_params, row.data_first, alias_args);
                bindings.extend(alias_bindings);
            }
            signature_type = expanded;
        }
        let Some(signature_row) = self.typed.type_pool.row(signature_type) else {
            self.record_refusal(
                TypeRefusalKind::NotCallable,
                span,
                None,
                Some(signature_type),
            );
            return None;
        };
        if signature_row.kind != TypeKind::Machine {
            self.record_refusal(
                TypeRefusalKind::NotCallable,
                span,
                None,
                Some(signature_type),
            );
            return None;
        }
        // Interning nested argument types can grow the pool. Keep the stable
        // signature offsets and borrow only while reading each parameter.
        let parameter_type = |pool: &typed_trees::side_table::TypePool, position: usize| {
            pool.arguments_slice(signature_row.data_first, signature_row.data_second)
                .get(position)
                .copied()
                .and_then(TypeId::new)
        };
        let parameter_count = self
            .typed
            .type_pool
            .arguments_slice(signature_row.data_first, signature_row.data_second)
            .len();
        let total_supplied = argument_handles.len() + usize::from(receiver.is_some());
        if total_supplied != parameter_count {
            self.record_refusal(
                TypeRefusalKind::ArityMismatch,
                span,
                None,
                Some(signature_type),
            );
        }

        let arg_offset = if let Some((recv_handle, recv_ty)) = receiver {
            if let Some(raw_formal) = parameter_type(&self.typed.type_pool, 0) {
                let formal = self.substitute_and_expand_aliases(raw_formal, bindings, span);
                // Allow auto-borrow (value T passed to @T / @mutable T) in addition to standard coercions.
                let formal_peeled = self.typed.type_pool.peel_references(formal);
                let recv_peeled = self.typed.type_pool.peel_references(recv_ty);
                let both_refs = self.typed.type_pool.kind(recv_ty) == Some(TypeKind::Reference)
                    && self.typed.type_pool.kind(formal) == Some(TypeKind::Reference);
                if formal != recv_ty && (formal_peeled != recv_peeled || both_refs) {
                    let _ = self.apply_expected_type(recv_handle, formal, recv_ty);
                }
            }
            1usize
        } else {
            0usize
        };

        let has_generic_params = generic_owner.is_some_and(|owner| {
            self.generic_params
                .for_owner(owner)
                .any(|entry| !entry.is_const)
        });

        let bindings_len_before_args = bindings.len();
        const INLINE_FORMAL_CAP: usize = 8;
        let mut inline_formals = [None; INLINE_FORMAL_CAP];
        let mut spilled_formals: Vec<Option<TypeId>> = Vec::new();
        let track_formals = generic_owner
            .and_then(SymbolId::new)
            .is_some_and(|owner| self.top_level_machine_by_symbol.contains_key(owner.raw()));
        let spill_formals = track_formals && argument_handles.len() > INLINE_FORMAL_CAP;
        if spill_formals {
            spilled_formals.reserve(argument_handles.len());
        }
        for (index, &argument_handle) in argument_handles.iter().enumerate() {
            let raw_formal = parameter_type(&self.typed.type_pool, index + arg_offset);
            let substituted_formal =
                raw_formal.map(|ty| self.substitute_and_expand_aliases(ty, bindings, span));
            if track_formals {
                if spill_formals {
                    spilled_formals.push(substituted_formal);
                } else {
                    inline_formals[index] = substituted_formal;
                }
            }

            if has_generic_params {
                // Inference can defer most arguments, but record literals need
                // their owner and comparisons need an already known Boolean width.
                let context = substituted_formal.filter(|&formal| {
                    let argument = self.ast.expressions.expression(argument_handle);
                    (matches!(argument, ExpressionNode::StructLiteral(_))
                        && self.typed.type_pool.kind(formal) == Some(TypeKind::GenericInstance))
                        || (matches!(argument, ExpressionNode::Binary(_))
                            && self.is_boolean_carrier(formal))
                });
                if let Some(actual_ty) = self.type_expression(argument_handle, context) {
                    if let (Some(owner), Some(formal_ty)) = (generic_owner, raw_formal) {
                        infer_generic_bindings(
                            &mut self.typed.type_pool,
                            &self.generic_params,
                            owner,
                            formal_ty,
                            actual_ty,
                            bindings,
                        );
                    }
                    if let Some(formal_ty) = raw_formal {
                        let expected =
                            self.substitute_and_expand_aliases(formal_ty, bindings, span);
                        if self.typed.type_pool.kind(expected) != Some(TypeKind::GenericParam) {
                            let _ = self.apply_at_destination(
                                argument_handle,
                                expected,
                                actual_ty,
                                Destination::Argument,
                            );
                        }
                    }
                }
            } else {
                let _ = self.type_at_destination(
                    argument_handle,
                    substituted_formal,
                    Destination::Argument,
                );
            }
        }

        if let Some(machine) = generic_owner
            .and_then(SymbolId::new)
            .and_then(|owner| self.find_machine_for_symbol(owner))
            && let Some(&entry) = self.ast.items.state_handles(machine.states).first()
        {
            let parameters = self
                .ast
                .items
                .state_parameters(self.ast.items.state(entry).parameters);
            let bindings_unchanged = bindings.len() == bindings_len_before_args;
            for (index, &argument_handle) in argument_handles.iter().enumerate() {
                if let Some(&parameter) = parameters.get(index + arg_offset)
                    && let Some(formal) = if bindings_unchanged
                        && track_formals
                        && let Some(prior_formal) = if spill_formals {
                            spilled_formals.get(index).copied().flatten()
                        } else {
                            inline_formals.get(index).copied().flatten()
                        } {
                        Some(prior_formal)
                    } else {
                        parameter_type(&self.typed.type_pool, index + arg_offset).map(
                            |raw_formal| {
                                self.substitute_and_expand_aliases(raw_formal, bindings, span)
                            },
                        )
                    }
                {
                    self.check_binding_domains(
                        formal,
                        self.ast.items.state_parameter(parameter).type_reference,
                        argument_handle,
                        Destination::Argument,
                    );
                }
            }
        }

        self.check_shared_call_lifetimes(handle, generic_owner, argument_handles, span);

        // A forwarded slice can become the inferred payload of a nested
        // call. Stage 04 has a read-only pool when it closes that application.
        for &(_, argument) in bindings.iter() {
            if self.typed.type_pool.kind(argument) != Some(TypeKind::GenericParam) {
                self.typed.type_pool.intern_slice(argument);
            }
        }
        let raw_return = TypeId::new(signature_row.data_third)?;
        Some(self.substitute_and_expand_aliases(raw_return, bindings, span))
    }

    fn declared_operator_result(
        &mut self,
        operator: BinaryOperator,
        left_type: TypeId,
        right_type: TypeId,
        operands: [ExpressionHandle; 2],
        span: SourceSpan,
        missing: MissingOperator,
    ) -> Option<TypeId> {
        use language_core::OperatorSpelling;
        let expected_spelling = match operator {
            BinaryOperator::Add => OperatorSpelling::Add,
            BinaryOperator::Subtract => OperatorSpelling::Subtract,
            BinaryOperator::Multiply => OperatorSpelling::Multiply,
            BinaryOperator::Divide => OperatorSpelling::Divide,
            BinaryOperator::Modulo => OperatorSpelling::Modulo,
            BinaryOperator::Equal => OperatorSpelling::Equal,
            BinaryOperator::NotEqual => OperatorSpelling::NotEqual,
            BinaryOperator::Less => OperatorSpelling::Less,
            BinaryOperator::LessOrEqual => OperatorSpelling::LessEqual,
            BinaryOperator::Greater => OperatorSpelling::Greater,
            BinaryOperator::GreaterOrEqual => OperatorSpelling::GreaterEqual,
            BinaryOperator::BitwiseAnd => OperatorSpelling::BitAnd,
            BinaryOperator::BitwiseOr => OperatorSpelling::BitOr,
            BinaryOperator::BitwiseXor => OperatorSpelling::BitXor,
            BinaryOperator::ShiftLeft => OperatorSpelling::ShiftLeft,
            BinaryOperator::ShiftRight => OperatorSpelling::ShiftRight,
            BinaryOperator::And | BinaryOperator::Or => return None,
        };
        let pool = &self.typed.type_pool;
        let source = self.ast.expressions.source_span(operands[0]).source_id;
        let actual = operands.map(|value| {
            self.known_supplied_domains(value).or_else(|| {
                self.known_supplied_domain(value)
                    .map(|domain| domain.into_iter().collect())
            })
        });
        // Count matching declarations, even when both signatures interned
        // to the same machine type. Result context cannot break a tie.
        let mut selected = None;
        for candidate in &self.operator_machines {
            let machine_type = candidate.machine_type;
            if candidate.spelling != expected_spelling
                || candidate
                    .private_declaration
                    .is_some_and(|span| span.source_id != source)
                || actual
                    .iter()
                    .zip(&candidate.domains)
                    .any(|(known, expected)| {
                        known.as_ref().is_some_and(|domains| {
                            domains.len() != expected.len()
                                || !expected.iter().all(|domain| domains.contains(domain))
                        })
                    })
            {
                continue;
            }
            let Some(row) = pool.row(machine_type) else {
                continue;
            };
            if row.kind != TypeKind::Machine || row.data_second != 2 {
                continue;
            }
            let params = pool.arguments_slice(row.data_first, 2);
            if TypeId::new(params[0]) != Some(left_type)
                || TypeId::new(params[1]) != Some(right_type)
            {
                continue;
            }
            if selected.is_some() {
                self.record_diagnostic(
                    TypeRefusalKind::DomainAmbiguous,
                    span,
                    Some(left_type),
                    Some(right_type),
                    format!(
                        "ambiguous operator `{}`: multiple declarations match both operands",
                        expected_spelling.symbol()
                    ),
                );
                return None;
            }
            selected = Some(row.data_third);
        }
        if let Some(result) = selected {
            return TypeId::new(result);
        }
        let message = match missing {
            MissingOperator::Builtin(reason) => {
                self.record_refusal(reason, span, Some(left_type), Some(right_type));
                return None;
            }
            MissingOperator::QualifiedComparison => {
                "cannot apply builtin comparison operator to domain-qualified operands with no declared overload".to_owned()
            }
            MissingOperator::QualifiedArithmetic => {
                let op_text = expected_spelling.symbol();
                format!(
                    "cannot apply operator `{op_text}` to domain-qualified operands with no declared `{op_text}` overload"
                )
            }
        };
        self.record_diagnostic(
            TypeRefusalKind::TypeMismatch,
            span,
            Some(left_type),
            Some(right_type),
            message,
        );
        None
    }

    // The core accepts one policy with a plain carrier, or two equal policies.
    // Shift counts are independent. Other combinations need a declared overload.
    fn needs_declared_operator(
        &self,
        operator: BinaryOperator,
        left: ExpressionHandle,
        right: ExpressionHandle,
    ) -> bool {
        if [left, right].iter().any(|&operand| {
            self.known_supplied_domains(operand)
                .is_some_and(|domains| !domains.is_empty())
        }) {
            return true;
        }
        !matches!(
            operator,
            BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight
        ) && self
            .supplied_domain(left)
            .zip(self.supplied_domain(right))
            .is_some_and(|(first, second)| {
                first != second && self.is_policy_domain(first) && self.is_policy_domain(second)
            })
    }

    fn comparison_argument(
        &mut self,
        left_handle: ExpressionHandle,
        operator: BinaryOperator,
        right_handle: ExpressionHandle,
        span: SourceSpan,
    ) -> Option<OverloadArgument> {
        let left = self.type_argument(left_handle, ArgumentUse::ComparisonOperand)?;
        let right = self.type_argument(right_handle, ArgumentUse::ComparisonOperand)?;
        let left_type = left.inferred_type();
        let right_type = right.inferred_type();
        if self.refuse_implicit_read(left_handle, left_type, right_type)
            || self.refuse_implicit_read(right_handle, right_type, left_type)
        {
            return None;
        }
        let literal_comparison = self.typed.type_pool.is_integer(left_type)
            && self.typed.type_pool.is_integer(right_type)
            && [left_handle, right_handle].into_iter().any(|operand| {
                matches!(
                    self.ast.expressions.expression(operand),
                    ExpressionNode::Integer(_)
                )
            });
        if self.needs_declared_operator(operator, left_handle, right_handle) && !literal_comparison
        {
            return self
                .declared_operator_result(
                    operator,
                    left_type,
                    right_type,
                    [left_handle, right_handle],
                    span,
                    MissingOperator::QualifiedComparison,
                )
                .map(OverloadArgument::Fixed);
        }
        // Only a fresh truth can take its peer's width. The comparison
        // result has its own destination, independent of both operands.
        if matches!(operator, BinaryOperator::Equal | BinaryOperator::NotEqual)
            && let Some((operand, peer)) = match (left, right) {
                (OverloadArgument::Truth, OverloadArgument::Fixed(ty)) => Some((left_handle, ty)),
                (OverloadArgument::Fixed(ty), OverloadArgument::Truth) => Some((right_handle, ty)),
                _ => None,
            }
            && self.is_boolean_carrier(peer)
        {
            if let Some(slot) = self.dense_index.expression_slot(operand) {
                self.write_expression_type(slot, peer);
            }
            return Some(OverloadArgument::Truth);
        }
        if let Some(unified) = self.unify_binary_types(left_type, right_type) {
            let _ = self.apply_expected_type(left_handle, unified, left_type);
            let _ = self.apply_expected_type(right_handle, unified, right_type);
            Some(OverloadArgument::Truth)
        } else if self.is_generic_parameter_type(left_type)
            || self.is_generic_parameter_type(right_type)
            || (self.typed.type_pool.is_integer(left_type)
                && self.typed.type_pool.is_integer(right_type))
            || (left_type == TypeId::STR && self.is_shared_u8_slice(right_type))
            || (right_type == TypeId::STR && self.is_shared_u8_slice(left_type))
            || (matches!(operator, BinaryOperator::Equal | BinaryOperator::NotEqual)
                && self.typed.type_pool.peel_references(left_type)
                    == self.typed.type_pool.peel_references(right_type))
        {
            Some(OverloadArgument::Truth)
        } else {
            self.declared_operator_result(
                operator,
                left_type,
                right_type,
                [left_handle, right_handle],
                span,
                MissingOperator::Builtin(TypeRefusalKind::TypeMismatch),
            )
            .map(OverloadArgument::Fixed)
        }
    }

    pub(super) fn inferred_constant_type(&mut self, handle: ExpressionHandle) -> Option<TypeId> {
        match self.type_argument(handle, ArgumentUse::InferredConstant)? {
            OverloadArgument::Fixed(carrier) => Some(carrier),
            OverloadArgument::Truth => None,
        }
    }

    fn type_argument(
        &mut self,
        handle: ExpressionHandle,
        usage: ArgumentUse,
    ) -> Option<OverloadArgument> {
        if !handle.is_valid() {
            return None;
        }
        let node = self.ast.expressions.expression(handle);
        if Self::is_intrinsic_truth(node) {
            if !matches!(usage, ArgumentUse::OverloadCandidate) {
                self.type_expression(handle, None)?;
            }
            return Some(OverloadArgument::Truth);
        }
        // A comparison may invoke an operator machine. Resolve it before
        // treating the result as an input to another overload.
        if let ExpressionNode::Binary(binary) = node
            && matches!(
                binary.operator,
                BinaryOperator::Equal
                    | BinaryOperator::NotEqual
                    | BinaryOperator::Less
                    | BinaryOperator::LessOrEqual
                    | BinaryOperator::Greater
                    | BinaryOperator::GreaterOrEqual
            )
        {
            let result = self.comparison_argument(
                binary.left,
                binary.operator,
                binary.right,
                self.ast.expressions.source_span(handle),
            )?;
            if !matches!(usage, ArgumentUse::OverloadCandidate) {
                self.record_expression_type(handle, result.inferred_type());
            }
            return Some(result);
        }
        let destination = match usage {
            ArgumentUse::InferredConstant => Destination::Result,
            ArgumentUse::OverloadCandidate | ArgumentUse::ComparisonOperand => Destination::Value,
        };
        self.type_expression_in_context(handle, None, destination)
            .map(OverloadArgument::Fixed)
    }

    pub(super) fn type_binary_expression(
        &mut self,
        expression: ExpressionHandle,
        left_handle: ExpressionHandle,
        operator: BinaryOperator,
        right_handle: ExpressionHandle,
        span: SourceSpan,
        expected_type: Option<TypeId>,
    ) -> Option<TypeId> {
        match operator {
            BinaryOperator::And | BinaryOperator::Or => {
                self.check_bool_condition(left_handle);
                self.check_bool_condition(right_handle);
                Some(self.truth_type(expected_type))
            }
            BinaryOperator::Equal
            | BinaryOperator::NotEqual
            | BinaryOperator::Less
            | BinaryOperator::LessOrEqual
            | BinaryOperator::Greater
            | BinaryOperator::GreaterOrEqual => {
                match self.comparison_argument(left_handle, operator, right_handle, span)? {
                    OverloadArgument::Fixed(ty) => Some(ty),
                    OverloadArgument::Truth => {
                        if expected_type.is_none() {
                            self.last_builtin_truth_comparison = Some(expression);
                        }
                        Some(self.truth_type(expected_type))
                    }
                }
            }
            BinaryOperator::Add
            | BinaryOperator::Subtract
            | BinaryOperator::Multiply
            | BinaryOperator::Divide
            | BinaryOperator::Modulo
            | BinaryOperator::BitwiseAnd
            | BinaryOperator::BitwiseOr
            | BinaryOperator::BitwiseXor
            | BinaryOperator::ShiftLeft
            | BinaryOperator::ShiftRight => {
                let left_type = self.type_expression(left_handle, None)?;
                let right_type = self.type_expression(right_handle, None)?;
                if self.needs_declared_operator(operator, left_handle, right_handle) {
                    // Built-in operand unification and shift rules do not
                    // determine the result of a selected operator machine.
                    return self.declared_operator_result(
                        operator,
                        left_type,
                        right_type,
                        [left_handle, right_handle],
                        span,
                        MissingOperator::QualifiedArithmetic,
                    );
                }
                let is_bitwise = matches!(
                    operator,
                    BinaryOperator::BitwiseAnd
                        | BinaryOperator::BitwiseOr
                        | BinaryOperator::BitwiseXor
                        | BinaryOperator::ShiftLeft
                        | BinaryOperator::ShiftRight
                );
                let valid_operand = |ty: TypeId| {
                    if self
                        .typed
                        .type_pool
                        .row(ty)
                        .is_some_and(|row| row.kind == TypeKind::GenericParam)
                        || self.is_generic_width_integer(ty).is_some()
                    {
                        true
                    } else if is_bitwise {
                        self.typed.type_pool.is_integer(ty)
                    } else {
                        self.typed.type_pool.is_numeric(ty)
                    }
                };
                if !valid_operand(left_type) || !valid_operand(right_type) {
                    return self.declared_operator_result(
                        operator,
                        left_type,
                        right_type,
                        [left_handle, right_handle],
                        span,
                        MissingOperator::Builtin(TypeRefusalKind::InvalidOperator),
                    );
                }
                if matches!(
                    operator,
                    BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight
                ) {
                    return Some(left_type);
                }
                if left_type == TypeId::ADDRESS && right_type == TypeId::ADDRESS {
                    if matches!(operator, BinaryOperator::Subtract) {
                        return Some(TypeId::U64);
                    }
                    self.record_refusal(
                        TypeRefusalKind::InvalidOperator,
                        span,
                        Some(left_type),
                        Some(right_type),
                    );
                    return None;
                }
                if matches!(operator, BinaryOperator::Add | BinaryOperator::Subtract)
                    && left_type == TypeId::ADDRESS
                    && right_type == TypeId::U64
                {
                    return Some(TypeId::ADDRESS);
                }
                if let Some(unified) = self.unify_binary_types(left_type, right_type) {
                    let _ = self.apply_expected_type(left_handle, unified, left_type);
                    let _ = self.apply_expected_type(right_handle, unified, right_type);
                    Some(unified)
                } else if self.is_generic_parameter_type(left_type) {
                    Some(left_type)
                } else if self.is_generic_parameter_type(right_type) {
                    Some(right_type)
                } else {
                    let right_span = self.ast.expressions.source_span(right_handle);
                    let message = self.refusal_message(
                        TypeRefusalKind::TypeMismatch,
                        Some(left_type),
                        Some(right_type),
                        super::refusals::Destination::Value,
                        Some(right_handle),
                    );
                    self.record_diagnostic(
                        TypeRefusalKind::TypeMismatch,
                        right_span,
                        Some(left_type),
                        Some(right_type),
                        message,
                    );
                    None
                }
            }
        }
    }
}
