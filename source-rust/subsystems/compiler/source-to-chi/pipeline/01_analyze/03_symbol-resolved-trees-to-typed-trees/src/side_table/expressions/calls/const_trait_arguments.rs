// Const-trait and conformance argument typing and projection for Stage 03 call expressions.

use super::*;

impl<'input> SideTableTyper<'input> {
    // A callback binder may rename its own generic parameters. Compare
    // their positions under identical reference modes, preserving all
    // concrete types exactly (including array lengths and Never).
    pub(super) fn callback_type_matches(&self, mut formal: TypeId, mut supplied: TypeId) -> bool {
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
    pub(in crate::side_table) fn check_const_trait_arguments(
        &mut self,
        owner: u32,
        static_arguments: &[StaticMachineArgument],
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
            static_arguments.len() < total_entries && static_arguments.len() == const_entries.len();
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
            let argument_position = if align_const {
                const_idx
            } else {
                param_index as usize
            };
            let Some(argument) = static_arguments.get(argument_position) else {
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
            let lowered_conf_arguments = self
                .lower_conformance_application_arguments(supplied, argument, span)
                .unwrap_or_default();
            let supplied_type = if lowered_conf_arguments.is_empty() {
                self.typed.type_pool.intern_data(supplied.raw())
            } else {
                self.typed
                    .type_pool
                    .intern_generic_instance(supplied.raw(), &lowered_conf_arguments)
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
                let argument_position = if align_const {
                    const_idx
                } else {
                    param_index as usize
                };
                let Some(argument) = static_arguments.get(argument_position) else {
                    continue;
                };
                let Some(supplied) = self
                    .resolved
                    .static_argument_symbol(self.dense_index, argument)
                else {
                    continue;
                };
                let expected_signature = substitute_type(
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
                        Some(expected_signature),
                        Some(actual_sig),
                    );
                    continue;
                };
                let supplied_bindings =
                    generic_bindings_for_owner(&self.generic_params, supplied.raw(), &arguments);
                let actual_sig =
                    substitute_type(&mut self.typed.type_pool, actual_sig, &supplied_bindings);
                let (Some(exp_row), Some(act_row)) = (
                    self.typed.type_pool.row(expected_signature),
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
                    let exp_parameters = self
                        .typed
                        .type_pool
                        .arguments_slice(exp_row.data_first, exp_row.data_second);
                    let act_parameters = self
                        .typed
                        .type_pool
                        .arguments_slice(act_row.data_first, act_row.data_second);
                    let params_match = exp_parameters.len() == act_parameters.len()
                        && exp_parameters
                            .iter()
                            .zip(act_parameters)
                            .all(|(expected, actual)| {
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
                            Some(expected_signature),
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
            let argument_position = if align_const {
                const_idx
            } else {
                param_index as usize
            };
            let Some(argument) = static_arguments.get(argument_position) else {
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
                let argument_span = argument
                    .selected_members(self.ast)
                    .last()
                    .map(|ident| ident.source_span())
                    .unwrap_or(span);
                let supplied_leaf = argument
                    .selected_members(self.ast)
                    .last()
                    .map(|ident| ident.as_str(self.ast))
                    .unwrap_or("");
                let forwarded_const_type = self
                    .active_generic_params
                    .iter()
                    .rev()
                    .find(|param| {
                        param.param_symbol == Some(supplied)
                            || param.param_name.as_ref() == supplied_leaf
                    })
                    .and_then(|param| param.const_type);
                if let Some(param_const_ty) = forwarded_const_type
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
                            argument_span,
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
                        let required_arguments: Vec<TypeId> = self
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
                        let supplied_arguments: Vec<TypeId> = self
                            .typed
                            .type_pool
                            .arguments_slice(param_row.data_second, param_row.data_third)
                            .to_vec()
                            .into_iter()
                            .filter_map(TypeId::new)
                            .collect();
                        let args_ok = required_arguments.len() == supplied_arguments.len()
                            && required_arguments
                                .iter()
                                .zip(supplied_arguments.iter())
                                .all(|(&req, &act)| self.const_arguments_compatible(req, act));
                        if !args_ok {
                            self.record_diagnostic(
                                TypeRefusalKind::ContractMismatch,
                                argument_span,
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
            let argument_span = argument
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
                .declaration_tables()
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
                    argument_span,
                    None,
                    None,
                    format!(
                        "`{supplied_leaf}` implements `{implemented_name}`, which neither is nor inherits `{required_name}` (ConformanceMismatch)"
                    ),
                );
                continue;
            }
            self.check_operational_refinements(supplied, required_trait, argument_span);
            if trait_row.kind == TypeKind::GenericInstance {
                let required_arguments: Vec<TypeId> = self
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
                let mut supplied_arguments = self
                    .conformance_keys
                    .iter()
                    .find(|key| key.alias_symbol == Some(supplied))
                    .map(|key| key.argument_types.to_vec());
                if let Some(actual_args) = supplied_arguments.as_mut()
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
                        for supplied_argument in actual_args.iter_mut() {
                            *supplied_argument = substitute_type(
                                &mut self.typed.type_pool,
                                *supplied_argument,
                                &conf_bindings,
                            );
                        }
                    }
                }
                let matches = if let Some(actual_args) = supplied_arguments.as_deref() {
                    if inherits_required {
                        self.project_trait_arguments(implemented, actual_args, required_trait)
                            .is_some_and(|projected_supplied| {
                                self.trait_arguments_match(
                                    required_trait,
                                    &required_arguments,
                                    &projected_supplied,
                                )
                            })
                    } else if let Some(common_parent) = refined_parent {
                        match (
                            self.project_trait_arguments(
                                required_trait,
                                &required_arguments,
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
                        argument_span,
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

    pub(in crate::side_table) fn lower_conformance_application_arguments(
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
                    let argument_handles = self
                        .ast
                        .type_references
                        .type_reference_handles(*arguments)
                        .to_vec();
                    let mut lowered_arguments = Vec::with_capacity(argument_handles.len());
                    for argument_handle in argument_handles {
                        self.type_argument_depth += 1;
                        let lowered = self.lower_type_reference(argument_handle, span);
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
            let expected_parameter = self
                .generic_params
                .param_by_index(conformance_symbol.raw(), argument_index as u32)
                .filter(|entry| entry.is_const)
                .map(|entry| (entry.const_type, entry.is_value_param));
            let expected_const_type = expected_parameter.and_then(|(ty, _)| ty);
            let is_value_parameter = expected_parameter.is_some_and(|(_, value)| value);
            self.type_argument_depth += 1;
            let lowered = self.lower_static_machine_argument_with_expected(
                nested_argument,
                expected_const_type,
                is_value_parameter,
                span,
            );
            self.type_argument_depth -= 1;
            lowered_arguments.push(lowered?.raw());
        }
        Some(lowered_arguments)
    }

    pub(in crate::side_table) fn project_trait_arguments(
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
            let mut parent_applications = schema.parent_applications.to_vec();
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
                    | TypeKind::ConstInteger
                    | TypeKind::ClassifiedScalar => continue,
                };
                if parent_symbol == target_trait {
                    return Some(parent_arguments);
                }
                pending.push((parent_symbol, parent_arguments));
            }
        }
        None
    }

    pub(in crate::side_table) fn trait_arguments_match(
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
                    let is_const_parameter = self
                        .generic_params
                        .is_const_param(trait_symbol.raw(), argument_index as u32);
                    if is_const_parameter {
                        self.const_arguments_compatible(required_arg, supplied_arg)
                    } else {
                        self.types_compatible_for_conformance(required_arg, supplied_arg, 0)
                    }
                })
    }

    pub(in crate::side_table) fn check_boolean_arguments(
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
}
