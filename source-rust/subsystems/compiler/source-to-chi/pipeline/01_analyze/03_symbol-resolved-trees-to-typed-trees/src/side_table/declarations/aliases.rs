// Type-alias declarations, const arguments inside aliases, multiplicity, and alias expansion.

use super::*;

impl<'input> SideTableTyper<'input> {
    pub(super) fn type_alias_declaration(
        &mut self,
        alias: &'input TypeAliasDefinition,
        symbol: Option<SymbolId>,
        item_slot: Option<u32>,
    ) {
        let Some(alias_symbol) = symbol else {
            return;
        };
        let saved_lifetimes = self.push_lifetimes(&alias.lifetime_parameters);
        let saved_generics = self.push_existing_owner_generic_params(alias_symbol.raw());
        if let Some(expanded_type) =
            self.resolve_alias_type(alias_symbol.raw(), alias.name.source_span())
        {
            if let Some(asserted) = alias.asserted_multiplicity
                && let Some(actual) = self.type_multiplicity(expanded_type, 0)
                && actual != asserted
            {
                let alias_name = alias.name.as_str(self.ast);
                let asserted_label = match asserted {
                    language_core::Multiplicity::Unrestricted => "`copy`",
                    language_core::Multiplicity::Affine => "affine",
                    language_core::Multiplicity::Linear => "`linear`",
                };
                let actual_label = match actual {
                    language_core::Multiplicity::Unrestricted => "`copy`",
                    language_core::Multiplicity::Affine => "affine",
                    language_core::Multiplicity::Linear => "`linear`",
                };
                self.record_diagnostic(
                    TypeRefusalKind::ContractMismatch,
                    alias.name.source_span(),
                    None,
                    Some(expanded_type),
                    format!(
                        "type alias `{alias_name}` asserts that its expansion is {asserted_label}, but the expansion is {actual_label}"
                    ),
                );
            }
            self.bind_symbol_type(alias_symbol, expanded_type);
            if let Some(slot) = item_slot {
                let _ = self.typed.bind_item_type(slot, expanded_type);
            }
        }
        self.check_type_alias_const_arguments(alias, alias_symbol);
        self.active_generic_params.truncate(saved_generics);
        self.active_lifetimes.truncate(saved_lifetimes);
    }

    pub(super) fn check_type_alias_const_arguments(
        &mut self,
        alias: &'input TypeAliasDefinition,
        alias_symbol: SymbolId,
    ) {
        let expansion = if alias.authored_expansion.is_valid() {
            alias.authored_expansion
        } else {
            alias.expansion
        };
        if !expansion.is_valid() {
            return;
        }
        let mut const_expressions = Vec::new();
        self.collect_type_ref_const_expressions(expansion, &mut const_expressions);
        for expression_handle in const_expressions {
            self.check_const_expression_in_type_alias(alias, alias_symbol, expression_handle);
        }
    }

    pub(super) fn collect_type_ref_const_expressions(
        &self,
        handle: TypeReferenceHandle,
        out: &mut Vec<ExpressionHandle>,
    ) {
        if !handle.is_valid() {
            return;
        }
        match self.ast.type_references.type_reference(handle) {
            TypeReferenceNode::ConstExpression(expr) => out.push(*expr),
            TypeReferenceNode::Generic { arguments, .. } => {
                for &arg in self.ast.type_references.type_reference_handles(*arguments) {
                    self.collect_type_ref_const_expressions(arg, out);
                }
            }
            TypeReferenceNode::Reference { referee, .. } => {
                self.collect_type_ref_const_expressions(*referee, out);
            }
            TypeReferenceNode::Constrained { base_type, .. } => {
                self.collect_type_ref_const_expressions(*base_type, out);
            }
            TypeReferenceNode::Slice { element_type }
            | TypeReferenceNode::FixedArray { element_type, .. } => {
                self.collect_type_ref_const_expressions(*element_type, out);
            }
            TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::Named(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => {}
        }
    }

    pub(super) fn find_machine_for_symbol(
        &self,
        symbol: SymbolId,
    ) -> Option<&'input syntax_trees::item::Machine> {
        match self.root_declaration(symbol)? {
            Item::Machine(machine) => Some(machine),
            Item::Conformance(_)
            | Item::Const(_)
            | Item::Data(_)
            | Item::Domain(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Use(_)
            | Item::Trait(_)
            | Item::TypeAlias(_) => None,
        }
    }

    pub(super) fn machine_has_requires_contract(
        &self,
        machine: &syntax_trees::item::Machine,
    ) -> bool {
        let states = self.ast.items.state_handles(machine.states);
        let state_contracts = states.first().map_or(&[][..], |&state| {
            self.ast
                .items
                .capability_contracts(self.ast.items.state(state).contracts)
        });
        self.ast
            .items
            .capability_contracts(machine.contracts)
            .iter()
            .chain(state_contracts)
            .any(|contract| contract.kind == syntax_trees::item::CapabilityContractKind::Requires)
    }

    pub(super) fn expression_references_active_generic_param(
        &self,
        handle: ExpressionHandle,
        alias_symbol: SymbolId,
    ) -> bool {
        if !handle.is_valid() {
            return false;
        }
        match self.ast.expressions.expression(handle) {
            ExpressionNode::Name { .. } => self
                .resolved
                .expression_symbol(self.dense_index, handle)
                .is_some_and(|sym| {
                    self.generic_params
                        .is_owner_param_symbol(alias_symbol.raw(), sym.raw())
                }),
            ExpressionNode::Call(call) => {
                self.ast
                    .expressions
                    .expression_handles(call.arguments)
                    .iter()
                    .any(|&arg| self.expression_references_active_generic_param(arg, alias_symbol))
                    || call.machine_arguments.iter().any(|arg| {
                        self.type_ref_references_active_generic_param(
                            arg.type_reference,
                            alias_symbol,
                        ) || arg.path.last().is_some_and(|ident| {
                            let name = ident.as_str(self.ast);
                            self.active_generic_params.iter().any(|param| {
                                param.owner_symbol == alias_symbol.raw()
                                    && param.param_name.as_ref() == name
                            })
                        })
                    })
            }
            ExpressionNode::Binary(binary) => {
                self.expression_references_active_generic_param(binary.left, alias_symbol)
                    || self.expression_references_active_generic_param(binary.right, alias_symbol)
            }
            ExpressionNode::Unary(unary) => {
                self.expression_references_active_generic_param(unary.operand, alias_symbol)
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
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
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => false,
        }
    }

    pub(super) fn type_ref_references_active_generic_param(
        &self,
        handle: TypeReferenceHandle,
        alias_symbol: SymbolId,
    ) -> bool {
        if !handle.is_valid() {
            return false;
        }
        match self.ast.type_references.type_reference(handle) {
            TypeReferenceNode::Named(_) => self
                .resolved
                .type_symbol(self.dense_index, handle)
                .is_some_and(|sym| {
                    self.generic_params
                        .is_owner_param_symbol(alias_symbol.raw(), sym.raw())
                }),
            TypeReferenceNode::ConstExpression(expr) => {
                self.expression_references_active_generic_param(*expr, alias_symbol)
            }
            TypeReferenceNode::Generic { arguments, .. } => self
                .ast
                .type_references
                .type_reference_handles(*arguments)
                .iter()
                .any(|&arg| self.type_ref_references_active_generic_param(arg, alias_symbol)),
            TypeReferenceNode::Reference { .. }
            | TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => false,
        }
    }

    pub(super) fn check_const_expression_in_type_alias(
        &mut self,
        alias: &'input TypeAliasDefinition,
        alias_symbol: SymbolId,
        handle: ExpressionHandle,
    ) {
        if !handle.is_valid() {
            return;
        }
        let expression_span = self.ast.expressions.source_span(handle);
        match self.ast.expressions.expression(handle) {
            ExpressionNode::Name { .. } => {
                if alias.is_public
                    && let Some(sym) = self.resolved.expression_symbol(self.dense_index, handle)
                    && let Some(machine) = self.find_machine_for_symbol(sym)
                    && !machine.is_public
                {
                    let machine_name = machine.name.as_str(self.ast);
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        expression_span,
                        None,
                        None,
                        format!(
                            "a public interface cannot select a private machine `{machine_name}`"
                        ),
                    );
                }
            }
            ExpressionNode::Call(call) => {
                let callee_sym = self
                    .resolved
                    .expression_symbol(self.dense_index, handle)
                    .or_else(|| {
                        call.callee.is_valid().then(|| {
                            self.resolved
                                .expression_symbol(self.dense_index, call.callee)
                        })?
                    });
                if let Some(sym) = callee_sym
                    && let Some(machine) = self.find_machine_for_symbol(sym)
                {
                    if alias.is_public && !machine.is_public {
                        let machine_name = machine.name.as_str(self.ast);
                        self.record_diagnostic(
                            TypeRefusalKind::ContractMismatch,
                            expression_span,
                            None,
                            None,
                            format!(
                                "a public interface cannot select a private machine `{machine_name}`"
                            ),
                        );
                    }
                    if self.machine_has_requires_contract(machine)
                        && self.expression_references_active_generic_param(handle, alias_symbol)
                    {
                        let machine_name = machine.name.as_str(self.ast);
                        self.record_diagnostic(
                            TypeRefusalKind::ContractMismatch,
                            expression_span,
                            None,
                            None,
                            format!(
                                "called machine `{machine_name}` in a type alias has an unproved precondition"
                            ),
                        );
                    }
                }
                let static_arguments = call.machine_arguments.clone();
                for argument in static_arguments.iter() {
                    if alias.is_public {
                        let arg_sym = self
                            .resolved
                            .static_argument_symbol(self.dense_index, argument)
                            .or_else(|| {
                                argument.type_reference.is_valid().then(|| {
                                    self.resolved
                                        .type_symbol(self.dense_index, argument.type_reference)
                                })?
                            });
                        if let Some(sym) = arg_sym
                            && let Some(machine) = self.find_machine_for_symbol(sym)
                            && !machine.is_public
                        {
                            let machine_name = machine.name.as_str(self.ast);
                            self.record_diagnostic(
                                TypeRefusalKind::ContractMismatch,
                                expression_span,
                                None,
                                None,
                                format!(
                                    "a public interface cannot select a private machine `{machine_name}`"
                                ),
                            );
                        }
                    }
                    if argument.type_reference.is_valid()
                        && let TypeReferenceNode::ConstExpression(inner_expr) = *self
                            .ast
                            .type_references
                            .type_reference(argument.type_reference)
                    {
                        self.check_const_expression_in_type_alias(alias, alias_symbol, inner_expr);
                    }
                }
                let call_arguments: Vec<_> = self
                    .ast
                    .expressions
                    .expression_handles(call.arguments)
                    .to_vec();
                for argument in call_arguments {
                    self.check_const_expression_in_type_alias(alias, alias_symbol, argument);
                }
            }
            ExpressionNode::Binary(binary) => {
                let (left, right) = (binary.left, binary.right);
                self.check_const_expression_in_type_alias(alias, alias_symbol, left);
                self.check_const_expression_in_type_alias(alias, alias_symbol, right);
            }
            ExpressionNode::Unary(unary) => {
                let operand = unary.operand;
                self.check_const_expression_in_type_alias(alias, alias_symbol, operand);
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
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
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => {}
        }
    }

    pub(super) fn type_multiplicity(
        &self,
        type_id: TypeId,
        depth: usize,
    ) -> Option<language_core::Multiplicity> {
        use language_core::Multiplicity;
        if depth >= 16 {
            return None;
        }
        let row = self.typed.type_pool.row(type_id)?;
        match row.kind {
            TypeKind::Unit
            | TypeKind::Bool
            | TypeKind::Int
            | TypeKind::Float
            | TypeKind::Never
            | TypeKind::Str
            | TypeKind::UntypedInt
            | TypeKind::UntypedFloat
            | TypeKind::ConstInteger
            | TypeKind::PolicyInteger
            | TypeKind::MathematicalSort
            | TypeKind::MathematicalInteger
            | TypeKind::Machine
            | TypeKind::Slice
            | TypeKind::ClassifiedScalar => Some(Multiplicity::Unrestricted),
            TypeKind::Reference => {
                if row.data_second == REFERENCE_ACCESS_MUTABLE {
                    Some(Multiplicity::Affine)
                } else {
                    Some(Multiplicity::Unrestricted)
                }
            }
            TypeKind::Array => {
                let element = TypeId::new(row.data_first)?;
                self.type_multiplicity(element, depth + 1)
            }
            TypeKind::Data | TypeKind::GenericInstance => {
                let symbol_raw = row.data_first;
                let data_def = self.data_definition_by_symbol(SymbolId::new(symbol_raw)?)?;
                Some(data_def.properties.multiplicity)
            }
            TypeKind::GenericParam | TypeKind::Tuple => None,
        }
    }

    pub(super) fn is_erased_data_type(&self, type_id: TypeId) -> bool {
        let Some(row) = self.typed.type_pool.row(type_id) else {
            return false;
        };
        match row.kind {
            TypeKind::Data | TypeKind::GenericInstance => SymbolId::new(row.data_first)
                .and_then(|symbol| self.data_definition_by_symbol(symbol))
                .is_some_and(|data_def| data_def.properties.erased),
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
            | TypeKind::ClassifiedScalar => false,
        }
    }

    pub(super) fn resolve_alias_type(
        &mut self,
        symbol_id: u32,
        span: SourceSpan,
    ) -> Option<TypeId> {
        if let Some(sym) = SymbolId::new(symbol_id)
            && let Some(cached) = self.symbol_type(sym)
        {
            return Some(cached);
        }
        self.lower_alias_expansion_uncached(symbol_id, span)
    }

    pub(super) fn lower_alias_expansion_uncached(
        &mut self,
        symbol_id: u32,
        span: SourceSpan,
    ) -> Option<TypeId> {
        if self.active_alias_stack.contains(&symbol_id) {
            self.record_refusal(TypeRefusalKind::AliasCycle, span, None, None);
            return None;
        }
        let expansion_reference = self.find_alias(symbol_id)?;
        let saved_generics = self.push_existing_owner_generic_params(symbol_id);
        self.active_alias_stack.push(symbol_id);
        let first_message = self.refusal_messages.len();
        let lowered = self.lower_type_reference(expansion_reference, span);
        self.active_alias_stack.pop();
        if self.refusal_messages.len() > first_message
            && let Some(Item::TypeAlias(alias)) =
                SymbolId::new(symbol_id).and_then(|sym| self.root_declaration(sym))
        {
            let name = alias.name.as_str(self.ast);
            for message in &mut self.refusal_messages[first_message..] {
                *message =
                    std::sync::Arc::from(format!("{message} in the alias expansion of `{name}`"));
            }
        }
        self.active_generic_params.truncate(saved_generics);
        lowered
    }

    pub(super) fn resolve_applied_alias_type(
        &mut self,
        owner_symbol_id: u32,
        lowered_arguments: &[u32],
        span: SourceSpan,
    ) -> Option<TypeId> {
        if let Some(Item::TypeAlias(alias)) =
            SymbolId::new(owner_symbol_id).and_then(|sym| self.root_declaration(sym))
        {
            let parameters = self.ast.items.type_parameters(alias.type_parameters);
            for (ordinal, &arg_raw) in lowered_arguments.iter().enumerate() {
                if let Some(param) = parameters.get(ordinal)
                    && param.bounds.multiplicity != language_core::Multiplicity::Affine
                    && let Some(argument_type) = TypeId::new(arg_raw)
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
        }
        // The alias can erase or reorder an implementation argument. Its own
        // bound still applies, including when a const forces fresh expansion.
        let bindings =
            generic_bindings_for_owner(&self.generic_params, owner_symbol_id, lowered_arguments);
        let bounds = self.implementation_bounds(owner_symbol_id, lowered_arguments);
        self.check_implementation_bounds(bounds, &bindings, span);

        let const_bindings: Vec<(SymbolId, u64)> = self
            .generic_params
            .for_owner(owner_symbol_id)
            .filter(|entry| entry.is_const)
            .filter_map(|entry| {
                let arg_raw = *lowered_arguments.get(entry.param_index as usize)?;
                let arg_ty = TypeId::new(arg_raw)?;
                let value = self.typed.type_pool.const_u64_value(arg_ty)?;
                Some((entry.param_symbol?, value))
            })
            .collect();
        if !const_bindings.is_empty() {
            let saved_const_parameters =
                std::mem::replace(&mut self.active_const_param_values, const_bindings);
            let expanded = self.lower_alias_expansion_uncached(owner_symbol_id, span);
            self.active_const_param_values = saved_const_parameters;
            return expanded.map(|ty| self.substitute_alias_arguments(ty, &bindings, span));
        }
        let expanded = self.resolve_alias_type(owner_symbol_id, span)?;
        let has_symbolic_const_argument = self
            .generic_params
            .iter()
            .filter(|entry| entry.owner_symbol == owner_symbol_id && entry.is_const)
            .any(|entry| {
                lowered_arguments
                    .get(entry.param_index as usize)
                    .and_then(|&raw| TypeId::new(raw))
                    .is_some_and(|arg_ty| self.typed.type_pool.const_u64_value(arg_ty).is_none())
            });
        if has_symbolic_const_argument
            && self
                .typed
                .type_pool
                .row(expanded)
                .is_some_and(|row| row.kind == TypeKind::Array)
            && matches!(
                self.typed.type_pool.array_extent(expanded),
                FixedArrayExtent::Expression { .. }
            )
        {
            return Some(
                self.typed
                    .type_pool
                    .intern_generic_instance(owner_symbol_id, lowered_arguments),
            );
        }
        let substituted = self.substitute_alias_arguments(expanded, &bindings, span);
        if self.typed.type_pool.kind(substituted) == Some(TypeKind::Machine)
            && self.type_contains_unbound_generic_param(substituted, 0)
        {
            self.record_diagnostic(
                TypeRefusalKind::TypeMismatch,
                span,
                None,
                Some(substituted),
                "runtime callable has no complete structural type identity: callable identity contains an unresolved type or lifetime".to_owned(),
            );
            return None;
        }
        Some(substituted)
    }

    pub(super) fn type_contains_unbound_generic_param(&self, type_id: TypeId, depth: u8) -> bool {
        if depth > 12 {
            return false;
        }
        let Some(row) = self.typed.type_pool.row(type_id) else {
            return false;
        };
        match row.kind {
            TypeKind::GenericParam | TypeKind::Data => {
                let is_existential_witness =
                    self.generic_params.is_witness_or_synthetic(row.data_first);
                is_existential_witness
                    && !self.active_generic_params.iter().any(|active| {
                        active
                            .param_symbol
                            .is_some_and(|sym| sym.raw() == row.data_first)
                            || ((active
                                .owner_symbol
                                .wrapping_mul(1024)
                                .wrapping_add(active.param_index + 1)
                                | 0x4000_0000)
                                == row.data_first)
                    })
            }
            TypeKind::Reference
            | TypeKind::Slice
            | TypeKind::Array
            | TypeKind::ClassifiedScalar => TypeId::new(row.data_first)
                .is_some_and(|inner| self.type_contains_unbound_generic_param(inner, depth + 1)),
            TypeKind::GenericInstance | TypeKind::Tuple => {
                let arguments: Vec<u32> = self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third)
                    .to_vec();
                arguments.into_iter().any(|arg| {
                    TypeId::new(arg).is_some_and(|arg_type| {
                        self.type_contains_unbound_generic_param(arg_type, depth + 1)
                    })
                })
            }
            TypeKind::Machine => {
                let parameters: Vec<u32> = self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_first, row.data_second)
                    .to_vec();
                let in_params = parameters.into_iter().any(|param_raw| {
                    TypeId::new(param_raw).is_some_and(|param_type| {
                        self.type_contains_unbound_generic_param(param_type, depth + 1)
                    })
                });
                let in_ret = TypeId::new(row.data_third).is_some_and(|return_type| {
                    self.type_contains_unbound_generic_param(return_type, depth + 1)
                });
                in_params || in_ret
            }
            TypeKind::Unit
            | TypeKind::Bool
            | TypeKind::Never
            | TypeKind::Str
            | TypeKind::Int
            | TypeKind::Float
            | TypeKind::UntypedInt
            | TypeKind::UntypedFloat
            | TypeKind::MathematicalSort
            | TypeKind::MathematicalInteger
            | TypeKind::PolicyInteger
            | TypeKind::ConstInteger => false,
        }
    }

    pub(super) fn expand_alias_instances_in_type(
        &mut self,
        type_id: TypeId,
        span: SourceSpan,
        depth: usize,
    ) -> TypeId {
        if depth >= 16 {
            return type_id;
        }
        let Some(row) = self.typed.type_pool.row(type_id) else {
            return type_id;
        };
        match row.kind {
            TypeKind::GenericInstance => {
                let owner = row.data_first;
                if self.is_open_boolean(type_id)
                    && let [argument] = self
                        .typed
                        .type_pool
                        .arguments_slice(row.data_second, row.data_third)
                    && let Some(width) = TypeId::new(*argument)
                        .and_then(|argument| self.typed.type_pool.const_u64_value(argument))
                {
                    if let Some(closed) = self.typed.type_pool.intern_boolean(width) {
                        return closed;
                    }
                    self.record_diagnostic(
                        TypeRefusalKind::TypeMismatch,
                        span,
                        None,
                        Some(type_id),
                        "a Boolean width must be positive (TypeMismatch)".to_owned(),
                    );
                    return type_id;
                }
                if let Some(signed) = self.is_generic_width_integer(type_id)
                    && let [argument] = self
                        .typed
                        .type_pool
                        .arguments_slice(row.data_second, row.data_third)
                    && let Some(width) = TypeId::new(*argument)
                        .and_then(|argument| self.typed.type_pool.const_u64_value(argument))
                {
                    if width == 0 {
                        self.record_diagnostic(
                            TypeRefusalKind::TypeMismatch,
                            span,
                            None,
                            Some(type_id),
                            format!("`{}<0>` has a zero width: an integer width must be positive (TypeMismatch)", if signed == 0 { "u" } else { "i" }),
                        );
                    } else if let Ok(width) = u32::try_from(width) {
                        return self.typed.type_pool.intern(TypeKind::Int, signed, width, 0);
                    } else {
                        self.record_diagnostic(
                            TypeRefusalKind::TypeMismatch,
                            span,
                            None,
                            Some(type_id),
                            "the integer width exceeds the type table's capacity (TypeMismatch)"
                                .into(),
                        );
                    }
                    return type_id;
                }
                let start = row.data_second as usize;
                let count = row.data_third as usize;
                let mut changed = false;
                let mut expanded_arguments: Option<Vec<u32>> = None;
                for offset in 0..count {
                    let raw = self
                        .typed
                        .type_pool
                        .arguments_slice(start as u32, count as u32)[offset];
                    let next_raw = if let Some(arg_ty) = TypeId::new(raw) {
                        let next = self.expand_alias_instances_in_type(arg_ty, span, depth + 1);
                        if next != arg_ty {
                            changed = true;
                        }
                        next.raw()
                    } else {
                        raw
                    };
                    if let Some(args) = expanded_arguments.as_mut() {
                        args.push(next_raw);
                    } else if next_raw != raw {
                        let mut args = Vec::with_capacity(count);
                        args.extend_from_slice(
                            self.typed
                                .type_pool
                                .arguments_slice(start as u32, offset as u32),
                        );
                        args.push(next_raw);
                        expanded_arguments = Some(args);
                    }
                }
                if self.find_alias(owner).is_some() {
                    if let Some(args) = expanded_arguments {
                        return self
                            .resolve_applied_alias_type(owner, &args, span)
                            .unwrap_or(type_id);
                    }
                    let args = self
                        .typed
                        .type_pool
                        .arguments_slice(start as u32, count as u32)
                        .to_vec();
                    return self
                        .resolve_applied_alias_type(owner, &args, span)
                        .unwrap_or(type_id);
                }
                if changed && let Some(args) = expanded_arguments {
                    self.typed.type_pool.intern_generic_instance(owner, &args)
                } else {
                    type_id
                }
            }
            TypeKind::Reference => {
                let Some(referent) = TypeId::new(row.data_first) else {
                    return type_id;
                };
                let next = self.expand_alias_instances_in_type(referent, span, depth + 1);
                if next == referent {
                    type_id
                } else {
                    self.typed.type_pool.intern_reference(next, row.data_second)
                }
            }
            TypeKind::Slice => {
                let Some(element) = TypeId::new(row.data_first) else {
                    return type_id;
                };
                let next = self.expand_alias_instances_in_type(element, span, depth + 1);
                if next == element {
                    type_id
                } else {
                    self.typed.type_pool.intern_slice(next)
                }
            }
            TypeKind::Tuple => {
                let start = row.data_first as usize;
                let count = row.data_second as usize;
                let mut next_elements: Option<Vec<TypeId>> = None;
                for offset in 0..count {
                    let raw = self
                        .typed
                        .type_pool
                        .arguments_slice(start as u32, count as u32)[offset];
                    let elem = TypeId::new(raw).unwrap_or(TypeId::UNIT);
                    let next = self.expand_alias_instances_in_type(elem, span, depth + 1);
                    if let Some(elements) = next_elements.as_mut() {
                        elements.push(next);
                    } else if next != elem {
                        let mut elements = Vec::with_capacity(count);
                        elements.extend(
                            self.typed
                                .type_pool
                                .arguments_slice(start as u32, offset as u32)
                                .iter()
                                .map(|&raw_type| TypeId::new(raw_type).unwrap_or(TypeId::UNIT)),
                        );
                        elements.push(next);
                        next_elements = Some(elements);
                    }
                }
                if let Some(elements) = next_elements {
                    self.typed.type_pool.intern_tuple(&elements)
                } else {
                    type_id
                }
            }
            TypeKind::ClassifiedScalar => {
                let Some((carrier, modality)) =
                    self.typed.type_pool.classified_scalar_parts(type_id)
                else {
                    return type_id;
                };
                let next_carrier = self.expand_alias_instances_in_type(carrier, span, depth + 1);
                let is_open_carrier = self.is_generic_parameter_type(next_carrier)
                    || self.is_generic_width_integer(next_carrier).is_some()
                    || self.is_open_boolean(next_carrier);
                if !is_open_carrier
                    && !self
                        .typed
                        .type_pool
                        .is_admitted_classified_carrier(next_carrier)
                {
                    let message = if self.typed.type_pool.is_classified_scalar(next_carrier) {
                        "cannot nest `Classified` or `Secret` inside another classification"
                            .to_owned()
                    } else {
                        "`Classified` and `Secret` admit only plain fixed-width integer and Boolean scalar carriers".to_owned()
                    };
                    self.record_diagnostic(
                        TypeRefusalKind::TypeMismatch,
                        span,
                        None,
                        Some(next_carrier),
                        message,
                    );
                }
                if next_carrier == carrier {
                    type_id
                } else {
                    self.typed
                        .type_pool
                        .intern_classified(next_carrier, Some(modality))
                }
            }
            TypeKind::Unit
            | TypeKind::Bool
            | TypeKind::Never
            | TypeKind::Str
            | TypeKind::Int
            | TypeKind::Float
            | TypeKind::UntypedInt
            | TypeKind::UntypedFloat
            | TypeKind::Data
            | TypeKind::GenericParam
            | TypeKind::Array
            | TypeKind::Machine
            | TypeKind::MathematicalSort
            | TypeKind::MathematicalInteger
            | TypeKind::PolicyInteger
            | TypeKind::ConstInteger => type_id,
        }
    }

    #[inline]
    pub(super) fn substitute_and_expand_aliases(
        &mut self,
        type_id: TypeId,
        bindings: &[(u32, TypeId)],
        span: SourceSpan,
    ) -> TypeId {
        let substituted = if bindings.is_empty() {
            type_id
        } else {
            substitute_type(&mut self.typed.type_pool, type_id, bindings)
        };
        if self.type_aliases.is_empty()
            && self.boolean_family.is_none()
            && !matches!(
                self.typed.type_pool.kind(substituted),
                Some(TypeKind::GenericInstance | TypeKind::ClassifiedScalar)
            )
        {
            return substituted;
        }
        if matches!(
            self.typed.type_pool.kind(substituted),
            Some(
                TypeKind::Unit
                    | TypeKind::Bool
                    | TypeKind::Never
                    | TypeKind::Str
                    | TypeKind::Int
                    | TypeKind::Float
                    | TypeKind::UntypedInt
                    | TypeKind::UntypedFloat
                    | TypeKind::Data
                    | TypeKind::GenericParam
                    | TypeKind::Array
                    | TypeKind::Machine
                    | TypeKind::MathematicalSort
                    | TypeKind::MathematicalInteger
                    | TypeKind::PolicyInteger
                    | TypeKind::ConstInteger
            )
        ) {
            return substituted;
        }
        self.expand_alias_instances_in_type(substituted, span, 0)
    }
}
