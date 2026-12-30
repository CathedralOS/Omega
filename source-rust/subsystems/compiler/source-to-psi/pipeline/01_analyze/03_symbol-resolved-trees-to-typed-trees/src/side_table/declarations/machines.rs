// Machine signatures, constant declarations, machine typing, and state/service clauses.

use super::*;

impl<'input> SideTableTyper<'input> {
    pub(super) fn first_parameter_data_owner(&self, signature_type: TypeId) -> Option<u32> {
        let row = self.typed.type_pool.row(signature_type)?;
        if row.kind != TypeKind::Machine || row.data_second == 0 {
            return None;
        }
        let first_param_raw = *self
            .typed
            .type_pool
            .arguments_slice(row.data_first, row.data_second)
            .first()?;
        let first_parameter = TypeId::new(first_param_raw)?;
        let carrier = self.typed.type_pool.peel_references(first_parameter);
        let carrier_row = self.typed.type_pool.row(carrier)?;
        matches!(carrier_row.kind, TypeKind::Data | TypeKind::GenericInstance)
            .then_some(carrier_row.data_first)
    }

    // Keep only direct entry facts about this machine's own const u64
    // parameters. A concrete caller cannot prove a generic declaration.
    pub(super) fn record_positive_widths(&mut self, machine: &Machine, owner: u32) {
        let parameters = self.ast.items.type_parameters(machine.type_parameters);
        if parameters.is_empty() {
            return;
        }
        for contract in self.ast.items.capability_contracts(machine.contracts) {
            if contract.kind != CapabilityContractKind::Requires {
                continue;
            }
            for fact in self.ast.items.proof_facts(contract.facts) {
                let ProofFact::Expression(handle) = fact else {
                    continue;
                };
                let ExpressionNode::Binary(binary) = self.ast.expressions.expression(*handle)
                else {
                    continue;
                };
                let (subject, bound) = if binary.operator == BinaryOperator::Greater {
                    (binary.left, binary.right)
                } else if binary.operator == BinaryOperator::Less {
                    (binary.right, binary.left)
                } else {
                    continue;
                };
                if matches!(self.ast.expressions.expression(bound), ExpressionNode::Integer(literal) if literal.value_u64() == Some(0))
                    && matches!(
                        self.ast.expressions.expression(subject),
                        ExpressionNode::Name { .. }
                    )
                    && let Some(symbol) = self.resolved.expression_symbol(self.dense_index, subject)
                    && let Some(parameter) = self.const_parameter(symbol)
                    && parameter.owner_symbol == owner
                    && parameter.const_type == Some(TypeId::U64)
                    && parameters
                        .get(parameter.param_index as usize)
                        .is_some_and(|param| matches!(param.kind, TypeParameterKind::Const { .. }))
                {
                    self.positive_widths.insert(symbol.raw(), owner);
                }
            }
        }
    }

    pub(super) fn lower_machine_signature(
        &mut self,
        machine: &'input Machine,
        generic_owner: u32,
    ) -> TypeId {
        let saved_lifetimes = self.push_lifetimes(&machine.lifetime_parameters);
        let saved_generics = self.push_generic_parameters(generic_owner, machine.type_parameters);
        let saved_carrier_families = self.push_machine_carrier_families(machine);
        self.record_positive_widths(machine, generic_owner);
        let state_handles = self.ast.items.state_handles(machine.states);
        let machine_type = if let Some(&entry_state_handle) = state_handles.first() {
            let entry_state = self.ast.items.state(entry_state_handle);
            let mut parameter_types = Vec::new();
            for &parameter_handle in self.ast.items.state_parameters(entry_state.parameters) {
                let parameter = self.ast.items.state_parameter(parameter_handle);
                let parameter_type = self
                    .lower_type_reference(parameter.type_reference, parameter.name.source_span())
                    .unwrap_or(TypeId::UNIT);
                parameter_types.push(parameter_type);
            }
            let return_type = self
                .lower_type_reference(entry_state.return_type, machine.name.source_span())
                .unwrap_or(TypeId::UNIT);
            self.lower_service_clause_type_arguments(
                machine.service_reaches,
                machine.name.source_span(),
            );
            self.lower_service_clause_type_arguments(machine.invokes, machine.name.source_span());
            self.typed
                .type_pool
                .intern_machine(&parameter_types, return_type)
        } else {
            self.typed.type_pool.intern_machine(&[], TypeId::UNIT)
        };
        self.active_carrier_families
            .truncate(saved_carrier_families);
        self.active_generic_params.truncate(saved_generics);
        self.active_lifetimes.truncate(saved_lifetimes);
        machine_type
    }

    pub(super) fn type_constant_initializer(
        &mut self,
        constant: &ConstDefinition,
        expected: Option<TypeId>,
    ) -> Option<TypeId> {
        let initializer = constant.value();
        let first = self.refusal_messages.len();
        // The checked initializer returns the declared carrier even if no
        // product machine uses the constant.
        let result = match expected {
            Some(_) => self.type_at_destination(initializer, expected, Destination::Result),
            None => self.inferred_constant_type(initializer),
        };
        // A direct query always demands native metadata. Nested calls stay
        // subject to the evaluator's control flow and crash checks.
        if self
            .dense_index
            .expression_slot(initializer)
            .and_then(|slot| self.read_call_target(slot))
            .and_then(|symbol| self.resolved.intrinsic(symbol))
            == Some(IntrinsicDeclaration::CodeLayout)
        {
            self.record_diagnostic(
                TypeRefusalKind::ContractMismatch,
                self.ast.expressions.source_span(initializer),
                expected,
                result,
                LATE_CODE_LAYOUT_REASON.into(),
            );
        }
        let float_width = expected
            .and_then(|carrier| self.typed.type_pool.row(carrier))
            .filter(|row| row.kind == TypeKind::Float)
            .map(|row| row.data_first);
        for message in &mut self.refusal_messages[first..] {
            let constant_name = constant.name.as_str(self.ast);
            *message = if let Some(width) = float_width
                && result != expected
            {
                std::sync::Arc::from(format!(
                    "constant `{constant_name}` evaluation: initializer is incompatible with floating-point type `f{width}`: {message}"
                ))
            } else {
                std::sync::Arc::from(format!("constant `{constant_name}` evaluation: {message}"))
            };
        }
        result
    }

    pub(super) fn type_const_declaration(
        &mut self,
        constant: &ConstDefinition,
        symbol: Option<SymbolId>,
        item_slot: Option<u32>,
    ) {
        if !constant.type_reference.is_valid() {
            return;
        }
        let Some(const_type) =
            self.lower_type_reference(constant.type_reference, constant.name.source_span())
        else {
            return;
        };
        if let Some(const_symbol) = symbol {
            self.bind_symbol_type(const_symbol, const_type);
        }
        if let Some(slot) = item_slot {
            let _ = self.typed.bind_item_type(slot, const_type);
        }
    }

    // An omitted annotation leaves an invalid type handle, distinct from an
    // authored unit type. Resolve dependencies before typing any consumer.
    pub(super) fn infer_constant(&mut self, index: usize) -> Option<TypeId> {
        let (symbol, handle, started) = self.inferred_constants[index];
        if let Some(carrier) = self.symbol_type(symbol) {
            return Some(carrier);
        }
        let Item::Const(constant) = self.ast.items.item(handle) else {
            unreachable!()
        };
        let span = constant.name.source_span();
        if started || self.constant_depth >= 64 {
            let message = if started {
                "constant bound callable depends on its own value"
            } else {
                "constant type dependency exceeds the nesting limit"
            };
            self.record_diagnostic(
                TypeRefusalKind::MissingAnnotation,
                span,
                None,
                None,
                message.into(),
            );
            return None;
        }
        self.inferred_constants[index].2 = true;
        self.constant_depth += 1;
        let carrier = self.type_constant_initializer(constant, None);
        self.constant_depth -= 1;
        let Some(carrier) = carrier.filter(|&carrier| {
            !matches!(
                self.typed.type_pool.kind(carrier),
                None | Some(TypeKind::UntypedFloat | TypeKind::UntypedInt | TypeKind::Never)
            )
        }) else {
            self.record_diagnostic(
                TypeRefusalKind::MissingAnnotation,
                span,
                None,
                None,
                "constant needs a type annotation because its initializer has no determined type"
                    .into(),
            );
            return None;
        };
        self.bind_symbol_type(symbol, carrier);
        if let Some(slot) = self.dense_index.item_slot(handle) {
            let _ = self.typed.bind_item_type(slot, carrier);
        }
        Some(carrier)
    }

    pub(super) fn is_unscoped_build_plan_machine(&self, machine: &Machine) -> bool {
        fn peel_build_plan_ref(
            ast: &SyntaxTrees,
            handle: TypeReferenceHandle,
        ) -> Option<TypeReferenceHandle> {
            if !handle.is_valid() {
                return None;
            }
            match ast.type_references.type_reference(handle) {
                TypeReferenceNode::Reference { referee, .. } => peel_build_plan_ref(ast, *referee),
                TypeReferenceNode::Named(ident) if ident.as_str(ast) == "BuildPlan" => Some(handle),
                TypeReferenceNode::Generic { base_name, .. }
                    if base_name.as_str(ast) == "BuildPlan" =>
                {
                    Some(handle)
                }
                TypeReferenceNode::Named(_)
                | TypeReferenceNode::Generic { .. }
                | TypeReferenceNode::Constrained { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_)
                | TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::Unit => None,
            }
        }
        self.ast
            .items
            .state_handles(machine.states)
            .iter()
            .any(|&state_handle| {
                let state = self.ast.items.state(state_handle);
                self.ast
                    .items
                    .state_parameters(state.parameters)
                    .iter()
                    .any(|&param_handle| {
                        let param_ref = self.ast.items.state_parameter(param_handle).type_reference;
                        peel_build_plan_ref(self.ast, param_ref).is_some_and(|inner| {
                            self.resolved.type_symbol(self.dense_index, inner).is_none()
                        })
                    })
            })
    }

    pub(super) fn type_machine_declaration(
        &mut self,
        machine: &'input Machine,
        symbol: Option<SymbolId>,
        item_slot: Option<u32>,
    ) {
        self.publish_machine_declaration(machine, symbol, item_slot, None);
    }

    pub(super) fn publish_machine_declaration(
        &mut self,
        machine: &'input Machine,
        symbol: Option<SymbolId>,
        item_slot: Option<u32>,
        signature: Option<TypeId>,
    ) {
        if self.is_unscoped_build_plan_machine(machine) {
            if let Some(slot) = item_slot {
                self.record_build_only_machine_recorded(slot);
            }
            return;
        }
        if symbol.is_some_and(|sym| self.is_deferred_body_symbol(sym)) {
            return;
        }
        let attached_owner = symbol
            .and_then(|machine_symbol| self.resolved.attached_owner(machine_symbol))
            .map(SymbolId::raw);
        let saved_owner_generics = attached_owner
            .map(|owner| self.push_existing_owner_generic_params(owner))
            .unwrap_or(self.active_generic_params.len());
        let generic_owner = symbol.map_or(0, SymbolId::raw);
        let machine_type =
            signature.unwrap_or_else(|| self.lower_machine_signature(machine, generic_owner));
        let saved_req_generics = self.push_existing_owner_generic_params(generic_owner);
        let saved_req_lifetimes = self.push_lifetimes(&machine.lifetime_parameters);
        for clause in self.ast.items.satisfies_clauses(machine.satisfies) {
            let Some(machine_symbol) = symbol else {
                continue;
            };
            let Some(required) = self
                .resolved
                .satisfied_trait(clause.trait_name.source_span())
            else {
                self.record_refusal(
                    TypeRefusalKind::ContractMismatch,
                    clause.trait_name.source_span(),
                    None,
                    None,
                );
                continue;
            };
            let req_name = clause
                .requirement
                .as_ref()
                .map(|requirement| requirement.as_str(self.ast).to_owned())
                .unwrap_or_default();
            let trait_arguments: Option<Vec<TypeId>> = self
                .ast
                .type_references
                .type_reference_handles(clause.arguments)
                .iter()
                .map(|&arg| self.lower_type_reference(arg, clause.trait_name.source_span()))
                .collect();
            let Some(trait_arguments) = trait_arguments else {
                self.record_refusal(
                    TypeRefusalKind::ContractMismatch,
                    clause.trait_name.source_span(),
                    None,
                    None,
                );
                continue;
            };
            let lifetimes = self.callback_lifetimes(
                machine.lifetime_parameters.len(),
                self.ast
                    .type_references
                    .type_reference_handles(clause.arguments),
            );
            self.machine_satisfies.push((
                machine_symbol,
                required,
                std::sync::Arc::from(req_name),
                std::sync::Arc::from(trait_arguments),
                lifetimes,
            ));
        }
        for (index, param) in self
            .ast
            .items
            .type_parameters(machine.type_parameters)
            .iter()
            .enumerate()
        {
            if let TypeParameterKind::Const { type_reference } = param.kind
                && type_reference.is_valid()
            {
                match self.ast.type_references.type_reference(type_reference) {
                    TypeReferenceNode::Named(_) => {
                        if let Some(method) = self
                            .resolved_trait_method(type_reference)
                            .map(|member| member.id)
                        {
                            self.const_param_callable_requirements.push((
                                generic_owner,
                                index as u32,
                                method,
                                std::sync::Arc::from([]),
                            ));
                        }
                    }
                    TypeReferenceNode::StaticSelection(selection) => {
                        if let Some((_, arguments)) = self
                            .callback_applications
                            .iter()
                            .find(|(reference, _)| *reference == type_reference)
                            && let Some(owner) =
                                self.resolved.type_symbol(self.dense_index, type_reference)
                            && let Some(member) = selection.selected_members(self.ast).last()
                            && let Some(method) = self
                                .lookup_trait_method_by_symbol(owner.raw(), member.as_str(self.ast))
                                .map(|entry| entry.id)
                        {
                            self.const_param_callable_requirements.push((
                                generic_owner,
                                index as u32,
                                method,
                                arguments.clone(),
                            ));
                        }
                    }
                    TypeReferenceNode::Reference { .. }
                    | TypeReferenceNode::Constrained { .. }
                    | TypeReferenceNode::FixedArray { .. }
                    | TypeReferenceNode::Slice { .. }
                    | TypeReferenceNode::Generic { .. }
                    | TypeReferenceNode::ConstructorCarrier(_)
                    | TypeReferenceNode::Callable { .. }
                    | TypeReferenceNode::ConstExpression(_)
                    | TypeReferenceNode::SomeOpening(_)
                    | TypeReferenceNode::Unit => {}
                }
            }
        }
        self.active_lifetimes.truncate(saved_req_lifetimes);
        self.active_generic_params.truncate(saved_req_generics);
        self.active_generic_params.truncate(saved_owner_generics);

        if let Some(machine_symbol) = symbol {
            self.bind_symbol_type(machine_symbol, machine_type);
        }
        if let Some(slot) = item_slot {
            self.bind_item_type_recorded(slot, machine_type);
        }
        if let Some(spelling) = machine.spelling
            && let Some(&entry) = self.ast.items.state_handles(machine.states).first()
            && let &[left, right] = self
                .ast
                .items
                .state_parameters(self.ast.items.state(entry).parameters)
        {
            let domains = [left, right].map(|parameter| {
                let reference = self.ast.items.state_parameter(parameter).type_reference;
                self.binding_domains(reference)
                    .map(std::sync::Arc::from)
                    .unwrap_or_else(|| self.binding_domain(reference).into_iter().collect())
            });
            self.operator_machines.push(OperatorMachine {
                private_declaration: (!machine.is_public).then(|| machine.name.source_span()),
                spelling,
                symbol,
                machine_type,
                domains,
            });
        }
        if let Some(owner_symbol) = attached_owner {
            let Some(&entry) = self.ast.items.state_handles(machine.states).first() else {
                return;
            };
            let method_name =
                std::sync::Arc::from(self.ast.items.state(entry).name.as_str(self.ast));
            self.attached_methods.push(AttachedMethodEntry {
                owner_symbol,
                method_name,
                method_symbol: symbol,
                signature_type: machine_type,
                generic_owner_symbol: symbol.map(SymbolId::raw),
            });
        } else {
            let machine_index = self.top_level_machines.len();
            self.top_level_machines.push(RegisteredMachine {
                item_slot,
                declaration: machine,
                symbol,
                signature: machine_type,
            });
            if let Some(sym) = symbol {
                self.top_level_machine_by_symbol
                    .insert(sym.raw(), machine_index);
            }
        }

        // Recursively declare nested machines with enclosing lifetimes and generics in scope
        // so sibling/outer references resolve their signatures cleanly.
        let saved_nested_lifetimes = self.push_lifetimes(&machine.lifetime_parameters);
        let saved_nested_generics = self.push_existing_owner_generic_params(generic_owner);
        for nested_handle in machine.nested_machines.handles() {
            if let Item::Machine(nested_machine) = self.ast.items.item(nested_handle) {
                let nested_sym = self.resolved.item_symbol(self.dense_index, nested_handle);
                let nested_slot = self.dense_index.item_slot(nested_handle);
                self.type_machine_declaration(nested_machine, nested_sym, nested_slot);
            }
        }
        self.active_generic_params.truncate(saved_nested_generics);
        self.active_lifetimes.truncate(saved_nested_lifetimes);
    }

    pub(super) fn lower_state_signature_type(
        &mut self,
        signature: &'input StateSignature,
        span: SourceSpan,
    ) -> TypeId {
        self.lower_state_signature_type_with_owner(signature, span)
            .0
    }

    // We synthesize a deterministic owner key in the high bit range (`>= 0x4000_0000`) so
    // signature-local generic parameters never collide with real SymbolIds.
    pub(super) fn signature_generic_owner(span: SourceSpan) -> u32 {
        span.source_id
            .0
            .wrapping_mul(1_000_003)
            .wrapping_add(span.span.start.wrapping_mul(31))
            .wrapping_add(span.span.end)
            .wrapping_add(0x4000_0000) as u32
    }

    pub(super) fn lower_state_signature_type_with_owner(
        &mut self,
        signature: &'input StateSignature,
        span: SourceSpan,
    ) -> (TypeId, u32) {
        let saved_lifetimes = self.push_lifetimes(&signature.lifetime_parameters);
        // Use a deterministic synthetic owner key for signature-local generic parameters
        // so trait/callable method type parameters (e.g. `<const Count: u64>`, `<T>`)
        // stay in scope while lowering the signature's parameter and return types.
        let signature_owner = Self::signature_generic_owner(span);
        let saved_generics =
            self.push_generic_parameters(signature_owner, signature.type_parameters);
        let mut parameter_types = Vec::new();
        for &parameter_handle in self.ast.items.state_parameters(signature.parameters) {
            let parameter = self.ast.items.state_parameter(parameter_handle);
            let parameter_type = self
                .lower_type_reference(parameter.type_reference, parameter.name.source_span())
                .unwrap_or(TypeId::UNIT);
            parameter_types.push(parameter_type);
        }
        let return_type = self
            .lower_type_reference(signature.return_type, span)
            .unwrap_or(TypeId::UNIT);
        self.lower_service_clause_type_arguments(signature.service_reaches, span);
        self.lower_service_clause_type_arguments(signature.invokes, span);
        self.active_generic_params.truncate(saved_generics);
        self.active_lifetimes.truncate(saved_lifetimes);
        let machine_type = self
            .typed
            .type_pool
            .intern_machine(&parameter_types, return_type);
        (machine_type, signature_owner)
    }

    pub(super) fn lower_service_clause_type_arguments(
        &mut self,
        clauses: arena::HandleSpan<TypeReferenceHandle>,
        span: SourceSpan,
    ) {
        let clause_handles = self.ast.type_references.type_reference_handles(clauses);
        for &clause_handle in clause_handles {
            if let TypeReferenceNode::Generic { arguments, .. } =
                self.ast.type_references.type_reference(clause_handle)
            {
                let argument_handles = self.ast.type_references.type_reference_handles(*arguments);
                for &argument_handle in argument_handles {
                    let _ = self.lower_type_reference(argument_handle, span);
                }
            }
        }
    }
}
