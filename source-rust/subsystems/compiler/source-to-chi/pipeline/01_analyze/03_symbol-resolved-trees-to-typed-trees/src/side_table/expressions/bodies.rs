// Pass 2 of Stage 03: infers untyped constants, checks machine/state/conformance/trait-default/domain/measure bodies, and collects contract type equations and proof facts.

use super::*;

// Keep empty buffers in the typer for the next state. Only a live outer
// scope needs to move its bindings aside while a state is checked.
fn save_bindings<Entry>(bindings: &mut Vec<Entry>) -> Vec<Entry> {
    if bindings.is_empty() {
        Vec::new()
    } else {
        std::mem::take(bindings)
    }
}

fn restore_bindings<Entry>(bindings: &mut Vec<Entry>, saved: Vec<Entry>) {
    if saved.is_empty() {
        bindings.clear();
    } else {
        *bindings = saved;
    }
}

impl<'input> SideTableTyper<'input> {
    // A boundary implementation owes formation of its static operands for
    // every permitted caller, including the endpoints of an unbounded u64.
    fn collect_unrestricted_boundary_parameters(
        &mut self,
        owner: Option<SymbolId>,
        machine: &Machine,
    ) {
        if machine.type_parameters.is_empty() {
            return;
        }
        let Some(schema) = owner
            .and_then(|symbol| self.resolved.conformance_trait(symbol))
            .and_then(|symbol| self.find_trait_schema(symbol.raw()))
        else {
            return;
        };
        let Item::Trait(declaration) = self.ast.items.item(schema.declaration) else {
            return;
        };
        if !declaration.is_boundary || !declaration.requires_facts.is_empty() {
            return;
        }
        let Some(method) = schema
            .methods
            .iter()
            .find(|method| method.name.as_ref() == machine.name.as_str(self.ast))
        else {
            return;
        };
        let signature = self.ast.items.state_signature(method.signature_handle);
        let items = &self.ast.items;
        if items
            .capability_contracts(signature.contracts)
            .iter()
            .chain(items.capability_contracts(machine.contracts))
            .any(|contract| contract.kind == CapabilityContractKind::Requires)
        {
            return;
        }
        for parameter in items.type_parameters(machine.type_parameters) {
            if let TypeParameterKind::Const { type_reference } = parameter.kind
                && type_reference.is_valid()
                && let TypeReferenceNode::Named(name) =
                    self.ast.type_references.type_reference(type_reference)
                && name.as_str(self.ast) == "u64"
                && let Some(symbol) = self.resolved.parameter_symbol(parameter.name.source_span())
            {
                self.unrestricted_boundary_parameters.push(symbol);
            }
        }
    }

    pub(super) fn check_static_arithmetic(
        &mut self,
        expression: ExpressionHandle,
        carrier: TypeId,
    ) -> Option<u64> {
        if !matches!(
            self.ast.expressions.expression(expression),
            ExpressionNode::Binary(_) | ExpressionNode::Integer(_)
        ) {
            return self.eval_const_u64(expression, 0);
        }
        let width = self.typed.type_pool.row(carrier).and_then(|row| {
            (row.kind == TypeKind::Int && row.data_first == 0 && row.data_second > 0)
                .then_some(row.data_second)
        });
        let maximum = symbol_resolved_trees::const_eval::unsigned_width_max(width);
        let folded = match self.fold_unsigned(expression, 0, maximum) {
            Ok(value) => value,
            Err(error) => {
                let (span, message) = match error {
                    const_eval::FoldError::ZeroDivisor(span) => (
                        span,
                        "division or remainder by zero in a static argument".into(),
                    ),
                    const_eval::FoldError::Overflow(span) => {
                        let name = self
                            .type_description(carrier, 0, None)
                            .unwrap_or_else(|| "u64".into());
                        (
                            span,
                            format!("exact arithmetic in a static argument may overflow `{name}`"),
                        )
                    }
                };
                self.record_diagnostic(
                    TypeRefusalKind::ContractMismatch,
                    span,
                    Some(carrier),
                    None,
                    message,
                );
                return None;
            }
        };
        if self.unrestricted_boundary_parameters.is_empty()
            || matches!(
                self.ast.expressions.expression(expression),
                ExpressionNode::Integer(_)
            )
        {
            return folded;
        }
        for &symbol in &self.unrestricted_boundary_parameters {
            for endpoint in [0, u64::MAX] {
                self.active_const_param_values.push((symbol, endpoint));
                let result = self.fold_const_u64(expression, 0);
                self.active_const_param_values.pop();
                if let Err(error) = result {
                    let (span, problem) = match error {
                        const_eval::FoldError::Overflow(span) => (span, "overflow `u64`"),
                        const_eval::FoldError::ZeroDivisor(span) => (span, "divide by zero"),
                    };
                    self.record_diagnostic(TypeRefusalKind::ContractMismatch, span, Some(TypeId::U64), None,
                        format!("exact arithmetic in a static argument may {problem} when the boundary parameter is {endpoint}"));
                    return None;
                }
            }
        }
        folded
    }

    fn collect_builtin_arguments(
        ast: &'input SyntaxTrees,
        dense_index: &DenseSyntaxIndex,
        resolved: &ResolvedSideTable,
        arguments: &'input [StaticMachineArgument],
        candidates: &mut Vec<(
            &'input syntax_trees::identifier::Identifier,
            Option<SymbolId>,
        )>,
    ) {
        for argument in arguments {
            if let Some(application) = &argument.application {
                Self::collect_builtin_arguments(
                    ast,
                    dense_index,
                    resolved,
                    &application.arguments,
                    candidates,
                );
            } else if let [name] = argument.path.as_ref()
                && generics::is_builtin_type_spelling_candidate(name.as_str(ast))
            {
                candidates.push((name, resolved.static_argument_symbol(dense_index, argument)));
            }
        }
    }
    pub(super) fn type_bodies(&mut self) {
        use worker_budget::prelude::*;
        let (ast, dense_index, resolved) = (self.ast, self.dense_index, self.resolved);
        let count = dense_index.expressions.len();
        let width = count.div_ceil(worker_budget::current_workers()).max(1024);
        let scans: Vec<_> = (0..count.div_ceil(width))
            .into_par_iter()
            .map(|chunk| {
                let start = chunk * width;
                let mut candidates = Vec::new();
                let mut decimals = Vec::new();
                let mut calls = 0usize;
                // Include contract operands that never receive an executable type.
                for (slot, handle) in dense_index.expressions.handles_from(start).take(width) {
                    let node = ast.expressions.expression(handle);
                    let arguments = match node {
                        ExpressionNode::Float(spelling) => {
                            if let Some(literal) = spelling.literal(ast) {
                                decimals.push((slot as u32, literal));
                            }
                            &[]
                        }
                        ExpressionNode::Name {
                            members,
                            application,
                        } => match application {
                            None => {
                                if let [name] = ast.expressions.identifier_path_members(*members)
                                    && generics::is_builtin_type_spelling_candidate(
                                        name.as_str(ast),
                                    )
                                {
                                    candidates.push((
                                        name,
                                        resolved
                                            .expr_syms
                                            .get_raw_slot(slot)
                                            .and_then(SymbolId::new),
                                    ));
                                }
                                &[]
                            }
                            Some(application) => &application.arguments[..],
                        },
                        ExpressionNode::Call(call) => {
                            calls += 1;
                            &call.machine_arguments[..]
                        }
                        ExpressionNode::Binary(_)
                        | ExpressionNode::Unary(_)
                        | ExpressionNode::Match(_)
                        | ExpressionNode::Block(_)
                        | ExpressionNode::SavedSubject(_)
                        | ExpressionNode::ArrayLiteral(_)
                        | ExpressionNode::Atomic(_)
                        | ExpressionNode::Boolean(_)
                        | ExpressionNode::Cast(_)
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
                        | ExpressionNode::ZeroValue(_) => &[],
                    };
                    if !arguments.is_empty() {
                        Self::collect_builtin_arguments(
                            ast,
                            dense_index,
                            resolved,
                            arguments,
                            &mut candidates,
                        );
                    }
                }

                (candidates, decimals, calls)
            })
            .collect();
        let mut calls = 0usize;
        let mut operands = Vec::new();
        for (candidates, decimals, chunk_calls) in scans {
            calls += chunk_calls;
            for (slot, literal) in decimals {
                self.typed.record_decimal(slot, &literal);
            }
            for (name, selected) in candidates {
                if let Some(ty) = self.builtin_operand_type(name, selected) {
                    operands.push((name.source_span(), ty));
                }
            }
        }
        self.typed.set_builtin_operands(operands);
        let targets = &mut self.typed.call_targets;
        targets.reserve_exact(calls.saturating_sub(targets.len()));
        self.inferred_constants
            .sort_unstable_by_key(|entry| entry.0.raw());
        for index in 0..self.inferred_constants.len() {
            if !self.inferred_constants[index].2 {
                self.infer_constant(index);
            }
        }

        let items = &self.ast.roots.items;
        let symbols: Vec<_> = items
            .iter()
            .map(|&item| {
                self.resolved
                    .item_symbol(self.dense_index, item)
                    .map_or(0, SymbolId::raw)
            })
            .collect();
        if worker_budget::current_workers() > 1 && items.len() >= 32 {
            self.type_body_chunks(items, &symbols);
        } else {
            self.type_body_tile(items, &symbols);
        }

        // Type-check mathematical definition bodies and `boundary let` assumptions so
        // opaque quotient field accesses and ill-typed terms/signatures are diagnosed.
        for &(symbol, handle) in &self.resolved.mathematical_definitions {
            let definition = self.ast.root_mathematical_definition(handle);
            let body_expression = match definition.body {
                syntax_trees::item::MathematicalDefinitionBody::Definition(body_expression) => {
                    body_expression.is_valid().then_some(body_expression)
                }
                syntax_trees::item::MathematicalDefinitionBody::Assumption => None,
                syntax_trees::item::MathematicalDefinitionBody::DependentArrow { .. } => continue,
            };
            let saved_generics = self.push_existing_owner_generic_params(symbol.raw());
            let saved_locals = self.local_bindings.len();
            let saved_in_contract = self.in_contract;
            let saved_in_math_def = self.in_mathematical_definition;
            self.in_contract = true;
            self.in_mathematical_definition = true;
            for &param_handle in self
                .ast
                .items
                .mathematical_parameters(definition.parameters)
            {
                let parameter = self.ast.items.mathematical_parameter(param_handle);
                if parameter.ty.is_valid() {
                    self.type_mathematical_type_expressions(
                        parameter.ty,
                        parameter.name.source_span(),
                        false,
                    );
                }
                let parameter_type = if parameter.ty.is_valid() {
                    self.lower_mathematical_field_type(parameter.ty, parameter.name.source_span())
                        .unwrap_or(TypeId::UNIT)
                } else {
                    TypeId::UNIT
                };
                let ordinary_type_ref = if parameter.ty.is_valid() {
                    match self.ast.items.mathematical_type(parameter.ty) {
                        syntax_trees::item::MathematicalTypeNode::Ordinary(type_ref) => *type_ref,
                        syntax_trees::item::MathematicalTypeNode::Arrow { .. }
                        | syntax_trees::item::MathematicalTypeNode::Application { .. } => {
                            TypeReferenceHandle::invalid()
                        }
                    }
                } else {
                    TypeReferenceHandle::invalid()
                };
                self.local_bindings.push(LocalBindingEntry {
                    type_reference: ordinary_type_ref,
                    symbol_id: self.resolved.parameter_symbol(parameter.name.source_span()),
                    name_text: parameter.name.as_str(self.ast),
                    type_id: parameter_type,
                    domain: None,
                    domain_unknown: false,
                    is_parameter: true,
                });
            }
            let (result_type, expected_body_type) = if definition.result.is_valid() {
                self.type_mathematical_type_expressions(
                    definition.result,
                    definition.name.source_span(),
                    body_expression.is_none(),
                );
                let lowered = self
                    .lower_mathematical_field_type(definition.result, definition.name.source_span())
                    .unwrap_or(TypeId::UNIT);
                let expected = match self.ast.items.mathematical_type(definition.result) {
                    syntax_trees::item::MathematicalTypeNode::Ordinary(type_ref)
                        if type_ref.is_valid() =>
                    {
                        let is_const_expr = matches!(
                            self.ast.type_references.type_reference(*type_ref),
                            TypeReferenceNode::ConstExpression(_)
                        );
                        let is_proof_sort = matches!(
                            self.resolved
                                .type_symbol(self.dense_index, *type_ref)
                                .and_then(|sym| self.resolved.intrinsic(sym.raw())),
                            Some(
                                IntrinsicDeclaration::Strict
                                    | IntrinsicDeclaration::Proposition
                                    | IntrinsicDeclaration::UniverseLevel
                                    | IntrinsicDeclaration::Identity
                                    | IntrinsicDeclaration::TypeWitness
                                    | IntrinsicDeclaration::ProofEmpty
                            )
                        );
                        (!is_const_expr && !is_proof_sort && lowered != TypeId::UNIT)
                            .then_some(lowered)
                    }
                    syntax_trees::item::MathematicalTypeNode::Ordinary(_)
                    | syntax_trees::item::MathematicalTypeNode::Arrow { .. }
                    | syntax_trees::item::MathematicalTypeNode::Application { .. } => None,
                };
                (lowered, expected)
            } else {
                (TypeId::UNIT, None)
            };
            if !definition.contracts.is_empty() {
                self.type_contracts(definition.contracts, result_type);
            }
            for &subject in self
                .ast
                .expressions
                .expression_handles(definition.ranking_subjects)
            {
                let _ = self.type_expression(subject, None);
            }
            for &arg in self
                .ast
                .expressions
                .expression_handles(definition.ranking_view_arguments)
            {
                let _ = self.type_expression(arg, None);
            }
            if let Some(body_expression) = body_expression {
                let _ = self.type_expression(body_expression, expected_body_type);
            }
            self.in_mathematical_definition = saved_in_math_def;
            self.in_contract = saved_in_contract;
            self.local_bindings.truncate(saved_locals);
            self.active_generic_params.truncate(saved_generics);
        }
        // Proof-only type operands may have no executable use.
        for (slot, handle) in self.dense_index.type_references.handles() {
            if self.typed.type_reference_type(slot as u32).is_none()
                && let TypeReferenceNode::Named(name) =
                    self.ast.type_references.type_reference(handle)
                && let Some(ty) = self.builtin_operand_type(
                    name,
                    self.resolved
                        .type_syms
                        .get_raw_slot(slot)
                        .and_then(SymbolId::new),
                )
            {
                self.typed.bind_type_reference_type(slot as u32, ty);
            }
        }
    }

    fn type_mathematical_type_expressions(
        &mut self,
        handle: syntax_trees::item::MathematicalTypeHandle,
        span: SourceSpan,
        lower_ordinary: bool,
    ) {
        if !handle.is_valid() {
            return;
        }
        match self.ast.items.mathematical_type(handle) {
            syntax_trees::item::MathematicalTypeNode::Ordinary(type_ref) => {
                if lower_ordinary && type_ref.is_valid() {
                    let _ = self.lower_type_reference(*type_ref, span);
                }
            }
            syntax_trees::item::MathematicalTypeNode::Arrow {
                binder,
                domain,
                codomain,
            } => {
                self.type_mathematical_type_expressions(*domain, span, false);
                let saved_locals = self.local_bindings.len();
                if let Some(name) = binder {
                    let domain_type = self
                        .lower_mathematical_field_type(*domain, name.source_span())
                        .unwrap_or(TypeId::UNIT);
                    self.local_bindings.push(LocalBindingEntry {
                        type_reference: TypeReferenceHandle::invalid(),
                        symbol_id: self.resolved.parameter_symbol(name.source_span()),
                        name_text: name.as_str(self.ast),
                        type_id: domain_type,
                        domain: None,
                        domain_unknown: false,
                        is_parameter: true,
                    });
                }
                self.type_mathematical_type_expressions(*codomain, span, false);
                self.local_bindings.truncate(saved_locals);
            }
            syntax_trees::item::MathematicalTypeNode::Application { callee, arguments } => {
                self.type_mathematical_type_expressions(*callee, span, false);
                let argument_handles = self.ast.expressions.expression_handles(*arguments);
                for &argument in argument_handles {
                    let _ = self.type_expression(argument, None);
                }
            }
        }
    }

    pub(super) fn type_body_tile(&mut self, items: &[ItemHandle], symbols: &[u32]) {
        for (&item_handle, &raw) in items.iter().zip(symbols) {
            let symbol = SymbolId::new(raw);
            match self.ast.items.item(item_handle) {
                Item::Const(constant) if constant.type_reference.is_valid() => {
                    let expected_type = self
                        .dense_index
                        .item_slot(item_handle)
                        .and_then(|slot| self.read_item_type(slot));
                    let initializer = constant.value();
                    if initializer.is_valid() {
                        let _ = self.type_constant_initializer(constant, expected_type);
                    }
                }
                Item::Machine(machine) => {
                    self.type_machine_body(machine, symbol);
                }
                Item::Conformance(conformance) => {
                    if symbol.is_some_and(|sym| self.is_deferred_body_symbol(sym)) {
                        continue;
                    }
                    let conf_sym = symbol.map_or(0, SymbolId::raw);
                    let saved_lifetimes = self.push_lifetimes(&conformance.lifetime_parameters);
                    let saved_generics = self.push_existing_owner_generic_params(conf_sym);
                    let saved_states = self.active_machine_states.len();
                    for (ordinal, member) in self
                        .ast
                        .items
                        .conformance_members(conformance.members)
                        .iter()
                        .enumerate()
                    {
                        if let ConformanceMember::Machine(machine)
                        | ConformanceMember::TraitDefault { machine, .. }
                        | ConformanceMember::Synthesized(machine) = member
                        {
                            let member_owner = self
                                .resolved
                                .conformance_member_symbol(conf_sym, ordinal)
                                .map_or(conf_sym, SymbolId::raw);
                            let signature_type =
                                self.lower_machine_signature(machine, member_owner);
                            self.active_machine_states
                                .push((machine.name.as_str(self.ast), signature_type));
                        }
                    }
                    for (ordinal, member) in self
                        .ast
                        .items
                        .conformance_members(conformance.members)
                        .iter()
                        .enumerate()
                    {
                        if let ConformanceMember::Machine(machine)
                        | ConformanceMember::TraitDefault { machine, .. }
                        | ConformanceMember::Synthesized(machine) = member
                        {
                            self.collect_unrestricted_boundary_parameters(symbol, machine);
                            let symbol = self.resolved.conformance_member_symbol(conf_sym, ordinal);
                            self.type_machine_body(machine, symbol);
                            self.unrestricted_boundary_parameters.clear();
                        }
                    }
                    self.active_machine_states.truncate(saved_states);
                    self.active_generic_params.truncate(saved_generics);
                    self.active_lifetimes.truncate(saved_lifetimes);
                }
                Item::Trait(trait_def) => {
                    let trait_sym = symbol.map_or(0, SymbolId::raw);
                    let saved_lifetimes = self.push_lifetimes(&trait_def.lifetime_parameters);
                    let saved_generics = self.push_existing_owner_generic_params(trait_sym);
                    let saved_states = self.active_machine_states.len();
                    for &super_ref in self
                        .ast
                        .type_references
                        .type_reference_handles(trait_def.parents)
                    {
                        if let Some(super_sym) =
                            self.resolved.type_symbol(self.dense_index, super_ref)
                            && let Some(super_schema) =
                                self.find_trait_schema(super_sym.raw()).cloned()
                        {
                            let super_arguments: Vec<u32> = match self
                                .ast
                                .type_references
                                .type_reference(super_ref)
                            {
                                TypeReferenceNode::Generic { arguments, .. } => self
                                    .ast
                                    .type_references
                                    .type_reference_handles(*arguments)
                                    .iter()
                                    .filter_map(|&arg| {
                                        self.lower_type_reference(arg, trait_def.name.source_span())
                                            .map(TypeId::raw)
                                    })
                                    .collect(),
                                TypeReferenceNode::Named(_)
                                | TypeReferenceNode::Reference { .. }
                                | TypeReferenceNode::Constrained { .. }
                                | TypeReferenceNode::FixedArray { .. }
                                | TypeReferenceNode::Slice { .. }
                                | TypeReferenceNode::StaticSelection(_)
                                | TypeReferenceNode::ConstructorCarrier(_)
                                | TypeReferenceNode::Callable { .. }
                                | TypeReferenceNode::ConstExpression(_)
                                | TypeReferenceNode::SomeOpening(_)
                                | TypeReferenceNode::Unit => Vec::new(),
                            };
                            let super_bindings = generic_bindings_for_owner(
                                &self.generic_params,
                                super_sym.raw(),
                                &super_arguments,
                            );
                            for method in super_schema.methods.iter() {
                                let method_sig =
                                    self.ast.items.state_signature(method.signature_handle);
                                let raw_type = self.lower_state_signature_type(
                                    method_sig,
                                    trait_def.name.source_span(),
                                );
                                let subst_type = substitute_type(
                                    &mut self.typed.type_pool,
                                    raw_type,
                                    &super_bindings,
                                );
                                self.active_machine_states
                                    .push((method_sig.name.as_str(self.ast), subst_type));
                            }
                        }
                    }
                    for &sig_handle in self.ast.items.state_signatures(trait_def.machines) {
                        let signature = self.ast.items.state_signature(sig_handle);
                        let signature_type = self
                            .lower_state_signature_type(signature, signature.name.source_span());
                        self.active_machine_states
                            .push((signature.name.as_str(self.ast), signature_type));
                    }
                    let saved_trait_field_locals = self.local_bindings.len();
                    for field in self.ast.items.trait_fields(trait_def.fields) {
                        let field_ty = self
                            .lower_type_reference(field.type_reference, field.name.source_span())
                            .unwrap_or(TypeId::UNIT);
                        self.local_bindings.push(LocalBindingEntry {
                            type_reference: field.type_reference,
                            symbol_id: None,
                            name_text: field.name.as_str(self.ast),
                            type_id: field_ty,
                            domain: None,
                            domain_unknown: false,
                            is_parameter: true,
                        });
                    }
                    self.type_proof_facts(trait_def.requires_facts);
                    self.local_bindings.truncate(saved_trait_field_locals);
                    for &sig_handle in self.ast.items.state_signatures(trait_def.machines) {
                        let signature = self.ast.items.state_signature(sig_handle);
                        // A requirement owns its contract even when every provider
                        // supplies its own body. Type the operands in the signature scope.
                        if signature.default_body.is_some()
                            || (trait_def.is_boundary && !signature.contracts.is_empty())
                        {
                            let saved_method_parameters = self.push_existing_owner_generic_params(
                                Self::signature_generic_owner(signature.name.source_span()),
                            );
                            let saved_method_lifetimes =
                                self.push_lifetimes(&signature.lifetime_parameters);
                            let saved_default_states = self.active_machine_states.len();
                            if let Some(default_body) = signature.default_body {
                                for nested_handle in default_body.nested_machines.handles() {
                                    if let Item::Machine(nested_machine) =
                                        self.ast.items.item(nested_handle)
                                    {
                                        let nested_sym = self
                                            .resolved
                                            .item_symbol(self.dense_index, nested_handle);
                                        let nested_slot = self.dense_index.item_slot(nested_handle);
                                        self.type_machine_declaration(
                                            nested_machine,
                                            nested_sym,
                                            nested_slot,
                                        );
                                        if let Some(&nested_entry_handle) = self
                                            .ast
                                            .items
                                            .state_handles(nested_machine.states)
                                            .first()
                                        {
                                            let nested_entry =
                                                self.ast.items.state(nested_entry_handle);
                                            let nested_name = nested_machine.name.as_str(self.ast);
                                            let nested_owner = nested_sym.map_or(0, SymbolId::raw);
                                            let saved_nested_g = self
                                                .push_existing_owner_generic_params(nested_owner);
                                            let nested_signature = self.state_signature(
                                                nested_entry,
                                                nested_machine.name.source_span(),
                                            );
                                            self.active_generic_params.truncate(saved_nested_g);
                                            self.active_machine_states
                                                .push((nested_name, nested_signature));
                                        }
                                    }
                                }
                            }
                            let saved_locals = self.local_bindings.len();
                            for &param_handle in
                                self.ast.items.state_parameters(signature.parameters)
                            {
                                let parameter = self.ast.items.state_parameter(param_handle);
                                let param_name = parameter.name.as_str(self.ast);
                                if self
                                    .active_generic_params
                                    .iter()
                                    .any(|gp| gp.is_const && gp.param_name.as_ref() == param_name)
                                {
                                    self.record_diagnostic(
                                        TypeRefusalKind::ContractMismatch,
                                        parameter.name.source_span(),
                                        None,
                                        None,
                                        format!(
                                            "binding `{param_name}` conflicts with an existing name: a static value with this name is still visible"
                                        ),
                                    );
                                }
                                let parameter_type = self
                                    .lower_type_reference(
                                        parameter.type_reference,
                                        parameter.name.source_span(),
                                    )
                                    .unwrap_or(TypeId::UNIT);
                                self.check_callable_binding_machine_collision(
                                    param_name,
                                    parameter_type,
                                    parameter.name.source_span(),
                                );
                                self.local_bindings.push(LocalBindingEntry {
                                    type_reference: parameter.type_reference,
                                    symbol_id: None,
                                    name_text: parameter.name.as_str(self.ast),
                                    type_id: parameter_type,
                                    domain: None,
                                    domain_unknown: false,
                                    is_parameter: true,
                                });
                            }
                            let return_type = self
                                .lower_type_reference(
                                    signature.return_type,
                                    signature.name.source_span(),
                                )
                                .unwrap_or(TypeId::UNIT);
                            self.type_contracts(signature.contracts, return_type);
                            if let Some(default_body) = signature.default_body {
                                for &stmt_handle in
                                    self.ast.items.statements(default_body.statements)
                                {
                                    self.type_statement(stmt_handle, return_type);
                                }
                                for nested_handle in default_body.nested_machines.handles() {
                                    if let Item::Machine(nested_machine) =
                                        self.ast.items.item(nested_handle)
                                    {
                                        let nested_sym = self
                                            .resolved
                                            .item_symbol(self.dense_index, nested_handle);
                                        self.type_machine_body(nested_machine, nested_sym);
                                    }
                                }
                            }
                            self.local_bindings.truncate(saved_locals);
                            self.active_machine_states.truncate(saved_default_states);
                            self.active_generic_params.truncate(saved_method_parameters);
                            self.active_lifetimes.truncate(saved_method_lifetimes);
                        }
                    }
                    self.active_machine_states.truncate(saved_states);
                    self.active_generic_params.truncate(saved_generics);
                    self.active_lifetimes.truncate(saved_lifetimes);
                }
                Item::Domain(domain) => {
                    let domain_sym = symbol.map_or(0, SymbolId::raw);
                    let saved_generics = self.push_existing_owner_generic_params(domain_sym);
                    let saved_locals = self.local_bindings.len();
                    if domain.target_type.is_valid()
                        && let Some(target_ty) =
                            self.lower_type_reference(domain.target_type, domain.name.source_span())
                    {
                        self.local_bindings.push(LocalBindingEntry {
                            type_reference: domain.target_type,
                            symbol_id: None,
                            name_text: "self",
                            type_id: target_ty,
                            domain: None,
                            domain_unknown: false,
                            is_parameter: true,
                        });
                    }
                    self.type_proof_facts(domain.facts);
                    self.validate_carrier_generic_domain_facts(domain);
                    self.local_bindings.truncate(saved_locals);
                    self.active_generic_params.truncate(saved_generics);
                }
                Item::Measure(measure) => {
                    let saved_locals = self.local_bindings.len();
                    if measure.parameter.is_valid() {
                        let parameter = self.ast.items.state_parameter(measure.parameter);
                        let parameter_type = self
                            .lower_type_reference(
                                parameter.type_reference,
                                parameter.name.source_span(),
                            )
                            .unwrap_or(TypeId::UNIT);
                        self.local_bindings.push(LocalBindingEntry {
                            type_reference: parameter.type_reference,
                            symbol_id: None,
                            name_text: parameter.name.as_str(self.ast),
                            type_id: parameter_type,
                            domain: None,
                            domain_unknown: false,
                            is_parameter: true,
                        });
                    } else if let Some(owner_ident) =
                        self.ast.items.identifier_path_members(measure.name).first()
                        && let Some(owner_sym) = self
                            .lookup_data_symbol_by_name_in(
                                owner_ident.as_str(self.ast),
                                owner_ident.source_span().source_id,
                            )
                            .or_else(|| {
                                self.lookup_data_symbol_by_name(owner_ident.as_str(self.ast))
                            })
                    {
                        self.local_bindings.extend(
                            self.data_fields
                                .iter()
                                .filter(|entry| entry.owner_symbol == owner_sym)
                                .map(|entry| LocalBindingEntry {
                                    type_reference: entry.field_type_ref,
                                    symbol_id: None,
                                    name_text: entry.field_name,
                                    type_id: entry.field_type,
                                    domain: None,
                                    domain_unknown: false,
                                    is_parameter: true,
                                }),
                        );
                    }
                    let return_type = if measure.return_type.is_valid() {
                        self.lower_type_reference(measure.return_type, SourceSpan::default())
                    } else {
                        None
                    };
                    for &expr_handle in self.ast.expressions.expression_handles(measure.body) {
                        let _ = self.type_expression_with_expected(expr_handle, return_type);
                    }
                    self.local_bindings.truncate(saved_locals);
                }
                Item::Const(_)
                | Item::Data(_)
                | Item::Package(_)
                | Item::Use(_)
                | Item::TypeAlias(_) => {}
            }
        }
    }

    #[inline]
    fn builtin_operand_type(
        &mut self,
        name: &syntax_trees::identifier::Identifier,
        selected: Option<SymbolId>,
    ) -> Option<TypeId> {
        let spelling = name.as_str(self.ast);
        if !generics::is_builtin_type_spelling_candidate(spelling) {
            return None;
        }
        if let Some(symbol) = selected {
            let builtins = &self.resolved.builtin_types;
            let raw = symbol.raw();
            if builtins.is_empty()
                || raw < builtins[0].raw()
                || raw > builtins[builtins.len() - 1].raw()
                || builtins
                    .binary_search_by_key(&raw, |candidate| candidate.raw())
                    .is_err()
            {
                return None;
            }
        }
        builtin_type_from_name(&mut self.typed.type_pool, spelling)
    }

    fn state_signature(&mut self, state: &State, site: source_text::SourceSpan) -> TypeId {
        let saved = self.signature_parameters.len();
        for &handle in self.ast.items.state_parameters(state.parameters) {
            let parameter = self.ast.items.state_parameter(handle);
            let parameter_type = self
                .lower_type_reference(parameter.type_reference, parameter.name.source_span())
                .unwrap_or(TypeId::UNIT);
            self.signature_parameters.push(parameter_type);
        }
        let result = self
            .lower_type_reference(state.return_type, site)
            .unwrap_or(TypeId::UNIT);
        let signature = self
            .typed
            .type_pool
            .intern_machine(&self.signature_parameters[saved..], result);
        self.signature_parameters.truncate(saved);
        signature
    }

    pub(super) fn type_machine_body(&mut self, machine: &'input Machine, symbol: Option<SymbolId>) {
        if self.is_unscoped_build_plan_machine(machine)
            || symbol.is_some_and(|sym| self.is_deferred_body_symbol(sym))
        {
            return;
        }
        let attached_owner = symbol
            .and_then(|machine_symbol| self.resolved.attached_owner(machine_symbol))
            .map(SymbolId::raw);
        let saved_owner_generics = attached_owner
            .map(|owner| self.push_existing_owner_generic_params(owner))
            .unwrap_or(self.active_generic_params.len());
        let saved_lifetimes = self.push_lifetimes(&machine.lifetime_parameters);
        let generic_owner = symbol.map_or(0, SymbolId::raw);
        let saved_generics = if generic_owner != 0
            && self
                .generic_params
                .for_owner(generic_owner)
                .next()
                .is_some()
        {
            self.push_existing_owner_generic_params(generic_owner)
        } else {
            self.push_generic_parameters(generic_owner, machine.type_parameters)
        };

        let saved_carrier_families = self.push_machine_carrier_families(machine);
        let saved_states_len = self.active_machine_states.len();
        for &state_handle in self.ast.items.state_handles(machine.states) {
            let state = self.ast.items.state(state_handle);
            if !state.name.is_source_backed() {
                continue;
            }
            let state_name = state.name.as_str(self.ast);
            let state_signature = self.state_signature(state, state.name.source_span());
            self.active_machine_states
                .push((state_name, state_signature));
        }
        for nested_handle in machine.nested_machines.handles() {
            if let Item::Machine(nested_machine) = self.ast.items.item(nested_handle)
                && let Some(&nested_entry_handle) =
                    self.ast.items.state_handles(nested_machine.states).first()
            {
                let nested_entry = self.ast.items.state(nested_entry_handle);
                let nested_name = nested_machine.name.as_str(self.ast);
                let nested_signature =
                    self.state_signature(nested_entry, nested_machine.name.source_span());
                self.active_machine_states
                    .push((nested_name, nested_signature));
            }
        }

        let saved_machine_equations = self.active_type_equations.len();
        let saved_secrecy_refinements = self.active_secrecy_refinements.len();
        let saved_const_equations = self.active_const_equations.len();
        self.collect_type_equations_from_contracts(machine.contracts, generic_owner);
        for contract in self.ast.items.capability_contracts(machine.contracts) {
            if contract.kind == CapabilityContractKind::Requires {
                for fact in self.ast.items.proof_facts(contract.facts) {
                    if let ProofFact::Expression(expr) = fact {
                        self.push_secrecy_refinements_from_condition(*expr);
                    }
                }
            }
        }

        for &state_handle in self.ast.items.state_handles(machine.states) {
            let state = self.ast.items.state(state_handle);
            self.receiving = refusals::ReceivingContext {
                machine: machine.name.as_str(self.ast),
                state: state.name.as_str(self.ast),
                local: None,
            };
            self.type_state_body(state);
            self.receiving = refusals::ReceivingContext::default();
        }

        // Type machine-level contracts and ranking clauses in the entry state's parameter scope.
        if let Some(&entry_handle) = self.ast.items.state_handles(machine.states).first() {
            let entry_state = self.ast.items.state(entry_handle);
            let saved_locals = self.local_bindings.len();
            let saved_binding_type_refs = self.state_binding_type_refs.len();
            for &param_handle in self.ast.items.state_parameters(entry_state.parameters) {
                let parameter = self.ast.items.state_parameter(param_handle);
                let parameter_type = self
                    .lower_type_reference(parameter.type_reference, parameter.name.source_span())
                    .unwrap_or(TypeId::UNIT);
                let parameter_name = parameter.name.as_str(self.ast);
                if parameter.type_reference.is_valid() {
                    self.state_binding_type_refs
                        .push((parameter_name, parameter.type_reference));
                }
                self.local_bindings.push(LocalBindingEntry {
                    type_reference: parameter.type_reference,
                    symbol_id: None,
                    name_text: parameter_name,
                    type_id: parameter_type,
                    domain: self.binding_domain(parameter.type_reference),
                    domain_unknown: false,
                    is_parameter: true,
                });
            }
            let entry_return_type = self
                .lower_type_reference(entry_state.return_type, machine.name.source_span())
                .unwrap_or(TypeId::UNIT);
            self.type_contracts(machine.contracts, entry_return_type);
            let ranking_uses_direct_integer = machine.ranking_view.is_empty()
                || self
                    .ast
                    .items
                    .identifier_path_members(machine.ranking_view)
                    .last()
                    .is_some_and(|ident| {
                        matches!(
                            ident.as_str(self.ast),
                            "Descending" | "IncreasingTo" | "BoundedDistance"
                        )
                    });
            for &subject in self
                .ast
                .expressions
                .expression_handles(machine.ranking_subjects)
            {
                if let Some(subject_ty) = self.type_expression(subject, None)
                    && ranking_uses_direct_integer
                    && self.typed.type_pool.row(subject_ty).is_some_and(|row| {
                        row.kind == TypeKind::Int && row.data_second == 0 && row.data_third != 0
                    })
                {
                    self.record_diagnostic(
                        TypeRefusalKind::TypeMismatch,
                        self.ast.expressions.source_span(subject),
                        None,
                        Some(subject_ty),
                        "termination ranking requires a finite-width integer carrier, not unbounded `i` or `u`".to_owned(),
                    );
                }
            }
            self.state_binding_type_refs
                .truncate(saved_binding_type_refs);
            self.local_bindings.truncate(saved_locals);
        }

        // Type nested machines.
        for nested_handle in machine.nested_machines.handles() {
            if let Item::Machine(nested_machine) = self.ast.items.item(nested_handle) {
                let nested_sym = self.resolved.item_symbol(self.dense_index, nested_handle);
                self.type_machine_body(nested_machine, nested_sym);
            }
        }

        self.active_const_equations.truncate(saved_const_equations);
        self.active_secrecy_refinements
            .truncate(saved_secrecy_refinements);
        self.active_type_equations.truncate(saved_machine_equations);
        self.active_machine_states.truncate(saved_states_len);
        self.active_carrier_families
            .truncate(saved_carrier_families);
        self.active_generic_params.truncate(saved_generics);
        self.active_lifetimes.truncate(saved_lifetimes);
        self.active_generic_params.truncate(saved_owner_generics);
    }

    pub(super) fn collect_type_equations_from_contracts(
        &mut self,
        contracts: arena::HandleSpan<CapabilityContract>,
        owner_symbol: u32,
    ) {
        for contract in self.ast.items.capability_contracts(contracts) {
            if !matches!(contract.kind, CapabilityContractKind::Requires) {
                continue;
            }
            for fact in self.ast.items.proof_facts(contract.facts) {
                if let ProofFact::Expression(expr) = fact {
                    self.collect_active_type_equations_from_expr(*expr, owner_symbol, 0);
                }
            }
        }
    }

    pub(super) fn collect_active_type_equations_from_expr(
        &mut self,
        expression: ExpressionHandle,
        owner_symbol: u32,
        depth: usize,
    ) {
        if !expression.is_valid() || depth >= 16 {
            return;
        }
        let ExpressionNode::Binary(binary) = self.ast.expressions.expression(expression) else {
            return;
        };
        match binary.operator {
            BinaryOperator::Or | BinaryOperator::And => {
                self.collect_active_type_equations_from_expr(binary.left, owner_symbol, depth + 1);
                self.collect_active_type_equations_from_expr(binary.right, owner_symbol, depth + 1);
            }
            BinaryOperator::Equal => {
                if let (Some(left_lin), Some(right_lin)) = (
                    self.parse_affine_const_expr(binary.left, 0),
                    self.parse_affine_const_expr(binary.right, 0),
                ) && let Some(diff) = left_lin.sub(&right_lin)
                    && !diff.is_zero()
                {
                    self.active_const_equations.push(diff);
                }
                if let Some(left) = self.simple_identifier_text(binary.left)
                    && let Some(gp_ty) =
                        self.lookup_active_type_param_id(owner_symbol, left, binary.left)
                    && let Some(concrete) = self.lower_type_equation_rhs(binary.right)
                {
                    self.active_type_equations.push((gp_ty, concrete));
                } else if let Some(right) = self.simple_identifier_text(binary.right)
                    && let Some(gp_ty) =
                        self.lookup_active_type_param_id(owner_symbol, right, binary.right)
                    && let Some(concrete) = self.lower_type_equation_rhs(binary.left)
                {
                    self.active_type_equations.push((gp_ty, concrete));
                }
            }
            BinaryOperator::Add
            | BinaryOperator::BitwiseAnd
            | BinaryOperator::BitwiseOr
            | BinaryOperator::BitwiseXor
            | BinaryOperator::Divide
            | BinaryOperator::Greater
            | BinaryOperator::GreaterOrEqual
            | BinaryOperator::Less
            | BinaryOperator::LessOrEqual
            | BinaryOperator::Modulo
            | BinaryOperator::Multiply
            | BinaryOperator::NotEqual
            | BinaryOperator::ShiftLeft
            | BinaryOperator::ShiftRight
            | BinaryOperator::Subtract => {}
        }
    }

    pub(super) fn lower_type_equation_rhs(
        &mut self,
        expression: ExpressionHandle,
    ) -> Option<TypeId> {
        let span = self.ast.expressions.source_span(expression);
        match self.ast.expressions.expression(expression) {
            ExpressionNode::TypeExpression(type_ref) => self.lower_type_reference(*type_ref, span),
            ExpressionNode::Name {
                members,
                application,
            } => {
                let idents = self.ast.expressions.identifier_path_members(*members);
                let leaf = idents.last().map(|ident| ident.as_str(self.ast))?;
                let resolved_sym = self
                    .resolved
                    .expression_symbol(self.dense_index, expression)
                    .map(SymbolId::raw);
                let shadowed_by_user = resolved_sym.is_some_and(|sym| {
                    self.find_alias(sym).is_some() || self.data_names.contains_key(sym)
                });
                if application.is_none()
                    && !shadowed_by_user
                    && let Some(builtin) = builtin_type_from_name(&mut self.typed.type_pool, leaf)
                {
                    return Some(builtin);
                }
                let symbol_raw = resolved_sym?;
                if let Some(app) = application
                    && !app.arguments.is_empty()
                {
                    let mut lowered_arguments = Vec::with_capacity(app.arguments.len());
                    for argument in app.arguments.iter() {
                        if let Some(arg_ty) = self.lower_static_machine_argument(argument, span) {
                            lowered_arguments.push(arg_ty.raw());
                        }
                    }
                    if lowered_arguments.len() == app.arguments.len() {
                        if self.find_alias(symbol_raw).is_some() {
                            let expanded = self.resolve_alias_type(symbol_raw, span)?;
                            let bindings = generic_bindings_for_owner(
                                &self.generic_params,
                                symbol_raw,
                                &lowered_arguments,
                            );
                            return Some(substitute_type(
                                &mut self.typed.type_pool,
                                expanded,
                                &bindings,
                            ));
                        }
                        return Some(
                            self.typed
                                .type_pool
                                .intern_generic_instance(symbol_raw, &lowered_arguments),
                        );
                    }
                }
                if self.find_alias(symbol_raw).is_some() {
                    return self.resolve_alias_type(symbol_raw, span);
                }
                Some(self.typed.type_pool.intern_data(symbol_raw))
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
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::ZeroValue(_) => {
                let name = self.simple_identifier_text(expression)?;
                builtin_type_from_name(&mut self.typed.type_pool, name)
            }
        }
    }

    pub(super) fn lookup_active_type_param_id(
        &mut self,
        owner_symbol: u32,
        name: &str,
        expression: ExpressionHandle,
    ) -> Option<TypeId> {
        let entry_index = self
            .generic_params
            .owner_indices(owner_symbol)
            .filter(|&index| {
                let entry = &self.generic_params[index];
                !entry.is_const && entry.param_name.as_ref() == name
            })
            .last()
            .or_else(|| {
                self.active_generic_params.iter().rev().find_map(|active| {
                    if active.is_const || active.param_name.as_ref() != name {
                        return None;
                    }
                    self.generic_params
                        .param_index_for(active.owner_symbol, active.param_index)
                        .filter(|&index| !self.generic_params[index].is_const)
                })
            })?;
        let parameter_symbol = if let Some(existing) = self.generic_params[entry_index].param_symbol
        {
            existing
        } else {
            let resolved_sym = self
                .resolved
                .expression_symbol(self.dense_index, expression)
                .or_else(|| {
                    if let ExpressionNode::TypeExpression(type_ref) =
                        self.ast.expressions.expression(expression)
                    {
                        self.resolved.type_symbol(self.dense_index, *type_ref)
                    } else {
                        None
                    }
                })?;
            self.generic_params[entry_index].param_symbol = Some(resolved_sym);
            resolved_sym
        };
        Some(self.typed.type_pool.intern(
            TypeKind::GenericParam,
            parameter_symbol.raw(),
            self.generic_params[entry_index].param_index,
            0,
        ))
    }

    pub(super) fn type_contracts(
        &mut self,
        contracts: arena::HandleSpan<CapabilityContract>,
        return_type: TypeId,
    ) {
        for contract in self.ast.items.capability_contracts(contracts) {
            if let CapabilityContractKind::CallbackDelegation { mapped, .. } = contract.kind {
                let Some(binding) = &contract.binding else {
                    continue;
                };
                let binder_name = binding.as_str(self.ast);
                let span = binding.source_span();
                let found = self
                    .active_generic_params
                    .iter()
                    .rev()
                    .find(|param| param.param_name.as_ref() == binder_name)
                    .cloned();
                let Some(param) = found else {
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        span,
                        None,
                        None,
                        format!(
                            "`from {binder_name}` must name an in-scope static callback parameter on this boundary declaration"
                        ),
                    );
                    continue;
                };
                let callback_type = param.const_type;
                let machine_parameters: Option<Vec<u32>> = callback_type.and_then(|ty| {
                    let row = self.typed.type_pool.row(ty)?;
                    (row.kind == TypeKind::Machine).then(|| {
                        self.typed
                            .type_pool
                            .arguments_slice(row.data_first, row.data_second)
                            .to_vec()
                    })
                });
                let is_machine_parameter = machine_parameters.is_some() || param.is_machine;
                if !is_machine_parameter {
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        span,
                        None,
                        callback_type,
                        format!(
                            "`from {binder_name}` requires a static callback parameter, not a value or type parameter"
                        ),
                    );
                    continue;
                }
                if mapped {
                    let facts = self.ast.items.proof_facts(contract.facts);
                    if let Some(expected_params) = &machine_parameters
                        && expected_params.len() != facts.len()
                    {
                        self.record_diagnostic(
                            TypeRefusalKind::ContractMismatch,
                            span,
                            None,
                            None,
                            format!(
                                "`from {binder_name}(...)` supplies {} argument(s), but `{binder_name}` expects {}",
                                facts.len(),
                                expected_params.len()
                            ),
                        );
                    }
                    let saved_in_contract = self.in_contract;
                    self.in_contract = true;
                    for (index, fact) in facts.iter().enumerate() {
                        if let ProofFact::Expression(expr) = fact
                            && expr.is_valid()
                        {
                            let expected = machine_parameters
                                .as_ref()
                                .and_then(|params| params.get(index).copied())
                                .and_then(TypeId::new);
                            let actual = self.type_expression(*expr, expected);
                            if let (Some(exp), Some(act)) = (expected, actual)
                                && !self.typed.type_pool.types_compatible(exp, act)
                            {
                                self.record_diagnostic(
                                    TypeRefusalKind::TypeMismatch,
                                    self.ast.expressions.source_span(*expr),
                                    Some(exp),
                                    Some(act),
                                    format!(
                                        "mapped argument {} in `from {binder_name}(...)` does not match the callback parameter type",
                                        index + 1
                                    ),
                                );
                            }
                        }
                    }
                    self.in_contract = saved_in_contract;
                }
                continue;
            }
            let saved_locals = self.local_bindings.len();
            let is_ensures = matches!(
                contract.kind,
                CapabilityContractKind::Ensures
                    | CapabilityContractKind::EnsuresForResultCase { .. }
            );
            if let Some(binding) = &contract.binding {
                self.local_bindings.push(LocalBindingEntry {
                    type_reference: TypeReferenceHandle::invalid(),
                    symbol_id: None,
                    name_text: binding.as_str(self.ast),
                    type_id: if is_ensures {
                        return_type
                    } else {
                        TypeId::UNIT
                    },
                    domain: None,
                    domain_unknown: false,
                    is_parameter: false,
                });
            }
            if is_ensures {
                self.local_bindings.push(LocalBindingEntry {
                    type_reference: TypeReferenceHandle::invalid(),
                    symbol_id: None,
                    name_text: "result",
                    type_id: return_type,
                    domain: None,
                    domain_unknown: false,
                    is_parameter: false,
                });
            }
            let saved_in_contract = self.in_contract;
            self.in_contract = true;
            self.type_proof_facts(contract.facts);
            self.in_contract = saved_in_contract;
            self.local_bindings.truncate(saved_locals);
        }
    }

    pub(super) fn type_proof_facts(&mut self, facts: arena::HandleSpan<ProofFact>) {
        let saved_in_contract = self.in_contract;
        self.in_contract = true;
        for fact in self.ast.items.proof_facts(facts) {
            match fact {
                ProofFact::Expression(expr) => {
                    if expr.is_valid() {
                        self.check_bool_condition(*expr);
                    }
                }
                ProofFact::Membership(membership) => {
                    if membership.value.is_valid() {
                        let members = self.ast.items.identifier_path_members(membership.domain);
                        if let Some(actual) = self.type_expression(membership.value, None)
                            && let Some(resolved_domain) =
                                self.resolve_membership_domain_symbol(members, None)
                        {
                            let domain = if let [member] = members
                                && let Some(original) = self.domain_definition(resolved_domain)
                            {
                                let text = member.as_str(self.ast);
                                let short_name = text.rsplit("::").next().unwrap_or(text);
                                let carrier = self.typed.type_pool.peel_references(actual);
                                let source = original.name.source_span().source_id;
                                let mut candidates =
                                    self.all_domain_items.iter().filter_map(|&item| {
                                        let Item::Domain(candidate_def) = self.ast.items.item(item)
                                        else {
                                            return None;
                                        };
                                        let symbol =
                                            self.resolved.item_symbol(self.dense_index, item)?;
                                        (candidate_def.name.source_span().source_id == source
                                            && self.resolved.domain_named(symbol.raw(), short_name)
                                            && self.domain_carrier_types.get(symbol.raw())
                                                == Some(&carrier))
                                        .then_some(symbol)
                                    });
                                match (candidates.next(), candidates.next()) {
                                    (Some(selected), None) => selected,
                                    _ => resolved_domain,
                                }
                            } else {
                                resolved_domain
                            };
                            self.check_domain_carrier(
                                domain,
                                membership.domain_arguments,
                                actual,
                                self.ast.expressions.source_span(membership.value),
                                Some(membership.value),
                                None,
                            );
                        }
                    }
                    for &arg in self
                        .ast
                        .type_references
                        .type_reference_handles(membership.domain_arguments)
                    {
                        let _ = self.lower_type_reference(arg, SourceSpan::default());
                    }
                }
            }
        }
        self.in_contract = saved_in_contract;
    }

    pub(super) fn type_state_body(&mut self, state: &State) {
        let saved_scope_depth = self.local_bindings.len();
        let saved_param_lifetimes = save_bindings(&mut self.state_parameter_lifetimes);
        let saved_binding_type_refs = save_bindings(&mut self.state_binding_type_refs);
        let saved_opened_packages = save_bindings(&mut self.state_opened_packages);
        let saved_return_lifetime = self.state_return_lifetime.take();
        let saved_return_type_ref = self.state_return_type_ref;
        let saved_return_has_declared_lifetime = self.state_return_has_declared_lifetime;
        let saved_domain_constraints = save_bindings(&mut self.state_domain_constraints);
        self.state_return_lifetime = self.reference_lifetime(state.return_type);
        self.state_return_type_ref = state.return_type;
        self.state_return_has_declared_lifetime =
            self.type_ref_has_declared_lifetime(state.return_type);

        for &parameter_handle in self.ast.items.state_parameters(state.parameters) {
            let parameter = self.ast.items.state_parameter(parameter_handle);
            let parameter_type = self
                .lower_type_reference(parameter.type_reference, parameter.name.source_span())
                .unwrap_or(TypeId::UNIT);
            if let TypeReferenceNode::Constrained { constraints, .. } = self
                .ast
                .type_references
                .type_reference(parameter.type_reference)
            {
                let carrier = self.typed.type_pool.peel_references(parameter_type);
                if let Some(row) = self.typed.type_pool.row(carrier)
                    && matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                {
                    let base_owner = row.data_first;
                    for (ordinal, domain_constraint) in self
                        .ast
                        .type_references
                        .constraints(*constraints)
                        .iter()
                        .enumerate()
                    {
                        let mut lowered_arguments = Vec::new();
                        for &arg in self
                            .ast
                            .type_references
                            .type_reference_handles(domain_constraint.arguments)
                        {
                            if let Some(arg_ty) =
                                self.lower_type_reference(arg, parameter.name.source_span())
                            {
                                lowered_arguments.push(arg_ty);
                            }
                        }
                        if let Some(domain_sym) = self
                            .resolved
                            .constraint_domain(self.dense_index, parameter.type_reference, ordinal)
                            .map(SymbolId::raw)
                        {
                            self.state_domain_constraints.push((
                                base_owner,
                                domain_sym,
                                std::sync::Arc::from(lowered_arguments),
                            ));
                        }
                    }
                }
            }
            let parameter_name = parameter.name.as_str(self.ast);
            self.check_callable_binding_machine_collision(
                parameter_name,
                parameter_type,
                parameter.name.source_span(),
            );
            let param_lt = self.reference_lifetime(parameter.type_reference);
            self.state_parameter_lifetimes
                .push((parameter_name, param_lt));
            if parameter.type_reference.is_valid() {
                self.state_binding_type_refs
                    .push((parameter_name, parameter.type_reference));
                self.register_opened_package_binding(
                    parameter_name,
                    parameter.type_reference,
                    None,
                );
            }
            self.local_bindings.push(LocalBindingEntry {
                type_reference: parameter.type_reference,
                symbol_id: None,
                name_text: parameter_name,
                type_id: parameter_type,
                domain: self.binding_domain(parameter.type_reference),
                domain_unknown: false,
                is_parameter: true,
            });
        }
        let return_type = self
            .lower_type_reference(state.return_type, state.name.source_span())
            .unwrap_or(TypeId::UNIT);
        if state.return_type.is_valid()
            && !self.state_opened_packages.is_empty()
            && self.type_ref_mentions_opened_witness(state.return_type)
        {
            self.record_diagnostic(
                TypeRefusalKind::ContractMismatch,
                state.name.source_span(),
                None,
                Some(return_type),
                "return type exposes a hidden type outside its opened package".to_owned(),
            );
        }

        let saved_state_equations = self.active_type_equations.len();
        let saved_state_const_equations = self.active_const_equations.len();
        let saved_state_secrecy_refinements = self.active_secrecy_refinements.len();
        self.collect_type_equations_from_contracts(state.contracts, 0);
        for contract in self.ast.items.capability_contracts(state.contracts) {
            if contract.kind == CapabilityContractKind::Requires {
                for fact in self.ast.items.proof_facts(contract.facts) {
                    if let ProofFact::Expression(expr) = fact {
                        self.push_secrecy_refinements_from_condition(*expr);
                    }
                }
            }
        }
        self.type_contracts(state.contracts, return_type);
        for &statement_handle in self.ast.items.statements(state.statements) {
            self.type_statement(statement_handle, return_type);
        }
        self.active_secrecy_refinements
            .truncate(saved_state_secrecy_refinements);
        self.active_const_equations
            .truncate(saved_state_const_equations);
        self.active_type_equations.truncate(saved_state_equations);
        self.local_bindings.truncate(saved_scope_depth);
        restore_bindings(&mut self.state_parameter_lifetimes, saved_param_lifetimes);
        restore_bindings(&mut self.state_binding_type_refs, saved_binding_type_refs);
        restore_bindings(&mut self.state_opened_packages, saved_opened_packages);
        self.state_return_lifetime = saved_return_lifetime;
        self.state_return_type_ref = saved_return_type_ref;
        self.state_return_has_declared_lifetime = saved_return_has_declared_lifetime;
        restore_bindings(&mut self.state_domain_constraints, saved_domain_constraints);
    }
}
