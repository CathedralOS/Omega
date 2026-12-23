// We register top-level declarations in dependency order â€” nominal types, aliases, constants, traits, domains, machines, and conformances â€” so forward references resolve before body typing begins.

use super::*;

impl<'input> SideTableTyper<'input> {
    pub(super) fn register_declaration_types(&mut self, needed: Option<&[ItemHandle]>) {
        // First pass: register nominal data, trait, capability, domain, alias, and const
        // symbols (plus lifetime counts and compile-time integer const values) so forward
        // references and const array extents resolve in any declaration order.
        for &item_handle in needed.unwrap_or(&self.ast.roots.items) {
            let symbol = self.resolved.item_symbol(self.dense_index, item_handle);
            match self.ast.items.item(item_handle) {
                Item::Data(data) => {
                    if let Some(symbol) = symbol {
                        let data_type = self.typed.type_pool.intern_data(symbol.raw());
                        self.bind_symbol_type(symbol, data_type);
                        if let Some(item_slot) = self.dense_index.item_slot(item_handle) {
                            let _ = self.typed.bind_item_type(item_slot, data_type);
                        }
                        self.record_data_name(
                            symbol.raw(),
                            data.name.as_str(self.ast),
                            Some(data.name.source_span().source_id),
                        );
                        if self.ast.items.proof_facts(data.requires_facts).iter().any(|fact| {
                            matches!(fact, ProofFact::Expression(expression)
                                if matches!(self.ast.expressions.expression(*expression), ExpressionNode::Boolean(false)))
                        }) {
                            self.empty_data.push(data_type);
                        }
                        self.owner_lifetime_counts
                            .insert(symbol.raw(), data.lifetime_parameters.len() as u32);
                        let saved_generics =
                            self.push_generic_parameters(symbol.raw(), data.type_parameters);
                        self.active_generic_params.truncate(saved_generics);
                    }
                }
                Item::TypeAlias(alias) => {
                    if let Some(symbol) = symbol {
                        self.record_alias(TypeAliasEntry {
                            symbol_id: symbol.raw(),
                            expansion_reference: alias.expansion,
                        });
                        self.owner_lifetime_counts
                            .insert(symbol.raw(), alias.lifetime_parameters.len() as u32);
                        let saved_generics =
                            self.push_generic_parameters(symbol.raw(), alias.type_parameters);
                        self.active_generic_params.truncate(saved_generics);
                    }
                }
                Item::Trait(trait_def) => {
                    if let Some(symbol) = symbol {
                        let nominal_type = self.typed.type_pool.intern_data(symbol.raw());
                        self.bind_symbol_type(symbol, nominal_type);
                        if let Some(item_slot) = self.dense_index.item_slot(item_handle) {
                            let _ = self.typed.bind_item_type(item_slot, nominal_type);
                        }
                        self.owner_lifetime_counts
                            .insert(symbol.raw(), trait_def.lifetime_parameters.len() as u32);
                    }
                }
                Item::Conformance(conformance) => {
                    if let Some(symbol) = symbol {
                        self.conformance_owners.push(symbol.raw());
                        // An alias can project away a provider application before the
                        // conformance body is checked, even for a forward reference.
                        if conformance.alias.is_some() && !conformance.type_parameters.is_empty() {
                            let saved_lifetimes =
                                self.push_lifetimes(&conformance.lifetime_parameters);
                            let saved_generics = self
                                .push_generic_parameters(symbol.raw(), conformance.type_parameters);
                            self.active_generic_params.truncate(saved_generics);
                            self.active_lifetimes.truncate(saved_lifetimes);
                        }
                    }
                }
                Item::Capability(_) | Item::Domain(_) => {
                    if let Some(symbol) = symbol {
                        let nominal_type = self.typed.type_pool.intern_data(symbol.raw());
                        self.bind_symbol_type(symbol, nominal_type);
                        if let Some(item_slot) = self.dense_index.item_slot(item_handle) {
                            let _ = self.typed.bind_item_type(item_slot, nominal_type);
                        }
                    }
                }
                Item::Machine(machine) => {
                    if let Some(symbol) = symbol {
                        self.owner_lifetime_counts
                            .insert(symbol.raw(), machine.lifetime_parameters.len() as u32);
                    }
                }
                Item::Const(constant) if needed.is_none() => {
                    if let Some(symbol) = symbol {
                        self.const_symbols[symbol.zero_based_index()] = true;
                        if !constant.type_reference.is_valid() {
                            self.inferred_constants.push((symbol, item_handle, false));
                        }
                        self.const_values_by_symbol[symbol.zero_based_index()] =
                            self.eval_const_u64(constant.value(), 0);
                    }
                }
                Item::Const(_) | Item::Measure(_) | Item::Package(_) | Item::Use(_) => {}
            }
        }
    }

    pub(super) fn type_declarations(&mut self) {
        self.register_declaration_types(None);
        for &(symbol, effect) in &self.resolved.assembly_effects {
            use symbol_resolved_trees::side_table::AssemblyEffect;
            let pool = &mut self.typed.type_pool;
            let arguments = match effect {
                AssemblyEffect::PortWritten => [TypeId::U16, TypeId::U8],
                AssemblyEffect::ModelSpecificWritten => [TypeId::U32, TypeId::U64],
                AssemblyEffect::AtomicReleaseWritten { cell, value } => {
                    let mut parameter =
                        |param_symbol: SymbolId, param_name: &str, param_index: u32| {
                            self.generic_params.push(GenericParamEntry {
                                owner_symbol: symbol.raw(),
                                param_index,
                                param_name: param_name.to_owned(),
                                param_symbol: Some(param_symbol),
                                is_const: false,
                                is_value_param: false,
                                public_index: Some(param_index),
                                const_type: None,
                            });
                            pool.intern(TypeKind::GenericParam, param_symbol.raw(), param_index, 0)
                        };
                    let cell = parameter(cell, "Cell", 0);
                    let value = parameter(value, "Value", 1);
                    [pool.intern_reference(cell, REFERENCE_ACCESS_SHARED), value]
                }
            };
            let signature = pool.intern_machine(&arguments, TypeId::BOOL);
            self.bind_symbol_type(symbol, signature);
        }
        // Fixed-point passes over constants so multi-hop derived constants
        // (`const A = 16; const B = A * 2; const C = (B as u64) * 3;`) fold across files.
        let mut unresolved_consts: Vec<(ItemHandle, SymbolId)> = self
            .ast
            .roots
            .items
            .iter()
            .copied()
            .filter_map(|item_handle| {
                if let Item::Const(_) = self.ast.items.item(item_handle)
                    && let Some(symbol) = self.resolved.item_symbol(self.dense_index, item_handle)
                    && self.const_value_for_symbol(symbol).is_none()
                {
                    Some((item_handle, symbol))
                } else {
                    None
                }
            })
            .collect();
        for _ in 0..8 {
            if unresolved_consts.is_empty() {
                break;
            }
            let mut made_progress = false;
            unresolved_consts.retain(|&(item_handle, symbol)| {
                if let Item::Const(constant) = self.ast.items.item(item_handle)
                    && let Some(value) = self.eval_const_u64(constant.value(), 0)
                {
                    self.const_values_by_symbol[symbol.zero_based_index()] = Some(value);
                    made_progress = true;
                    return false;
                }
                true
            });
            if !made_progress {
                break;
            }
        }
        // Pass 1.5: lower all type aliases first so cross-file generic aliases
        // (e.g. `CLayout<Record>`, `Chosen<u64>`, `CompactFieldMeasure<Payload>`) have their
        // generic parameters and expanded types registered before any machine/data uses them.
        for &item_handle in &self.ast.roots.items {
            match self.ast.items.item(item_handle) {
                Item::TypeAlias(alias) => {
                    let symbol = self.resolved.item_symbol(self.dense_index, item_handle);
                    let item_slot = self.dense_index.item_slot(item_handle);
                    self.type_alias_declaration(alias, symbol, item_slot);
                }
                Item::Conformance(conformance) if conformance.alias.is_some() => {
                    // Pre-register named conformance descriptor types (e.g. `InitSlot` in
                    // `Build::bind(builder, InitSlot, plugin_init)`) before machine bodies type.
                    if let Some(conf_symbol) =
                        self.resolved.item_symbol(self.dense_index, item_handle)
                        && self.symbol_type(conf_symbol).is_none()
                    {
                        let descriptor_ty = self.typed.type_pool.intern_data(conf_symbol.raw());
                        self.bind_symbol_type(conf_symbol, descriptor_ty);
                    }
                }
                Item::Capability(_)
                | Item::Conformance(_)
                | Item::Const(_)
                | Item::Data(_)
                | Item::Domain(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Use(_)
                | Item::Machine(_)
                | Item::Trait(_) => {}
            }
        }

        // Refresh any const generic parameter types registered during Pass 1 that referenced
        // a generic `Item::TypeAlias` before Pass 1.5 lowered its expansion (e.g. `TaskWorker<A, R>`).
        let pending_alias_expansions: Vec<(usize, u32, Vec<u32>)> = self
            .generic_params
            .iter()
            .enumerate()
            .filter_map(|(idx, entry)| {
                let const_ty = entry.const_type?;
                let row = self.typed.type_pool.row(const_ty)?;
                if row.kind == TypeKind::GenericInstance
                    && self.find_alias(row.data_first).is_some()
                {
                    let args = self
                        .typed
                        .type_pool
                        .arguments_slice(row.data_second, row.data_third)
                        .to_vec();
                    Some((idx, row.data_first, args))
                } else {
                    None
                }
            })
            .collect();
        for (idx, alias_sym, args) in pending_alias_expansions {
            if let Some(expanded) =
                self.resolve_applied_alias_type(alias_sym, &args, SourceSpan::default())
            {
                self.generic_params[idx].const_type = Some(expanded);
            }
        }

        // A mathematical definition reached only through another definition
        // has no direct machine call to establish its const parameter types.
        for &(symbol, handle) in &self.resolved.mathematical_definitions {
            let definition = self.ast.root_mathematical_definition(handle);
            let saved = self.push_generic_parameters(symbol.raw(), definition.type_parameters);
            self.active_generic_params.truncate(saved);
        }

        // Second pass: lower full signatures for data fields/variants, traits,
        // capabilities, domains, propositions, measures, constants, and machines.
        for &item_handle in &self.ast.roots.items {
            let symbol = self.resolved.item_symbol(self.dense_index, item_handle);
            let item_slot = self.dense_index.item_slot(item_handle);
            match self.ast.items.item(item_handle) {
                Item::TypeAlias(_) => {}
                Item::Data(data) => self.type_data_declaration(data, symbol),
                Item::Const(constant) => self.type_const_declaration(constant, symbol, item_slot),
                Item::Trait(trait_def) => {
                    self.type_trait_declaration(item_handle, trait_def, symbol)
                }
                Item::Capability(capability) => self.type_capability_declaration(capability),
                Item::Domain(domain) => self.type_domain_declaration(domain, symbol),
                Item::Measure(measure) => self.type_measure_declaration(measure, symbol, item_slot),
                Item::Conformance(_) | Item::Package(_) | Item::Use(_) | Item::Machine(_) => {}
            }
        }
        // An applied callback names a trait member even when the trait follows the machine.
        let mut parallel_decl_machines: Vec<(&'input Machine, Option<SymbolId>, Option<u32>)> =
            Vec::new();
        let mut serial_decl_machines: Vec<(&'input Machine, Option<SymbolId>, Option<u32>)> =
            Vec::new();
        for &item_handle in &self.ast.roots.items {
            if let Item::Machine(machine) = self.ast.items.item(item_handle) {
                let symbol = self.resolved.item_symbol(self.dense_index, item_handle);
                let item_slot = self.dense_index.item_slot(item_handle);
                if symbol
                    .and_then(|machine_symbol| self.resolved.attached_owner(machine_symbol))
                    .is_some()
                {
                    serial_decl_machines.push((machine, symbol, item_slot));
                } else {
                    parallel_decl_machines.push((machine, symbol, item_slot));
                }
            }
        }
        if worker_budget::current_workers() > 1 && parallel_decl_machines.len() >= 64 {
            self.type_machine_declarations_parallel(&parallel_decl_machines);
        } else {
            for (machine, symbol, item_slot) in parallel_decl_machines {
                self.type_machine_declaration(machine, symbol, item_slot);
            }
        }
        for (machine, symbol, item_slot) in serial_decl_machines {
            self.type_machine_declaration(machine, symbol, item_slot);
        }
        // Third pass: check conformances after all traits, data, and machines are registered
        // so forward-declared traits (e.g. `IssuedBy satisfies AccessPolicy` before `trait AccessPolicy`)
        // resolve against their own file's trait schema.
        for &item_handle in &self.ast.roots.items {
            if let Item::Conformance(conformance) = self.ast.items.item(item_handle) {
                let symbol = self.resolved.item_symbol(self.dense_index, item_handle);
                self.type_conformance_declaration(conformance, symbol);
            }
        }
        if let Some(applications) = self.pending_data_implementations.take() {
            for (required, supplied, span) in applications {
                self.check_data_implementation(required, supplied, span);
            }
        }
        let pending = std::mem::take(&mut self.pending_operational_refinement_checks);
        for (supplied, required, span) in pending {
            self.check_operational_refinements(supplied, required, span);
        }
        let pending_selections = std::mem::take(&mut self.pending_selection_checks);
        for (source_conf, required_trait, required_args, span) in pending_selections {
            let source_key = self
                .conformance_keys
                .iter()
                .find(|key| key.alias_symbol == Some(source_conf))
                .cloned();
            if let Some(source_key) = source_key {
                let trait_ok = SymbolId::new(source_key.trait_symbol).is_some_and(|src_trait| {
                    self.trait_inherits_or_equals(src_trait, required_trait)
                });
                let args_ok = if source_key.trait_symbol == required_trait.raw() {
                    source_key.argument_types.len() == required_args.len()
                        && required_args
                            .iter()
                            .zip(source_key.argument_types.iter())
                            .all(|(&req, &src)| self.const_arguments_compatible(req, src))
                } else {
                    trait_ok
                };
                if !trait_ok || !args_ok {
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        span,
                        None,
                        None,
                        "selected conformance member does not satisfy this requirement application"
                            .to_owned(),
                    );
                }
            }
        }
        self.check_boundary_retained_custody();
    }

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

    fn check_type_alias_const_arguments(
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
        for expr_handle in const_expressions {
            self.check_const_expression_in_type_alias(alias, alias_symbol, expr_handle);
        }
    }

    fn collect_type_ref_const_expressions(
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
            Item::Capability(_)
            | Item::Conformance(_)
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

    fn machine_has_requires_contract(&self, machine: &syntax_trees::item::Machine) -> bool {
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

    fn expression_references_active_generic_param(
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
                                param.owner_symbol == alias_symbol.raw() && param.param_name == name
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

    fn type_ref_references_active_generic_param(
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

    fn check_const_expression_in_type_alias(
        &mut self,
        alias: &'input TypeAliasDefinition,
        alias_symbol: SymbolId,
        handle: ExpressionHandle,
    ) {
        if !handle.is_valid() {
            return;
        }
        let expr_span = self.ast.expressions.source_span(handle);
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
                        expr_span,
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
                            expr_span,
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
                            expr_span,
                            None,
                            None,
                            format!(
                                "called machine `{machine_name}` in a type alias has an unproved precondition"
                            ),
                        );
                    }
                }
                let static_args = call.machine_arguments.clone();
                for arg in &static_args {
                    if alias.is_public {
                        let arg_sym = self
                            .resolved
                            .static_argument_symbol(self.dense_index, arg)
                            .or_else(|| {
                                arg.type_reference.is_valid().then(|| {
                                    self.resolved
                                        .type_symbol(self.dense_index, arg.type_reference)
                                })?
                            });
                        if let Some(sym) = arg_sym
                            && let Some(machine) = self.find_machine_for_symbol(sym)
                            && !machine.is_public
                        {
                            let machine_name = machine.name.as_str(self.ast);
                            self.record_diagnostic(
                                TypeRefusalKind::ContractMismatch,
                                expr_span,
                                None,
                                None,
                                format!(
                                    "a public interface cannot select a private machine `{machine_name}`"
                                ),
                            );
                        }
                    }
                    if arg.type_reference.is_valid()
                        && let TypeReferenceNode::ConstExpression(inner_expr) =
                            *self.ast.type_references.type_reference(arg.type_reference)
                    {
                        self.check_const_expression_in_type_alias(alias, alias_symbol, inner_expr);
                    }
                }
                let call_args: Vec<_> = self
                    .ast
                    .expressions
                    .expression_handles(call.arguments)
                    .to_vec();
                for arg in call_args {
                    self.check_const_expression_in_type_alias(alias, alias_symbol, arg);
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
            | TypeKind::Slice => Some(Multiplicity::Unrestricted),
            TypeKind::Reference => {
                if row.data_second == REFERENCE_ACCESS_MUTABLE {
                    Some(Multiplicity::Affine)
                } else {
                    Some(Multiplicity::Unrestricted)
                }
            }
            TypeKind::Array => {
                let elem = TypeId::new(row.data_first)?;
                self.type_multiplicity(elem, depth + 1)
            }
            TypeKind::Data | TypeKind::GenericInstance => {
                let symbol_raw = row.data_first;
                let data_def = self.data_definition_by_symbol(SymbolId::new(symbol_raw)?)?;
                Some(data_def.properties.multiplicity)
            }
            TypeKind::GenericParam | TypeKind::Tuple => None,
        }
    }

    pub(super) fn is_erased_data_type(&self, ty: TypeId) -> bool {
        let Some(row) = self.typed.type_pool.row(ty) else {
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
            | TypeKind::ConstInteger => false,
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
                message.push_str(&format!(" in the alias expansion of `{name}`"));
            }
        }
        self.active_generic_params.truncate(saved_generics);
        lowered
    }

    pub(super) fn resolve_applied_alias_type(
        &mut self,
        owner_symbol_id: u32,
        lowered_args: &[u32],
        span: SourceSpan,
    ) -> Option<TypeId> {
        if let Some(Item::TypeAlias(alias)) =
            SymbolId::new(owner_symbol_id).and_then(|sym| self.root_declaration(sym))
        {
            let params = self.ast.items.type_parameters(alias.type_parameters);
            for (ordinal, &arg_raw) in lowered_args.iter().enumerate() {
                if let Some(param) = params.get(ordinal)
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
            generic_bindings_for_owner(&self.generic_params, owner_symbol_id, lowered_args);
        let bounds = self.implementation_bounds(owner_symbol_id, lowered_args);
        self.check_implementation_bounds(bounds, &bindings, span);

        let const_bindings: Vec<(SymbolId, u64)> = self
            .generic_params
            .for_owner(owner_symbol_id)
            .filter(|entry| entry.is_const)
            .filter_map(|entry| {
                let arg_raw = *lowered_args.get(entry.param_index as usize)?;
                let arg_ty = TypeId::new(arg_raw)?;
                let value = self.typed.type_pool.const_u64_value(arg_ty)?;
                Some((entry.param_symbol?, value))
            })
            .collect();
        if !const_bindings.is_empty() {
            let saved_const_params =
                std::mem::replace(&mut self.active_const_param_values, const_bindings);
            let expanded = self.lower_alias_expansion_uncached(owner_symbol_id, span);
            self.active_const_param_values = saved_const_params;
            return expanded.map(|ty| self.substitute_alias_arguments(ty, &bindings, span));
        }
        let expanded = self.resolve_alias_type(owner_symbol_id, span)?;
        let has_symbolic_const_arg = self
            .generic_params
            .iter()
            .filter(|entry| entry.owner_symbol == owner_symbol_id && entry.is_const)
            .any(|entry| {
                lowered_args
                    .get(entry.param_index as usize)
                    .and_then(|&raw| TypeId::new(raw))
                    .is_some_and(|arg_ty| self.typed.type_pool.const_u64_value(arg_ty).is_none())
            });
        if has_symbolic_const_arg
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
                    .intern_generic_instance(owner_symbol_id, lowered_args),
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

    fn type_contains_unbound_generic_param(&self, type_id: TypeId, depth: u8) -> bool {
        if depth > 12 {
            return false;
        }
        let Some(row) = self.typed.type_pool.row(type_id) else {
            return false;
        };
        match row.kind {
            TypeKind::GenericParam | TypeKind::Data => {
                let is_existential_witness =
                    self.generic_params.is_witness_or_synthetic(row.data_first)
                        || self.ast.roots.items.iter().any(|&item| {
                            let Item::Data(data) = self.ast.items.item(item) else {
                                return false;
                            };
                            let owner_raw = self
                                .resolved
                                .item_symbol(self.dense_index, item)
                                .map_or(0, SymbolId::raw);
                            self.ast
                                .items
                                .type_parameters(data.type_parameters)
                                .iter()
                                .enumerate()
                                .any(|(idx, param)| {
                                    matches!(
                                        param.kind,
                                        syntax_trees::item::TypeParameterKind::SomeType
                                            | syntax_trees::item::TypeParameterKind::Implementation
                                    ) && (self
                                        .resolved
                                        .parameter_symbol(param.name.source_span())
                                        .is_some_and(|sym| sym.raw() == row.data_first)
                                        || (owner_raw != 0
                                            && ((owner_raw
                                                .wrapping_mul(1024)
                                                .wrapping_add(idx as u32 + 1)
                                                | 0x4000_0000)
                                                == row.data_first)))
                                })
                        });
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
            TypeKind::Reference | TypeKind::Slice | TypeKind::Array => TypeId::new(row.data_first)
                .is_some_and(|inner| self.type_contains_unbound_generic_param(inner, depth + 1)),
            TypeKind::GenericInstance | TypeKind::Tuple => {
                let args: Vec<u32> = self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third)
                    .to_vec();
                args.into_iter().any(|arg| {
                    TypeId::new(arg)
                        .is_some_and(|t| self.type_contains_unbound_generic_param(t, depth + 1))
                })
            }
            TypeKind::Machine => {
                let params: Vec<u32> = self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_first, row.data_second)
                    .to_vec();
                let in_params = params.into_iter().any(|p| {
                    TypeId::new(p)
                        .is_some_and(|t| self.type_contains_unbound_generic_param(t, depth + 1))
                });
                let in_ret = TypeId::new(row.data_third)
                    .is_some_and(|t| self.type_contains_unbound_generic_param(t, depth + 1));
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
                let mut expanded_args: Option<Vec<u32>> = None;
                for offset in 0..count {
                    let raw = self.typed.type_pool.arguments[start + offset];
                    let next_raw = if let Some(arg_ty) = TypeId::new(raw) {
                        let next = self.expand_alias_instances_in_type(arg_ty, span, depth + 1);
                        if next != arg_ty {
                            changed = true;
                        }
                        next.raw()
                    } else {
                        raw
                    };
                    if let Some(args) = expanded_args.as_mut() {
                        args.push(next_raw);
                    } else if next_raw != raw {
                        let mut args = Vec::with_capacity(count);
                        args.extend_from_slice(
                            &self.typed.type_pool.arguments[start..start + offset],
                        );
                        args.push(next_raw);
                        expanded_args = Some(args);
                    }
                }
                if self.find_alias(owner).is_some() {
                    if let Some(args) = expanded_args {
                        return self
                            .resolve_applied_alias_type(owner, &args, span)
                            .unwrap_or(type_id);
                    }
                    let args = self.typed.type_pool.arguments[start..start + count].to_vec();
                    return self
                        .resolve_applied_alias_type(owner, &args, span)
                        .unwrap_or(type_id);
                }
                if changed && let Some(args) = expanded_args {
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
                    let raw = self.typed.type_pool.arguments[start + offset];
                    let elem = TypeId::new(raw).unwrap_or(TypeId::UNIT);
                    let next = self.expand_alias_instances_in_type(elem, span, depth + 1);
                    if let Some(elements) = next_elements.as_mut() {
                        elements.push(next);
                    } else if next != elem {
                        let mut elements = Vec::with_capacity(count);
                        elements.extend(
                            self.typed.type_pool.arguments[start..start + offset]
                                .iter()
                                .map(|&r| TypeId::new(r).unwrap_or(TypeId::UNIT)),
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
            && self.typed.type_pool.kind(substituted) != Some(TypeKind::GenericInstance)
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

    fn lower_mathematical_field_type(
        &mut self,
        handle: syntax_trees::item::MathematicalTypeHandle,
        span: SourceSpan,
    ) -> Option<TypeId> {
        use syntax_trees::item::MathematicalTypeNode;
        let mut params = Vec::new();
        let mut current = handle;
        let mut depth = 0usize;
        while depth < 64 {
            depth += 1;
            match self.ast.items.mathematical_type(current) {
                MathematicalTypeNode::Arrow {
                    domain, codomain, ..
                } => {
                    let param_ty = match self.ast.items.mathematical_type(*domain) {
                        MathematicalTypeNode::Ordinary(type_ref) => self
                            .lower_type_reference(*type_ref, span)
                            .unwrap_or(TypeId::UNIT),
                        MathematicalTypeNode::Arrow { .. }
                        | MathematicalTypeNode::Application { .. } => TypeId::UNIT,
                    };
                    params.push(param_ty);
                    current = *codomain;
                }
                MathematicalTypeNode::Ordinary(type_ref) => {
                    let ret = self.lower_type_reference(*type_ref, span)?;
                    return if params.is_empty() {
                        Some(ret)
                    } else {
                        Some(self.typed.type_pool.intern_machine(&params, ret))
                    };
                }
                MathematicalTypeNode::Application { .. } => {
                    return if params.is_empty() {
                        Some(TypeId::UNIT)
                    } else {
                        Some(self.typed.type_pool.intern_machine(&params, TypeId::UNIT))
                    };
                }
            }
        }
        Some(TypeId::UNIT)
    }

    pub(super) fn type_data_declaration(
        &mut self,
        data: &'input DataDefinition,
        symbol: Option<SymbolId>,
    ) {
        let Some(owner_symbol) = symbol else {
            return;
        };
        let saved_lifetimes = self.push_lifetimes(&data.lifetime_parameters);
        let saved_generics = self.push_generic_parameters(owner_symbol.raw(), data.type_parameters);
        if let Some(quotient) = &data.quotient {
            let _ = self.lower_type_reference(quotient.carrier, data.name.source_span());
        }
        let mut field_index: u32 = 0;
        for member in self.ast.items.data_members(data.members) {
            match member {
                DataMember::Field(field) => {
                    let lowered_field = if let Some(math_type) = field.mathematical_type {
                        self.lower_mathematical_field_type(math_type, field.name.source_span())
                    } else {
                        self.lower_type_reference(field.type_reference, field.name.source_span())
                    };
                    if let Some(field_type) = lowered_field {
                        if data.properties.erased
                            && field.relevance != language_core::BindingRelevance::Erased
                            && field.mathematical_type.is_none()
                            && !self.is_erased_data_type(field_type)
                        {
                            self.record_diagnostic(
                                TypeRefusalKind::ContractMismatch,
                                field.name.source_span(),
                                None,
                                Some(field_type),
                                "an `[erased]` data declaration cannot contain runtime fields"
                                    .to_owned(),
                            );
                        }
                        let field_name = field.name.as_str(self.ast);
                        // Witness fields (`State: |proof|::Type<0>`) need a parameter slot that never collides
                        // with declared type parameters, so we offset them by 1000 and expose `State` to sibling fields.
                        if self.typed.type_pool.row(field_type).is_some_and(|row| {
                            row.kind == TypeKind::GenericInstance
                                && self.resolved.intrinsic(row.data_first)
                                    == Some(IntrinsicDeclaration::TypeWitness)
                        }) {
                            let witness_index = 1000 + field_index;
                            self.generic_params.push(GenericParamEntry {
                                owner_symbol: owner_symbol.raw(),
                                param_index: witness_index,
                                param_symbol: None,
                                param_name: field_name.to_owned(),
                                is_const: false,
                                is_value_param: false,
                                public_index: Some(witness_index),
                                const_type: None,
                            });
                            self.active_generic_params.push(ActiveGenericParam {
                                param_symbol: None,
                                owner_symbol: owner_symbol.raw(),
                                param_index: witness_index,
                                param_name: field_name.to_owned(),
                                is_const: false,
                                const_type: None,
                            });
                        } else if self
                            .typed
                            .type_pool
                            .row(field_type)
                            .is_some_and(|row| matches!(row.kind, TypeKind::Int | TypeKind::Bool))
                        {
                            // Expose earlier sibling scalar/address fields in scope so later
                            // value-indexed fields (e.g. `region [erased]: Region<..., base, length>`)
                            // can validate sibling value arguments against their declared types.
                            self.active_generic_params.push(ActiveGenericParam {
                                param_symbol: None,
                                owner_symbol: owner_symbol.raw(),
                                param_index: 2000 + field_index,
                                param_name: field_name.to_owned(),
                                is_const: true,
                                const_type: Some(field_type),
                            });
                        }
                        self.record_data_field(DataFieldEntry {
                            owner_symbol: owner_symbol.raw(),
                            field_index,
                            field_name,
                            field_type,
                            field_type_ref: field.type_reference,
                            is_mathematical_evidence: field.mathematical_type.is_some(),
                        });
                    }
                    field_index = field_index.saturating_add(1);
                }
                DataMember::Variant(variant) => {
                    let variant_name = variant.name.as_str(self.ast);
                    let mut payload_fields = Vec::new();
                    for (payload_index, payload_field) in self
                        .ast
                        .items
                        .data_payload_fields(variant.payload)
                        .iter()
                        .enumerate()
                    {
                        let field_type = self
                            .lower_type_reference(
                                payload_field.type_reference,
                                payload_field.name.source_span(),
                            )
                            .unwrap_or(TypeId::UNIT);
                        if data.properties.erased
                            && payload_field.relevance != language_core::BindingRelevance::Erased
                            && !self.is_erased_data_type(field_type)
                        {
                            self.record_diagnostic(
                                TypeRefusalKind::ContractMismatch,
                                payload_field.name.source_span(),
                                None,
                                Some(field_type),
                                "an `[erased]` data declaration cannot contain runtime variant fields"
                                    .to_owned(),
                            );
                        }
                        payload_fields.push(VariantPayloadField {
                            field_type_ref: payload_field.type_reference,
                            field_index: payload_index as u32,
                            field_name: payload_field.name.as_str(self.ast),
                            field_type,
                        });
                    }
                    let variant_index = self.data_variants.len();
                    let ordinal = self
                        .data_variant_counts
                        .get(owner_symbol.raw())
                        .copied()
                        .unwrap_or(0);
                    self.data_variant_counts
                        .insert(owner_symbol.raw(), ordinal + 1);
                    if !self
                        .data_variant_by_name
                        .contains_key(owner_symbol.raw(), variant_name)
                    {
                        self.data_variant_by_name.insert(
                            owner_symbol.raw(),
                            variant_name,
                            variant_index,
                        );
                    }
                    self.data_variant_by_ordinal
                        .insert((owner_symbol.raw(), ordinal), variant_index);
                    self.data_variants.push(DataVariantEntry {
                        owner_symbol: owner_symbol.raw(),
                        variant_name,
                        fields: payload_fields,
                    });
                }
                DataMember::Retired(_) => {}
            }
        }
        for fact in self.ast.items.proof_facts(data.requires_facts) {
            if let ProofFact::Expression(expr) = fact {
                self.collect_case_type_equations_from_expression(owner_symbol.raw(), *expr, 0);
            }
        }
        self.active_generic_params.truncate(saved_generics);
        self.active_lifetimes.truncate(saved_lifetimes);
    }

    pub(super) fn type_trait_declaration(
        &mut self,
        declaration: ItemHandle,
        trait_def: &'input TraitDefinition,
        symbol: Option<SymbolId>,
    ) {
        let owner_sym = symbol.map_or(0, SymbolId::raw);
        let saved_lifetimes = self.push_lifetimes(&trait_def.lifetime_parameters);
        let saved_generics = self.push_generic_parameters(owner_sym, trait_def.type_parameters);
        let mut parent_traits = Vec::new();
        let mut parent_applications = Vec::new();
        for &parent in self
            .ast
            .type_references
            .type_reference_handles(trait_def.parents)
        {
            if let Some(owner) = self.resolved.type_symbol(self.dense_index, parent) {
                parent_traits.push(owner.raw());
            }
            if let Some(application) =
                self.lower_type_reference(parent, trait_def.name.source_span())
            {
                parent_applications.push(application);
            }
        }
        let mut refined_application = None;
        let mut refines = None;
        if let Some(refined) = trait_def.refines {
            if let Some(owner) = self.resolved.type_symbol(self.dense_index, refined) {
                refines = Some(owner.raw());
            }
            refined_application = self.lower_type_reference(refined, trait_def.name.source_span());
        }
        for (trait_field_index, field) in self
            .ast
            .items
            .trait_fields(trait_def.fields)
            .iter()
            .enumerate()
        {
            let lowered_field = if let Some(math_type) = field.mathematical_type {
                self.lower_mathematical_field_type(math_type, field.name.source_span())
            } else {
                self.lower_type_reference(field.type_reference, field.name.source_span())
            };
            if let Some(field_type) = lowered_field {
                self.record_data_field(DataFieldEntry {
                    owner_symbol: owner_sym,
                    field_index: trait_field_index as u32,
                    field_name: field.name.as_str(self.ast),
                    field_type,
                    field_type_ref: field.type_reference,
                    is_mathematical_evidence: field.mathematical_type.is_some(),
                });
            }
        }
        let mut methods = Vec::new();
        for &sig_handle in self.ast.items.state_signatures(trait_def.machines) {
            let sig = self.ast.items.state_signature(sig_handle);
            let (sig_type, method_generic_owner) =
                self.lower_state_signature_type_with_owner(sig, sig.name.source_span());
            let parameter_domains = self
                .ast
                .items
                .state_parameters(sig.parameters)
                .iter()
                .map(|&param_handle| {
                    let param = self.ast.items.state_parameter(param_handle);
                    self.binding_domain(param.type_reference)
                })
                .collect();
            methods.push(TraitMethodEntry {
                id: typed_trees::side_table::TraitMethodId {
                    trait_symbol: owner_sym,
                    signature_index: u32::try_from(methods.len()).expect("signature index"),
                },
                name: sig.name.as_str(self.ast).to_owned(),
                signature_handle: sig_handle,
                signature_type: sig_type,
                method_generic_owner,
                parameter_domains,
                has_default: sig.default_body.is_some(),
                effects: MethodEffects {
                    blocks: sig.block_modality,
                    suspends: sig.suspend_modality,
                },
            });
        }
        let mut const_param_trait_requirements = Vec::new();
        for (index, param) in self
            .ast
            .items
            .type_parameters(trait_def.type_parameters)
            .iter()
            .enumerate()
        {
            if let TypeParameterKind::Const { type_reference } = param.kind
                && type_reference.is_valid()
                && let Some(owner) = self.resolved.type_symbol(self.dense_index, type_reference)
            {
                const_param_trait_requirements.push((index as u32, owner));
            }
        }
        if let Some(owner) = symbol {
            self.typed
                .qualifications
                .bind_trait(typed_trees::side_table::TraitRelations {
                    symbol: owner.raw(),
                    parents: parent_traits,
                    refines,
                    is_refinement: trait_def.refines.is_some()
                        || !trait_def.refinement_clauses.is_empty(),
                });
        }
        let schema_index = self.trait_schemas.len();
        self.trait_schema_by_symbol.insert(owner_sym, schema_index);
        self.trait_schemas.push(TraitSchemaEntry {
            symbol_id: owner_sym,
            name: trait_def.name.as_str(self.ast).to_owned(),
            type_param_count: self
                .ast
                .items
                .type_parameters(trait_def.type_parameters)
                .len() as u32,
            lifetime_param_count: trait_def.lifetime_parameters.len() as u32,
            declaration,
            parent_applications,
            refined_application,
            const_param_trait_requirements,
            methods,
        });
        self.active_generic_params.truncate(saved_generics);
        self.active_lifetimes.truncate(saved_lifetimes);
    }

    pub(super) fn type_capability_declaration(&mut self, capability: &CapabilityDefinition) {
        for member in self.ast.items.capability_members(capability.members) {
            match member {
                CapabilityMember::Field(field) => {
                    let _ =
                        self.lower_type_reference(field.type_reference, field.name.source_span());
                }
                CapabilityMember::State(state) => {
                    let _ = self.lower_state_signature_type(
                        &state.signature,
                        state.signature.name.source_span(),
                    );
                }
            }
        }
    }

    pub(super) fn type_domain_declaration(
        &mut self,
        domain: &DomainDefinition,
        symbol: Option<SymbolId>,
    ) {
        let owner_sym = symbol.map_or(0, SymbolId::raw);
        let saved_generics = self.push_generic_parameters(owner_sym, domain.type_parameters);
        if domain.target_type.is_valid()
            && let Some(carrier_ty) =
                self.lower_type_reference(domain.target_type, domain.name.source_span())
            && owner_sym != 0
            && !self.is_generic_parameter_type(carrier_ty)
        {
            self.domain_carrier_types.insert(owner_sym, carrier_ty);
        }
        let index_handles = self
            .ast
            .type_references
            .type_reference_handles(domain.index_arguments);
        let mut index_param_syms = Vec::with_capacity(index_handles.len());
        for &arg in index_handles {
            let lowered = self.lower_type_reference(arg, domain.name.source_span());
            let param_sym = lowered.and_then(|ty| {
                let row = self.typed.type_pool.row(ty)?;
                (row.kind == TypeKind::GenericParam).then_some(row.data_first)
            });
            index_param_syms.push(param_sym);
        }
        if owner_sym != 0 && !index_param_syms.is_empty() {
            self.domain_index_param_symbols
                .insert(owner_sym, index_param_syms);
        }
        if let Some(domain_sym) = symbol {
            for fact in self.ast.items.proof_facts(domain.facts) {
                if let ProofFact::Expression(expr) = fact {
                    self.collect_case_type_equations_from_expression(domain_sym.raw(), *expr, 0);
                }
            }
        }
        self.active_generic_params.truncate(saved_generics);
    }

    pub(super) fn type_measure_declaration(
        &mut self,
        measure: &MeasureDefinition,
        symbol: Option<SymbolId>,
        item_slot: Option<u32>,
    ) {
        let mut param_types = Vec::new();
        if measure.parameter.is_valid() {
            let param = self.ast.items.state_parameter(measure.parameter);
            let param_ty = self
                .lower_type_reference(param.type_reference, param.name.source_span())
                .unwrap_or(TypeId::UNIT);
            param_types.push(param_ty);
        }
        let return_ty = self
            .lower_type_reference(measure.return_type, SourceSpan::default())
            .unwrap_or(TypeId::UNIT);
        let measure_ty = self.typed.type_pool.intern_machine(&param_types, return_ty);
        if let Some(measure_sym) = symbol {
            self.bind_symbol_type(measure_sym, measure_ty);
        }
        if let Some(slot) = item_slot {
            let _ = self.typed.bind_item_type(slot, measure_ty);
        }
    }

    pub(super) fn check_termination_promise(
        &mut self,
        requirement: syntax_trees::item::StateSignatureHandle,
        machine: &Machine,
    ) {
        if self
            .ast
            .items
            .state_signature(requirement)
            .terminates_guarantee
            && !machine.terminates_guarantee
        {
            self.record_diagnostic(
                TypeRefusalKind::ContractMismatch,
                machine.name.source_span(),
                None,
                None,
                "termination promise invokes a callable without a termination guarantee".to_owned(),
            );
        }
    }

    fn types_match_modulo_method_generics(
        &self,
        expected: TypeId,
        actual: TypeId,
        expected_owner: u32,
        actual_owner: u32,
        depth: usize,
    ) -> bool {
        if depth > 24 {
            return false;
        }
        let Some(e_row) = self.typed.type_pool.row(expected) else {
            return false;
        };
        let Some(a_row) = self.typed.type_pool.row(actual) else {
            return false;
        };
        if e_row.kind == TypeKind::GenericParam && a_row.kind == TypeKind::GenericParam {
            let is_owned_gp = |sym_raw: u32, owner: u32| -> bool {
                sym_raw == owner || self.generic_params.is_owner_param_symbol(owner, sym_raw)
            };
            if is_owned_gp(e_row.data_first, expected_owner)
                && is_owned_gp(a_row.data_first, actual_owner)
            {
                return e_row.data_second == a_row.data_second;
            }
            return e_row.data_first == a_row.data_first && e_row.data_second == a_row.data_second;
        }
        if expected == actual {
            return true;
        }
        if e_row.kind != a_row.kind {
            return false;
        }
        match e_row.kind {
            TypeKind::Machine => {
                if e_row.data_second != a_row.data_second {
                    return false;
                }
                let Some(e_ret) = TypeId::new(e_row.data_third) else {
                    return false;
                };
                let Some(a_ret) = TypeId::new(a_row.data_third) else {
                    return false;
                };
                if !self.types_match_modulo_method_generics(
                    e_ret,
                    a_ret,
                    expected_owner,
                    actual_owner,
                    depth + 1,
                ) {
                    return false;
                }
                let e_params = self
                    .typed
                    .type_pool
                    .arguments_slice(e_row.data_first, e_row.data_second);
                let a_params = self
                    .typed
                    .type_pool
                    .arguments_slice(a_row.data_first, a_row.data_second);
                e_params.iter().zip(a_params.iter()).all(|(&ep, &ap)| {
                    TypeId::new(ep)
                        .zip(TypeId::new(ap))
                        .is_some_and(|(et, at)| {
                            self.types_match_modulo_method_generics(
                                et,
                                at,
                                expected_owner,
                                actual_owner,
                                depth + 1,
                            )
                        })
                })
            }
            TypeKind::Reference => {
                e_row.data_second == a_row.data_second
                    && TypeId::new(e_row.data_first)
                        .zip(TypeId::new(a_row.data_first))
                        .is_some_and(|(et, at)| {
                            self.types_match_modulo_method_generics(
                                et,
                                at,
                                expected_owner,
                                actual_owner,
                                depth + 1,
                            )
                        })
            }
            TypeKind::Slice => TypeId::new(e_row.data_first)
                .zip(TypeId::new(a_row.data_first))
                .is_some_and(|(et, at)| {
                    self.types_match_modulo_method_generics(
                        et,
                        at,
                        expected_owner,
                        actual_owner,
                        depth + 1,
                    )
                }),
            TypeKind::Array => {
                self.typed.type_pool.array_extent(expected)
                    == self.typed.type_pool.array_extent(actual)
                    && TypeId::new(e_row.data_first)
                        .zip(TypeId::new(a_row.data_first))
                        .is_some_and(|(et, at)| {
                            self.types_match_modulo_method_generics(
                                et,
                                at,
                                expected_owner,
                                actual_owner,
                                depth + 1,
                            )
                        })
            }
            TypeKind::GenericInstance => {
                if e_row.data_first != a_row.data_first || e_row.data_third != a_row.data_third {
                    return false;
                }
                let e_args = self
                    .typed
                    .type_pool
                    .arguments_slice(e_row.data_second, e_row.data_third);
                let a_args = self
                    .typed
                    .type_pool
                    .arguments_slice(a_row.data_second, a_row.data_third);
                e_args.iter().zip(a_args.iter()).all(|(&ea, &aa)| {
                    TypeId::new(ea)
                        .zip(TypeId::new(aa))
                        .is_some_and(|(et, at)| {
                            self.types_match_modulo_method_generics(
                                et,
                                at,
                                expected_owner,
                                actual_owner,
                                depth + 1,
                            )
                        })
                })
            }
            TypeKind::Tuple => {
                if e_row.data_second != a_row.data_second {
                    return false;
                }
                let e_args = self
                    .typed
                    .type_pool
                    .arguments_slice(e_row.data_first, e_row.data_second);
                let a_args = self
                    .typed
                    .type_pool
                    .arguments_slice(a_row.data_first, a_row.data_second);
                e_args.iter().zip(a_args.iter()).all(|(&ea, &aa)| {
                    TypeId::new(ea)
                        .zip(TypeId::new(aa))
                        .is_some_and(|(et, at)| {
                            self.types_match_modulo_method_generics(
                                et,
                                at,
                                expected_owner,
                                actual_owner,
                                depth + 1,
                            )
                        })
                })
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
            | TypeKind::MathematicalSort
            | TypeKind::MathematicalInteger
            | TypeKind::PolicyInteger
            | TypeKind::ConstInteger => expected == actual,
        }
    }

    fn record_requirement(
        &mut self,
        provided: &mut Vec<typed_trees::side_table::TraitMethodId>,
        requirement: typed_trees::side_table::TraitMethodId,
        span: SourceSpan,
        name: &str,
    ) {
        if provided.contains(&requirement) {
            self.record_diagnostic(
                TypeRefusalKind::ContractMismatch,
                span,
                None,
                None,
                format!("duplicate implementation of requirement `{name}`"),
            );
        } else {
            provided.push(requirement);
        }
    }

    pub(super) fn type_conformance_declaration(
        &mut self,
        conformance: &'input ConformanceItem,
        symbol: Option<SymbolId>,
    ) {
        let conf_sym = symbol.map_or(0, SymbolId::raw);
        let saved_lifetimes = self.push_lifetimes(&conformance.lifetime_parameters);
        let saved_generics = self.push_generic_parameters(conf_sym, conformance.type_parameters);
        for lt in &conformance.trait_lifetime_arguments {
            if !self.is_lifetime_in_scope(lt.as_str(self.ast)) {
                self.record_refusal(
                    TypeRefusalKind::InvalidLifetimeArgument,
                    lt.source_span(),
                    None,
                    None,
                );
            }
        }
        let mut target_owner_symbol: Option<u32> = None;
        let mut lowered_trait_args: Vec<TypeId> = Vec::new();
        for &arg in self
            .ast
            .type_references
            .type_reference_handles(conformance.trait_arguments)
        {
            if let Some(arg_ty) =
                self.lower_type_reference(arg, conformance.trait_name.source_span())
            {
                lowered_trait_args.push(arg_ty);
                if target_owner_symbol.is_none() {
                    let carrier = self.typed.type_pool.peel_references(arg_ty);
                    if let Some(row) = self.typed.type_pool.row(carrier)
                        && matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                    {
                        target_owner_symbol = Some(row.data_first);
                    }
                }
            }
        }

        let selected_trait = symbol.and_then(|symbol| self.resolved.conformance_trait(symbol));
        let trait_schema =
            selected_trait.and_then(|selected| self.find_trait_schema(selected.raw()).cloned());
        let alias_name = conformance
            .alias
            .as_ref()
            .map(|alias| alias.as_str(self.ast).to_owned());

        let alias_symbol = alias_name.as_ref().and(symbol);
        let trait_symbol = selected_trait.map_or(0, SymbolId::raw);

        // Unnamed implementations share the trait and arguments as their key.
        // A named implementation belongs to its declaration, even if a second
        // file independently declares the same alias for the same trait.
        if self.conformance_keys.iter().any(|existing| {
            existing.trait_symbol == trait_symbol
                && existing.alias_symbol == alias_symbol
                && existing.argument_types == lowered_trait_args
        }) {
            self.record_refusal(
                TypeRefusalKind::ContractMismatch,
                conformance.trait_name.source_span(),
                None,
                None,
            );
        } else {
            let lifetimes = self.callback_lifetimes(
                conformance.lifetime_parameters.len(),
                self.ast
                    .type_references
                    .type_reference_handles(conformance.trait_arguments),
            );
            self.conformance_keys.push(ConformanceKeyEntry {
                lifetimes,
                trait_symbol,
                alias_symbol,
                argument_types: lowered_trait_args.clone(),
            });
            if let Some(alias_sym) = alias_symbol {
                let mut member_ids = Vec::new();
                for (ordinal, member) in self
                    .ast
                    .items
                    .conformance_members(conformance.members)
                    .iter()
                    .enumerate()
                {
                    match member {
                        ConformanceMember::Selection { requirement, .. } => {
                            let req_name = requirement.as_str(self.ast).to_owned();
                            let id = self
                                .resolved
                                .conformance_member_symbol(conf_sym, ordinal)
                                .and_then(|m| self.resolved.selected_machine(m))
                                .map(ConformanceMemberIdentity::Selected)
                                .unwrap_or(ConformanceMemberIdentity::OwnMember(conf_sym, ordinal));
                            member_ids.push((req_name, id));
                        }
                        ConformanceMember::TraitDefault {
                            declaring_trait,
                            requirement_ordinal,
                            machine,
                        } => {
                            member_ids.push((
                                machine.name.as_str(self.ast).to_owned(),
                                ConformanceMemberIdentity::TraitDefault {
                                    declaring_trait: declaring_trait.as_str(self.ast).to_owned(),
                                    requirement_ordinal: *requirement_ordinal,
                                },
                            ));
                        }
                        ConformanceMember::Machine(machine)
                        | ConformanceMember::Synthesized(machine) => {
                            member_ids.push((
                                machine.name.as_str(self.ast).to_owned(),
                                ConformanceMemberIdentity::OwnMember(conf_sym, ordinal),
                            ));
                        }
                    }
                }
                member_ids.sort_by(|a, b| a.0.cmp(&b.0));
                let type_param_symbols: Vec<u32> = self
                    .ast
                    .items
                    .type_parameters(conformance.type_parameters)
                    .iter()
                    .map(|param| {
                        self.resolved
                            .parameter_symbol(param.name.source_span())
                            .map_or(0, SymbolId::raw)
                    })
                    .collect();
                self.conformance_identities.insert(
                    alias_sym.raw(),
                    ConformanceValueIdentity {
                        trait_symbol,
                        type_param_symbols,
                        argument_types: lowered_trait_args.clone(),
                        members: member_ids,
                    },
                );
            }
        }
        let trait_arg_handles = self
            .ast
            .type_references
            .type_reference_handles(conformance.trait_arguments);
        let trait_bindings = if let Some(schema) = &trait_schema {
            if lowered_trait_args.len() as u32 != schema.type_param_count {
                self.record_refusal(
                    TypeRefusalKind::ContractMismatch,
                    conformance.trait_name.source_span(),
                    None,
                    None,
                );
            }
            for &(param_index, required) in &schema.const_param_trait_requirements {
                let Some(&reference) = trait_arg_handles.get(param_index as usize) else {
                    continue;
                };
                let Some(supplied) = self.resolved.type_symbol(self.dense_index, reference) else {
                    continue;
                };
                let Some(implemented) = self.resolved.conformance_trait(supplied) else {
                    continue;
                };
                if self
                    .typed
                    .qualifications
                    .static_argument_target(implemented.raw(), required.raw())
                    .is_none()
                {
                    let supplied_name = match self.ast.type_references.type_reference(reference) {
                        TypeReferenceNode::Named(ident) => ident.as_str(self.ast),
                        TypeReferenceNode::Generic { base_name, .. } => base_name.as_str(self.ast),
                        TypeReferenceNode::Reference { .. }
                        | TypeReferenceNode::Constrained { .. }
                        | TypeReferenceNode::FixedArray { .. }
                        | TypeReferenceNode::Slice { .. }
                        | TypeReferenceNode::StaticSelection(_)
                        | TypeReferenceNode::ConstructorCarrier(_)
                        | TypeReferenceNode::Callable { .. }
                        | TypeReferenceNode::ConstExpression(_)
                        | TypeReferenceNode::SomeOpening(_)
                        | TypeReferenceNode::Unit => "",
                    };
                    let supplied_leaf = supplied_name.rsplit("::").next().unwrap_or(supplied_name);
                    let implemented_name = self
                        .find_trait_schema(implemented.raw())
                        .map_or("", |schema| schema.name.as_str());
                    let required_name = self
                        .find_trait_schema(required.raw())
                        .map_or("", |schema| schema.name.as_str());
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        conformance.trait_name.source_span(),
                        None,
                        None,
                        format!(
                            "`{supplied_leaf}` implements `{implemented_name}<>`, which neither is nor inherits `{required_name}`"
                        ),
                    );
                } else {
                    self.pending_operational_refinement_checks.push((
                        supplied,
                        required,
                        conformance.trait_name.source_span(),
                    ));
                }
            }
            if !conformance.trait_lifetime_arguments.is_empty()
                && conformance.trait_lifetime_arguments.len() as u32 != schema.lifetime_param_count
            {
                self.record_refusal(
                    TypeRefusalKind::InvalidLifetimeArgument,
                    conformance.trait_name.source_span(),
                    None,
                    None,
                );
            }
            let raw_args: Vec<u32> = lowered_trait_args.iter().map(|ty| ty.raw()).collect();
            generic_bindings_for_owner(&self.generic_params, schema.symbol_id, &raw_args)
        } else {
            Vec::new()
        };

        let mut provided_methods = Vec::new();
        for (ordinal, member) in self
            .ast
            .items
            .conformance_members(conformance.members)
            .iter()
            .enumerate()
        {
            match member {
                ConformanceMember::Machine(machine)
                | ConformanceMember::TraitDefault { machine, .. }
                | ConformanceMember::Synthesized(machine) => {
                    let member = self.resolved.conformance_member_symbol(conf_sym, ordinal);
                    let member_owner = member.map_or(conf_sym, SymbolId::raw);
                    let sig_ty = self.lower_machine_signature(machine, member_owner);
                    if let Some(member) = member {
                        if let Some(method) = self.lookup_trait_method_by_symbol(
                            trait_symbol,
                            machine.name.as_str(self.ast),
                        ) {
                            self.typed.bind_projected_method(member.raw(), method.id);
                        }
                        self.bind_symbol_type(member, sig_ty);
                    }
                    let method_name = machine.name.as_str(self.ast).to_owned();

                    if alias_symbol.is_some() {
                        self.conformance_member_types.push(ConformanceMethod {
                            conformance_symbol: conf_sym,
                            inherited: None,
                            name: method_name.clone(),
                            signature: sig_ty,
                            effects: MethodEffects {
                                blocks: machine.block_modality,
                                suspends: machine.suspend_modality,
                            },
                        });
                    }

                    if let Some(schema) = &trait_schema
                        && let Some(expected_method) = schema
                            .methods
                            .iter()
                            .find(|declared| declared.name == method_name)
                    {
                        self.record_requirement(
                            &mut provided_methods,
                            expected_method.id,
                            machine.name.source_span(),
                            &method_name,
                        );
                        self.check_termination_promise(expected_method.signature_handle, machine);
                        let substituted_expected = substitute_type(
                            &mut self.typed.type_pool,
                            expected_method.signature_type,
                            &trait_bindings,
                        );
                        self.typed.metrics.callable_contract_checks = self
                            .typed
                            .metrics
                            .callable_contract_checks
                            .saturating_add(1);
                        let implementation_label = match alias_name.as_deref() {
                            Some(alias) => format!("{alias}::{method_name}"),
                            None => method_name.clone(),
                        };
                        if !self.signatures_compatible(substituted_expected, sig_ty) {
                            self.record_diagnostic(
                                TypeRefusalKind::ContractMismatch,
                                machine.name.source_span(),
                                Some(substituted_expected),
                                Some(sig_ty),
                                "conformance member signature differs from its requirement"
                                    .to_owned(),
                            );
                        }
                        self.check_conformance_member_callback_binders(
                            expected_method.signature_handle,
                            machine,
                            &trait_bindings,
                            &implementation_label,
                            &method_name,
                            substituted_expected,
                            sig_ty,
                        );
                        if let Some(clause) = self.conformance_member_requires_violation(
                            expected_method.signature_handle,
                            machine,
                        ) {
                            self.record_diagnostic(
                                TypeRefusalKind::ContractMismatch,
                                machine.name.source_span(),
                                Some(substituted_expected),
                                Some(sig_ty),
                                format!(
                                    "cannot prove that requirement `{method_name}` implies `{clause}` required by implementation `{implementation_label}`"
                                ),
                            );
                        }
                        if !self.conformance_member_domains_compatible(
                            expected_method.signature_handle,
                            machine,
                            &trait_bindings,
                        ) {
                            self.record_refusal(
                                TypeRefusalKind::ContractMismatch,
                                machine.name.source_span(),
                                Some(substituted_expected),
                                Some(sig_ty),
                            );
                        }
                    }

                    let owner =
                        target_owner_symbol.or_else(|| self.first_parameter_data_owner(sig_ty));
                    if let Some(owner_symbol) = owner {
                        self.attached_methods.push(AttachedMethodEntry {
                            owner_symbol,
                            method_name,
                            method_symbol: None,
                            signature_type: sig_ty,
                            generic_owner_symbol: Some(conf_sym),
                        });
                    }
                }
                ConformanceMember::Selection { requirement, .. } => {
                    let name = requirement.as_str(self.ast);
                    let candidates: Vec<(
                        typed_trees::side_table::TraitMethodId,
                        TypeId,
                        syntax_trees::item::StateSignatureHandle,
                        u32,
                    )> = self
                        .find_trait_schema(trait_symbol)
                        .map(|schema| {
                            schema
                                .methods
                                .iter()
                                .filter(|method| method.name == name)
                                .map(|method| {
                                    (
                                        method.id,
                                        method.signature_type,
                                        method.signature_handle,
                                        method.method_generic_owner,
                                    )
                                })
                                .collect()
                        })
                        .unwrap_or_default();
                    let resolved_selection = if let Some(member) =
                        self.resolved.conformance_member_symbol(conf_sym, ordinal)
                    {
                        if candidates.len() == 1 {
                            Some((member, candidates[0]))
                        } else if candidates.len() > 1 {
                            let target_info =
                                self.resolved.selected_machine(member).and_then(|target| {
                                    let target_item =
                                        self.ast.root_item_handles().iter().copied().find(
                                            |&item| {
                                                self.resolved.item_symbol(self.dense_index, item)
                                                    == Some(target)
                                            },
                                        )?;
                                    let Item::Machine(machine) = self.ast.items.item(target_item)
                                    else {
                                        return None;
                                    };
                                    let sig_ty = self.symbol_type(target).unwrap_or_else(|| {
                                        self.lower_machine_signature(machine, target.raw())
                                    });
                                    Some((target.raw(), machine.type_parameters.len(), sig_ty))
                                });
                            let matched: Vec<_> =
                                if let Some((target_raw, target_tp_len, target_sig_ty)) =
                                    target_info
                                {
                                    candidates
                                        .iter()
                                        .copied()
                                        .filter(|&(_, cand_sig, cand_handle, cand_gen_owner)| {
                                            let sig_def =
                                                self.ast.items.state_signature(cand_handle);
                                            if sig_def.type_parameters.len() != target_tp_len {
                                                return false;
                                            }
                                            let expected_sig = substitute_type(
                                                &mut self.typed.type_pool,
                                                cand_sig,
                                                &trait_bindings,
                                            );
                                            self.types_match_modulo_method_generics(
                                                expected_sig,
                                                target_sig_ty,
                                                cand_gen_owner,
                                                target_raw,
                                                0,
                                            )
                                        })
                                        .collect()
                                } else {
                                    Vec::new()
                                };
                            if matched.len() == 1 {
                                Some((member, matched[0]))
                            } else {
                                self.record_diagnostic(
                                    TypeRefusalKind::ContractMismatch,
                                    requirement.source_span(),
                                    None,
                                    None,
                                    format!(
                                        "selection `{name}` does not match a unique inherited overload"
                                    ),
                                );
                                None
                            }
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    if let Some((member, (method_id, original_signature, signature_handle, _))) =
                        resolved_selection
                    {
                        self.record_requirement(
                            &mut provided_methods,
                            method_id,
                            requirement.source_span(),
                            name,
                        );
                        let mut selected_effects = MethodEffects {
                            blocks: OperationalModality::Never,
                            suspends: OperationalModality::Never,
                        };
                        if let Some(target) = self.resolved.selected_machine(member) {
                            if let Some(source_conf) =
                                self.resolved.conformance_member_owner(target)
                                && let Some(required_trait_sym) = SymbolId::new(trait_symbol)
                            {
                                self.pending_selection_checks.push((
                                    source_conf,
                                    required_trait_sym,
                                    lowered_trait_args.clone(),
                                    requirement.source_span(),
                                ));
                            } else if let Some(selected) =
                                self.ast.root_item_handles().iter().copied().find(|&item| {
                                    self.resolved.item_symbol(self.dense_index, item)
                                        == Some(target)
                                })
                                && let Item::Machine(machine) = self.ast.items.item(selected)
                            {
                                self.check_termination_promise(signature_handle, machine);
                                selected_effects = MethodEffects {
                                    blocks: machine.block_modality,
                                    suspends: machine.suspend_modality,
                                };
                            }
                        }
                        let signature = substitute_type(
                            &mut self.typed.type_pool,
                            original_signature,
                            &trait_bindings,
                        );
                        if alias_symbol.is_some() {
                            self.conformance_member_types.push(ConformanceMethod {
                                conformance_symbol: conf_sym,
                                inherited: None,
                                name: name.to_owned(),
                                signature,
                                effects: selected_effects,
                            });
                        }
                        self.typed.bind_projected_method(member.raw(), method_id);
                        self.bind_symbol_type(member, signature);
                    } else if candidates.len() <= 1 {
                        self.record_refusal(
                            TypeRefusalKind::ContractMismatch,
                            requirement.source_span(),
                            None,
                            None,
                        );
                    }
                }
            }
        }

        // Verify all required (non-default) trait methods are supplied by this conformance,
        // and register inherited default trait methods (including from super-traits) under the conformance alias.
        if let Some(schema) = &trait_schema {
            let mut next_member_index = self
                .ast
                .items
                .conformance_members(conformance.members)
                .len();
            let explicitly_provided_names: Vec<String> = self
                .conformance_member_types
                .iter()
                .filter(|m| m.conformance_symbol == conf_sym)
                .map(|m| m.name.clone())
                .collect();
            let mut registered_names: Vec<String> = explicitly_provided_names.clone();
            let mut inherited_default_owners: Vec<(String, u32)> = Vec::new();
            for (signature_index, declared) in schema.methods.iter().enumerate() {
                if !provided_methods.contains(&declared.id) {
                    if declared.has_default {
                        if alias_symbol.is_some() {
                            let substituted = substitute_type(
                                &mut self.typed.type_pool,
                                declared.signature_type,
                                &trait_bindings,
                            );
                            let application = self.typed.type_pool.intern_generic_instance(
                                schema.symbol_id,
                                &lowered_trait_args
                                    .iter()
                                    .map(|ty| ty.raw())
                                    .collect::<Vec<_>>(),
                            );
                            let member_index = (next_member_index + signature_index) as u32;
                            self.conformance_member_types.push(ConformanceMethod {
                                conformance_symbol: conf_sym,
                                inherited: Some(InheritedMethod {
                                    application,
                                    signature_index: signature_index as u32,
                                    member_index,
                                    method_owner: declared.method_generic_owner,
                                }),
                                name: declared.name.clone(),
                                signature: substituted,
                                effects: declared.effects,
                            });
                            self.typed.inherited_conformance_defaults.push(
                                typed_trees::side_table::TraitDefaultCall {
                                    expression_slot: u32::MAX,
                                    conformance_symbol: conf_sym,
                                    trait_application: application,
                                    signature_index: signature_index as u32,
                                    member_index,
                                },
                            );
                            registered_names.push(declared.name.clone());
                        }
                    } else {
                        self.record_refusal(
                            TypeRefusalKind::ContractMismatch,
                            conformance.trait_name.source_span(),
                            Some(declared.signature_type),
                            None,
                        );
                    }
                }
            }
            next_member_index += schema.methods.len();
            if alias_symbol.is_some() {
                let mut parent_queue: Vec<(u32, Vec<TypeId>)> =
                    vec![(schema.symbol_id, lowered_trait_args.clone())];
                let mut visited_traits: Vec<u32> = vec![schema.symbol_id];
                let mut cursor = 0usize;
                while let Some((cur_trait_sym, cur_args)) = parent_queue.get(cursor).cloned() {
                    cursor += 1;
                    let Some(cur_schema) = self.find_trait_schema(cur_trait_sym).cloned() else {
                        continue;
                    };
                    let Item::Trait(cur_def) = self.ast.items.item(cur_schema.declaration) else {
                        continue;
                    };
                    let cur_raw_args: Vec<u32> = cur_args.iter().map(|t| t.raw()).collect();
                    let cur_bindings = generic_bindings_for_owner(
                        &self.generic_params,
                        cur_trait_sym,
                        &cur_raw_args,
                    );
                    let saved_cur_g = self.push_existing_owner_generic_params(cur_trait_sym);
                    let parent_refs: Vec<TypeReferenceHandle> = self
                        .ast
                        .type_references
                        .type_reference_handles(cur_def.parents)
                        .to_vec();
                    for parent_ref in parent_refs {
                        let Some(parent_sym) =
                            self.resolved.type_symbol(self.dense_index, parent_ref)
                        else {
                            continue;
                        };
                        if visited_traits.contains(&parent_sym.raw()) {
                            continue;
                        }
                        visited_traits.push(parent_sym.raw());
                        let parent_args: Vec<TypeId> =
                            match self.ast.type_references.type_reference(parent_ref) {
                                TypeReferenceNode::Generic { arguments, .. } => self
                                    .ast
                                    .type_references
                                    .type_reference_handles(*arguments)
                                    .iter()
                                    .filter_map(|&arg| {
                                        let lowered = self.lower_type_reference(
                                            arg,
                                            conformance.trait_name.source_span(),
                                        )?;
                                        Some(substitute_type(
                                            &mut self.typed.type_pool,
                                            lowered,
                                            &cur_bindings,
                                        ))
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
                        if let Some(parent_schema) =
                            self.find_trait_schema(parent_sym.raw()).cloned()
                        {
                            let parent_raw: Vec<u32> =
                                parent_args.iter().map(|t| t.raw()).collect();
                            let parent_bindings = generic_bindings_for_owner(
                                &self.generic_params,
                                parent_sym.raw(),
                                &parent_raw,
                            );
                            for (sig_idx, declared) in parent_schema.methods.iter().enumerate() {
                                if declared.has_default
                                    && !provided_methods.contains(&declared.id)
                                    && !explicitly_provided_names.contains(&declared.name)
                                {
                                    if let Some(&(_, first_owner)) = inherited_default_owners
                                        .iter()
                                        .find(|(n, _)| n == &declared.name)
                                    {
                                        if first_owner != parent_schema.symbol_id {
                                            self.record_diagnostic(
                                                TypeRefusalKind::ContractMismatch,
                                                conformance.trait_name.source_span(),
                                                None,
                                                None,
                                                format!(
                                                    "conflicting inherited defaults for `{}` from multiple parent traits",
                                                    declared.name
                                                ),
                                            );
                                        }
                                        continue;
                                    }
                                    if !registered_names.contains(&declared.name) {
                                        let substituted = substitute_type(
                                            &mut self.typed.type_pool,
                                            declared.signature_type,
                                            &parent_bindings,
                                        );
                                        let application =
                                            self.typed.type_pool.intern_generic_instance(
                                                parent_schema.symbol_id,
                                                &parent_raw,
                                            );
                                        let member_index = (next_member_index + sig_idx) as u32;
                                        self.conformance_member_types.push(ConformanceMethod {
                                            conformance_symbol: conf_sym,
                                            inherited: Some(InheritedMethod {
                                                application,
                                                signature_index: sig_idx as u32,
                                                member_index,
                                                method_owner: declared.method_generic_owner,
                                            }),
                                            name: declared.name.clone(),
                                            signature: substituted,
                                            effects: declared.effects,
                                        });
                                        self.typed.inherited_conformance_defaults.push(
                                            typed_trees::side_table::TraitDefaultCall {
                                                expression_slot: u32::MAX,
                                                conformance_symbol: conf_sym,
                                                trait_application: application,
                                                signature_index: sig_idx as u32,
                                                member_index,
                                            },
                                        );
                                        registered_names.push(declared.name.clone());
                                        inherited_default_owners
                                            .push((declared.name.clone(), parent_schema.symbol_id));
                                    }
                                }
                            }
                            next_member_index += parent_schema.methods.len();
                        }
                        parent_queue.push((parent_sym.raw(), parent_args));
                    }
                    self.active_generic_params.truncate(saved_cur_g);
                }
            }
        }

        self.active_generic_params.truncate(saved_generics);
        self.active_lifetimes.truncate(saved_lifetimes);
    }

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
        let first_param = TypeId::new(first_param_raw)?;
        let carrier = self.typed.type_pool.peel_references(first_param);
        let carrier_row = self.typed.type_pool.row(carrier)?;
        matches!(carrier_row.kind, TypeKind::Data | TypeKind::GenericInstance)
            .then_some(carrier_row.data_first)
    }

    // Keep only direct entry facts about this machine's own const u64
    // parameters. A concrete caller cannot prove a generic declaration.
    fn record_positive_widths(&mut self, machine: &Machine, owner: u32) {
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
                        .is_some_and(|p| matches!(p.kind, TypeParameterKind::Const { .. }))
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
            if let Some(width) = float_width
                && result != expected
            {
                message.insert_str(
                    0,
                    &format!("initializer is incompatible with floating-point type `f{width}`: "),
                );
            }
            message.insert_str(
                0,
                &format!("constant `{}` evaluation: ", constant.name.as_str(self.ast)),
            );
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
        let machine_type = self.lower_machine_signature(machine, generic_owner);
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
                .map(|r| r.as_str(self.ast).to_owned())
                .unwrap_or_default();
            let trait_args: Option<Vec<TypeId>> = self
                .ast
                .type_references
                .type_reference_handles(clause.arguments)
                .iter()
                .map(|&arg| self.lower_type_reference(arg, clause.trait_name.source_span()))
                .collect();
            let Some(trait_args) = trait_args else {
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
                req_name,
                trait_args,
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
                                Vec::new(),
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
                    .unwrap_or_else(|| self.binding_domain(reference).into_iter().collect())
            });
            self.operator_machines.push(OperatorMachine {
                private_declaration: (!machine.is_public).then(|| machine.name.source_span()),
                spelling,
                machine_type,
                domains,
            });
        }
        if let Some(owner_symbol) = attached_owner {
            let Some(&entry) = self.ast.items.state_handles(machine.states).first() else {
                return;
            };
            let method_name = self.ast.items.state(entry).name.as_str(self.ast).to_owned();
            self.attached_methods.push(AttachedMethodEntry {
                owner_symbol,
                method_name,
                method_symbol: symbol,
                signature_type: machine_type,
                generic_owner_symbol: symbol.map(SymbolId::raw),
            });
        } else {
            let machine_source_id = machine.name.source_span().source_id;
            let machine_name = machine.name.as_str(self.ast);
            let machine_index = self.top_level_machines.len();
            self.top_level_machines.push(RegisteredMachine {
                item_slot,
                declaration: machine,
                symbol,
                signature: machine_type,
            });
            self.top_level_machine_by_source_name.insert(
                machine_source_id.0 as u32,
                machine_name,
                machine_index,
            );
            self.top_level_machine_by_name
                .insert(0, machine_name, machine_index);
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
        let sig_owner = Self::signature_generic_owner(span);
        let saved_generics = self.push_generic_parameters(sig_owner, signature.type_parameters);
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
        self.active_generic_params.truncate(saved_generics);
        self.active_lifetimes.truncate(saved_lifetimes);
        let machine_ty = self
            .typed
            .type_pool
            .intern_machine(&parameter_types, return_type);
        (machine_ty, sig_owner)
    }
}
