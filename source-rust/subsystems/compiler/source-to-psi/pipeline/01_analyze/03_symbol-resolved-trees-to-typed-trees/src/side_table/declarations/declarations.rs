// Top-level declaration registration and dependency-ordered dispatch.
// Domain-specific declaration typing lives in sibling modules under `declarations/`:
// `aliases`, `items`, `conformances`, `conformance_checks`, `machines`, `generics`,
// `type_references`, and `build_prelude`.

use super::*;

impl<'input> SideTableTyper<'input> {
    pub(super) fn register_declaration_types(&mut self, needed: Option<&[ItemHandle]>) {
        // First pass: register nominal data, trait, domain, alias, and const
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
                Item::Domain(_) => {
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
                        let evaluated = self.eval_const_u64(constant.value(), 0);
                        self.const_values_by_symbol
                            .set(symbol.zero_based_index(), evaluated);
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
                                param_name: std::sync::Arc::from(param_name),
                                param_symbol: Some(param_symbol),
                                is_const: false,
                                is_value_param: false,
                                is_machine: false,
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
                    self.const_values_by_symbol
                        .set(symbol.zero_based_index(), Some(value));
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
                        let descriptor_type = self.typed.type_pool.intern_data(conf_symbol.raw());
                        self.bind_symbol_type(conf_symbol, descriptor_type);
                    }
                }
                Item::Conformance(_)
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
            .filter_map(|(param_index, entry)| {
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
                    Some((param_index, row.data_first, args))
                } else {
                    None
                }
            })
            .collect();
        for (param_index, alias_sym, args) in pending_alias_expansions {
            if let Some(expanded) =
                self.resolve_applied_alias_type(alias_sym, &args, SourceSpan::default())
            {
                self.generic_params[param_index].const_type = Some(expanded);
            }
        }

        // A mathematical definition reached only through another definition
        // has no direct machine call to establish its const parameter types.
        let previous_in_math = self.in_mathematical_definition;
        self.in_mathematical_definition = true;
        for &(symbol, handle) in &self.resolved.mathematical_definitions {
            let definition = self.ast.root_mathematical_definition(handle);
            let saved = self.push_generic_parameters(symbol.raw(), definition.type_parameters);
            self.active_generic_params.truncate(saved);
        }
        self.in_mathematical_definition = previous_in_math;

        // Second pass: lower full signatures for data fields/variants, traits,
        // domains, propositions, measures, constants, and machines.
        let nominal: Vec<_> = self
            .ast
            .roots
            .items
            .iter()
            .copied()
            .filter(|&item| !matches!(self.ast.items.item(item), Item::Machine(_)))
            .collect();
        self.lower_signatures(&nominal);
        // An applied callback names a trait member even when the trait follows the machine.
        let (machines, attached): (Vec<_>, Vec<_>) = self
            .ast
            .roots
            .items
            .iter()
            .copied()
            .filter(|&item| matches!(self.ast.items.item(item), Item::Machine(_)))
            .partition(|&item| {
                self.resolved
                    .item_symbol(self.dense_index, item)
                    .and_then(|symbol| self.resolved.attached_owner(symbol))
                    .is_none()
            });
        self.lower_signatures(&machines);
        for item in attached {
            self.publish_signature(item, &[]);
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
        if let Some(applications) = self.pending_generic_storage_checks.take() {
            for (application, span) in applications {
                self.check_generic_data_unsized_boolean_storage(application, span);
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
                            .all(|(&req, &source_arg)| {
                                self.const_arguments_compatible(req, source_arg)
                            })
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
    pub(super) fn publish_signature(&mut self, item_handle: ItemHandle, prepared: &[TypeId]) {
        let symbol = self.resolved.item_symbol(self.dense_index, item_handle);
        let item_slot = self.dense_index.item_slot(item_handle);
        match self.ast.items.item(item_handle) {
            Item::TypeAlias(_) => {}
            Item::Data(data) => self.type_data_declaration(data, symbol),
            Item::Const(constant) => self.type_const_declaration(constant, symbol, item_slot),
            Item::Trait(trait_def) => {
                self.type_trait_declaration(item_handle, trait_def, prepared, symbol)
            }
            Item::Domain(domain) => self.type_domain_declaration(domain, symbol),
            Item::Measure(measure) => self.type_measure_declaration(measure, symbol, item_slot),
            Item::Conformance(_) | Item::Package(_) | Item::Use(_) => {}
            Item::Machine(machine) => self.publish_machine_declaration(
                machine,
                symbol,
                item_slot,
                prepared.first().copied(),
            ),
        }
    }
}
