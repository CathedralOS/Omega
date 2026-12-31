// Trait conformance declaration typing and member signature verification.

use super::*;

impl<'input> SideTableTyper<'input> {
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
        let mut lowered_trait_arguments: Vec<TypeId> = Vec::new();
        for &arg in self
            .ast
            .type_references
            .type_reference_handles(conformance.trait_arguments)
        {
            if let Some(arg_ty) =
                self.lower_type_reference(arg, conformance.trait_name.source_span())
            {
                lowered_trait_arguments.push(arg_ty);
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
        let is_layout_trait = trait_schema
            .as_ref()
            .is_some_and(|schema| schema.name.as_ref() == "Layout")
            || conformance.trait_name.as_str(self.ast) == "Layout";
        if is_layout_trait
            && let Some(&subject_type) = lowered_trait_arguments.first()
            && let Some(detail) = self.stored_unsized_bool_detail(subject_type, 0)
        {
            self.record_diagnostic(
                TypeRefusalKind::ContractMismatch,
                conformance.trait_name.source_span(),
                None,
                Some(subject_type),
                format!(
                    "layout conformance `Layout<...>` requires a sized Boolean carrier ({detail}); use an explicit width such as `bool8` or `bool1`"
                ),
            );
        }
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
                && existing.argument_types.as_ref() == lowered_trait_arguments.as_slice()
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
            let shared_trait_arguments: std::sync::Arc<[TypeId]> =
                std::sync::Arc::from(lowered_trait_arguments.as_slice());
            self.conformance_keys.push(ConformanceKeyEntry {
                lifetimes,
                trait_symbol,
                alias_symbol,
                argument_types: std::sync::Arc::clone(&shared_trait_arguments),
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
                            let req_name =
                                std::sync::Arc::<str>::from(requirement.as_str(self.ast));
                            let id = self
                                .resolved
                                .conformance_member_symbol(conf_sym, ordinal)
                                .and_then(|member_sym| self.resolved.selected_machine(member_sym))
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
                                std::sync::Arc::from(machine.name.as_str(self.ast)),
                                ConformanceMemberIdentity::TraitDefault {
                                    declaring_trait: std::sync::Arc::from(
                                        declaring_trait.as_str(self.ast),
                                    ),
                                    requirement_ordinal: *requirement_ordinal,
                                },
                            ));
                        }
                        ConformanceMember::Machine(machine)
                        | ConformanceMember::Synthesized(machine) => {
                            member_ids.push((
                                std::sync::Arc::from(machine.name.as_str(self.ast)),
                                ConformanceMemberIdentity::OwnMember(conf_sym, ordinal),
                            ));
                        }
                    }
                }
                member_ids.sort_by(|left, right| left.0.cmp(&right.0));
                let type_param_symbols: std::sync::Arc<[u32]> = self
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
                        argument_types: shared_trait_arguments,
                        members: member_ids.into(),
                    },
                );
            }
        }
        if symbol.is_some_and(|sym| self.is_deferred_body_symbol(sym)) {
            self.active_generic_params.truncate(saved_generics);
            self.active_lifetimes.truncate(saved_lifetimes);
            return;
        }
        let trait_arg_handles = self
            .ast
            .type_references
            .type_reference_handles(conformance.trait_arguments);
        let trait_bindings = if let Some(schema) = &trait_schema {
            if lowered_trait_arguments.len() as u32 != schema.type_param_count {
                self.record_refusal(
                    TypeRefusalKind::ContractMismatch,
                    conformance.trait_name.source_span(),
                    None,
                    None,
                );
            }
            for &(param_index, required) in schema.const_param_trait_requirements.iter() {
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
                        .map_or("", |schema| schema.name.as_ref());
                    let required_name = self
                        .find_trait_schema(required.raw())
                        .map_or("", |schema| schema.name.as_ref());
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
            let raw_arguments: Vec<u32> =
                lowered_trait_arguments.iter().map(|ty| ty.raw()).collect();
            generic_bindings_for_owner(&self.generic_params, schema.symbol_id, &raw_arguments)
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
                    let signature_type = self.lower_machine_signature(machine, member_owner);
                    if let Some(member) = member {
                        if let Some(method) = self.lookup_trait_method_by_symbol(
                            trait_symbol,
                            machine.name.as_str(self.ast),
                        ) {
                            let method_id = method.id;
                            self.typed.bind_projected_method(member.raw(), method_id);
                        }
                        self.bind_symbol_type(member, signature_type);
                    }
                    let method_name = std::sync::Arc::<str>::from(machine.name.as_str(self.ast));

                    if alias_symbol.is_some() {
                        self.conformance_member_types.push(ConformanceMethod {
                            conformance_symbol: conf_sym,
                            inherited: None,
                            name: method_name.clone(),
                            signature: signature_type,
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
                            None => method_name.as_ref().to_owned(),
                        };
                        if !self.signatures_compatible(substituted_expected, signature_type) {
                            self.record_diagnostic(
                                TypeRefusalKind::ContractMismatch,
                                machine.name.source_span(),
                                Some(substituted_expected),
                                Some(signature_type),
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
                            signature_type,
                        );
                        if let Some(clause) = self.conformance_member_requires_violation(
                            expected_method.signature_handle,
                            machine,
                        ) {
                            self.record_diagnostic(
                                TypeRefusalKind::ContractMismatch,
                                machine.name.source_span(),
                                Some(substituted_expected),
                                Some(signature_type),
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
                                Some(signature_type),
                            );
                        }
                    }

                    let owner = target_owner_symbol
                        .or_else(|| self.first_parameter_data_owner(signature_type));
                    if let Some(owner_symbol) = owner {
                        self.attached_methods.push(AttachedMethodEntry {
                            owner_symbol,
                            method_name,
                            method_symbol: None,
                            signature_type,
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
                                .filter(|method| method.name.as_ref() == name)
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
                                    let machine = self.root_machine_by_symbol(target)?;
                                    let signature_type =
                                        self.symbol_type(target).unwrap_or_else(|| {
                                            self.lower_machine_signature(machine, target.raw())
                                        });
                                    Some((
                                        target.raw(),
                                        machine.type_parameters.len(),
                                        signature_type,
                                    ))
                                });
                            let matched: Vec<_> =
                                if let Some((target_raw, target_tp_len, target_sig_ty)) =
                                    target_info
                                {
                                    candidates
                                        .iter()
                                        .copied()
                                        .filter(|&(_, cand_sig, cand_handle, cand_gen_owner)| {
                                            let signature_def =
                                                self.ast.items.state_signature(cand_handle);
                                            if signature_def.type_parameters.len() != target_tp_len
                                            {
                                                return false;
                                            }
                                            let expected_signature = substitute_type(
                                                &mut self.typed.type_pool,
                                                cand_sig,
                                                &trait_bindings,
                                            );
                                            self.types_match_modulo_method_generics(
                                                expected_signature,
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
                                    std::sync::Arc::from(lowered_trait_arguments.as_slice()),
                                    requirement.source_span(),
                                ));
                            } else if let Some(machine) = self.root_machine_by_symbol(target) {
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
                                name: std::sync::Arc::from(name),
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
            let explicitly_provided_names: Vec<std::sync::Arc<str>> = self
                .conformance_member_types
                .iter()
                .filter(|member| member.conformance_symbol == conf_sym)
                .map(|member| member.name.clone())
                .collect();
            let mut registered_names: Vec<std::sync::Arc<str>> = explicitly_provided_names.clone();
            let mut inherited_default_owners: Vec<(std::sync::Arc<str>, u32)> = Vec::new();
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
                                &lowered_trait_arguments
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
                    vec![(schema.symbol_id, lowered_trait_arguments.clone())];
                let mut visited_traits: Vec<u32> = vec![schema.symbol_id];
                let mut cursor = 0usize;
                while let Some((current_trait_symbol, current_trait_arguments)) =
                    parent_queue.get(cursor).cloned()
                {
                    cursor += 1;
                    let Some(current_trait_schema) =
                        self.find_trait_schema(current_trait_symbol).cloned()
                    else {
                        continue;
                    };
                    let Item::Trait(current_trait_definition) =
                        self.ast.items.item(current_trait_schema.declaration)
                    else {
                        continue;
                    };
                    let current_trait_argument_ids: Vec<u32> = current_trait_arguments
                        .iter()
                        .map(|type_arg| type_arg.raw())
                        .collect();
                    let current_trait_bindings = generic_bindings_for_owner(
                        &self.generic_params,
                        current_trait_symbol,
                        &current_trait_argument_ids,
                    );
                    let previous_generic_parameter_count =
                        self.push_existing_owner_generic_params(current_trait_symbol);
                    let parent_refs: Vec<TypeReferenceHandle> = self
                        .ast
                        .type_references
                        .type_reference_handles(current_trait_definition.parents)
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
                        let parent_arguments: Vec<TypeId> =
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
                                            &current_trait_bindings,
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
                            let parent_raw: Vec<u32> = parent_arguments
                                .iter()
                                .map(|type_arg| type_arg.raw())
                                .collect();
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
                                        .find(|(name, _)| name == &declared.name)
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
                        parent_queue.push((parent_sym.raw(), parent_arguments));
                    }
                    self.active_generic_params
                        .truncate(previous_generic_parameter_count);
                }
            }
        }

        self.active_generic_params.truncate(saved_generics);
        self.active_lifetimes.truncate(saved_lifetimes);
    }
}
