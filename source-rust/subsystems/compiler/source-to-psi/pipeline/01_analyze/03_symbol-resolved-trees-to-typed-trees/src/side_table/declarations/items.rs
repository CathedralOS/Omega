// Nominal item declarations: data, trait, domain, and measure typing.

use super::*;

impl<'input> SideTableTyper<'input> {
    pub(super) fn lower_mathematical_field_type(
        &mut self,
        handle: syntax_trees::item::MathematicalTypeHandle,
        span: SourceSpan,
    ) -> Option<TypeId> {
        use syntax_trees::item::MathematicalTypeNode;
        let mut parameters = Vec::new();
        let mut current = handle;
        let mut depth = 0usize;
        while depth < 64 {
            depth += 1;
            match self.ast.items.mathematical_type(current) {
                MathematicalTypeNode::Arrow {
                    domain, codomain, ..
                } => {
                    let parameter_type = match self.ast.items.mathematical_type(*domain) {
                        MathematicalTypeNode::Ordinary(type_ref) => self
                            .lower_type_reference(*type_ref, span)
                            .unwrap_or(TypeId::UNIT),
                        MathematicalTypeNode::Arrow { .. } => self
                            .lower_mathematical_field_type(*domain, span)
                            .unwrap_or(TypeId::UNIT),
                        MathematicalTypeNode::Application { .. } => TypeId::BOOL,
                    };
                    parameters.push(parameter_type);
                    current = *codomain;
                }
                MathematicalTypeNode::Ordinary(type_ref) => {
                    let return_type = self.lower_type_reference(*type_ref, span)?;
                    return if parameters.is_empty() {
                        Some(return_type)
                    } else {
                        Some(
                            self.typed
                                .type_pool
                                .intern_machine(&parameters, return_type),
                        )
                    };
                }
                MathematicalTypeNode::Application { .. } => {
                    return if parameters.is_empty() {
                        Some(TypeId::BOOL)
                    } else {
                        Some(
                            self.typed
                                .type_pool
                                .intern_machine(&parameters, TypeId::BOOL),
                        )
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
                        let is_erased = data.properties.erased
                            || field.relevance == language_core::BindingRelevance::Erased
                            || field.mathematical_type.is_some();
                        let field_name = field.name.as_str(self.ast);
                        if !is_erased
                            && !self.reject_unsized_boolean_storage(
                                field_type,
                                "record field storage",
                                field.name.source_span(),
                            )
                            && let Some(detail) = self.stored_unsized_bool_detail(field_type, 0)
                        {
                            self.record_diagnostic(
                                TypeRefusalKind::ContractMismatch,
                                field.name.source_span(),
                                None,
                                Some(field_type),
                                format!(
                                    "stored field `{field_name}` cannot use {detail} (no observable storage layout); use an explicit sized Boolean such as `bool8` or `bool1`"
                                ),
                            );
                        }
                        // Witness fields (`State: |proof|::Type<0>`) need a parameter slot that never collides
                        // with declared type parameters, so we offset them by 1000 and expose `State` to sibling fields.
                        if self.typed.type_pool.row(field_type).is_some_and(|row| {
                            row.kind == TypeKind::GenericInstance
                                && self.resolved.intrinsic(row.data_first)
                                    == Some(IntrinsicDeclaration::TypeWitness)
                        }) {
                            let witness_index = 1000 + field_index;
                            let param_name = std::sync::Arc::<str>::from(field_name);
                            self.generic_params.push(GenericParamEntry {
                                owner_symbol: owner_symbol.raw(),
                                param_index: witness_index,
                                param_symbol: None,
                                param_name: param_name.clone(),
                                is_const: false,
                                is_value_param: false,
                                is_machine: false,
                                public_index: Some(witness_index),
                                const_type: None,
                            });
                            self.active_generic_params.push(ActiveGenericParam {
                                param_symbol: None,
                                owner_symbol: owner_symbol.raw(),
                                param_index: witness_index,
                                param_name,
                                is_const: false,
                                is_machine: false,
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
                                param_name: std::sync::Arc::from(field_name),
                                is_const: true,
                                is_machine: false,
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
                            is_erased,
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
                        let payload_is_erased = data.properties.erased
                            || payload_field.relevance == language_core::BindingRelevance::Erased;
                        let payload_name = payload_field.name.as_str(self.ast);
                        if !payload_is_erased
                            && !self.reject_unsized_boolean_storage(
                                field_type,
                                "variant payload storage",
                                payload_field.name.source_span(),
                            )
                            && let Some(detail) = self.stored_unsized_bool_detail(field_type, 0)
                        {
                            self.record_diagnostic(
                                TypeRefusalKind::ContractMismatch,
                                payload_field.name.source_span(),
                                None,
                                Some(field_type),
                                format!(
                                    "stored variant field `{variant_name}::{payload_name}` cannot use {detail} (no observable storage layout); use an explicit sized Boolean such as `bool8` or `bool1`"
                                ),
                            );
                        }
                        payload_fields.push(VariantPayloadField {
                            field_type_ref: payload_field.type_reference,
                            field_index: payload_index as u32,
                            field_name: payload_name,
                            field_type,
                            is_erased: payload_is_erased,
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
                        fields: payload_fields.into(),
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

    fn is_calling_trait_symbol(&self, trait_symbol: u32) -> bool {
        if self
            .find_trait_schema(trait_symbol)
            .is_some_and(|schema| schema.name.as_ref() == "Calling")
        {
            return true;
        }
        SymbolId::new(trait_symbol)
            .and_then(|symbol| self.root_declaration(symbol))
            .is_some_and(|item| {
                matches!(item, Item::Trait(trait_item) if trait_item.name.as_str(self.ast) == "Calling")
            })
    }

    pub(super) fn stored_unsized_bool_detail(
        &mut self,
        ty: TypeId,
        depth: usize,
    ) -> Option<String> {
        if depth >= 16 {
            return None;
        }
        if ty == TypeId::BOOL {
            return Some("unsized `bool`".to_owned());
        }
        let row = self.typed.type_pool.row(ty)?;
        match row.kind {
            TypeKind::Array | TypeKind::Slice => {
                let element = TypeId::new(row.data_first)?;
                self.stored_unsized_bool_detail(element, depth + 1)
            }
            TypeKind::Data => {
                let owner_symbol = row.data_first;
                let mut position: u32 = 0;
                while let Some(&field_index) =
                    self.data_field_by_position.get((owner_symbol, position))
                {
                    position = position.saturating_add(1);
                    let Some(entry) = self.data_fields.get(field_index) else {
                        break;
                    };
                    if entry.is_erased || entry.is_mathematical_evidence {
                        continue;
                    }
                    let field_type = entry.field_type;
                    let field_name = entry.field_name;
                    if let Some(detail) = self.stored_unsized_bool_detail(field_type, depth + 1) {
                        return Some(format!("field `{field_name}` storing {detail}"));
                    }
                }
                let variant_count = self
                    .data_variant_counts
                    .get(owner_symbol)
                    .copied()
                    .unwrap_or(0);
                for ordinal in 0..variant_count {
                    let Some(&variant_index) =
                        self.data_variant_by_ordinal.get((owner_symbol, ordinal))
                    else {
                        continue;
                    };
                    let Some(variant) = self.data_variants.get(variant_index).cloned() else {
                        continue;
                    };
                    for payload in variant.fields.iter() {
                        if payload.is_erased {
                            continue;
                        }
                        if let Some(detail) =
                            self.stored_unsized_bool_detail(payload.field_type, depth + 1)
                        {
                            return Some(format!(
                                "variant `{}` field `{}` storing {detail}",
                                variant.variant_name, payload.field_name
                            ));
                        }
                    }
                }
                None
            }
            TypeKind::GenericInstance => {
                let owner_symbol = row.data_first;
                let args: Vec<u32> = self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third)
                    .to_vec();
                match self.resolved.intrinsic(owner_symbol) {
                    Some(IntrinsicDeclaration::LayoutStorage | IntrinsicDeclaration::Atomic) => {
                        let subject = TypeId::new(*args.first()?)?;
                        return self.stored_unsized_bool_detail(subject, depth + 1);
                    }
                    Some(IntrinsicDeclaration::Resident) => {
                        let subject = TypeId::new(*args.get(2)?)?;
                        return self.stored_unsized_bool_detail(subject, depth + 1);
                    }
                    _ => {}
                }
                if self
                    .find_trait_schema(owner_symbol)
                    .is_some_and(|schema| schema.name.as_ref() == "Layout")
                    && let Some(&subject_raw) = args.first()
                    && let Some(subject) = TypeId::new(subject_raw)
                {
                    return self.stored_unsized_bool_detail(subject, depth + 1);
                }
                let bindings =
                    generic_bindings_for_owner(&self.generic_params, owner_symbol, &args);
                if bindings.is_empty() {
                    return None;
                }
                let mut position: u32 = 0;
                while let Some(&field_index) =
                    self.data_field_by_position.get((owner_symbol, position))
                {
                    position = position.saturating_add(1);
                    let Some(entry) = self.data_fields.get(field_index) else {
                        break;
                    };
                    if entry.is_erased || entry.is_mathematical_evidence {
                        continue;
                    }
                    let field_name = entry.field_name;
                    let substituted =
                        substitute_type(&mut self.typed.type_pool, entry.field_type, &bindings);
                    if let Some(detail) = self.stored_unsized_bool_detail(substituted, depth + 1) {
                        return Some(format!("field `{field_name}` storing {detail}"));
                    }
                }
                let variant_count = self
                    .data_variant_counts
                    .get(owner_symbol)
                    .copied()
                    .unwrap_or(0);
                for ordinal in 0..variant_count {
                    let Some(&variant_index) =
                        self.data_variant_by_ordinal.get((owner_symbol, ordinal))
                    else {
                        continue;
                    };
                    let Some(variant) = self.data_variants.get(variant_index).cloned() else {
                        continue;
                    };
                    for payload in variant.fields.iter() {
                        if payload.is_erased {
                            continue;
                        }
                        let substituted = substitute_type(
                            &mut self.typed.type_pool,
                            payload.field_type,
                            &bindings,
                        );
                        if let Some(detail) =
                            self.stored_unsized_bool_detail(substituted, depth + 1)
                        {
                            return Some(format!(
                                "variant `{}` field `{}` storing {detail}",
                                variant.variant_name, payload.field_name
                            ));
                        }
                    }
                }
                None
            }
            TypeKind::ClassifiedScalar => {
                if self.typed.type_pool.is_truth_only_boolean_or_classified(ty) {
                    Some(String::from("classified unsized `bool`"))
                } else {
                    None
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
            | TypeKind::GenericParam
            | TypeKind::Reference
            | TypeKind::Tuple
            | TypeKind::Machine
            | TypeKind::MathematicalSort
            | TypeKind::MathematicalInteger
            | TypeKind::PolicyInteger
            | TypeKind::ConstInteger => None,
        }
    }

    pub(super) fn validate_instantiation_for_unsized_bool(
        &mut self,
        application: TypeId,
        span: SourceSpan,
    ) {
        let Some(row) = self.typed.type_pool.row(application) else {
            return;
        };
        if row.kind != TypeKind::GenericInstance {
            return;
        }
        let owner_symbol = row.data_first;
        let owner_name = self
            .data_names
            .get(owner_symbol)
            .copied()
            .or_else(|| {
                self.find_trait_schema(owner_symbol)
                    .map(|schema| schema.name.as_ref())
            })
            .unwrap_or("generic type")
            .to_owned();
        if let Some(detail) = self.stored_unsized_bool_detail(application, 0) {
            self.record_diagnostic(
                TypeRefusalKind::ContractMismatch,
                span,
                None,
                Some(application),
                format!(
                    "type instantiation `{owner_name}` requires a sized Boolean carrier ({detail}); use an explicit width such as `bool8` or `bool1`"
                ),
            );
        }
    }

    pub(super) fn type_trait_declaration(
        &mut self,
        declaration: ItemHandle,
        trait_def: &'input TraitDefinition,
        prepared: &[TypeId],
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
                    is_erased: field.mathematical_type.is_some(),
                });
            }
        }
        let is_calling_boundary = trait_def.is_boundary
            && parent_traits
                .iter()
                .any(|&parent_sym| self.is_calling_trait_symbol(parent_sym));
        let mut methods = Vec::new();
        for &sig_handle in self.ast.items.state_signatures(trait_def.machines) {
            let signature = self.ast.items.state_signature(sig_handle);
            let (signature_type, method_generic_owner) = if prepared.is_empty() {
                self.lower_state_signature_type_with_owner(signature, signature.name.source_span())
            } else {
                (
                    prepared[methods.len()],
                    Self::signature_generic_owner(signature.name.source_span()),
                )
            };
            if is_calling_boundary
                && let Some(sig_row) = self.typed.type_pool.row(signature_type)
                && sig_row.kind == TypeKind::Machine
            {
                let trait_name = trait_def.name.as_str(self.ast);
                let method_name = signature.name.as_str(self.ast);
                let param_types: Vec<u32> = self
                    .typed
                    .type_pool
                    .arguments_slice(sig_row.data_first, sig_row.data_second)
                    .to_vec();
                let param_handles = self.ast.items.state_parameters(signature.parameters);
                for (param_idx, &param_raw) in param_types.iter().enumerate() {
                    if let Some(param_ty) = TypeId::new(param_raw)
                        && let Some(detail) = self.stored_unsized_bool_detail(param_ty, 0)
                    {
                        let param_span = param_handles.get(param_idx).map_or_else(
                            || signature.name.source_span(),
                            |&h| self.ast.items.state_parameter(h).name.source_span(),
                        );
                        self.record_diagnostic(
                            TypeRefusalKind::ContractMismatch,
                            param_span,
                            None,
                            Some(param_ty),
                            format!(
                                "foreign ABI boundary `{trait_name}::{method_name}` parameter cannot use {detail}; use an explicit sized Boolean such as `bool8`"
                            ),
                        );
                    }
                }
                if let Some(ret_ty) = TypeId::new(sig_row.data_third)
                    && let Some(detail) = self.stored_unsized_bool_detail(ret_ty, 0)
                {
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        signature.name.source_span(),
                        None,
                        Some(ret_ty),
                        format!(
                            "foreign ABI boundary `{trait_name}::{method_name}` result cannot use {detail}; use an explicit sized Boolean such as `bool8`"
                        ),
                    );
                }
            }
            let parameter_domains = self
                .ast
                .items
                .state_parameters(signature.parameters)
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
                name: std::sync::Arc::from(signature.name.as_str(self.ast)),
                signature_handle: sig_handle,
                signature_type,
                method_generic_owner,
                parameter_domains,
                has_default: signature.default_body.is_some(),
                effects: MethodEffects {
                    blocks: signature.block_modality,
                    suspends: signature.suspend_modality,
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
            name: std::sync::Arc::from(trait_def.name.as_str(self.ast)),
            type_param_count: self
                .ast
                .items
                .type_parameters(trait_def.type_parameters)
                .len() as u32,
            lifetime_param_count: trait_def.lifetime_parameters.len() as u32,
            declaration,
            parent_applications: parent_applications.into(),
            refined_application,
            const_param_trait_requirements: const_param_trait_requirements.into(),
            methods: methods.into(),
        });
        self.active_generic_params.truncate(saved_generics);
        self.active_lifetimes.truncate(saved_lifetimes);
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
            let parameter_symbol = lowered.and_then(|ty| {
                let row = self.typed.type_pool.row(ty)?;
                (row.kind == TypeKind::GenericParam).then_some(row.data_first)
            });
            index_param_syms.push(parameter_symbol);
        }
        if owner_sym != 0 && !index_param_syms.is_empty() {
            self.domain_index_param_symbols
                .insert(owner_sym, std::sync::Arc::from(index_param_syms));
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
        let mut parameter_types = Vec::new();
        if measure.parameter.is_valid() {
            let parameter = self.ast.items.state_parameter(measure.parameter);
            let parameter_type = self
                .lower_type_reference(parameter.type_reference, parameter.name.source_span())
                .unwrap_or(TypeId::UNIT);
            parameter_types.push(parameter_type);
        }
        let return_type = self
            .lower_type_reference(measure.return_type, SourceSpan::default())
            .unwrap_or(TypeId::UNIT);
        let measure_type = self
            .typed
            .type_pool
            .intern_machine(&parameter_types, return_type);
        if let Some(measure_sym) = symbol {
            self.bind_symbol_type(measure_sym, measure_type);
        }
        if let Some(slot) = item_slot {
            let _ = self.typed.bind_item_type(slot, measure_type);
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

    pub(super) fn types_match_modulo_method_generics(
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
            TypeKind::ClassifiedScalar => {
                e_row.data_second == a_row.data_second
                    && e_row.data_third == a_row.data_third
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

    pub(super) fn record_requirement(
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
}
