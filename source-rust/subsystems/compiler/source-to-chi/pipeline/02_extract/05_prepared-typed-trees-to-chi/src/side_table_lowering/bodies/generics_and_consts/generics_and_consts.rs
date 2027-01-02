// Support for `bodies`: resolves generic/static parameters, erased constructor
// witnesses, quotient/theorem calls, type-equality guards, and prepared const
// payloads.

use super::*;

impl<'a, 'ctx> BodyLowerer<'a, 'ctx> {
    pub(super) fn effective_type_parameter_names(&self) -> Vec<&str> {
        self.effective_type_parameters()
            .into_iter()
            .map(|param| param.name.as_str(self.context.syntax))
            .collect()
    }
    pub(super) fn effective_type_parameters(&self) -> Vec<&syntax_trees::item::TypeParameter> {
        let mut names = Vec::new();
        match self.source {
            MachineSource::TraitDefault { index, .. } => {
                let default = &self.context.defaults[index];
                if let syntax_trees::item::Item::Trait(definition) =
                    self.context.syntax.items.item(default.trait_item)
                {
                    for params in [definition.type_parameters, default.machine.type_parameters] {
                        names.extend(self.context.syntax.items.type_parameters(params).iter());
                    }
                }
            }
            MachineSource::ConformanceMember {
                conformance_item, ..
            } => {
                if let syntax_trees::item::Item::Conformance(conformance) =
                    self.context.syntax.items.item(conformance_item)
                {
                    for param in self
                        .context
                        .syntax
                        .items
                        .type_parameters(conformance.type_parameters)
                    {
                        names.push(param);
                    }
                }
                if let Some(machine_decl) = self.context.machine_decl(self.source) {
                    for param in self
                        .context
                        .syntax
                        .items
                        .type_parameters(machine_decl.type_parameters)
                    {
                        names.push(param);
                    }
                }
            }
            MachineSource::Item(_) | MachineSource::MathematicalEquation { .. } => {
                if let Some(machine_decl) = self.context.machine_decl(self.source) {
                    for param in self
                        .context
                        .syntax
                        .items
                        .type_parameters(machine_decl.type_parameters)
                    {
                        names.push(param);
                    }
                }
                if names.is_empty() && !self.spec_type_args.is_empty() {
                    // Nested machine inside a generic enclosing machine inherits its parent's
                    // type parameters when specialized.
                    if let Some(enclosing) = self.context.enclosing_machine_parameters(self.source)
                    {
                        for param in self.context.syntax.items.type_parameters(enclosing) {
                            names.push(param);
                        }
                        return names;
                    }
                }
            }
        }
        names
    }

    pub(super) fn is_local_callable(&self, callee: ExpressionHandle) -> bool {
        if !callee.is_valid() {
            return false;
        }
        let syntax = self.context.syntax;
        let ExpressionNode::Name { members, .. } = syntax.expressions.expression(callee) else {
            return false;
        };
        let [name] = syntax.expressions.identifier_path_members(*members) else {
            return false;
        };
        let slot = self
            .context
            .effective_expression_symbol(self.active_spec, callee)
            .and_then(|symbol| self.scope.lookup_symbol(symbol.raw()))
            // Parameters are bound in the current state's lexical scope.
            .or_else(|| self.scope.lookup_name(name.as_str(syntax)));
        matches!(
            slot.and_then(|slot| self.scope.slot_type(slot)),
            Some(ValueType::Scalar(ScalarType::Callable(_), _))
        )
    }

    pub(super) fn try_lower_generic_boundary_call(
        &mut self,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
    ) -> Checked<Option<semantic_vocabulary::BoundaryMachineId>> {
        let symbol = self
            .context
            .effective_expression_symbol(self.active_spec, handle)
            .or_else(|| {
                call.callee
                    .is_valid()
                    .then(|| {
                        self.context
                            .effective_expression_symbol(self.active_spec, call.callee)
                    })
                    .flatten()
            });
        let Some(symbol) = symbol else {
            return Ok(None);
        };
        let Some(item_handle) = self.context.item_for_symbol(symbol.raw()) else {
            return Ok(None);
        };
        let syntax_trees::declarations::Item::Machine(machine_decl) =
            self.context.syntax.items.item(item_handle)
        else {
            return Ok(None);
        };
        if !machine_decl.boundary || machine_decl.type_parameters.is_empty() {
            return Ok(None);
        }
        let caller_tparams: Vec<&str> = match self.source {
            MachineSource::ConformanceMember {
                conformance_item, ..
            } => match self.context.syntax.items.item(conformance_item) {
                syntax_trees::declarations::Item::Conformance(conf) => self
                    .context
                    .syntax
                    .items
                    .type_parameters(conf.type_parameters)
                    .iter()
                    .map(|tp| tp.name.as_str(self.context.syntax))
                    .collect(),
                _ => Vec::new(),
            },
            _ => self
                .context
                .machine_decl(self.source)
                .map(|decl| {
                    let span = self
                        .context
                        .effective_machine_type_parameters(Some(self.source), decl);
                    self.context
                        .syntax
                        .items
                        .type_parameters(span)
                        .iter()
                        .map(|tp| tp.name.as_str(self.context.syntax))
                        .collect()
                })
                .unwrap_or_default(),
        };
        let mut resolved_arguments = Vec::with_capacity(call.machine_arguments.len());
        let mut resolved_arg_refs = Vec::with_capacity(call.machine_arguments.len());
        for argument in call.machine_arguments.iter() {
            if let [single] = argument.path.as_ref()
                && argument.application.is_none()
                && let Some(position) = caller_tparams
                    .iter()
                    .position(|&name| name == single.as_str(self.context.syntax))
                && let Some(&concrete) = self.spec_type_args.get(position)
            {
                resolved_arguments.push(concrete);
                resolved_arg_refs.push(
                    self.context
                        .active_spec_type_arg_refs()
                        .get(position)
                        .copied()
                        .unwrap_or_else(syntax_trees::types::TypeReferenceHandle::invalid),
                );
            } else if argument.type_reference.is_valid()
                && let Some(ty) = self.context.type_reference_type(argument.type_reference)
            {
                resolved_arguments.push(ty.raw());
                let forwarded = if self
                    .context
                    .type_reference_has_constrained_descendant(argument.type_reference)
                {
                    argument.type_reference
                } else {
                    syntax_trees::types::TypeReferenceHandle::invalid()
                };
                resolved_arg_refs.push(forwarded);
            } else if !argument.type_reference.is_valid()
                && let [single] = argument.path.as_ref()
                && argument.application.is_none()
                && let Some((ty, target)) =
                    self.context.local_alias_targets(single).find_map(|target| {
                        let ty = self.context.type_reference_type(target)?;
                        Some((ty, target))
                    })
            {
                resolved_arguments.push(ty.raw());
                let forwarded = if self
                    .context
                    .type_reference_has_constrained_descendant(target)
                {
                    target
                } else {
                    syntax_trees::types::TypeReferenceHandle::invalid()
                };
                resolved_arg_refs.push(forwarded);
            } else {
                return Ok(None);
            }
        }
        if resolved_arguments.len()
            != self
                .context
                .syntax
                .items
                .type_parameters(machine_decl.type_parameters)
                .len()
        {
            return Ok(None);
        }
        let boundary = {
            let ctx = self.context.as_mut_or_defer(self.machine_id)?;
            super::super::declarations::register_specialized_boundary_machine(
                ctx,
                self.machine_id,
                symbol.raw(),
                machine_decl,
                &resolved_arguments,
                &resolved_arg_refs,
            )?
        };
        Ok(Some(boundary))
    }

    pub(super) fn resolve_enclosing_static_callback_param(
        &self,
        expression: ExpressionHandle,
        callee: ExpressionHandle,
    ) -> Option<MachineId> {
        let selected = self
            .context
            .resolved
            .expression_symbol(self.context.dense_index, expression)
            .or_else(|| {
                callee
                    .is_valid()
                    .then(|| {
                        self.context
                            .resolved
                            .expression_symbol(self.context.dense_index, callee)
                    })
                    .flatten()
            })?;
        if let Some(&(_, machine_id, _)) = self
            .context
            .open_callback_binders
            .iter()
            .find(|(sym, _, _)| *sym == selected)
        {
            return Some(machine_id);
        }
        let ordinal = self.effective_type_parameters().iter().position(|param| {
            self.context
                .resolved
                .parameter_symbol(param.name.source_span())
                == Some(selected)
        })?;
        self.context
            .callback_machine(*self.spec_type_args.get(ordinal)?, self.spec_type_args)
    }

    pub(super) fn resolve_static_conformance_selection_call(
        &self,
        callee: ExpressionHandle,
    ) -> Option<MachineId> {
        if !callee.is_valid() {
            return None;
        }
        let ExpressionNode::Name { members, .. } =
            self.context.syntax.expressions.expression(callee)
        else {
            return None;
        };
        let path = self
            .context
            .syntax
            .expressions
            .identifier_path_members(*members);
        if path.len() != 2 {
            return None;
        }
        let parameter_name = path[0].as_str(self.context.syntax);
        let method_name = path[1].as_str(self.context.syntax);
        let ordinal = self
            .effective_type_parameters()
            .iter()
            .position(|param| param.name.as_str(self.context.syntax) == parameter_name)?;
        let raw_argument = *self.spec_type_args.get(ordinal)?;
        let conf_symbol =
            prepared_source::side_table::decode_spec_symbol(raw_argument).or_else(|| {
                TypeId::new(raw_argument)
                    .and_then(|ty| self.context.typed.type_pool.row(ty))
                    .map(|row| row.data_first)
            })?;
        let item_handle = self.context.item_for_symbol(conf_symbol)?;
        let syntax_trees::item::Item::Conformance(provider) =
            self.context.syntax.items.item(item_handle)
        else {
            return None;
        };
        let members = self
            .context
            .syntax
            .items
            .conformance_members(provider.members);
        for (member_ordinal, member) in members.iter().enumerate() {
            if let syntax_trees::item::ConformanceMember::Selection { requirement, .. } = member
                && requirement.as_str(self.context.syntax) == method_name
            {
                let selected = self
                    .context
                    .resolved
                    .conformance_member_symbol(conf_symbol, member_ordinal)
                    .and_then(|sym| self.context.resolved.selected_machine(sym))?;
                return self.context.machine_for_symbol(selected.raw());
            }
        }
        None
    }

    pub(super) fn resolve_static_boundary_slot_call(
        &self,
        call: &syntax_trees::expression::TableCallExpression,
    ) -> Option<semantic_vocabulary::BoundaryMachineId> {
        let (owner_name, owner_symbol_hint, method_name) = if call.callee.is_valid()
            && let ExpressionNode::Name { members, .. } =
                self.context.syntax.expressions.expression(call.callee)
            && let path = self
                .context
                .syntax
                .expressions
                .identifier_path_members(*members)
            && path.len() >= 2
        {
            let owner_ident = &path[path.len() - 2];
            let method_ident = &path[path.len() - 1];
            (
                owner_ident.as_str(self.context.syntax),
                None,
                method_ident.as_str(self.context.syntax),
            )
        } else if call.receiver.is_valid() && call.target_is_static {
            let receiver_sym = self
                .context
                .resolved
                .expression_symbol(self.context.dense_index, call.receiver);
            let owner_name = match self.context.syntax.expressions.expression(call.receiver) {
                ExpressionNode::Name { members, .. } => self
                    .context
                    .syntax
                    .expressions
                    .identifier_path_members(*members)
                    .last()
                    .map(|ident| ident.as_str(self.context.syntax))?,
                _ => return None,
            };
            (
                owner_name,
                receiver_sym,
                call.target.as_str(self.context.syntax),
            )
        } else {
            return None;
        };

        let mut bound_trait_symbol = None;
        let mut resolved_symbol = if let Some(ordinal) = self
            .effective_type_parameters()
            .iter()
            .position(|param| param.name.as_str(self.context.syntax) == owner_name)
            && let Some(&raw_arg) = self.spec_type_args.get(ordinal)
        {
            if let Some(param) = self.effective_type_parameters().get(ordinal)
                && let syntax_trees::item::TypeParameterKind::Const { type_reference } = param.kind
            {
                bound_trait_symbol = self
                    .context
                    .resolved
                    .type_symbol(self.context.dense_index, type_reference);
            }
            prepared_source::side_table::decode_spec_symbol(raw_arg)
                .or_else(|| {
                    TypeId::new(raw_arg)
                        .and_then(|ty| self.context.typed.type_pool.row(ty))
                        .map(|row| row.data_first)
                })
                .and_then(symbol_resolved_trees::SymbolId::new)?
        } else if let Some(sym) = owner_symbol_hint {
            sym
        } else {
            self.context
                .syntax
                .root_item_handles()
                .iter()
                .find_map(|&handle| {
                    let matches_name = match self.context.syntax.items.item(handle) {
                        syntax_trees::item::Item::Trait(trait_def) => {
                            trait_def.is_boundary
                                && trait_def.name.as_str(self.context.syntax) == owner_name
                        }
                        syntax_trees::item::Item::Const(const_def) => {
                            const_def.name.as_str(self.context.syntax) == owner_name
                        }
                        _ => false,
                    };
                    matches_name
                        .then(|| {
                            self.context
                                .resolved
                                .item_symbol(self.context.dense_index, handle)
                        })
                        .flatten()
                })?
        };

        for _ in 0..8 {
            let Some(item_handle) = self.context.item_for_symbol(resolved_symbol.raw()) else {
                break;
            };
            let syntax_trees::item::Item::Const(const_def) =
                self.context.syntax.items.item(item_handle)
            else {
                break;
            };
            let value = const_def.value();
            if !value.is_valid() {
                break;
            }
            let Some(next) = self
                .context
                .resolved
                .expression_symbol(self.context.dense_index, value)
            else {
                break;
            };
            if next == resolved_symbol {
                break;
            }
            resolved_symbol = next;
        }

        if let Some(bound_trait) = bound_trait_symbol
            && !self.context.trait_satisfies(resolved_symbol, bound_trait)
        {
            return None;
        }

        self.context
            .lowered_requirements
            .iter()
            .find(|row| {
                row.requirement.owner_symbol == resolved_symbol.raw()
                    && self
                        .context
                        .syntax
                        .items
                        .state_signature(syntax_trees::item::StateSignatureHandle::from_parts(
                            row.requirement.signature_index,
                            row.requirement.signature_generation,
                        ))
                        .name
                        .as_str(self.context.syntax)
                        == method_name
            })
            .map(|row| row.boundary)
    }

    pub(super) fn is_erased_field(
        &self,
        record_id: semantic_vocabulary::StructuralTypeId,
        case: Option<usize>,
        name: &str,
    ) -> bool {
        self.context.records.get(record_id).is_some_and(|record| {
            record.erased.iter().any(|field| {
                field.value_parameter.is_none()
                    && field.case == case
                    && field.identity.as_ref() == name
            })
        })
    }

    /// A value index comes from the application at the destination, while a
    /// written erased field comes from the literal. Both use declaration IDs.
    pub(super) fn record_witnesses(
        &mut self,
        record_id: semantic_vocabulary::StructuralTypeId,
        case: Option<usize>,
        destination: syntax_trees::types::TypeReferenceHandle,
        literal: Option<&[syntax_trees::expression::TableStructLiteralField]>,
        source: SourceOrigin,
    ) -> Checked<Vec<(semantic_vocabulary::StructuralFieldId, Expression)>> {
        use syntax_trees::types::TypeReferenceNode;
        let machine_id = self.machine_id;
        let invalid = || {
            Unserved::Expression("missing or invalid erased constructor argument")
                .at_machine(machine_id)
        };
        let record = self.context.records.get(record_id).ok_or_else(invalid)?;
        if record.erased.is_empty() {
            return Ok(Vec::new());
        }
        let syntax = self.context.syntax;
        let mut witnesses = Vec::with_capacity(record.erased.len());
        for position in 0..record.erased.len() {
            let field = &self
                .context
                .records
                .get(record_id)
                .ok_or_else(invalid)?
                .erased[position];
            if field.case != case {
                continue;
            }
            if field.evidence {
                let field_identity = field.identity.clone();
                let Some(fields) = literal else {
                    return Err(crate::reject(
                        machine_id,
                        source,
                        format!("missing mathematical evidence field `{field_identity}`"),
                    ));
                };
                let mut matching = fields
                    .iter()
                    .filter(|written| written.name.as_str(syntax) == field_identity.as_ref());
                let (Some(written), None) = (matching.next(), matching.next()) else {
                    return Err(crate::reject(
                        machine_id,
                        source,
                        format!(
                            "missing or duplicate mathematical evidence field `{field_identity}`"
                        ),
                    ));
                };
                self.verify_mathematical_evidence_field(
                    record_id,
                    &field_identity,
                    written.value,
                    fields,
                    source,
                )?;
                continue;
            }
            let (id, expected) = (field.id, field.value_type);
            let handle = if let Some(index) = field.value_parameter {
                let mut unwrapped_destination = destination;
                while unwrapped_destination.is_valid() {
                    match syntax.type_references.type_reference(unwrapped_destination) {
                        TypeReferenceNode::Constrained { base_type, .. } => {
                            unwrapped_destination = *base_type;
                        }
                        TypeReferenceNode::Reference { referee, .. } => {
                            unwrapped_destination = *referee;
                        }
                        _ => break,
                    }
                }
                if !unwrapped_destination.is_valid() {
                    return Err(Unserved::Expression(
                        "value index needs a destination application",
                    )
                    .at_machine(machine_id));
                }
                let owner = self
                    .context
                    .type_reference_type(unwrapped_destination)
                    .and_then(|ty| self.context.typed.type_pool.row(ty))
                    .and_then(|row| self.context.item_for_symbol(row.data_first))
                    .ok_or_else(invalid)?;
                let syntax_trees::item::Item::Data(data) = syntax.items.item(owner) else {
                    return Err(invalid());
                };
                let parameters = syntax.items.type_parameters(data.type_parameters);
                if self
                    .context
                    .record_metadata_for(record_id)
                    .and_then(|metadata| metadata.owner)
                    .and_then(|symbol| self.context.item_for_symbol(symbol))
                    != Some(owner)
                    || self.context.value_parameter(record_id, index).is_none()
                {
                    return Err(invalid());
                }
                match syntax.type_references.type_reference(unwrapped_destination) {
                    TypeReferenceNode::Generic { arguments, .. } => {
                        let arguments = syntax.type_references.type_reference_handles(*arguments);
                        if arguments.len() != parameters.len() {
                            return Err(invalid());
                        }
                        match syntax.type_references.type_reference(arguments[index]) {
                            TypeReferenceNode::ConstExpression(handle) => *handle,
                            node => {
                                let argument = node
                                    .nominal_selection(&syntax.type_references)
                                    .ok_or_else(invalid)?;
                                let value = self.lower_runtime_value_static_arg(
                                    &argument,
                                    Some(expected),
                                    source,
                                )?;
                                if value.result != Some(expected) {
                                    return Err(invalid());
                                }
                                witnesses.push((id, value));
                                continue;
                            }
                        }
                    }
                    TypeReferenceNode::StaticSelection(selection)
                    | TypeReferenceNode::ConstructorCarrier(selection) => {
                        let mut static_arguments = Vec::new();
                        if let Some(app) = &selection.application {
                            static_arguments.extend(app.arguments.iter());
                            if app.member.is_valid()
                                && let Some(member) = syntax.expressions.static_member(app.member)
                                && let Some(member_app) = &member.application
                            {
                                static_arguments.extend(member_app.arguments.iter());
                            }
                        }
                        let argument = *static_arguments.get(index).ok_or_else(invalid)?;
                        let value =
                            self.lower_runtime_value_static_arg(argument, Some(expected), source)?;
                        if value.result != Some(expected) {
                            return Err(invalid());
                        }
                        witnesses.push((id, value));
                        continue;
                    }
                    _ => return Err(invalid()),
                }
            } else {
                let Some(fields) = literal else {
                    continue;
                };
                let mut matching = fields
                    .iter()
                    .filter(|written| written.name.as_str(syntax) == field.identity.as_ref());
                let (Some(written), None) = (matching.next(), matching.next()) else {
                    return Err(invalid());
                };
                written.value
            };
            let saved_erased_context = self.erased_context;
            self.erased_context = true;
            let lowered_witness = self.lower_expression(handle);
            self.erased_context = saved_erased_context;
            let mut value = lowered_witness?;
            self.coerce_literal_expression(handle, &mut value, expected);
            if value.result != Some(expected) {
                return Err(invalid());
            }
            witnesses.push((id, value));
        }
        Ok(witnesses)
    }

    fn verify_mathematical_evidence_field(
        &self,
        record_id: semantic_vocabulary::StructuralTypeId,
        field_name: &str,
        value_expr: ExpressionHandle,
        literal_fields: &[syntax_trees::expression::TableStructLiteralField],
        source: SourceOrigin,
    ) -> Checked<()> {
        use syntax_trees::item::{
            CapabilityContractKind, DataMember, Item, MathematicalDefinitionBody,
            MathematicalTypeNode, ProofFact,
        };
        let syntax = self.context.syntax;
        let value_origin = self.origin_for_expression(value_expr);

        // Locate the declared mathematical type for this evidence field on the record owner.
        let owner_symbol = self
            .context
            .record_metadata_for(record_id)
            .and_then(|meta| meta.owner);
        let owner_item = owner_symbol
            .or_else(|| {
                self.context
                    .trait_record(record_id)
                    .map(|(owner, _)| owner.raw())
            })
            .and_then(|symbol| self.context.item_for_symbol(symbol));
        let field_math_type = owner_item.and_then(|item| match syntax.items.item(item) {
            Item::Data(data) => syntax
                .items
                .data_members(data.members)
                .iter()
                .find_map(|member| match member {
                    DataMember::Field(field) if field.name.as_str(syntax) == field_name => {
                        field.mathematical_type
                    }
                    _ => None,
                }),
            Item::Trait(trait_def) => {
                syntax
                    .items
                    .trait_fields(trait_def.fields)
                    .iter()
                    .find_map(|field| {
                        (field.name.as_str(syntax) == field_name)
                            .then_some(field.mathematical_type)
                            .flatten()
                    })
            }
            _ => None,
        });
        let Some(math_type_handle) = field_math_type else {
            return Err(crate::reject(
                self.machine_id,
                source,
                format!("unknown mathematical evidence field `{field_name}`"),
            ));
        };

        // Cited initializer must name a checked machine.
        let cited_symbol = matches!(
            syntax.expressions.expression(value_expr),
            ExpressionNode::Name { .. }
        )
        .then(|| {
            self.context
                .effective_expression_symbol(self.active_spec, value_expr)
        })
        .flatten();
        let Some(cited_source) = cited_symbol.and_then(|sym| {
            let target = self.context.resolved.selected_machine(sym).unwrap_or(sym);
            self.context.machine_source_for_symbol(target.raw())
        }) else {
            return Err(crate::reject(
                self.machine_id,
                value_origin,
                "mathematical evidence field initializer must cite a checked machine",
            ));
        };
        let (Some(machine_decl), Some(entry_state)) = (
            self.context.machine_decl(cited_source),
            self.context.machine_state(cited_source, 0),
        ) else {
            return Err(crate::reject(
                self.machine_id,
                value_origin,
                "mathematical evidence field initializer must cite a checked machine",
            ));
        };

        let mismatch_err = || {
            crate::reject(
                self.machine_id,
                value_origin,
                "evidence field citation does not establish its declared mathematical type",
            )
        };

        // Unwrap dependent arrow binders `(x: T) -> prop(...)`.
        let mut expected_binders: Vec<&str> = Vec::new();
        let mut current_math = math_type_handle;
        let mut depth = 0usize;
        while depth < 64 {
            depth += 1;
            match syntax.items.mathematical_type(current_math) {
                MathematicalTypeNode::Arrow {
                    binder, codomain, ..
                } => {
                    expected_binders.push(
                        binder
                            .as_ref()
                            .map(|id| id.as_str(syntax))
                            .unwrap_or_default(),
                    );
                    current_math = *codomain;
                }
                MathematicalTypeNode::Application { .. } | MathematicalTypeNode::Ordinary(_) => {
                    break;
                }
            }
        }

        // Cited proof machine must return unit, accept no `@mutable` parameters, match arity,
        // have no non-empty service reach, and carry no unaccounted `requires` premises.
        if entry_state.return_type.is_valid() {
            return Err(mismatch_err());
        }
        if !machine_decl.service_reaches.is_empty() {
            return Err(mismatch_err());
        }
        let state_params = syntax.items.state_parameters(entry_state.parameters);
        if state_params.len() != expected_binders.len() {
            return Err(mismatch_err());
        }
        let mut cited_param_names: Vec<&str> = Vec::with_capacity(state_params.len());
        for &param_handle in state_params {
            let param = syntax.items.state_parameter(param_handle);
            if matches!(
                syntax.type_references.type_reference(param.type_reference),
                syntax_trees::types::TypeReferenceNode::Reference {
                    access: language_core::ReferenceAccess::Mutable,
                    ..
                }
            ) {
                return Err(mismatch_err());
            }
            cited_param_names.push(param.name.as_str(syntax));
        }
        for contracts in [machine_decl.contracts, entry_state.contracts] {
            for contract in syntax.items.capability_contracts(contracts) {
                if matches!(contract.kind, CapabilityContractKind::Requires)
                    && !syntax.items.proof_facts(contract.facts).is_empty()
                {
                    return Err(mismatch_err());
                }
            }
        }

        // Map sibling field names (e.g. trait requirement `encode`) to their selected machine names
        // (e.g. `encode_one` or `encode_zero`).
        let mut sibling_subst: Vec<(&str, &str)> = Vec::new();
        for sib in literal_fields {
            let sib_name = sib.name.as_str(syntax);
            if sib_name == field_name {
                continue;
            }
            let target_expr = match syntax.expressions.expression(sib.value) {
                ExpressionNode::RequirementBinding(binding) if binding.machine.is_valid() => {
                    binding.machine
                }
                _ => sib.value,
            };
            if let ExpressionNode::Name { members, .. } = syntax.expressions.expression(target_expr)
                && let Some(last) = syntax.expressions.identifier_path_members(*members).last()
            {
                sibling_subst.push((sib_name, last.as_str(syntax)));
            }
        }

        #[derive(Copy, Clone, PartialEq, Eq)]
        struct CanonPropId(usize);

        enum CanonProp<'a> {
            Param(usize),
            Int(u128),
            Bool(bool),
            Ident(&'a str),
            Unary(syntax_trees::expression::UnaryOperator, CanonPropId),
            Binary(
                syntax_trees::expression::BinaryOperator,
                CanonPropId,
                CanonPropId,
            ),
            Call(&'a str, usize, usize),
        }

        fn push_canon_prop<'a>(nodes: &mut Vec<CanonProp<'a>>, node: CanonProp<'a>) -> CanonPropId {
            let id = CanonPropId(nodes.len());
            nodes.push(node);
            id
        }

        fn push_canon_call<'a>(
            nodes: &mut Vec<CanonProp<'a>>,
            call_args: &mut Vec<CanonPropId>,
            callee: &'a str,
            args: &[CanonPropId],
        ) -> CanonPropId {
            let start = call_args.len();
            call_args.extend_from_slice(args);
            push_canon_prop(nodes, CanonProp::Call(callee, start, args.len()))
        }

        fn canon_prop_eq(
            nodes: &[CanonProp<'_>],
            call_args: &[CanonPropId],
            left: CanonPropId,
            right: CanonPropId,
        ) -> bool {
            if left == right {
                return true;
            }
            match (&nodes[left.0], &nodes[right.0]) {
                (CanonProp::Param(left_param), CanonProp::Param(right_param)) => {
                    left_param == right_param
                }
                (CanonProp::Int(left_int), CanonProp::Int(right_int)) => left_int == right_int,
                (CanonProp::Bool(left_bool), CanonProp::Bool(right_bool)) => {
                    left_bool == right_bool
                }
                (CanonProp::Ident(left_ident), CanonProp::Ident(right_ident)) => {
                    left_ident == right_ident
                }
                (CanonProp::Unary(op_a, sub_a), CanonProp::Unary(op_b, sub_b)) => {
                    op_a == op_b && canon_prop_eq(nodes, call_args, *sub_a, *sub_b)
                }
                (CanonProp::Binary(op_a, lhs_a, rhs_a), CanonProp::Binary(op_b, lhs_b, rhs_b)) => {
                    op_a == op_b
                        && canon_prop_eq(nodes, call_args, *lhs_a, *lhs_b)
                        && canon_prop_eq(nodes, call_args, *rhs_a, *rhs_b)
                }
                (
                    CanonProp::Call(name_a, start_a, len_a),
                    CanonProp::Call(name_b, start_b, len_b),
                ) => {
                    name_a == name_b
                        && len_a == len_b
                        && call_args[*start_a..*start_a + *len_a]
                            .iter()
                            .zip(&call_args[*start_b..*start_b + *len_b])
                            .all(|(&left_arg, &right_arg)| {
                                canon_prop_eq(nodes, call_args, left_arg, right_arg)
                            })
                }
                _ => false,
            }
        }

        fn find_math_def<'a>(
            syntax: &'a syntax_trees::SyntaxTrees,
            name: &str,
        ) -> Option<&'a syntax_trees::item::MathematicalDefinition> {
            syntax
                .roots
                .mathematical_definitions
                .iter()
                .find_map(|&def_handle| {
                    let def = syntax.items.mathematical_definition(def_handle);
                    (def.name.as_str(syntax) == name).then_some(def)
                })
        }

        fn canon_expr<'a>(
            nodes: &mut Vec<CanonProp<'a>>,
            call_args: &mut Vec<CanonPropId>,
            syntax: &'a syntax_trees::SyntaxTrees,
            expr: ExpressionHandle,
            params: &[(&'a str, CanonPropId)],
            siblings: &[(&'a str, &'a str)],
            depth: usize,
        ) -> Option<CanonPropId> {
            if !expr.is_valid() || depth > 24 {
                return None;
            }
            match syntax.expressions.expression(expr) {
                ExpressionNode::Integer(lit) => {
                    let value = lit.value_bignum()?.to_u64()?;
                    Some(push_canon_prop(nodes, CanonProp::Int(u128::from(value))))
                }
                ExpressionNode::Boolean(flag) => {
                    Some(push_canon_prop(nodes, CanonProp::Bool(*flag)))
                }
                ExpressionNode::Name { members, .. } => {
                    let idents = syntax.expressions.identifier_path_members(*members);
                    let name = idents.last()?.as_str(syntax);
                    if idents.len() == 1
                        && let Some(&(_, replacement)) = params
                            .iter()
                            .rev()
                            .find(|(param_name, _)| *param_name == name)
                    {
                        return Some(replacement);
                    }
                    let mapped = siblings
                        .iter()
                        .find(|(source_name, _)| *source_name == name)
                        .map(|(_, target_name)| *target_name)
                        .unwrap_or(name);
                    Some(push_canon_prop(nodes, CanonProp::Ident(mapped)))
                }
                ExpressionNode::Unary(unary) => {
                    let operand = canon_expr(
                        nodes,
                        call_args,
                        syntax,
                        unary.operand,
                        params,
                        siblings,
                        depth + 1,
                    )?;
                    Some(push_canon_prop(
                        nodes,
                        CanonProp::Unary(unary.operator, operand),
                    ))
                }
                ExpressionNode::Binary(binary) => {
                    let left = canon_expr(
                        nodes,
                        call_args,
                        syntax,
                        binary.left,
                        params,
                        siblings,
                        depth + 1,
                    )?;
                    let right = canon_expr(
                        nodes,
                        call_args,
                        syntax,
                        binary.right,
                        params,
                        siblings,
                        depth + 1,
                    )?;
                    Some(push_canon_prop(
                        nodes,
                        CanonProp::Binary(binary.operator, left, right),
                    ))
                }
                ExpressionNode::Call(call) => {
                    let callee_name = if !call.target.as_str(syntax).is_empty() {
                        call.target.as_str(syntax)
                    } else if call.callee.is_valid()
                        && let ExpressionNode::Name { members, .. } =
                            syntax.expressions.expression(call.callee)
                        && let Some(last) =
                            syntax.expressions.identifier_path_members(*members).last()
                    {
                        last.as_str(syntax)
                    } else {
                        return None;
                    };
                    let mapped_callee = siblings
                        .iter()
                        .find(|(source_name, _)| *source_name == callee_name)
                        .map(|(_, target_name)| *target_name)
                        .unwrap_or(callee_name);
                    let mut args = Vec::new();
                    for &arg_h in syntax.expressions.expression_handles(call.arguments) {
                        args.push(canon_expr(
                            nodes,
                            call_args,
                            syntax,
                            arg_h,
                            params,
                            siblings,
                            depth + 1,
                        )?);
                    }
                    if let Some(math_def) = find_math_def(syntax, mapped_callee) {
                        let def_params = syntax.items.mathematical_parameters(math_def.parameters);
                        if def_params.len() == args.len()
                            && let MathematicalDefinitionBody::Definition(body_expr) = math_def.body
                        {
                            let mut nested_params = Vec::with_capacity(def_params.len());
                            for (&param_h, arg_val) in def_params.iter().zip(args) {
                                let p_name = syntax
                                    .items
                                    .mathematical_parameter(param_h)
                                    .name
                                    .as_str(syntax);
                                nested_params.push((p_name, arg_val));
                            }
                            return canon_expr(
                                nodes,
                                call_args,
                                syntax,
                                body_expr,
                                &nested_params,
                                siblings,
                                depth + 1,
                            );
                        }
                    }
                    Some(push_canon_call(nodes, call_args, mapped_callee, &args))
                }
                _ => None,
            }
        }

        let mut nodes = Vec::new();
        let mut call_args = Vec::new();
        let target_params: Vec<(&str, CanonPropId)> = expected_binders
            .iter()
            .enumerate()
            .map(|(param_index, &name)| {
                (
                    name,
                    push_canon_prop(&mut nodes, CanonProp::Param(param_index)),
                )
            })
            .collect();
        let target_prop = match syntax.items.mathematical_type(current_math) {
            MathematicalTypeNode::Application { callee, arguments } => {
                let callee_name = match syntax.items.mathematical_type(*callee) {
                    MathematicalTypeNode::Ordinary(type_ref) => {
                        match syntax.type_references.type_reference(*type_ref) {
                            syntax_trees::types::TypeReferenceNode::Named(id) => {
                                Some(id.as_str(syntax))
                            }
                            _ => None,
                        }
                    }
                    _ => None,
                };
                let Some(callee_name) = callee_name else {
                    return Err(mismatch_err());
                };
                let mapped_callee = sibling_subst
                    .iter()
                    .find(|(source_name, _)| *source_name == callee_name)
                    .map(|(_, target_name)| *target_name)
                    .unwrap_or(callee_name);
                let mut args = Vec::new();
                for &arg_h in syntax.expressions.expression_handles(*arguments) {
                    let Some(arg_prop) = canon_expr(
                        &mut nodes,
                        &mut call_args,
                        syntax,
                        arg_h,
                        &target_params,
                        &sibling_subst,
                        0,
                    ) else {
                        return Err(mismatch_err());
                    };
                    args.push(arg_prop);
                }
                if let Some(math_def) = find_math_def(syntax, mapped_callee)
                    && let MathematicalDefinitionBody::Definition(body_expr) = math_def.body
                {
                    let def_params = syntax.items.mathematical_parameters(math_def.parameters);
                    if def_params.len() == args.len() {
                        let nested_params: Vec<(&str, CanonPropId)> = def_params
                            .iter()
                            .zip(args)
                            .map(|(&p_h, arg_val)| {
                                (
                                    syntax.items.mathematical_parameter(p_h).name.as_str(syntax),
                                    arg_val,
                                )
                            })
                            .collect();
                        canon_expr(
                            &mut nodes,
                            &mut call_args,
                            syntax,
                            body_expr,
                            &nested_params,
                            &sibling_subst,
                            0,
                        )
                    } else {
                        None
                    }
                } else {
                    Some(push_canon_call(
                        &mut nodes,
                        &mut call_args,
                        mapped_callee,
                        &args,
                    ))
                }
            }
            MathematicalTypeNode::Ordinary(_) | MathematicalTypeNode::Arrow { .. } => None,
        };
        let Some(target_prop) = target_prop else {
            return Err(mismatch_err());
        };

        let cited_params: Vec<(&str, CanonPropId)> = cited_param_names
            .iter()
            .enumerate()
            .map(|(param_index, &name)| {
                (
                    name,
                    push_canon_prop(&mut nodes, CanonProp::Param(param_index)),
                )
            })
            .collect();
        let mut established = false;
        for contracts in [machine_decl.contracts, entry_state.contracts] {
            for contract in syntax.items.capability_contracts(contracts) {
                if !matches!(contract.kind, CapabilityContractKind::Ensures) {
                    continue;
                }
                for fact in syntax.items.proof_facts(contract.facts) {
                    if let ProofFact::Expression(fact_expr) = fact
                        && let Some(ensures_prop) = canon_expr(
                            &mut nodes,
                            &mut call_args,
                            syntax,
                            *fact_expr,
                            &cited_params,
                            &[],
                            0,
                        )
                        && canon_prop_eq(&nodes, &call_args, ensures_prop, target_prop)
                    {
                        established = true;
                        break;
                    }
                }
            }
        }
        if !established {
            return Err(mismatch_err());
        }
        Ok(())
    }

    pub(super) fn static_argument_display_name(
        &self,
        static_argument: &syntax_trees::expression::StaticMachineArgument,
    ) -> String {
        let syntax = self.context.syntax;
        if let Some(const_lit) = &static_argument.const_literal
            && let Some(value) = const_lit.value_bignum()
        {
            return value.to_string();
        }
        if static_argument.type_reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::ConstExpression(expr_handle) = syntax
                .type_references
                .type_reference(static_argument.type_reference)
        {
            return syntax
                .expressions
                .expression(*expr_handle)
                .display_name(syntax);
        }
        if let Some(proj) = &static_argument.evidence_projection {
            return format!(
                "{}.{}",
                proj.term.as_str(syntax),
                proj.member.as_str(syntax)
            );
        }
        static_argument
            .selected_members(syntax)
            .map(|ident| ident.as_str(syntax))
            .collect::<Vec<_>>()
            .join(".")
    }

    pub(super) fn try_lower_quotient_induct_call(
        &mut self,
        call: &syntax_trees::expression::TableCallExpression,
    ) -> Checked<Option<Expression>> {
        if !super::super::structural_laws::quotient_induct::is_quotient_induct_call(
            &self.context,
            call,
        ) {
            return Ok(None);
        }
        Err(Unserved::Call(
            "Quotient::induct requires a pure, resultless proof machine with an ensures contract",
        )
        .at_machine(self.machine_id))
    }

    pub(super) fn try_lower_quotient_lift_call(
        &mut self,
        call_handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let target_spelling = call.target.as_str(self.context.syntax);
        let is_quotient = matches!(target_spelling, "Quotient::lift" | "Quotient::define")
            || (call.callee.is_valid()
                && matches!(
                    self.context.syntax.expressions.expression(call.callee),
                    ExpressionNode::Name { members, .. }
                        if {
                            let idents = self
                                .context
                                .syntax
                                .expressions
                                .identifier_path_members(*members);
                            idents.len() >= 2
                                && idents[idents.len() - 2].as_str(self.context.syntax)
                                    == "Quotient"
                                && matches!(
                                    idents[idents.len() - 1].as_str(self.context.syntax),
                                    "lift" | "define"
                                )
                        }
                ));
        if !is_quotient {
            return Ok(None);
        }
        let static_arguments: Vec<syntax_trees::expression::StaticMachineArgument> =
            if !call.machine_arguments.is_empty() {
                call.machine_arguments.to_vec()
            } else if call.callee.is_valid()
                && let ExpressionNode::Name {
                    application: Some(application),
                    ..
                } = self.context.syntax.expressions.expression(call.callee)
            {
                application.arguments.to_vec()
            } else {
                Vec::new()
            };
        let Some(op_arg) = static_arguments.first() else {
            return Err(Unserved::Call("Quotient::lift missing operation argument")
                .at_machine(self.machine_id));
        };
        let Some(respects_arg) = static_arguments.get(1) else {
            return Err(
                Unserved::Call("Quotient::lift missing respects proof argument")
                    .at_machine(self.machine_id),
            );
        };
        let selected = |argument| {
            self.context
                .resolved
                .static_argument_symbol(self.context.dense_index, argument)
                .ok_or_else(|| {
                    Unserved::Call("unresolved quotient argument").at_machine(self.machine_id)
                })
        };
        let operation = selected(op_arg)?;
        let theorem = selected(respects_arg)?;
        let Some(op_plan) = self.context.machine_plans.iter().find(|plan| {
            matches!(plan.source, super::super::context::MachineSource::Item(handle) if self.context.resolved.item_symbol(self.context.dense_index, handle) == Some(operation))
        }) else {
            return Err(Unserved::Call("Quotient::lift unresolved operation machine").at_machine(self.machine_id));
        };
        let call_args_slice = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        let result_quotient = self
            .context
            .effective_expression_type(None, call_handle)
            .and_then(|ty| self.context.typed.type_pool.row(ty))
            .filter(|row| {
                matches!(
                    row.kind,
                    typed_trees::TypeKind::Data | typed_trees::TypeKind::GenericInstance
                ) && self
                    .context
                    .resolved
                    .quotient_relation(row.data_first)
                    .is_some()
            })
            .map(|row| row.data_first);
        super::super::structural_laws::quotient_contracts::congruence(
            &self.context,
            self.machine_id,
            operation.raw(),
            theorem.raw(),
            call_args_slice,
            result_quotient,
        )?;
        let op_machine_id = op_plan.machine_id;
        let op_sig_info = self
            .signatures
            .get(op_machine_id)
            .map(|sig| (sig.parameters.clone(), sig.result));
        let argument_handles: Vec<ExpressionHandle> = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments)
            .to_vec();
        let mut arguments = Vec::with_capacity(argument_handles.len());
        for (argument_index, argument_handle) in argument_handles.into_iter().enumerate() {
            let mut arg_expr = self.lower_expression(argument_handle)?;
            if let Some(expected_ty) = op_sig_info
                .as_ref()
                .and_then(|(params, _)| params.get(argument_index).copied())
            {
                self.coerce_literal_expression(argument_handle, &mut arg_expr, expected_ty);
            }
            arguments.push(arg_expr);
        }
        let mut expression = Expression::new(
            ExpressionKind::Call {
                callee: CallTarget::Machine(op_machine_id),
                required_contract: None,
                static_reach_binding: None,
                static_reach_arguments: std::sync::Arc::from([]),
                forwarded_binders: std::sync::Arc::from([]),
                proof_arguments: std::sync::Arc::from([]),
                arguments: std::sync::Arc::from(arguments),
                designated: None,
            },
            op_sig_info
                .and_then(|(_, signature_result)| signature_result)
                .or(result_type),
            source,
        );
        chi_internal::operational_retain(&mut expression, call.operational_acknowledgement, true);
        Ok(Some(expression))
    }

    pub(super) fn resolve_theorem_static_arg(
        &self,
        static_argument: &syntax_trees::expression::StaticMachineArgument,
    ) -> Checked<terminal_psi::TheoremSource> {
        let members: Vec<String> = static_argument
            .selected_members(self.context.syntax)
            .map(|ident| ident.as_str(self.context.syntax).to_owned())
            .collect();
        let leaf = members.last().map(String::as_str).unwrap_or_default();
        if members.len() == 1
            && let Some((_, _, _, proof_position)) = self
                .context
                .theorem_param_bindings
                .iter()
                .find(|(machine_id, _, name, _)| {
                    *machine_id == self.machine_id && name.as_ref() == leaf
                })
        {
            return Ok(terminal_psi::TheoremSource::Formal(*proof_position));
        }
        if let Some(plan) = self.context.machine_plans.iter().find(|plan| {
            self.context
                .machine_decl(plan.source)
                .is_some_and(|decl| decl.name.as_str(self.context.syntax) == leaf)
        }) {
            return Ok(terminal_psi::TheoremSource::Named(plan.machine_id));
        }
        Err(Unserved::Expression("unresolved theorem argument at call").at_machine(self.machine_id))
    }

    pub(super) fn try_lower_theorem_param_call(
        &mut self,
        call: &syntax_trees::expression::TableCallExpression,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        if !call.callee.is_valid() {
            return Ok(None);
        }
        let ExpressionNode::Name { members, .. } =
            self.context.syntax.expressions.expression(call.callee)
        else {
            return Ok(None);
        };
        let idents = self
            .context
            .syntax
            .expressions
            .identifier_path_members(*members);
        if idents.len() != 1 {
            return Ok(None);
        }
        let callee_name = idents[0].as_str(self.context.syntax);
        let Some(&(_, _, _, proof_position)) =
            self.context
                .theorem_param_bindings
                .iter()
                .find(|(machine_id, _, param_name, _)| {
                    *machine_id == self.machine_id && param_name.as_ref() == callee_name
                })
        else {
            return Ok(None);
        };
        let parameter_scalar_types: Vec<ScalarType> = self
            .context
            .theorem_parameters
            .iter()
            .find(|param| {
                param.machine == self.machine_id && param.proof_position == proof_position
            })
            .map(|param| {
                param
                    .contract
                    .parameters
                    .iter()
                    .map(|decl| decl.scalar_type)
                    .collect()
            })
            .unwrap_or_default();
        let argument_handles: Vec<ExpressionHandle> = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments)
            .to_vec();
        let mut arguments = Vec::with_capacity(argument_handles.len());
        for (argument_index, argument_handle) in argument_handles.into_iter().enumerate() {
            let mut arg_expr = self.lower_expression(argument_handle)?;
            if let Some(&scalar_ty) = parameter_scalar_types.get(argument_index) {
                self.coerce_literal_expression(
                    argument_handle,
                    &mut arg_expr,
                    ValueType::plain(scalar_ty),
                );
            }
            arguments.push(arg_expr);
        }
        let fields: std::sync::Arc<[_]> = (0..arguments.len())
            .map(|_| std::sync::Arc::from([]))
            .collect();
        Ok(Some(Expression::new(
            ExpressionKind::TheoremApplication {
                source: terminal_psi::TheoremSource::Formal(proof_position),
                arguments: std::sync::Arc::from(arguments),
                fields,
                sums: std::sync::Arc::from([]),
                instantiation: std::sync::Arc::from([]),
            },
            None,
            source,
        )))
    }

    pub(super) fn lower_runtime_value_static_arg(
        &mut self,
        static_argument: &syntax_trees::expression::StaticMachineArgument,
        expected_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let argument = self.runtime_value_expression(static_argument, expected_type, source)?;
        check_runtime_argument(self.machine_id, expected_type, &argument)?;
        Ok(argument)
    }

    fn runtime_value_expression(
        &mut self,
        static_argument: &syntax_trees::expression::StaticMachineArgument,
        expected_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        if let Some(const_lit) = &static_argument.const_literal {
            let is_signed = matches!(
                expected_type,
                Some(ValueType::Scalar(ScalarType::Integer(int_ty), _))
                    if int_ty.sign() == IntegerSign::Signed
            );
            let int_val = if is_signed || const_lit.is_negative() {
                IntegerValue::Signed(i128::from(const_lit.value_i64().ok_or_else(|| {
                    Unserved::Expression("signed value generic literal out of range")
                        .at_machine(self.machine_id)
                })?))
            } else {
                IntegerValue::Unsigned(u128::from(const_lit.value_u64().ok_or_else(|| {
                    Unserved::Expression("unsigned value generic literal out of range")
                        .at_machine(self.machine_id)
                })?))
            };
            return Ok(Expression::new(
                ExpressionKind::Integer(int_val),
                expected_type,
                source,
            ));
        }
        if static_argument.type_reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::ConstExpression(expr_handle) = self
                .context
                .syntax
                .type_references
                .type_reference(static_argument.type_reference)
        {
            return self.lower_expression(*expr_handle);
        }
        let members: Vec<String> = if let Some(proj) = &static_argument.evidence_projection {
            vec![
                proj.term.as_str(self.context.syntax).to_owned(),
                proj.member.as_str(self.context.syntax).to_owned(),
            ]
        } else {
            static_argument
                .selected_members(self.context.syntax)
                .map(|ident| ident.as_str(self.context.syntax).to_owned())
                .collect()
        };
        if let Some(root_name) = members.first() {
            if let Some(slot) = self.scope.lookup_name(root_name) {
                let mut current_type = self.scope.slot_type(slot);
                let mut expression =
                    Expression::new(ExpressionKind::Slot(slot), current_type, source);
                for field_name in members.iter().skip(1) {
                    let Some(ValueType::Record(record_id, _, _)) = current_type else {
                        return Err(Unserved::Expression(
                            "non-record base in runtime value generic projection",
                        )
                        .at_machine(self.machine_id));
                    };
                    let field_index = self
                        .context
                        .record_metadata_for(record_id)
                        .and_then(|meta| {
                            meta.field_names
                                .iter()
                                .position(|name| name.as_ref() == field_name.as_str())
                        })
                        .ok_or_else(|| {
                            Unserved::Expression(
                                "unknown field in runtime value generic projection",
                            )
                            .at_machine(self.machine_id)
                        })?;
                    current_type = self
                        .context
                        .records
                        .get(record_id)
                        .and_then(|record| record.fields().get(field_index))
                        .map(|field| field.value_type);
                    expression = Expression::new(
                        ExpressionKind::Field {
                            base: std::sync::Arc::new(expression),
                            field: field_index,
                        },
                        current_type,
                        source,
                    );
                }
                return Ok(expression);
            }
            if members.len() == 1
                && let Some(const_expr) =
                    self.lookup_const_generic_param(root_name, expected_type, source)?
            {
                return Ok(const_expr);
            }
        }
        Err(
            Unserved::Expression("unresolved runtime value generic argument")
                .at_machine(self.machine_id),
        )
    }

    pub(super) fn lookup_const_generic_param(
        &mut self,
        ident_name: &str,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let parameter_names = self.effective_type_parameter_names();
        for (ordinal, (param_name, &raw_arg)) in parameter_names
            .iter()
            .zip(self.spec_type_args.iter())
            .enumerate()
        {
            if *param_name != ident_name {
                continue;
            }
            if let Some(&(_, override_val)) = self
                .context
                .active_const_overrides()
                .iter()
                .find(|&&(ci, _)| ci == ordinal)
            {
                let Some(int_ty) = (match result_type.and_then(ValueType::scalar) {
                    Some(ScalarType::Integer(ty)) => Some(ty),
                    _ => IntegerType::new(IntegerSign::Unsigned, 64).ok(),
                }) else {
                    return Ok(None);
                };
                let integer_val = if int_ty.sign() == IntegerSign::Signed {
                    IntegerValue::Signed(i128::from(override_val as i64))
                } else {
                    IntegerValue::Unsigned(u128::from(override_val))
                };
                return Ok(Some(Expression::new(
                    ExpressionKind::Integer(integer_val),
                    Some(
                        result_type
                            .unwrap_or_else(|| ValueType::plain(ScalarType::Integer(int_ty))),
                    ),
                    source,
                )));
            }
            if let Some(cv) = self.context.resolve_spec_const_value(raw_arg) {
                if let Some(expr) = self.lower_prepared_const(cv, result_type, source)? {
                    return Ok(Some(expr));
                }
                continue;
            }
            // High tag bits `0b01` (`0x4000_0000`) mark an encoded symbol ID in `spec_type_args`.
            if (raw_arg & 0xc000_0000) == 0x4000_0000 {
                if let Some(symbol) = prepared_source::side_table::decode_spec_symbol(raw_arg)
                    .and_then(symbol_resolved_trees::side_table::SymbolId::new)
                {
                    let variant = self.context.resolved.variant_owner(symbol);
                    if let Some((owner, ordinal)) = variant
                        && let Some(ValueType::Record(record, ..)) = result_type
                        && self
                            .context
                            .record_metadata_for(record)
                            .and_then(|metadata| metadata.owner)
                            == Some(owner.raw())
                        && let Some(row) = self.context.records.get(record)
                        && let StorageShape::Sum(cases) = &row.shape
                        && cases
                            .get(ordinal as usize)
                            .is_some_and(|case| case.fields.is_empty())
                    {
                        return Ok(Some(Expression::new(
                            ExpressionKind::Case {
                                mutable_omission: None,
                                case: ordinal as usize,
                                fields: std::sync::Arc::from([]),
                                erased: std::sync::Arc::from([]),
                            },
                            result_type,
                            source,
                        )));
                    }
                }
                let matched_const_value = prepared_source::side_table::decode_spec_symbol(raw_arg)
                    .and_then(|symbol| self.context.item_for_symbol(symbol))
                    .and_then(|item| match self.context.syntax.items.item(item) {
                        syntax_trees::item::Item::Const(declaration) => Some(declaration.value()),
                        _ => None,
                    });
                if let Some(const_value_expr) = matched_const_value {
                    return self.lower_expression(const_value_expr).map(Some);
                }
                continue;
            }
            let raw_bits = if let Some(type_id) = TypeId::new(raw_arg)
                && let Some(row) = self.context.typed.type_pool.row(type_id)
                && row.kind == typed_trees::side_table::TypeKind::ConstInteger
            {
                u64::from(row.data_second) | (u64::from(row.data_third) << 32)
            } else if let Some(type_id) = TypeId::new(raw_arg)
                && let Some(const_value) = self.context.resolve_const_type_arg_u64(type_id)
            {
                const_value
            } else {
                // Never reinterpret an unresolved TypeId or unknown tag as an integer literal.
                continue;
            };
            let Some(int_ty) = (match result_type.and_then(ValueType::scalar) {
                Some(ScalarType::Integer(ty)) => Some(ty),
                _ => IntegerType::new(IntegerSign::Unsigned, 64).ok(),
            }) else {
                return Ok(None);
            };
            let integer_val = if int_ty.sign() == IntegerSign::Signed {
                IntegerValue::Signed(i128::from(raw_bits as i64))
            } else {
                IntegerValue::Unsigned(u128::from(raw_bits))
            };
            return Ok(Some(Expression::new(
                ExpressionKind::Integer(integer_val),
                Some(result_type.unwrap_or_else(|| ValueType::plain(ScalarType::Integer(int_ty)))),
                source,
            )));
        }
        Ok(None)
    }

    pub(super) fn lower_prepared_integer(
        value: i128,
        default_sign: IntegerSign,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Option<Expression> {
        let carrier = result_type.unwrap_or_else(|| {
            let default_type = IntegerType::new(default_sign, 64).expect("64-bit integer");
            ValueType::plain(ScalarType::Integer(default_type))
        });
        let (kind, result) = match carrier.scalar()? {
            scalar @ ScalarType::IeeeFloat(format) => {
                let ieee = match format {
                    IeeeFloatFormat::Binary32 => IeeeFloatValue::Binary32((value as f32).to_bits()),
                    IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64((value as f64).to_bits()),
                };
                (ExpressionKind::Float(ieee), ValueType::plain(scalar))
            }
            ScalarType::Integer(integer_type) => {
                // Keep the operation when the folded result cannot inhabit this carrier.
                // An enclosing cast can still supply a signed type for `0 - 1`, while
                // unsigned subtraction must retain its exact arithmetic obligation.
                let integer = IntegerValue::for_sign(integer_type.sign(), value).ok()?;
                if !integer_type.admits(integer) {
                    return None;
                }
                (ExpressionKind::Integer(integer), carrier)
            }
            _ => return None,
        };
        Some(Expression::new(kind, Some(result), source))
    }

    pub(super) fn lower_prepared_const(
        &self,
        const_value: PreparedConstValue,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        match const_value {
            PreparedConstValue::Uint(value) => Ok(Self::lower_prepared_integer(
                i128::from(value),
                IntegerSign::Unsigned,
                result_type,
                source,
            )),
            PreparedConstValue::Int(value) => Ok(Self::lower_prepared_integer(
                i128::from(value),
                IntegerSign::Signed,
                result_type,
                source,
            )),
            PreparedConstValue::Bool(value) => Ok(Some(Expression::new(
                ExpressionKind::Boolean(value),
                Some(ValueType::plain(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ))),
                source,
            ))),
            PreparedConstValue::FloatBits(bits) => {
                let format = match result_type.and_then(ValueType::scalar) {
                    Some(ScalarType::IeeeFloat(fmt)) => fmt,
                    _ => IeeeFloatFormat::Binary64,
                };
                let ieee = match format {
                    IeeeFloatFormat::Binary32 => {
                        IeeeFloatValue::Binary32((f64::from_bits(bits) as f32).to_bits())
                    }
                    IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64(bits),
                };
                Ok(Some(Expression::new(
                    ExpressionKind::Float(ieee),
                    Some(ValueType::plain(ScalarType::IeeeFloat(format))),
                    source,
                )))
            }
            PreparedConstValue::NullaryCase { symbol_id } => {
                let Some(ValueType::Record(record_id, _, _)) = result_type else {
                    return Ok(None);
                };
                let Some(sym) = symbol_resolved_trees::side_table::SymbolId::new(symbol_id) else {
                    return Ok(None);
                };
                let Some((owner, ordinal)) = self.context.resolved.variant_owner(sym) else {
                    return Ok(None);
                };
                let Some(metadata) = self.context.record_metadata_for(record_id) else {
                    return Ok(None);
                };
                if metadata.owner != Some(owner.raw())
                    || (ordinal as usize) >= metadata.case_names.len()
                {
                    return Ok(None);
                }
                Ok(Some(Expression::new(
                    ExpressionKind::Case {
                        mutable_omission: None,
                        case: ordinal as usize,
                        fields: std::sync::Arc::from([]),
                        erased: std::sync::Arc::from([]),
                    },
                    result_type,
                    source,
                )))
            }
            PreparedConstValue::EvaluatedRef { index } => {
                let Some(expected_ty) = result_type else {
                    return Ok(None);
                };
                Ok(self.lower_constant_payload(index, expected_ty, source))
            }
        }
    }

    pub(super) fn lower_constant_payload(
        &self,
        index: u32,
        expected: ValueType,
        source: SourceOrigin,
    ) -> Option<Expression> {
        use prepared_source::side_table::PreparedPayload;
        let nested = |value, ty| {
            self.lower_prepared_const(value, Some(ty), source)
                .ok()
                .flatten()
        };
        let kind = match self.context.prepared.payload(index)? {
            PreparedPayload::Word(word) => {
                let integer = expected.scalar()?.as_integer()?;
                let value = match integer.sign() {
                    IntegerSign::Signed => i128::from(*word),
                    IntegerSign::Unsigned => i128::from(word.cast_unsigned()),
                };
                return Self::lower_prepared_integer(value, integer.sign(), Some(expected), source);
            }
            PreparedPayload::Signed(number) => {
                return Self::lower_prepared_integer(
                    *number,
                    IntegerSign::Signed,
                    Some(expected),
                    source,
                );
            }
            PreparedPayload::Unsigned(number) => {
                let integer = expected.scalar()?.as_integer()?;
                let value = match integer.sign() {
                    IntegerSign::Unsigned => IntegerValue::Unsigned(*number),
                    IntegerSign::Signed => IntegerValue::Signed(i128::try_from(*number).ok()?),
                };
                if !integer.admits(value) {
                    return None;
                }
                ExpressionKind::Integer(value)
            }
            PreparedPayload::Bytes(bytes) => {
                if let ValueType::Record(record, ..) = expected
                    && let StorageShape::FixedArray {
                        element,
                        qualification,
                        length,
                    } = self.context.records.get(record)?.shape
                {
                    let element_type =
                        element_value_type_for_record(&self.context, element, qualification)?;
                    let integer = element_type.scalar()?.as_integer()?;
                    if integer.sign() != IntegerSign::Unsigned
                        || integer.bits() != Some(8)
                        || !matches!(length, terminal_psi::ArrayExtent::Literal(count) if count as usize == bytes.len())
                    {
                        return None;
                    }
                    let elements = bytes
                        .iter()
                        .map(|byte| {
                            nested(PreparedConstValue::Uint(u64::from(*byte)), element_type)
                        })
                        .collect::<Option<_>>()?;
                    ExpressionKind::Array { elements }
                } else {
                    ExpressionKind::ByteLiteral(std::sync::Arc::clone(bytes))
                }
            }
            PreparedPayload::Record {
                owner,
                application,
                name,
                fields,
            } => {
                let ValueType::Record(record, ..) = expected else {
                    return None;
                };
                let definition = self.context.records.get(record)?;
                let metadata = self.context.record_metadata_for(record)?;
                let StorageShape::Record(declarations) = &definition.shape else {
                    return None;
                };
                if fields.len() != declarations.len() || metadata.field_names.len() != fields.len()
                {
                    return None;
                }
                // The ordinary constructor supplies erased witnesses and
                // establishes indexed invariants at the construction site.
                if !definition.erased.is_empty() || !definition.requires.is_empty() {
                    return None;
                }
                if let Some(application) = application
                    && self.context.record_for_type(*application) != Some(record)
                {
                    return None;
                }
                if let Some(owner) = owner {
                    if metadata.owner? != owner.arena_index() {
                        return None;
                    }
                } else if definition.identity.as_ref() != name.as_ref() {
                    return None;
                }
                let mut lowered = Vec::with_capacity(fields.len());
                for (field, value) in fields.iter() {
                    let ordinal = metadata
                        .field_names
                        .iter()
                        .position(|known| known.as_ref() == field.as_ref())?;
                    if lowered.iter().any(|(prior, _)| *prior == ordinal) {
                        return None;
                    }
                    lowered.push((
                        ordinal,
                        nested(*value, declarations.get(ordinal)?.value_type)?,
                    ));
                }
                let bare = Expression::new(
                    ExpressionKind::Record {
                        mutable_omission: None,
                        package_witnesses: std::sync::Arc::from([]),
                        erased: std::sync::Arc::from([]),
                        fields: std::sync::Arc::from(lowered),
                    },
                    Some(ValueType::record(record)),
                    source,
                );
                if let ValueType::Record(_, qual, _) = expected
                    && !qual.is_none()
                {
                    ExpressionKind::Requalify(std::sync::Arc::new(bare))
                } else {
                    bare.kind
                }
            }
            PreparedPayload::Array(values) => {
                let ValueType::Record(record, ..) = expected else {
                    return None;
                };
                let StorageShape::FixedArray {
                    element,
                    qualification,
                    length,
                } = self.context.records.get(record)?.shape
                else {
                    return None;
                };
                if !matches!(length, terminal_psi::ArrayExtent::Literal(count) if count as usize == values.len())
                {
                    return None;
                }
                let element_type =
                    element_value_type_for_record(&self.context, element, qualification)?;
                let elements = values
                    .iter()
                    .map(|value| nested(*value, element_type))
                    .collect::<Option<_>>()?;
                ExpressionKind::Array { elements }
            }
            PreparedPayload::Receipt
            | PreparedPayload::DeferredLayout { .. }
            | PreparedPayload::Case { .. } => return None,
        };
        Some(Expression::new(kind, Some(expected), source))
    }

    pub(super) fn resolve_type_operand_for_equality(
        &self,
        handle: ExpressionHandle,
    ) -> Option<(TypeId, bool)> {
        match self.context.syntax.expressions.expression(handle) {
            ExpressionNode::TypeExpression(type_ref) => {
                let raw = self.context.type_reference_type(*type_ref)?;
                Some((
                    substitute_generic_param_type(&self.context, raw, self.spec_type_args),
                    true,
                ))
            }
            ExpressionNode::Name { members, .. } => {
                let idents = self
                    .context
                    .syntax
                    .expressions
                    .identifier_path_members(*members);
                if idents.len() == 1 {
                    let name = idents[0].as_str(self.context.syntax);
                    let parameter_names = self.effective_type_parameter_names();
                    if let Some(ordinal) = parameter_names
                        .iter()
                        .position(|&param_name| param_name == name)
                        && let Some(&raw_arg) = self.spec_type_args.get(ordinal)
                        && (raw_arg & 0xC000_0000) == 0
                        && let Some(bound_ty) = TypeId::new(raw_arg)
                    {
                        return Some((bound_ty, true));
                    }
                    let primitive = self.context.typed.builtin_operand(idents[0].source_span());
                    if let Some(prim_ty) = primitive {
                        return Some((prim_ty, false));
                    }
                }
                if let Some(symbol) = self
                    .context
                    .resolved
                    .expression_symbol(self.context.dense_index, handle)
                    && let Some(operand) = self.context.data_type_for_symbol(symbol)
                {
                    return Some((operand, true));
                }
                if let Some(raw) = self
                    .context
                    .effective_expression_type(self.active_spec, handle)
                {
                    return Some((
                        substitute_generic_param_type(&self.context, raw, self.spec_type_args),
                        false,
                    ));
                }
                None
            }
            _ => None,
        }
    }

    pub(super) fn try_lower_type_equality_binary(
        &self,
        operator: BinaryOperator,
        left: ExpressionHandle,
        right: ExpressionHandle,
        source: SourceOrigin,
    ) -> Option<Expression> {
        if self.spec_type_args.is_empty() {
            return None;
        }
        let (left_type, left_is_type) = self.resolve_type_operand_for_equality(left)?;
        let (right_type, right_is_type) = self.resolve_type_operand_for_equality(right)?;
        if !left_is_type && !right_is_type {
            return None;
        }
        let equal = left_type == right_type;
        let holds = match operator {
            BinaryOperator::Equal => equal,
            BinaryOperator::NotEqual => !equal,
            _ => return None,
        };
        Some(Expression::new(
            ExpressionKind::Boolean(holds),
            Some(ValueType::plain(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            ))),
            source,
        ))
    }

    pub(super) fn is_required_stage_05_const_site(
        &self,
        handle: ExpressionHandle,
        kind: syntax_trees::expression::ExpressionKind,
    ) -> bool {
        use syntax_trees::expression::ExpressionKind as SyntaxKind;
        match kind {
            SyntaxKind::Name => true,
            // Anonymous arithmetic has no runtime carrier until its destination.
            // Use the once-rounded value from preparation, or nested literals
            // can create binary64 edges entering a binary32 match result.
            SyntaxKind::Binary => self
                .context
                .dense_index
                .expression_slot(handle)
                .and_then(|slot| self.context.typed.coercion_for_expression(slot))
                .is_some_and(|entry| {
                    matches!(
                        entry.kind,
                        typed_trees::side_table::CoercionKind::UntypedFloatMaterialize
                            | typed_trees::side_table::CoercionKind::UntypedIntMaterialize
                    )
                }),

            SyntaxKind::Match
            | SyntaxKind::Block
            | SyntaxKind::SavedSubject
            | SyntaxKind::ArrayLiteral
            | SyntaxKind::Atomic
            | SyntaxKind::Cast
            | SyntaxKind::Call
            | SyntaxKind::Float
            | SyntaxKind::UndeterminedNaN
            | SyntaxKind::Indexed
            | SyntaxKind::Integer
            | SyntaxKind::Membership
            | SyntaxKind::Member
            | SyntaxKind::Borrow
            | SyntaxKind::Range
            | SyntaxKind::RequirementBinding
            | SyntaxKind::StructLiteral
            | SyntaxKind::String
            | SyntaxKind::Unary
            | SyntaxKind::TypeExpression
            | SyntaxKind::ZeroValue
            | SyntaxKind::True
            | SyntaxKind::False => false,
        }
    }

    pub(super) fn is_compile_time_type_guard(&self, handle: ExpressionHandle) -> bool {
        if self.spec_type_args.is_empty() {
            return false;
        }
        match self.context.syntax.expressions.expression(handle) {
            ExpressionNode::Binary(binary)
                if matches!(
                    binary.operator,
                    BinaryOperator::Equal | BinaryOperator::NotEqual
                ) =>
            {
                self.try_lower_type_equality_binary(
                    binary.operator,
                    binary.left,
                    binary.right,
                    self.origin_for_expression(handle),
                )
                .is_some()
                    || (self.syntax_expr_mentions_machine_generic(handle)
                        && self.is_secrecy_expression(binary.left)
                        && self.is_secrecy_expression(binary.right))
            }
            ExpressionNode::Binary(binary)
                if matches!(binary.operator, BinaryOperator::And | BinaryOperator::Or) =>
            {
                self.is_compile_time_type_guard(binary.left)
                    && self.is_compile_time_type_guard(binary.right)
            }
            ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
                self.is_compile_time_type_guard(unary.operand)
            }
            ExpressionNode::Block(block)
                if block.statements.is_empty() && block.tail.is_valid() =>
            {
                self.is_compile_time_type_guard(block.tail)
            }
            _ => false,
        }
    }

    fn is_secrecy_expression(&self, handle: ExpressionHandle) -> bool {
        let Some(slot) = self.context.dense_index.expression_slot(handle) else {
            return false;
        };
        let Some(type_id) = self.context.typed.expression_type(slot) else {
            return false;
        };
        let Some(row) = self.context.typed.type_pool.row(type_id) else {
            return false;
        };
        if row.kind != typed_trees::side_table::TypeKind::Data {
            return false;
        }
        self.context.resolved.intrinsic(row.data_first)
            == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Secrecy)
    }
}

// A runtime index occupies an ordinary trailing parameter. Check the
// final expression, including projections and forwarded constants, before
// publishing the call. A literal already carries the destination type,
// so comparing result types alone cannot establish representability.
fn check_runtime_argument(
    machine: MachineId,
    expected: Option<ValueType>,
    argument: &Expression,
) -> Checked<()> {
    let Some(ValueType::Scalar(scalar, _)) = expected else {
        return Ok(());
    };
    if argument.result != expected {
        return Err(Unserved::Call(
            "runtime value argument does not match the declared scalar type",
        )
        .at_machine(machine));
    }
    if let ExpressionKind::Integer(value) = argument.kind {
        let admitted = match scalar {
            // Parameterized widths are discharged by proof requirements.
            ScalarType::Integer(integer) if integer.bits().is_none() && !integer.is_unbounded() => {
                true
            }
            ScalarType::Integer(integer) => integer.admits(value),
            _ => false,
        };
        if !admitted {
            return Err(Unserved::Call(
                "runtime value argument outside the declared integer range",
            )
            .at_machine(machine));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests;
