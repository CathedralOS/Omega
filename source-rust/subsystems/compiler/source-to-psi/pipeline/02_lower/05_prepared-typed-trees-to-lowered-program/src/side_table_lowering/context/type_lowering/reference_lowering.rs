// Parameter carrier, reference-storage, and `TypeReference` lowering for `SideTableContext`.

use super::super::*;

impl<'a> SideTableContext<'a> {
    // A direct mutable slice carries permission on the parameter, not in
    // the descriptor. The descriptor borrows the elements, so it has no
    // linear cleanup of its own even when the owned slice is linear.
    pub(crate) fn lower_parameter_carrier(
        &mut self,
        machine_id: MachineId,
        type_reference: TypeReferenceHandle,
        type_id: TypeId,
        spec_type_arguments: &[u32],
    ) -> Checked<Option<ValueType>> {
        if self.slice_reference_access(type_id) != Some(language_core::ReferenceAccess::Mutable) {
            return self.lower_type_for_reference(
                machine_id,
                type_reference,
                type_id,
                spec_type_arguments,
            );
        }
        let inner = self
            .typed
            .type_pool
            .row(type_id)
            .and_then(|row| TypeId::new(row.data_first))
            .ok_or_else(|| Unserved::Type("missing slice referent").at_machine(machine_id))?;
        let mut carrier =
            self.lower_type_for_reference(machine_id, type_reference, inner, spec_type_arguments)?;
        if let Some(ValueType::Record(record_id, _, _)) = &mut carrier
            && let Some(record) = self.records.get(*record_id)
            && matches!(record.shape, StorageShape::ElementView { access: None, .. })
            && record.multiplicity == StructuralMultiplicity::Linear
        {
            let identity = format!("borrowed#{}", record.identity);
            let existing = self
                .records
                .iter()
                .find_map(|(id, row)| (row.identity.as_ref() == identity.as_str()).then_some(id));
            *record_id = if let Some(id) = existing {
                id
            } else {
                let descriptor = RecordType {
                    identity: std::sync::Arc::from(identity),
                    multiplicity: StructuralMultiplicity::Affine,
                    ..record.clone()
                };
                self.record_metadata.push(LoweredRecordMetadata::default());
                self.records.push(descriptor)
            };
        }
        Ok(carrier)
    }

    pub(super) fn reference_storage(
        &mut self,
        machine: MachineId,
        inner: TypeId,
        syntax: Option<TypeReferenceHandle>,
        lowered: Option<ValueType>,
    ) -> Checked<Option<ValueType>> {
        let (Some(access), Some(value)) = (self.reference_access(inner), lowered) else {
            return Ok(lowered);
        };
        let access = match syntax
            .filter(|reference| reference.is_valid())
            .map(|reference| self.syntax.type_references.type_reference(reference))
        {
            Some(syntax_trees::types::TypeReferenceNode::Reference { access, .. }) => *access,
            _ => access,
        };
        let descriptor = self.intern_reference_record(
            machine,
            value,
            crate::lower::places::borrowed_access(access),
        )?;
        Ok(Some(ValueType::record(descriptor)))
    }

    pub(in crate::side_table_lowering) fn integer_family_sign(
        &self,
        owner_symbol: u32,
    ) -> Option<IntegerSign> {
        use symbol_resolved_trees::side_table::IntrinsicDeclaration;
        let intrinsic = self.resolved.intrinsic(owner_symbol);
        let unsigned = self.is_builtin_unsigned_width_symbol(owner_symbol)
            || matches!(intrinsic, Some(IntrinsicDeclaration::Unsigned));
        let signed = self.is_builtin_signed_width_symbol(owner_symbol)
            || matches!(intrinsic, Some(IntrinsicDeclaration::Signed));
        match (unsigned, signed) {
            (true, false) => Some(IntegerSign::Unsigned),
            (false, true) => Some(IntegerSign::Signed),
            (false, false) | (true, true) => None,
        }
    }

    pub(crate) fn lower_type_for_reference(
        &mut self,
        machine_id: MachineId,
        type_reference: TypeReferenceHandle,
        type_id: TypeId,
        spec_type_arguments: &[u32],
    ) -> Checked<Option<ValueType>> {
        if (!type_reference.is_valid()
            || (self.typed.type_pool.kind(type_id) == Some(TypeKind::GenericParam)
                && matches!(
                    self.syntax.type_references.type_reference(type_reference),
                    syntax_trees::types::TypeReferenceNode::Named(_)
                )
                && self
                    .resolved
                    .type_symbol(self.dense_index, type_reference)
                    .and_then(|sym| self.item_for_symbol(sym.raw()))
                    .is_none()))
            && self
                .active_spec_arg_ref_for_type_reference(type_reference)
                .is_none()
            && self.policy_for_type_reference(type_reference).is_none()
        {
            return self.lower_type(machine_id, type_id, spec_type_arguments);
        }
        self.lower_type_for_reference_full(machine_id, type_reference, type_id, spec_type_arguments)
    }

    #[inline(never)]
    fn lower_type_for_reference_full(
        &mut self,
        machine_id: MachineId,
        type_reference: TypeReferenceHandle,
        type_id: TypeId,
        spec_type_arguments: &[u32],
    ) -> Checked<Option<ValueType>> {
        if type_reference.is_valid()
            && self.typed.type_pool.kind(type_id) == Some(TypeKind::Machine)
        {
            let signature_handle = match self.syntax.type_references.type_reference(type_reference)
            {
                syntax_trees::types::TypeReferenceNode::Callable { signature } => Some(*signature),
                _ => self
                    .resolved
                    .type_symbol(self.dense_index, type_reference)
                    .and_then(|sym| self.item_for_symbol(sym.raw()))
                    .and_then(|item| match self.syntax.items.item(item) {
                        Item::TypeAlias(alias) if alias.expansion.is_valid() => {
                            match self.syntax.type_references.type_reference(alias.expansion) {
                                syntax_trees::types::TypeReferenceNode::Callable { signature } => {
                                    Some(*signature)
                                }
                                _ => None,
                            }
                        }
                        _ => None,
                    }),
            };
            if let Some(signature) = signature_handle {
                if self.callable_signature_for_type(type_id).is_none() {
                    self.bind_callable_signature(type_id, signature);
                }
                // Distinct callable aliases (for example `CloseSync<S>` vs `SettleAsync<S>`)
                // share one `TypeId` in `TypePool::intern_machine`, which keys only on
                // parameter and return types. Lower the referenced alias's exact signature
                // directly so its effects and contracts are never replaced by a colliding alias.
                let is_finite_family = self
                    .prepared
                    .finite_callable_rows
                    .iter()
                    .any(|&(raw, _, _)| raw == type_id.raw());
                if !is_finite_family {
                    let contract_id = self.lower_callable_row_with_signature(
                        machine_id,
                        type_id,
                        Some(signature),
                        spec_type_arguments,
                    )?;
                    if self.callable_contract_for_type(type_id).is_none() {
                        self.bind_type_callable_contract(type_id, contract_id);
                    }
                    return Ok(Some(ValueType::plain(ScalarType::Callable(contract_id))));
                }
            }
        }
        if type_reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::Reference { referee, .. } =
                *self.syntax.type_references.type_reference(type_reference)
        {
            if let Some(row) = self.typed.type_pool.row(type_id)
                && row.kind == TypeKind::Reference
                && let Some(inner_type_id) = TypeId::new(row.data_first)
                && !self
                    .typed
                    .type_pool
                    .row(inner_type_id)
                    .is_some_and(|inner| inner.kind == TypeKind::Slice)
            {
                let lowered = self.lower_type_for_reference(
                    machine_id,
                    referee,
                    inner_type_id,
                    spec_type_arguments,
                )?;
                // The outer loan is carried by the binding. Each inner loan
                // occupies a descriptor in the borrowed storage.
                return self.reference_storage(machine_id, inner_type_id, Some(referee), lowered);
            }
            if self
                .active_spec_arg_ref_for_type_reference(referee)
                .is_some()
            {
                return self.lower_type_for_reference(
                    machine_id,
                    referee,
                    type_id,
                    spec_type_arguments,
                );
            }
        }
        if let Some((tp_index, arg_ref)) =
            self.active_spec_arg_ref_for_type_reference(type_reference)
        {
            let concrete_type_id = spec_type_arguments
                .get(tp_index)
                .copied()
                .and_then(TypeId::new)
                .unwrap_or(type_id);
            let prev_refs = std::mem::take(&mut self.active_spec_type_arg_refs);
            let result = self.lower_type_for_reference(machine_id, arg_ref, concrete_type_id, &[]);
            self.active_spec_type_arg_refs = prev_refs;
            return result;
        }
        if let Some(view) =
            crate::side_table_lowering::views::placed(self, machine_id, type_reference)?
        {
            return Ok(Some(ValueType::record(view)));
        }
        if type_reference.is_valid()
            && !self.scalar_applications.is_empty()
            && let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } =
                *self.syntax.type_references.type_reference(type_reference)
            && self
                .syntax
                .type_references
                .constraints(constraints)
                .iter()
                .enumerate()
                .any(|(ordinal, _)| {
                    self.resolved
                        .constraint_domain(self.dense_index, type_reference, ordinal)
                        .is_some_and(|domain| {
                            self.scalar_applications
                                .iter()
                                .any(|application| application.declaration_symbol() == domain)
                        })
                })
            && let Some(ValueType::Scalar(scalar, _)) =
                self.lower_type(machine_id, type_id, spec_type_arguments)?
        {
            let qualification = self.resident_qualification(
                machine_id,
                scalar,
                type_reference,
                spec_type_arguments,
            )?;
            return Ok(Some(ValueType::Scalar(scalar, qualification)));
        }
        if type_reference.is_valid()
            && let Some(row) = self.typed.type_pool.row(type_id)
            && row.kind == TypeKind::GenericInstance
            && let Some(sign) = self.integer_family_sign(row.data_first)
            && let &[argument] = self.typed.type_pool.arguments_slice(row.data_second, row.data_third)
            && let Some(argument_kind) = TypeId::new(argument).and_then(|argument| self.typed.type_pool.kind(argument))
            // Closed arguments belong to ordinary type lowering, including invalid widths.
            && argument_kind != TypeKind::ConstInteger
            && let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } = self.syntax.type_references.type_reference(type_reference)
            && let &[width_ref] = self
                .syntax
                .type_references
                .type_reference_handles(*arguments)
            && let syntax_trees::types::TypeReferenceNode::ConstExpression(width_expr) =
                self.syntax.type_references.type_reference(width_ref)
            && let Some(bits) = self.evaluate_extent_expression(
                *width_expr,
                true,
                0,
                Some((machine_id, spec_type_arguments)),
            )
            && bits > 0
            && let Ok(width_bits) = u16::try_from(bits)
            && let Ok(integer_type) = IntegerType::new(sign, width_bits)
        {
            return Ok(Some(ValueType::plain(ScalarType::Integer(integer_type))));
        }
        // The type pool interns constrained arguments by carrier. Recover the exact
        // resident from this reference before consulting the carrier-only cache.
        if type_reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } =
                *self.syntax.type_references.type_reference(type_reference)
            && let Some(row) = self.typed.type_pool.row(type_id)
            && row.kind == TypeKind::GenericInstance
            && self.is_builtin_atomic_generic_symbol(row.data_first)
            && let &[resident] = self
                .syntax
                .type_references
                .type_reference_handles(arguments)
            && matches!(
                self.syntax.type_references.type_reference(resident),
                syntax_trees::types::TypeReferenceNode::Constrained { .. }
            )
        {
            let Some(inner) = self.type_reference_type(resident) else {
                return Err(Unserved::Type("atomic resident has no type").at_machine(machine_id));
            };
            let Some(ValueType::Scalar(scalar, _)) =
                self.lower_type(machine_id, inner, spec_type_arguments)?
            else {
                return Err(Unserved::Type("atomic resident is not scalar").at_machine(machine_id));
            };
            let qualification =
                self.resident_qualification(machine_id, scalar, resident, spec_type_arguments)?;
            return Ok(Some(ValueType::record(self.atomic_record(
                machine_id,
                scalar,
                qualification,
            )?)));
        }
        // Recover constrained scalar generic arguments on generic data records
        // (e.g. `AtomicCompareExchangeOutcome<u32 in AtMost<100>>`) before
        // falling through to the carrier-only `TypeId` cache.
        if type_reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } =
                *self.syntax.type_references.type_reference(type_reference)
            && let Some(row) = self.typed.type_pool.row(type_id)
            && row.kind == TypeKind::GenericInstance
            && !self.is_builtin_atomic_generic_symbol(row.data_first)
            && let &[resident] = self
                .syntax
                .type_references
                .type_reference_handles(arguments)
            && matches!(
                self.syntax.type_references.type_reference(resident),
                syntax_trees::types::TypeReferenceNode::Constrained { .. }
            )
            && let Some(inner) = self.type_reference_type(resident)
            && let Some(ValueType::Scalar(scalar, _)) =
                self.lower_type(machine_id, inner, spec_type_arguments)?
            && let Some(ValueType::Record(base_id, qual, mult)) =
                self.lower_type(machine_id, type_id, spec_type_arguments)?
        {
            let qualification =
                self.resident_qualification(machine_id, scalar, resident, spec_type_arguments)?;
            // Nominal markers belong only to fields which use the type parameter.
            // Re-lower those field references, including nested array elements,
            // instead of tagging every field of the same scalar width.
            if let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } =
                *self.syntax.type_references.type_reference(resident)
                && self
                    .syntax
                    .type_references
                    .constraints(constraints)
                    .iter()
                    .enumerate()
                    .all(|(ordinal, _)| {
                        self.constraint_definition(resident, ordinal)
                            .is_some_and(|domain| {
                                domain.predicate_presence
                                    == language_core::DomainPredicatePresence::Absent
                                    && domain.access_policy.is_none()
                            })
                    })
                && let Some(item) = self.item_for_symbol(row.data_first)
                && let Item::Data(definition) = self.syntax.items.item(item)
            {
                let qualified_id = self.qualify_generic_data_record(
                    machine_id,
                    base_id,
                    definition,
                    &[resident],
                    &[inner.raw()],
                    spec_type_arguments,
                )?;
                return Ok(Some(ValueType::Record(qualified_id, qual, mult)));
            }
            let qualified_id =
                self.qualified_scalar_carrier_record(machine_id, base_id, scalar, qualification)?;
            return Ok(Some(ValueType::Record(qualified_id, qual, mult)));
        }
        // A non-generic type alias (such as `VacantStorage = Extent in Granted & Vacant`)
        // may already have been expanded to its bare carrier `TypeId` in Stage 03.
        // Expand its syntax target before falling through so its declared domains are kept.
        if type_reference.is_valid()
            && !matches!(
                self.syntax.type_references.type_reference(type_reference),
                syntax_trees::types::TypeReferenceNode::Generic { .. }
            )
            && let Some(alias_symbol) = self
                .resolved
                .type_symbol(self.dense_index, type_reference)
                .map(SymbolId::raw)
            && !self.expanding_aliases.contains(&alias_symbol)
            && self.typed.type_pool.row(type_id).is_none_or(|row| {
                !matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                    || row.data_first != alias_symbol
            })
            && let Some(alias_item) = self.item_for_symbol(alias_symbol)
            && let Item::TypeAlias(alias) = self.syntax.items.item(alias_item)
            && alias.type_parameters.is_empty()
        {
            let target_ref = if alias.expansion.is_valid() {
                alias.expansion
            } else {
                alias.authored_expansion
            };
            let target_type = self.type_reference_type(target_ref).unwrap_or(type_id);
            self.expanding_aliases.push(alias_symbol);
            let result = self.lower_type_for_reference(machine_id, target_ref, target_type, &[]);
            self.expanding_aliases.pop();
            return result;
        }
        if type_reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } =
                *self.syntax.type_references.type_reference(type_reference)
            && let Some(alias_symbol) = self
                .resolved
                .type_symbol(self.dense_index, type_reference)
                .map(SymbolId::raw)
            && !self.expanding_aliases.contains(&alias_symbol)
            && self.typed.type_pool.row(type_id).is_none_or(|row| {
                !matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                    || row.data_first != alias_symbol
            })
            && let Some(alias_item) = self.item_for_symbol(alias_symbol)
            && let Item::TypeAlias(alias) = self.syntax.items.item(alias_item)
        {
            let argument_refs: Vec<TypeReferenceHandle> = self
                .syntax
                .type_references
                .type_reference_handles(arguments)
                .to_vec();
            let tparams_span = self
                .active_type_parameters
                .filter(|span| !span.is_empty())
                .or_else(|| {
                    let plan = self.machine_plan(machine_id)?;
                    let machine_span = self
                        .machine_decl(plan.source)
                        .map(|decl| self.effective_machine_type_parameters(Some(plan.source), decl))
                        .filter(|span| !span.is_empty());
                    machine_span.or_else(|| match plan.source {
                        MachineSource::ConformanceMember {
                            conformance_item, ..
                        } => match self.syntax.items.item(conformance_item) {
                            Item::Conformance(conf) if !conf.type_parameters.is_empty() => {
                                Some(conf.type_parameters)
                            }
                            _ => None,
                        },
                        _ => None,
                    })
                });
            let machine_tparams = tparams_span
                .map(|span| self.syntax.items.type_parameters(span))
                .unwrap_or(&[]);
            let alias_tparams = self
                .syntax
                .items
                .type_parameters(alias.type_parameters)
                .to_vec();
            let mut alias_instance_arguments = Vec::with_capacity(argument_refs.len());
            let mut alias_const_parameters = Vec::new();
            for (param_index, &arg_ref) in argument_refs.iter().enumerate() {
                let argument_symbol = match self.syntax.type_references.type_reference(arg_ref) {
                    syntax_trees::types::TypeReferenceNode::Named(_) => {
                        self.resolved.type_symbol(self.dense_index, arg_ref)
                    }
                    syntax_trees::types::TypeReferenceNode::ConstExpression(expression)
                        if matches!(
                            self.syntax.expressions.expression(*expression),
                            syntax_trees::expression::ExpressionNode::Name { .. }
                        ) =>
                    {
                        self.resolved
                            .expression_symbol(self.dense_index, *expression)
                    }
                    _ => None,
                };
                let resolved_raw = if let Some(symbol) = argument_symbol
                    && let Some(tp_index) = machine_tparams.iter().position(|parameter| {
                        self.resolved.parameter_symbol(parameter.name.source_span()) == Some(symbol)
                    })
                    && let Some(&concrete_raw) = spec_type_arguments.get(tp_index)
                {
                    concrete_raw
                } else if let syntax_trees::types::TypeReferenceNode::ConstExpression(expression) =
                    self.syntax.type_references.type_reference(arg_ref)
                    && let Some(evaluated) = self.evaluate_const_arg_expression(
                        *expression,
                        true,
                        0,
                        Some((machine_id, spec_type_arguments)),
                    )
                {
                    match evaluated {
                        super::services_and_symbols::EvaluatedConstArg::U64(uint_value) => {
                            self.intern_evaluated_const_u64_arg(uint_value)
                        }
                        super::services_and_symbols::EvaluatedConstArg::Bool(bool_value) => {
                            self.intern_evaluated_const_bool_arg(bool_value)
                        }
                        super::services_and_symbols::EvaluatedConstArg::Machine(sym) => {
                            prepared_source::side_table::encode_spec_symbol(sym).unwrap_or(0)
                        }
                    }
                } else {
                    self.type_reference_type(arg_ref).map_or(0, TypeId::raw)
                };
                if let Some(param) = alias_tparams.get(param_index)
                    && matches!(
                        param.kind,
                        syntax_trees::item::TypeParameterKind::Const { .. }
                            | syntax_trees::item::TypeParameterKind::Value { .. }
                    )
                    && let Some(value) = self.resolve_raw_const_arg_u64(resolved_raw)
                    && let Some(parameter) =
                        self.resolved.parameter_symbol(param.name.source_span())
                {
                    alias_const_parameters.push((parameter, value));
                }
                alias_instance_arguments.push(resolved_raw);
            }
            let prev_tparams = self.active_type_parameters;
            if !alias.type_parameters.is_empty() {
                self.active_type_parameters = Some(alias.type_parameters);
            }
            let saved_alias_const_parameters =
                std::mem::replace(&mut self.active_alias_const_params, alias_const_parameters);
            let target_ref = if alias.expansion.is_valid() {
                alias.expansion
            } else {
                alias.authored_expansion
            };
            self.expanding_aliases.push(alias_symbol);
            let expanded = self.lower_type_for_reference(
                machine_id,
                target_ref,
                type_id,
                &alias_instance_arguments,
            );
            self.expanding_aliases.pop();
            self.active_alias_const_params = saved_alias_const_parameters;
            self.active_type_parameters = prev_tparams;
            return expanded;
        }
        if let Some(argument_refs) = self.generic_argument_type_references(type_reference)
            && (!spec_type_arguments.is_empty()
                || argument_refs.iter().any(|&arg| {
                    arg.is_valid()
                        && (self.type_reference_has_constrained_descendant(arg)
                            || matches!(
                                self.syntax.type_references.type_reference(arg),
                                syntax_trees::types::TypeReferenceNode::ConstExpression(_)
                                    | syntax_trees::types::TypeReferenceNode::StaticSelection(_)
                            )
                            || (matches!(
                                self.syntax.type_references.type_reference(arg),
                                syntax_trees::types::TypeReferenceNode::Named(_)
                            ) && self
                                .resolved
                                .type_symbol(self.dense_index, arg)
                                .is_some_and(|sym| {
                                    self.resolved.variant_owner(sym).is_some()
                                        || self.machine_source_for_symbol(sym.raw()).is_some()
                                })))
                }))
            && let Some(row) = self.typed.type_pool.row(type_id)
            && row.kind == TypeKind::GenericInstance
        {
            let owner_symbol = row.data_first;
            let ref_symbol = self
                .resolved
                .type_symbol(self.dense_index, type_reference)
                .map(SymbolId::raw);
            let raw_instance_arguments: Vec<u32> = self
                .typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third)
                .to_vec();
            let tparams_span = self
                .active_type_parameters
                .filter(|span| !span.is_empty())
                .or_else(|| {
                    let plan = self.machine_plan(machine_id)?;
                    let machine_span = self
                        .machine_decl(plan.source)
                        .map(|decl| self.effective_machine_type_parameters(Some(plan.source), decl))
                        .filter(|span| !span.is_empty());
                    machine_span.or_else(|| match plan.source {
                        MachineSource::ConformanceMember {
                            conformance_item, ..
                        } => match self.syntax.items.item(conformance_item) {
                            Item::Conformance(conf) if !conf.type_parameters.is_empty() => {
                                Some(conf.type_parameters)
                            }
                            _ => None,
                        },
                        _ => None,
                    })
                });
            if ref_symbol.is_none_or(|sym| sym == owner_symbol)
                && !argument_refs.is_empty()
                && argument_refs.len() <= raw_instance_arguments.len()
            {
                let machine_tparams = tparams_span
                    .map(|span| self.syntax.items.type_parameters(span))
                    .unwrap_or(&[]);
                let mut instance_arguments = Vec::with_capacity(raw_instance_arguments.len());
                let mut substituted_any = false;
                for (&arg_ref, &raw_arg) in argument_refs.iter().zip(raw_instance_arguments.iter())
                {
                    let mut symbol_ref = arg_ref;
                    while symbol_ref.is_valid()
                        && let syntax_trees::types::TypeReferenceNode::Constrained {
                            base_type, ..
                        } = *self.syntax.type_references.type_reference(symbol_ref)
                    {
                        symbol_ref = base_type;
                    }
                    let argument_symbol = if symbol_ref.is_valid() {
                        match self.syntax.type_references.type_reference(symbol_ref) {
                            syntax_trees::types::TypeReferenceNode::Named(_) => {
                                self.resolved.type_symbol(self.dense_index, symbol_ref)
                            }
                            syntax_trees::types::TypeReferenceNode::StaticSelection(selection) => {
                                self.resolved
                                    .static_argument_symbol(self.dense_index, selection)
                                    .or_else(|| {
                                        self.resolved.type_symbol(self.dense_index, symbol_ref)
                                    })
                            }
                            syntax_trees::types::TypeReferenceNode::ConstExpression(expression)
                                if matches!(
                                    self.syntax.expressions.expression(*expression),
                                    syntax_trees::expression::ExpressionNode::Name { .. }
                                ) =>
                            {
                                self.resolved
                                    .expression_symbol(self.dense_index, *expression)
                            }
                            _ => None,
                        }
                    } else {
                        None
                    };
                    if let Some(symbol) = argument_symbol
                        && let Some(tp_index) = self
                            .boundary_method
                            .and_then(|signature| {
                                self.boundary_extent_index(
                                    signature,
                                    symbol,
                                    spec_type_arguments.len(),
                                )
                            })
                            .or_else(|| {
                                machine_tparams.iter().position(|parameter| {
                                    self.resolved.parameter_symbol(parameter.name.source_span())
                                        == Some(symbol)
                                })
                            })
                        && let Some(&concrete_raw) = spec_type_arguments.get(tp_index)
                    {
                        instance_arguments.push(concrete_raw);
                        substituted_any = true;
                    } else if let Some(arg_type) = TypeId::new(raw_arg)
                        && let Some(arg_row) = self.typed.type_pool.row(arg_type)
                        && arg_row.kind == TypeKind::GenericParam
                        && let Some(&concrete_raw) =
                            spec_type_arguments.get(arg_row.data_second as usize)
                    {
                        instance_arguments.push(concrete_raw);
                        substituted_any = true;
                    } else if arg_ref.is_valid()
                        && let syntax_trees::types::TypeReferenceNode::ConstExpression(expression) =
                            self.syntax.type_references.type_reference(arg_ref)
                        && let Some(evaluated) = self.evaluate_const_arg_expression(
                            *expression,
                            true,
                            0,
                            Some((machine_id, spec_type_arguments)),
                        )
                    {
                        let encoded = match evaluated {
                            super::services_and_symbols::EvaluatedConstArg::U64(uint_value) => {
                                self.intern_evaluated_const_u64_arg(uint_value)
                            }
                            super::services_and_symbols::EvaluatedConstArg::Bool(bool_value) => {
                                self.intern_evaluated_const_bool_arg(bool_value)
                            }
                            super::services_and_symbols::EvaluatedConstArg::Machine(sym) => {
                                prepared_source::side_table::encode_spec_symbol(sym)
                                    .unwrap_or(raw_arg)
                            }
                        };
                        instance_arguments.push(encoded);
                        substituted_any = true;
                    } else if let Some(sym) = argument_symbol
                        && (self.resolved.variant_owner(sym).is_some()
                            || self.machine_source_for_symbol(sym.raw()).is_some())
                        && let Some(encoded) =
                            prepared_source::side_table::encode_spec_symbol(sym.raw())
                    {
                        instance_arguments.push(encoded);
                        substituted_any = true;
                    } else {
                        instance_arguments.push(raw_arg);
                    }
                }
                if argument_refs.len() < raw_instance_arguments.len() {
                    instance_arguments
                        .extend_from_slice(&raw_instance_arguments[argument_refs.len()..]);
                }
                if (substituted_any
                    || argument_refs.iter().any(|&arg| {
                        self.type_reference_has_constrained_descendant(arg)
                            || (!spec_type_arguments.is_empty()
                                && self
                                    .type_reference_has_spec_param_descendant(arg, machine_tparams))
                    }))
                    && let Some(item_handle) = self.item_for_symbol(owner_symbol)
                    && let Item::Data(definition) = self.syntax.items.item(item_handle)
                {
                    let record_id = if substituted_any {
                        self.materialize_data_record(
                            machine_id,
                            owner_symbol,
                            definition,
                            &instance_arguments,
                            spec_type_arguments,
                            None,
                        )?
                    } else if let Some(ValueType::Record(base_id, _, _)) =
                        self.lower_type(machine_id, type_id, spec_type_arguments)?
                    {
                        base_id
                    } else {
                        self.materialize_data_record(
                            machine_id,
                            owner_symbol,
                            definition,
                            &instance_arguments,
                            spec_type_arguments,
                            None,
                        )?
                    };
                    let qualified_id = self.qualify_generic_data_record(
                        machine_id,
                        record_id,
                        definition,
                        &argument_refs,
                        &instance_arguments,
                        spec_type_arguments,
                    )?;
                    return Ok(Some(ValueType::record(qualified_id)));
                }
            }
        }
        if spec_type_arguments.is_empty()
            && let Some(argument_refs) = self.generic_argument_type_references(type_reference)
            && let Some(row) = self.typed.type_pool.row(type_id)
            && row.kind == TypeKind::GenericInstance
            && !self.is_builtin_atomic_generic_symbol(row.data_first)
        {
            let owner_symbol = row.data_first;
            let raw_instance_arguments: Vec<u32> = self
                .typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third)
                .to_vec();
            if !argument_refs.is_empty()
                && argument_refs.len() <= raw_instance_arguments.len()
                && let Some(item_handle) = self.item_for_symbol(owner_symbol)
                && let Item::Data(definition) = self.syntax.items.item(item_handle)
            {
                let mut instance_arguments = Vec::with_capacity(raw_instance_arguments.len());
                let mut encoded_static_machine = false;
                for (&arg_ref, &raw_arg) in argument_refs.iter().zip(raw_instance_arguments.iter())
                {
                    if arg_ref.is_valid()
                        && matches!(
                            self.syntax.type_references.type_reference(arg_ref),
                            syntax_trees::types::TypeReferenceNode::Named(_)
                        )
                        && let Some(symbol) = self.resolved.type_symbol(self.dense_index, arg_ref)
                        && self.machine_source_for_symbol(symbol.raw()).is_some()
                        && let Some(encoded) =
                            prepared_source::side_table::encode_spec_symbol(symbol.raw())
                    {
                        instance_arguments.push(encoded);
                        encoded_static_machine = true;
                    } else {
                        instance_arguments.push(raw_arg);
                    }
                }
                if argument_refs.len() < raw_instance_arguments.len() {
                    instance_arguments
                        .extend_from_slice(&raw_instance_arguments[argument_refs.len()..]);
                }
                if encoded_static_machine {
                    let record_id = self.materialize_data_record(
                        machine_id,
                        owner_symbol,
                        definition,
                        &instance_arguments,
                        spec_type_arguments,
                        None,
                    )?;
                    let qualified_id = self.qualify_generic_data_record(
                        machine_id,
                        record_id,
                        definition,
                        &argument_refs,
                        &instance_arguments,
                        spec_type_arguments,
                    )?;
                    return Ok(Some(ValueType::record(qualified_id)));
                }
                if argument_refs
                    .iter()
                    .any(|&arg| self.type_reference_has_constrained_descendant(arg))
                    && let Some(ValueType::Record(base_id, qual, mult)) =
                        self.lower_type(machine_id, type_id, spec_type_arguments)?
                {
                    let qualified_id = self.qualify_generic_data_record(
                        machine_id,
                        base_id,
                        definition,
                        &argument_refs,
                        &raw_instance_arguments,
                        spec_type_arguments,
                    )?;
                    return Ok(Some(ValueType::Record(qualified_id, qual, mult)));
                }
            }
        }
        if type_reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::FixedArray {
                element_type,
                ref length,
            } = *self.syntax.type_references.type_reference(type_reference)
            && (self.type_reference_has_nested_constraint(element_type)
                || self
                    .active_spec_arg_ref_for_type_reference(element_type)
                    .is_some()
                || matches!(
                    length,
                    syntax_trees::types::FixedArrayLength::ConstParameter(_)
                        | syntax_trees::types::FixedArrayLength::Expression(_)
                ))
            && let Some(row) = self.typed.type_pool.row(type_id)
            && row.kind == TypeKind::Array
        {
            let extent_override = match length {
                syntax_trees::types::FixedArrayLength::Expression(len_ref) => {
                    match self.syntax.type_references.type_reference(*len_ref) {
                        syntax_trees::types::TypeReferenceNode::ConstExpression(expr_handle) => {
                            self.evaluate_extent_expression(
                                *expr_handle,
                                true,
                                0,
                                Some((machine_id, spec_type_arguments)),
                            )
                            .map(terminal_psi::ArrayExtent::Literal)
                        }
                        _ => None,
                    }
                }
                _ => None,
            };
            return self.lower_fixed_array_with_extent(
                machine_id,
                type_id,
                row.data_first,
                Some(element_type),
                spec_type_arguments,
                extent_override,
            );
        }
        let mut prelowered_slice_base: Option<ValueType> = None;
        let constraint_ref = if type_reference.is_valid() {
            match *self.syntax.type_references.type_reference(type_reference) {
                syntax_trees::types::TypeReferenceNode::Reference { referee, .. }
                    if matches!(
                        self.syntax.type_references.type_reference(referee),
                        syntax_trees::types::TypeReferenceNode::Constrained { .. }
                    ) =>
                {
                    referee
                }
                _ => type_reference,
            }
        } else {
            type_reference
        };
        let has_outer_constraints = constraint_ref.is_valid()
            && matches!(
                self.syntax.type_references.type_reference(constraint_ref),
                syntax_trees::types::TypeReferenceNode::Constrained { .. }
            );
        if type_reference.is_valid() {
            let inner_ref = match *self.syntax.type_references.type_reference(type_reference) {
                syntax_trees::types::TypeReferenceNode::Constrained { base_type, .. } => base_type,
                _ => type_reference,
            };
            let slice_with_constraint = match *self.syntax.type_references.type_reference(inner_ref)
            {
                syntax_trees::types::TypeReferenceNode::Reference {
                    access, referee, ..
                } => {
                    let slice_ref = match *self.syntax.type_references.type_reference(referee) {
                        syntax_trees::types::TypeReferenceNode::Constrained {
                            base_type, ..
                        } => base_type,
                        _ => referee,
                    };
                    if let syntax_trees::types::TypeReferenceNode::Slice { element_type } =
                        *self.syntax.type_references.type_reference(slice_ref)
                        && self.type_reference_has_nested_constraint(element_type)
                        && let Some(row) = self.typed.type_pool.row(type_id)
                    {
                        if row.kind == TypeKind::Reference
                            && let Some(inner_type_id) = TypeId::new(row.data_first)
                            && let Some(inner_row) = self.typed.type_pool.row(inner_type_id)
                            && inner_row.kind == TypeKind::Slice
                            && let Some(element_type_id) = TypeId::new(inner_row.data_first)
                        {
                            let structural_access = match access {
                                language_core::ReferenceAccess::Shared => {
                                    StructuralAccess::SharedBorrow
                                }
                                language_core::ReferenceAccess::Mutable => {
                                    StructuralAccess::MutableBorrow
                                }
                                language_core::ReferenceAccess::WriteOnly => {
                                    StructuralAccess::WriteOnlyBorrow
                                }
                            };
                            Some((element_type, element_type_id, Some(structural_access)))
                        } else if row.kind == TypeKind::Slice
                            && let Some(element_type_id) = TypeId::new(row.data_first)
                        {
                            Some((element_type, element_type_id, None))
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                }
                syntax_trees::types::TypeReferenceNode::Slice { element_type } => {
                    if self.type_reference_has_nested_constraint(element_type)
                        && let Some(row) = self.typed.type_pool.row(type_id)
                        && row.kind == TypeKind::Slice
                        && let Some(element_type_id) = TypeId::new(row.data_first)
                    {
                        Some((element_type, element_type_id, None))
                    } else {
                        None
                    }
                }
                _ => None,
            };
            if let Some((element_type, element_type_id, access)) = slice_with_constraint {
                let element_value = self
                    .lower_type_for_reference(
                        machine_id,
                        element_type,
                        element_type_id,
                        spec_type_arguments,
                    )?
                    .ok_or_else(|| {
                        Unserved::Type("unit element type in slice").at_machine(machine_id)
                    })?;
                let (element_record_id, qualification) = match element_value {
                    ValueType::Scalar(scalar_type, qual) => (
                        self.intern_scalar_element_record(
                            scalar_type,
                            Qualification {
                                policy: qual.policy,
                                domains: crate::body::DomainSet::EMPTY,
                            },
                        ),
                        Qualification {
                            policy: None,
                            domains: qual.domains,
                        },
                    ),
                    ValueType::Record(record_id, qual, _) => (record_id, qual),
                    ValueType::Rigid(_) => {
                        return Err(
                            Unserved::Type("rigid element type in slice").at_machine(machine_id)
                        );
                    }
                };
                let slice_record_id = if let Some(structural_access) = access {
                    self.intern_collection_view_record(
                        element_record_id,
                        qualification,
                        structural_access,
                    )
                } else {
                    self.intern_unborrowed_slice_record(element_record_id, qualification)
                };
                if !has_outer_constraints {
                    return Ok(Some(ValueType::record(slice_record_id)));
                }
                prelowered_slice_base = Some(ValueType::record(slice_record_id));
            }
        }
        let base = match prelowered_slice_base {
            Some(base) => Some(base),
            None => {
                if constraint_ref == type_reference
                    && let syntax_trees::types::TypeReferenceNode::Constrained { base_type, .. } =
                        *self.syntax.type_references.type_reference(constraint_ref)
                    && base_type.is_valid()
                    && base_type != type_reference
                {
                    self.lower_type_for_reference(
                        machine_id,
                        base_type,
                        type_id,
                        spec_type_arguments,
                    )?
                } else {
                    self.lower_type(machine_id, type_id, spec_type_arguments)?
                }
            }
        };
        let mut base = base
            .map(|ty| {
                crate::side_table_lowering::access::qualify(
                    self,
                    machine_id,
                    constraint_ref,
                    ty,
                    spec_type_arguments,
                )
            })
            .transpose()?;
        if let Some(ValueType::Record(carrier, mut qualification, regions)) = base
            && constraint_ref.is_valid()
            && let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } =
                self.syntax.type_references.type_reference(constraint_ref)
        {
            for (ordinal, constraint) in self
                .syntax
                .type_references
                .constraints(*constraints)
                .iter()
                .enumerate()
            {
                if let Some(definition) = self.constraint_definition(constraint_ref, ordinal)
                    && let Some(domain) =
                        crate::side_table_lowering::access::domain_symbol(self, definition)
                            .and_then(SymbolId::new)
                    && let Some(instance) = self.nominal_instance(
                        machine_id,
                        carrier,
                        domain,
                        constraint.arguments,
                        spec_type_arguments,
                    )?
                {
                    qualification.domains =
                        qualification.domains.with(instance).ok_or_else(|| {
                            Unserved::Type("invalid nominal domain set").at_machine(machine_id)
                        })?;
                }
            }
            return Ok(Some(ValueType::Record(carrier, qualification, regions)));
        }
        if let Some(ValueType::Scalar(scalar, mut qualification)) = base
            && type_reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } =
                self.syntax.type_references.type_reference(type_reference)
        {
            let mut changed = false;
            for (ordinal, constraint) in self
                .syntax
                .type_references
                .constraints(*constraints)
                .iter()
                .enumerate()
            {
                if let Some(definition) = self.constraint_definition(type_reference, ordinal)
                    && let Some(domain) =
                        crate::side_table_lowering::access::domain_symbol(self, definition)
                            .and_then(SymbolId::new)
                {
                    for instance in self.scalar_nominal_with_ancestors(
                        machine_id,
                        scalar,
                        domain,
                        constraint.arguments,
                    )? {
                        if !qualification.domains.contains(instance) {
                            qualification.domains =
                                qualification.domains.with(instance).ok_or_else(|| {
                                    Unserved::Type("invalid nominal domain set")
                                        .at_machine(machine_id)
                                })?;
                            changed = true;
                        }
                    }
                }
            }
            if changed {
                base = Some(ValueType::Scalar(scalar, qualification));
            }
        }
        if let (Some(ty), Some(policy)) = (base, self.policy_for_type_reference(type_reference)) {
            let mut qualification = ty.qualification();
            qualification.policy = Some(policy);
            Ok(ty.qualified(qualification).or(Some(ty)))
        } else {
            Ok(base)
        }
    }

    pub(in crate::side_table_lowering) fn boolean_scalar(
        &self,
        type_id: TypeId,
    ) -> Option<ScalarType> {
        let row = self.typed.type_pool.row(type_id)?;
        if row.is_truth_only_boolean() {
            return Some(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            ));
        }
        ScalarType::boolean_storage_type(row.boolean_width()?)
    }

    pub(super) fn integer_or_boolean_scalar(&self, type_id: TypeId) -> Option<ScalarType> {
        self.boolean_scalar(type_id)
            .or_else(|| self.integer_type(type_id).map(ScalarType::Integer))
    }

    pub(in crate::side_table_lowering) fn domain_scalar(
        &self,
        type_id: TypeId,
    ) -> Option<ScalarType> {
        match type_id {
            TypeId::F32 => Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary32)),
            TypeId::F64 => Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary64)),
            _ => self.integer_or_boolean_scalar(type_id),
        }
    }

    pub(in crate::side_table_lowering) fn integer_type(
        &self,
        type_id: TypeId,
    ) -> Option<IntegerType> {
        let row = self.typed.type_pool.row(type_id)?;
        if row.kind != TypeKind::Int {
            return None;
        }
        match type_id {
            TypeId::ADDRESS => Some(self.target.address_type),
            _ if row.data_second == 0 && row.data_third == 1 => {
                let sign = if row.data_first != 0 {
                    IntegerSign::Signed
                } else {
                    IntegerSign::Unsigned
                };
                Some(IntegerType::unbounded(sign))
            }
            _ => {
                let sign = if row.data_first != 0 {
                    IntegerSign::Signed
                } else {
                    IntegerSign::Unsigned
                };
                let bits = u16::try_from(row.data_second).ok()?;
                IntegerType::new(sign, bits).ok()
            }
        }
    }
}
