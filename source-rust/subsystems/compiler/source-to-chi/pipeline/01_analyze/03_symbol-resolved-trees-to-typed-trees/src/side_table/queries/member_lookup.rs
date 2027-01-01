// We check conformance signature compatibility and operational refinements, look up trait/operation/data/variant members, scope generic parameters, and type build-facet method calls.

use super::*;

impl<'input> SideTableTyper<'input> {
    pub(super) fn reference_lifetime(
        &self,
        type_ref: TypeReferenceHandle,
    ) -> Option<LifetimeBinding> {
        self.lifetime_binding(self.reference_lifetime_name(type_ref)?)
    }

    pub(super) fn signatures_compatible(
        &self,
        expected_signature: TypeId,
        actual_signature: TypeId,
    ) -> bool {
        self.types_compatible_for_conformance(expected_signature, actual_signature, 0)
    }

    pub(super) fn types_compatible_for_conformance(
        &self,
        expected_type: TypeId,
        actual_type: TypeId,
        depth: u8,
    ) -> bool {
        if depth > 12 {
            return false;
        }
        if expected_type == actual_type
            || self
                .typed
                .type_pool
                .types_compatible(expected_type, actual_type)
        {
            return true;
        }
        let (Some(exp_row), Some(act_row)) = (
            self.typed.type_pool.row(expected_type),
            self.typed.type_pool.row(actual_type),
        ) else {
            return false;
        };
        match (exp_row.kind, act_row.kind) {
            // Alpha-renamed method-level generic parameters at the same parameter position match.
            (TypeKind::GenericParam, TypeKind::GenericParam) => {
                exp_row.data_second == act_row.data_second
            }
            (TypeKind::Reference, TypeKind::Reference)
                if exp_row.data_second == act_row.data_second =>
            {
                match (
                    TypeId::new(exp_row.data_first),
                    TypeId::new(act_row.data_first),
                ) {
                    (Some(exp_inner), Some(act_inner)) => {
                        self.types_compatible_for_conformance(exp_inner, act_inner, depth + 1)
                    }
                    _ => false,
                }
            }
            (TypeKind::Slice, TypeKind::Slice) | (TypeKind::Array, TypeKind::Array) => {
                match (
                    TypeId::new(exp_row.data_first),
                    TypeId::new(act_row.data_first),
                ) {
                    (Some(exp_elem), Some(act_elem)) => {
                        self.types_compatible_for_conformance(exp_elem, act_elem, depth + 1)
                    }
                    _ => false,
                }
            }
            (TypeKind::GenericInstance, TypeKind::GenericInstance)
                if exp_row.data_first == act_row.data_first
                    && exp_row.data_third == act_row.data_third =>
            {
                let owner_sym = exp_row.data_first;
                let exp_arguments = self
                    .typed
                    .type_pool
                    .arguments_slice(exp_row.data_second, exp_row.data_third);
                let act_arguments = self
                    .typed
                    .type_pool
                    .arguments_slice(act_row.data_second, act_row.data_third);
                exp_arguments
                    .iter()
                    .zip(act_arguments.iter())
                    .enumerate()
                    .all(|(arg_index, (&e_raw, &a_raw))| {
                        match (TypeId::new(e_raw), TypeId::new(a_raw)) {
                            (Some(expected_arg), Some(actual_arg)) => {
                                let is_const_parameter = self
                                    .generic_params
                                    .is_const_param(owner_sym, arg_index as u32);
                                if is_const_parameter {
                                    self.const_arguments_compatible(expected_arg, actual_arg)
                                } else {
                                    self.types_compatible_for_conformance(
                                        expected_arg,
                                        actual_arg,
                                        depth + 1,
                                    )
                                }
                            }
                            _ => false,
                        }
                    })
            }
            (TypeKind::Machine, TypeKind::Machine)
                if exp_row.data_second == act_row.data_second =>
            {
                let exp_parameters = self
                    .typed
                    .type_pool
                    .arguments_slice(exp_row.data_first, exp_row.data_second);
                let act_parameters = self
                    .typed
                    .type_pool
                    .arguments_slice(act_row.data_first, act_row.data_second);
                let params_ok =
                    exp_parameters
                        .iter()
                        .zip(act_parameters.iter())
                        .all(|(&exp_raw, &act_raw)| {
                            match (TypeId::new(exp_raw), TypeId::new(act_raw)) {
                                (Some(exp_p), Some(act_p)) => {
                                    self.types_compatible_for_conformance(exp_p, act_p, depth + 1)
                                }
                                _ => false,
                            }
                        });
                let ret_ok = match (
                    TypeId::new(exp_row.data_third),
                    TypeId::new(act_row.data_third),
                ) {
                    (Some(exp_ret), Some(act_ret)) => {
                        self.types_compatible_for_conformance(exp_ret, act_ret, depth + 1)
                    }
                    _ => false,
                };
                params_ok && ret_ok
            }
            _ => false,
        }
    }

    pub(super) fn is_shared_u8_slice(&self, type_id: TypeId) -> bool {
        let Some(ref_row) = self.typed.type_pool.row(type_id) else {
            return false;
        };
        if ref_row.kind != TypeKind::Reference || ref_row.data_second != 0 {
            return false;
        }
        let Some(inner_id) = TypeId::new(ref_row.data_first) else {
            return false;
        };
        let Some(slice_row) = self.typed.type_pool.row(inner_id) else {
            return false;
        };
        slice_row.kind == TypeKind::Slice && TypeId::new(slice_row.data_first) == Some(TypeId::U8)
    }

    pub(super) fn lookup_trait_method_by_symbol(
        &self,
        trait_sym: u32,
        method_name: &str,
    ) -> Option<&TraitMethodEntry> {
        let schema = self.find_trait_schema(trait_sym)?;
        schema
            .methods
            .iter()
            .find(|method| method.name.as_ref() == method_name)
    }

    // A qualified operation field must belong to the receiver's actual ancestry.
    // Two paths to the same declaration and application describe a single field.
    pub(super) fn operation_field(
        &mut self,
        owner: u32,
        name: &str,
        origin: Option<&str>,
    ) -> Option<TypeId> {
        let schema = self.find_trait_schema(owner)?;
        if origin.is_none_or(|origin| origin == schema.name.as_ref())
            && let Some(method) = schema
                .methods
                .iter()
                .find(|method| method.name.as_ref() == name)
        {
            return Some(method.signature_type);
        }
        let mut pending = schema.parent_applications.to_vec();
        if let Some(refined) = schema.refined_application {
            pending.push(refined);
        }
        let mut seen = Vec::new();
        let mut selected = None;
        while let Some(application) = pending.pop() {
            if seen.contains(&application) {
                continue;
            }
            if seen.len() >= self.trait_schemas.len() {
                return None;
            }
            seen.push(application);
            let row = self.typed.type_pool.row(application)?;
            let &parent_index = self.trait_schema_by_symbol.get(row.data_first)?;
            let parent = &self.trait_schemas[parent_index];
            let arguments = match row.kind {
                TypeKind::Data => &[][..],
                TypeKind::GenericInstance => self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third),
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
                | TypeKind::ClassifiedScalar => return None,
            };
            if arguments.len() != parent.type_param_count as usize {
                return None;
            }
            let bindings =
                generic_bindings_for_owner(&self.generic_params, parent.symbol_id, arguments);
            if origin.is_none_or(|origin| origin == parent.name.as_ref())
                && let Some(method) = parent
                    .methods
                    .iter()
                    .find(|method| method.name.as_ref() == name)
            {
                if selected.is_some() {
                    return None;
                }
                selected = Some(substitute_type(
                    &mut self.typed.type_pool,
                    method.signature_type,
                    &bindings,
                ));
            }
            for &ancestor in parent.parent_applications.iter() {
                pending.push(substitute_type(
                    &mut self.typed.type_pool,
                    ancestor,
                    &bindings,
                ));
            }
            if let Some(refined) = parent.refined_application {
                pending.push(substitute_type(
                    &mut self.typed.type_pool,
                    refined,
                    &bindings,
                ));
            }
        }
        selected
    }

    /// Build and Product captures can each supply an authenticated copy of
    /// layout.omg. Select in the caller's dependency scope even if no type
    /// annotation keeps an explicit import live.
    pub(super) fn installed_data(
        &self,
        kind: IntrinsicDeclaration,
        caller: Option<SourceId>,
    ) -> Option<SymbolId> {
        let build = caller.map(|source| self.resolved.build_sources.contains(&source));
        let mut matching = self
            .resolved
            .intrinsics
            .iter()
            .filter_map(|&(symbol, found)| {
                (found == kind
                    && build.is_none_or(|scope| {
                        self.data_sources.get(symbol.raw()).is_some_and(|source| {
                            self.resolved.build_sources.contains(source) == scope
                        })
                    }))
                .then_some(symbol)
            });
        let symbol = matching.next()?;
        matching.next().is_none().then_some(symbol)
    }

    pub(super) fn atomic_element_type(&mut self, carrier: TypeId) -> Option<TypeId> {
        let row = self.typed.type_pool.row(carrier)?;
        if !matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance) {
            return None;
        }
        let name = self.data_names.get(row.data_first).copied()?;
        if !name.starts_with("Atomic") {
            return None;
        }
        if name == "Atomic" && row.kind == TypeKind::GenericInstance && row.data_third >= 1 {
            let arguments = self
                .typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third);
            return TypeId::new(arguments[0]);
        }
        match name {
            "AtomicBool" => self.typed.type_pool.intern_boolean(8),
            "AtomicU8" => Some(TypeId::U8),
            "AtomicU16" => Some(TypeId::U16),
            "AtomicU32" => Some(TypeId::U32),
            "AtomicU64" => Some(TypeId::U64),
            "AtomicU128" => Some(self.typed.type_pool.intern(TypeKind::Int, 0, 128, 0)),
            "AtomicI8" => Some(TypeId::I8),
            "AtomicI16" => Some(TypeId::I16),
            "AtomicI32" => Some(TypeId::I32),
            "AtomicI64" => Some(TypeId::I64),
            _ => None,
        }
    }

    pub(super) fn same_atomic_carrier(&self, expected: TypeId, actual: TypeId) -> bool {
        let atomic_key = |ty: TypeId| -> Option<(u8, u32, u32)> {
            let row = self.typed.type_pool.row(ty)?;
            if !matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance) {
                return None;
            }
            let name = self.data_names.get(row.data_first).copied()?;
            if !name.starts_with("Atomic") {
                return None;
            }
            if name == "Atomic" && row.kind == TypeKind::GenericInstance && row.data_third >= 1 {
                let arguments = self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third);
                let element = TypeId::new(arguments[0])?;
                let elem_row = self.typed.type_pool.row(element)?;
                if elem_row.kind == TypeKind::Bool && elem_row.boolean_width() == Some(8) {
                    return Some((0, 0, 8));
                }
                if elem_row.kind == TypeKind::Int
                    && elem_row.data_third == 0
                    && elem_row.data_second > 0
                {
                    return Some((1, elem_row.data_first, elem_row.data_second));
                }
                return None;
            }
            match name {
                "AtomicBool" => Some((0, 0, 8)),
                "AtomicU8" => Some((1, 0, 8)),
                "AtomicU16" => Some((1, 0, 16)),
                "AtomicU32" => Some((1, 0, 32)),
                "AtomicU64" => Some((1, 0, 64)),
                "AtomicU128" => Some((1, 0, 128)),
                "AtomicI8" => Some((1, 1, 8)),
                "AtomicI16" => Some((1, 1, 16)),
                "AtomicI32" => Some((1, 1, 32)),
                "AtomicI64" => Some((1, 1, 64)),
                _ => None,
            }
        };
        matches!((atomic_key(expected), atomic_key(actual)), (Some(left), Some(right)) if left == right)
    }

    pub(super) fn method_owner(&self, selected: SymbolId) -> SymbolId {
        self.resolved
            .trait_method(selected)
            .map(|(owner, _)| owner)
            .or_else(|| self.resolved.conformance_member_owner(selected))
            .unwrap_or(selected)
    }

    pub(super) fn conformance_method_entry(
        &self,
        owner: SymbolId,
        name: &str,
    ) -> Option<&ConformanceMethod> {
        let mut members = self.conformance_member_types.iter().filter(|method| {
            method.conformance_symbol == owner.raw() && method.name.as_ref() == name
        });
        let member = members.next()?;
        members.next().is_none().then_some(member)
    }

    pub(super) fn member_signature(&self, selected: SymbolId, name: &str) -> Option<TypeId> {
        let owner = self.method_owner(selected);
        if let Some((_, ordinal)) = self.resolved.trait_method(selected) {
            return self
                .find_trait_schema(owner.raw())?
                .methods
                .get(ordinal as usize)
                .map(|method| method.signature_type);
        }
        self.conformance_method_entry(owner, name)
            .map(|method| method.signature)
            .or_else(|| {
                self.lookup_trait_method_by_symbol(owner.raw(), name)
                    .map(|method| method.signature_type)
            })
    }

    pub(super) fn check_operational_refinements(
        &mut self,
        alias: SymbolId,
        required: SymbolId,
        fallback: SourceSpan,
    ) {
        let Some(schema) = self.find_trait_schema(required.raw()) else {
            return;
        };
        let Item::Trait(bound) = self.ast.items.item(schema.declaration) else {
            return;
        };
        if bound.refinement_clauses.is_empty() {
            return;
        }
        let methods = self
            .conformance_member_types
            .iter()
            .filter(|method| method.conformance_symbol == alias.raw());
        for clause in &bound.refinement_clauses {
            if let Some(name) = &clause.requirement
                && !methods
                    .clone()
                    .any(|method| method.name.as_ref() == name.as_str(self.ast))
            {
                self.record_refusal(TypeRefusalKind::ContractMismatch, fallback, None, None);
                return;
            }
        }
        let base = bound
            .refines
            .and_then(|base| self.resolved.type_symbol(self.dense_index, base));
        // Check the same supplied methods as before, including inherited
        // defaults. Rank failures by declaration order even if the alias
        // implements the operations in another order.
        let failure = methods
            .filter_map(|method| {
                let (axis, limit) = bound.refinement_clauses.iter().find_map(|clause| {
                    if clause
                        .requirement
                        .as_ref()
                        .is_some_and(|name| name.as_str(self.ast) != method.name.as_ref())
                    {
                        return None;
                    }
                    let limit = &clause.signature;
                    method.effects.violation(limit).map(|axis| (axis, limit))
                })?;
                let operation = base
                    .and_then(|base| self.lookup_trait_method_by_symbol(base.raw(), &method.name));
                Some((operation, &method.name, axis, limit))
            })
            .min_by_key(|(operation, ..)| {
                operation.map_or(u32::MAX, |method_op| method_op.id.signature_index)
            });
        let Some((operation, name, axis, limit)) = failure else {
            return;
        };
        let span = operation
            .map(|method_op| {
                self.ast
                    .items
                    .state_signature(method_op.signature_handle)
                    .name
                    .source_span()
            })
            .unwrap_or(fallback);
        let message = match axis {
            RefinedAxis::Blocking if limit.block_modality == OperationalModality::Never => {
                format!(
                    "call may block but its caller's blocks ceiling is false in machine `{name}` (blocking)"
                )
            }
            RefinedAxis::Suspension if limit.suspend_modality == OperationalModality::Never => {
                format!(
                    "call may suspend but its caller's suspends ceiling is false in machine `{name}` (suspension)"
                )
            }
            RefinedAxis::Blocking => {
                format!("machine `{name}` does not guarantee blocking")
            }
            RefinedAxis::Suspension => {
                format!("machine `{name}` does not guarantee suspension")
            }
        };
        self.record_diagnostic(TypeRefusalKind::ContractMismatch, span, None, None, message);
    }

    pub(super) fn trait_application_satisfies(&mut self, actual: TypeId, expected: TypeId) -> bool {
        let Some(exp_row) = self.typed.type_pool.row(expected) else {
            return false;
        };
        if !matches!(exp_row.kind, TypeKind::Data | TypeKind::GenericInstance)
            || self.find_trait_schema(exp_row.data_first).is_none()
        {
            return false;
        }
        let Some(act_row) = self.typed.type_pool.row(actual) else {
            return false;
        };
        if !matches!(act_row.kind, TypeKind::Data | TypeKind::GenericInstance) {
            return false;
        }
        let mut pending = if self.find_trait_schema(act_row.data_first).is_some() {
            vec![actual]
        } else {
            let mut targets = Vec::new();
            let matching_entries: Vec<_> = self
                .conformance_keys
                .iter()
                .filter(|entry| entry.alias_symbol.map(SymbolId::raw) == Some(act_row.data_first))
                .map(|entry| (entry.trait_symbol, entry.argument_types.clone()))
                .collect();
            for (trait_symbol, argument_types) in matching_entries {
                let target_type = if argument_types.is_empty() {
                    self.typed.type_pool.intern_data(trait_symbol)
                } else {
                    let raw_args: Vec<u32> = argument_types.iter().map(|ty| ty.raw()).collect();
                    self.typed
                        .type_pool
                        .intern_generic_instance(trait_symbol, &raw_args)
                };
                targets.push(target_type);
            }
            if targets.is_empty() {
                return false;
            }
            targets
        };
        let mut seen = Vec::new();
        while let Some(candidate) = pending.pop() {
            if candidate == expected {
                return true;
            }
            if seen.contains(&candidate) || seen.len() >= self.trait_schemas.len() {
                continue;
            }
            seen.push(candidate);
            let Some(row) = self.typed.type_pool.row(candidate) else {
                continue;
            };
            let Some(&schema_index) = self.trait_schema_by_symbol.get(row.data_first) else {
                continue;
            };
            let schema = &self.trait_schemas[schema_index];
            let arguments = match row.kind {
                TypeKind::Data => &[][..],
                TypeKind::GenericInstance => self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third),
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
            if arguments.len() != schema.type_param_count as usize {
                continue;
            }
            let bindings =
                generic_bindings_for_owner(&self.generic_params, schema.symbol_id, arguments);
            let parents: Vec<TypeId> = schema
                .parent_applications
                .iter()
                .copied()
                .chain(schema.refined_application)
                .collect();
            for ancestor in parents {
                pending.push(substitute_type(
                    &mut self.typed.type_pool,
                    ancestor,
                    &bindings,
                ));
            }
        }
        false
    }

    pub(super) fn is_boundary_slot_expression(
        &self,
        expression: ExpressionHandle,
        actual: TypeId,
        depth: usize,
    ) -> bool {
        if depth >= 8 {
            return false;
        }
        if let Some(row) = self.typed.type_pool.row(actual)
            && matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
            && let Some(schema) = self.find_trait_schema(row.data_first)
            && let Item::Trait(trait_def) = self.ast.items.item(schema.declaration)
            && trait_def.is_boundary
        {
            return true;
        }
        if let Some(symbol) = self
            .resolved
            .expression_symbol(self.dense_index, expression)
        {
            if let Some(schema) = self.find_trait_schema(symbol.raw())
                && let Item::Trait(trait_def) = self.ast.items.item(schema.declaration)
                && trait_def.is_boundary
            {
                return true;
            }
            if let Some(Item::Const(constant)) = self.root_declaration(symbol) {
                let value = constant.value();
                let value_type = self
                    .dense_index
                    .expression_slot(value)
                    .and_then(|slot| self.read_expression_type(slot))
                    .unwrap_or(TypeId::UNIT);
                return self.is_boundary_slot_expression(value, value_type, depth + 1);
            }
        }
        false
    }

    pub(super) fn trait_inherits_or_equals(&self, concrete: SymbolId, required: SymbolId) -> bool {
        self.declaration_tables()
            .qualifications
            .inherits(concrete.raw(), required.raw())
    }

    pub(super) fn resolved_trait_method(
        &self,
        reference: TypeReferenceHandle,
    ) -> Option<&TraitMethodEntry> {
        let member = self.resolved.type_symbol(self.dense_index, reference)?;
        let (owner, ordinal) = self.resolved.trait_method(member)?;
        self.find_trait_schema(owner.raw())?
            .methods
            .get(ordinal as usize)
    }

    pub(super) fn callable_binder_span(&self, signature: &StateSignature) -> Option<SourceSpan> {
        self.ast
            .items
            .type_parameters(signature.type_parameters)
            .first()
            .map(|parameter| parameter.name.source_span())
    }

    fn callback_generic_owner(&self, mut reference: TypeReferenceHandle) -> Option<u32> {
        // A machine TypeId describes its runtime shape. Two declarations with
        // that shape can bind different static parameters, even none at all.
        for _ in 0..=self.type_aliases.len() {
            if !reference.is_valid() {
                return None;
            }
            if let TypeReferenceNode::Callable { signature } =
                self.ast.type_references.type_reference(reference)
            {
                let signature = self.ast.items.state_signature(*signature);
                return self
                    .callable_binder_span(signature)
                    .map(Self::signature_generic_owner);
            }
            if let Some(method) = self.resolved_trait_method(reference) {
                return Some(method.method_generic_owner);
            }
            let symbol = self.resolved.type_symbol(self.dense_index, reference)?;
            reference = self.find_alias(symbol.raw())?;
        }
        None
    }

    pub(super) fn push_generic_parameters(
        &mut self,
        owner_symbol: u32,
        type_parameters: arena::HandleSpan<syntax_trees::item::TypeParameter>,
    ) -> usize {
        let saved_depth = self.active_generic_params.len();
        let parameters = self.ast.items.type_parameters(type_parameters);
        // Both registration passes must see the same public positions,
        // including when a witness separates a type from a const parameter.
        let positions = parameters
            .iter()
            .enumerate()
            .scan(0u32, |next, (index, parameter)| {
                let public_index = match parameter.kind {
                    TypeParameterKind::Implementation | TypeParameterKind::SomeType => None,
                    TypeParameterKind::Type
                    | TypeParameterKind::Const { .. }
                    | TypeParameterKind::Value { .. }
                    | TypeParameterKind::Proof { .. }
                    | TypeParameterKind::Machine { .. }
                    | TypeParameterKind::Proposition { .. } => {
                        let position = *next;
                        *next += 1;
                        Some(position)
                    }
                };
                Some((index, public_index, parameter))
            });
        // Pass 1: register non-const type parameters first so const generic parameters declared
        // earlier in the same list (e.g. `<const Measure: CompactFieldMeasure<Payload>, Payload>`)
        // resolve `Payload` to this owner's type parameter rather than an unrelated outer symbol.
        for (index, public_index, parameter) in positions.clone() {
            if matches!(
                parameter.kind,
                TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. }
            ) {
                continue;
            }
            let param_index = index as u32;
            let param_name = std::sync::Arc::<str>::from(parameter.name.as_str(self.ast));
            if self
                .generic_params
                .param_by_index(owner_symbol, param_index)
                .is_none()
            {
                self.generic_params.push(GenericParamEntry {
                    owner_symbol,
                    param_index,
                    param_name: param_name.clone(),
                    param_symbol: self.resolved.parameter_symbol(parameter.name.source_span()),
                    is_const: false,
                    is_value_param: false,
                    is_machine: matches!(parameter.kind, TypeParameterKind::Machine { .. }),
                    public_index,
                    const_type: None,
                });
            }
            self.active_generic_params.push(ActiveGenericParam {
                param_symbol: self.resolved.parameter_symbol(parameter.name.source_span()),
                owner_symbol,
                param_index,
                param_name,
                is_const: false,
                is_machine: matches!(parameter.kind, TypeParameterKind::Machine { .. }),
                const_type: None,
            });
        }
        // Pass 2: lower const/value parameter types now that all sibling type parameters are active.
        for (index, public_index, parameter) in positions {
            let (TypeParameterKind::Const { type_reference }
            | TypeParameterKind::Value { type_reference }) = parameter.kind
            else {
                continue;
            };
            let param_index = index as u32;
            let param_name = std::sync::Arc::<str>::from(parameter.name.as_str(self.ast));
            let const_type = if type_reference.is_valid() {
                self.lower_type_reference(type_reference, parameter.name.source_span())
            } else {
                Some(TypeId::U64)
            };
            if const_type.is_some_and(|ty| self.typed.type_pool.kind(ty) == Some(TypeKind::Machine))
                && let Some(signature_owner) = self.callback_generic_owner(type_reference)
            {
                self.callback_generic_owners
                    .insert((owner_symbol, param_index), signature_owner);
            }
            if let Some(existing) = self
                .generic_params
                .get_mut_by_owner_and_index(owner_symbol, param_index)
            {
                if existing.const_type.is_none() && const_type.is_some() {
                    existing.const_type = const_type;
                }
            } else {
                self.generic_params.push(GenericParamEntry {
                    owner_symbol,
                    param_index,
                    param_name: param_name.clone(),
                    param_symbol: self.resolved.parameter_symbol(parameter.name.source_span()),
                    is_const: true,
                    is_value_param: matches!(parameter.kind, TypeParameterKind::Value { .. }),
                    is_machine: false,
                    public_index,
                    const_type,
                });
            }
            self.active_generic_params.push(ActiveGenericParam {
                param_symbol: self.resolved.parameter_symbol(parameter.name.source_span()),
                owner_symbol,
                param_index,
                param_name,
                is_const: true,
                is_machine: false,
                const_type,
            });
        }
        saved_depth
    }

    pub(super) fn push_existing_owner_generic_params(&mut self, owner_symbol: u32) -> usize {
        let saved_depth = self.active_generic_params.len();
        let existing =
            self.generic_params
                .for_owner(owner_symbol)
                .map(|entry| ActiveGenericParam {
                    param_symbol: entry.param_symbol,
                    owner_symbol: entry.owner_symbol,
                    param_index: entry.param_index,
                    param_name: entry.param_name.clone(),
                    is_const: entry.is_const,
                    is_machine: entry.is_machine,
                    const_type: entry.const_type,
                });
        self.active_generic_params.extend(existing);
        saved_depth
    }

    pub(super) fn registered_machine(
        &self,
        symbol: SymbolId,
    ) -> Option<&RegisteredMachine<'input>> {
        let &index = self.top_level_machine_by_symbol.get(symbol.raw())?;
        self.top_level_machines.get(index)
    }

    pub(super) fn root_machine_by_symbol(&self, symbol: SymbolId) -> Option<&'input Machine> {
        if let Some(registered) = self.registered_machine(symbol) {
            return Some(registered.declaration);
        }
        // Attached methods are stored in `attached_methods` instead of
        // `top_level_machines`; skip scanning when `symbol` is not attached.
        self.resolved.attached_owner(symbol)?;
        self.ast
            .root_item_handles()
            .iter()
            .copied()
            .find_map(|item| {
                if self.resolved.item_symbol(self.dense_index, item) != Some(symbol) {
                    return None;
                }
                let Item::Machine(machine) = self.ast.items.item(item) else {
                    return None;
                };
                Some(machine)
            })
    }

    fn installed_machine(&self, kind: IntrinsicDeclaration) -> Option<(SymbolId, TypeId)> {
        let mut matching = self
            .resolved
            .intrinsics
            .iter()
            .filter_map(|&(symbol, found)| (found == kind).then_some(symbol));
        let symbol = matching.next()?;
        if matching.next().is_some() {
            return None;
        }
        Some((symbol, self.registered_machine(symbol)?.signature))
    }

    pub(super) fn type_build_facet_method_call(
        &mut self,
        owner_symbol: u32,
        method_name: &str,
        receiver: (ExpressionHandle, TypeId),
        type_argument_count: usize,
        argument_handles: &[ExpressionHandle],
        handle: ExpressionHandle,
        span: SourceSpan,
    ) -> Option<TypeId> {
        use language_core::build_operations::{BuildFacet as Facet, BuildFacetMethod as Method};
        use symbol_resolved_trees::side_table::IntrinsicDeclaration::{
            BuildFacet, BuildFacetMethod as FacetMethod,
        };
        let BuildFacet(facet) = self.resolved.intrinsic(owner_symbol)? else {
            return None;
        };
        let method = facet.method(method_name)?;
        if type_argument_count == 0
            && let Some((machine_symbol, signature_type)) =
                self.installed_machine(FacetMethod(method))
        {
            if let Some(expr_slot) = self.dense_index.expression_slot(handle) {
                self.write_call_target(expr_slot, machine_symbol.raw());
                self.write_build_method(expr_slot, method);
            }
            return self.check_signature_call(
                handle,
                signature_type,
                None,
                Some(receiver),
                argument_handles,
                &mut Vec::new(),
                span,
            );
        }
        let installed = |expected| {
            self.installed_data(BuildFacet(expected), None)
                .map(SymbolId::raw)
        };
        let result = match method {
            Method::Group => {
                if !argument_handles.is_empty() {
                    return None;
                }
                let settings = self
                    .typed
                    .type_pool
                    .intern_data(installed(Facet::TestGroupSettings)?);
                self.typed
                    .type_pool
                    .intern_reference(settings, REFERENCE_ACCESS_MUTABLE)
            }
            Method::Entry => self
                .typed
                .type_pool
                .intern_data(installed(Facet::ProductEntryRef)?),
            Method::Schema => self
                .typed
                .type_pool
                .intern_data(installed(Facet::ProductTypeSchema)?),
            Method::Provider => self
                .typed
                .type_pool
                .intern_data(installed(Facet::ProductProviderRef)?),
            Method::RequiredOutputPath
            | Method::ProductTypeSchemaPath
            | Method::ProductProviderRefPath => {
                if !argument_handles.is_empty() {
                    return None;
                }
                let bytes = self.typed.type_pool.intern_slice(TypeId::U8);
                self.typed
                    .type_pool
                    .intern_reference(bytes, REFERENCE_ACCESS_SHARED)
            }
            Method::Engine
            | Method::Tag
            | Method::Stdin
            | Method::Stdout
            | Method::Stderr
            | Method::File
            | Method::Directory
            | Method::PrivateFilesystem
            | Method::WriteLine
            | Method::Enable
            | Method::Disable
            | Method::DisableAll
            | Method::EmitReport => TypeId::UNIT,
        };
        for &argument in argument_handles {
            self.type_expression(argument, None)?;
        }
        self.write_build_method(self.dense_index.expression_slot(handle)?, method);
        Some(result)
    }

    /// Check the installed stub's unit placeholder and its own record type.
    /// The Product path itself has no value or type in this source graph.
    pub(super) fn product_description_result(
        &self,
        target: SymbolId,
        expected: ReflectionDeclaration,
    ) -> Option<TypeId> {
        let machine = self.registered_machine(target)?;
        let source_id = machine.declaration.name.source_span().source_id;
        let pool = &self.typed.type_pool;
        let signature = pool.row(machine.signature)?;
        if signature.kind != TypeKind::Machine
            || signature.data_second != 1
            || pool.arguments_slice(signature.data_first, signature.data_second)
                != [TypeId::UNIT.raw()]
        {
            return None;
        }
        let result = TypeId::new(signature.data_third)?;
        let record = pool.row(result)?;
        let owner = record.data_first;
        let entry = CoreVocabularyCatalog::declaration(CoreVocabulary::Reflection(expected))?;
        (matches!(record.kind, TypeKind::Data | TypeKind::GenericInstance)
            && self.data_sources.get(owner) == Some(&source_id)
            && self.owner_lifetime_counts.get(owner) == Some(&1)
            && self.data_names.get(owner) == Some(&entry.declaration))
        .then_some(result)
    }

    pub(super) fn lookup_data_symbol_by_name(&self, data_name: &str) -> Option<u32> {
        self.unique_data_symbol(data_name, None)
    }

    pub(super) fn unique_data_symbol(&self, name: &str, source: Option<SourceId>) -> Option<u32> {
        match source {
            Some(source_id) => self
                .data_symbols_by_source_name
                .get(source_id.0 as u32, name)
                .copied()
                .flatten(),
            None => self
                .data_symbols_by_name
                .get(GLOBAL_DATA_NAME_SCOPE, name)
                .copied()
                .flatten(),
        }
    }

    pub(super) fn lookup_data_symbol_by_name_in(
        &self,
        data_name: &str,
        source_id: SourceId,
    ) -> Option<u32> {
        let path = self.resolved.product_path(source_id, data_name)?;
        if let Some(target) = path.source {
            return self.unique_data_symbol(path.declaration, Some(target));
        }
        self.unique_data_symbol(path.declaration, Some(source_id))
            .or_else(|| self.lookup_data_symbol_by_name(path.declaration))
    }

    #[inline]
    pub(super) fn lookup_variant_by_owner_and_name(
        &self,
        owner_symbol: u32,
        variant_name: &str,
    ) -> Option<&DataVariantEntry<'input>> {
        let &index = self.data_variant_by_name.get(owner_symbol, variant_name)?;
        self.data_variants.get(index)
    }

    #[inline]
    pub(super) fn resolved_variant(
        &self,
        handle: ExpressionHandle,
    ) -> Option<&DataVariantEntry<'input>> {
        let symbol = self.resolved.expression_symbol(self.dense_index, handle)?;
        let (owner, ordinal) = self.resolved.variant_owner(symbol)?;
        let &index = self.data_variant_by_ordinal.get((owner.raw(), ordinal))?;
        self.data_variants.get(index)
    }
}
