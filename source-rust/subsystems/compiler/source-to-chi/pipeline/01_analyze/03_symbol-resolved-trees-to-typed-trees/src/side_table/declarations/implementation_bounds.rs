// Transparent alias unwrapping, type-reference domain formatting, and conformance implementation bounds.

use super::*;

impl<'input> SideTableTyper<'input> {
    pub(super) fn unwrap_transparent_alias_ref(
        &self,
        mut handle: TypeReferenceHandle,
    ) -> TypeReferenceHandle {
        for _ in 0..16 {
            if !handle.is_valid() {
                break;
            }
            if let TypeReferenceNode::Named(_) = self.ast.type_references.type_reference(handle)
                && let Some(sym) = self.resolved.type_symbol(self.dense_index, handle)
                && let Some(expanded) = self.find_alias(sym.raw())
                && expanded.is_valid()
                && expanded != handle
            {
                handle = expanded;
                continue;
            }
            break;
        }
        handle
    }

    pub(super) fn type_ref_domain_constraints(&self, handle: TypeReferenceHandle) -> Vec<SymbolId> {
        let mut output_symbol_ids = Vec::new();
        let mut current_handle = handle;
        for _ in 0..16 {
            current_handle = self.unwrap_transparent_alias_ref(current_handle);
            if !current_handle.is_valid() {
                break;
            }
            if let TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } = self.ast.type_references.type_reference(current_handle)
            {
                let count = self.ast.type_references.constraints(*constraints).len();
                for ordinal in 0..count {
                    if let Some(sym) = self.binding_constraint(current_handle, ordinal) {
                        output_symbol_ids.push(sym);
                    }
                }
                current_handle = *base_type;
                continue;
            }
            break;
        }
        output_symbol_ids.sort_unstable();
        output_symbol_ids.dedup();
        output_symbol_ids
    }

    pub(super) fn format_type_ref_with_domains(&self, handle: TypeReferenceHandle) -> String {
        let expanded = self.unwrap_transparent_alias_ref(handle);
        if !expanded.is_valid() {
            return String::new();
        }
        match self.ast.type_references.type_reference(expanded) {
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                let base = self.format_type_ref_with_domains(*base_type);
                let mut names = Vec::new();
                for (ordinal, constraint) in self
                    .ast
                    .type_references
                    .constraints(*constraints)
                    .iter()
                    .enumerate()
                {
                    let name = self
                        .resolved
                        .constraint_domain(self.dense_index, expanded, ordinal)
                        .and_then(|sym| self.domain_display_name(sym))
                        .unwrap_or_else(|| constraint.name.as_str(self.ast).to_owned());
                    names.push(name);
                }
                if names.is_empty() {
                    base
                } else {
                    format!("{base} in {}", names.join(" & "))
                }
            }
            TypeReferenceNode::Named(ident) => ident.as_str(self.ast).to_owned(),
            TypeReferenceNode::Generic {
                base_name,
                arguments,
                ..
            } => {
                let args: Vec<String> = self
                    .ast
                    .type_references
                    .type_reference_handles(*arguments)
                    .iter()
                    .map(|&arg| self.format_type_ref_with_domains(arg))
                    .collect();
                format!("{}<{}>", base_name.as_str(self.ast), args.join(", "))
            }
            TypeReferenceNode::Reference { referee, .. } => {
                format!("@{}", self.format_type_ref_with_domains(*referee))
            }
            TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => self
                .dense_index
                .type_reference_slot(expanded)
                .and_then(|slot| self.read_type_reference_type(slot))
                .and_then(|ty| self.type_description(ty, 0, None))
                .unwrap_or_default(),
        }
    }

    pub(super) fn substitute_alias_arguments(
        &mut self,
        expansion: TypeId,
        bindings: &[(u32, TypeId)],
        span: SourceSpan,
    ) -> TypeId {
        // An alias can close an implementation argument anywhere in its expansion.
        // Finish substitution before checking bounds, which also uses the type pool.
        let mut applications = Vec::new();
        let result = super::generics::substitute_type_with_applications(
            &mut self.typed.type_pool,
            expansion,
            bindings,
            |application| applications.push(application),
        );
        // The same type can occur in multiple positions at one alias use.
        applications.sort_unstable();
        applications.dedup();
        for application in applications {
            self.validate_data_const_trait_bounds(application, span);
            self.validate_classified_scalar_type(application, span);
            self.validate_unsized_boolean_generic_instantiation(application, span);
        }
        self.validate_classified_scalar_type(result, span);
        self.validate_unsized_boolean_generic_instantiation(result, span);
        result
    }

    pub(super) fn validate_data_const_trait_bounds(
        &mut self,
        application: TypeId,
        span: SourceSpan,
    ) {
        let Some(instance) = self.typed.type_pool.row(application) else {
            return;
        };
        if instance.kind != TypeKind::GenericInstance
            || SymbolId::new(instance.data_first)
                .and_then(|symbol| self.data_definition_by_symbol(symbol))
                .is_none()
        {
            return;
        }
        let owner_symbol_id = instance.data_first;
        let lowered_arguments = self
            .typed
            .type_pool
            .arguments_slice(instance.data_second, instance.data_third);
        let bounds = self.implementation_bounds(owner_symbol_id, lowered_arguments);
        if bounds.is_empty() {
            return;
        }
        let bindings =
            generic_bindings_for_owner(&self.generic_params, owner_symbol_id, lowered_arguments);
        self.check_implementation_bounds(bounds, &bindings, span);
    }

    pub(super) fn implementation_bounds(
        &self,
        owner_symbol_id: u32,
        lowered_arguments: &[u32],
    ) -> Vec<(TypeId, TypeId)> {
        // Use public positions: a hidden witness does not consume an argument.
        self.generic_params
            .for_owner(owner_symbol_id)
            .filter(|parameter| parameter.is_const && !parameter.is_value_param)
            .filter_map(|parameter| {
                let index = parameter.public_index? as usize;
                let supplied = TypeId::new(*lowered_arguments.get(index)?)?;
                let row = self.typed.type_pool.row(supplied)?;
                if !matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                    || !matches!(
                        self.root_declaration(SymbolId::new(row.data_first)?),
                        Some(Item::Conformance(_))
                    )
                {
                    return None;
                }
                Some((parameter.const_type?, supplied))
            })
            .collect()
    }

    pub(super) fn check_implementation_bounds(
        &mut self,
        bounds: Vec<(TypeId, TypeId)>,
        bindings: &[(u32, TypeId)],
        span: SourceSpan,
    ) {
        for (bound, supplied) in bounds {
            let required = substitute_type(&mut self.typed.type_pool, bound, bindings);
            if let Some(pending) = &mut self.pending_data_implementations {
                pending.push((required, supplied, span));
            } else {
                self.check_data_implementation(required, supplied, span);
            }
        }
    }

    pub(super) fn check_data_implementation(
        &mut self,
        required: TypeId,
        supplied: TypeId,
        span: SourceSpan,
    ) {
        let Some(bound) = self.typed.type_pool.row(required) else {
            return;
        };
        if !matches!(bound.kind, TypeKind::Data | TypeKind::GenericInstance)
            || self.find_trait_schema(bound.data_first).is_none()
        {
            return;
        }
        let application = self.applied_conformance_trait(supplied);
        if let Some(actual) = application
            && (conformance_types_compatible(&self.typed.type_pool, required, actual, 0)
                || self.trait_application_satisfies(actual, required))
        {
            return;
        }
        // A forwarding alias and its expansion can require the same bound
        // at one use. Report that failure once, preserving distinct bounds.
        if self.typed.refusals().contains(&TypeRefusal {
            kind: TypeRefusalKind::ContractMismatch,
            span,
            expected_type: Some(required),
            found_type: Some(supplied),
        }) {
            return;
        }
        let message = match (
            self.type_description(supplied, 0, None),
            application.and_then(|actual| self.type_description(actual, 0, None)),
            self.type_description(required, 0, None),
        ) {
            (Some(name), Some(actual), Some(expected)) => format!(
                "implementation `{name}` supplies `{actual}` but this parameter requires `{expected}`"
            ),
            _ => "conformance argument does not satisfy the required trait application".to_owned(),
        };
        self.record_diagnostic(
            TypeRefusalKind::ContractMismatch,
            span,
            Some(required),
            Some(supplied),
            message,
        );
    }

    pub(super) fn applied_conformance_trait(&mut self, type_id: TypeId) -> Option<TypeId> {
        let pool = &mut self.typed.type_pool;
        let row = pool.row(type_id)?;
        if !matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance) {
            return None;
        }
        let identity = self.conformance_identities.get(row.data_first)?;
        if identity.argument_types.is_empty() {
            return Some(pool.intern_data(identity.trait_symbol));
        }
        let raw_arguments: &[u32] = if row.kind == TypeKind::GenericInstance {
            pool.arguments_slice(row.data_second, row.data_third)
        } else {
            &[]
        };
        let mut conformance_bindings = Vec::with_capacity(identity.type_param_symbols.len());
        for (position, &param_symbol) in identity.type_param_symbols.iter().enumerate() {
            if param_symbol != 0
                && let Some(&raw) = raw_arguments.get(position)
                && let Some(arg_type) = TypeId::new(raw)
            {
                conformance_bindings.push((param_symbol, arg_type));
            }
        }
        let arguments: Vec<_> = identity
            .argument_types
            .iter()
            .map(|&argument| substitute_type(pool, argument, &conformance_bindings).raw())
            .collect();
        Some(pool.intern_generic_instance(identity.trait_symbol, &arguments))
    }
}

pub(super) fn conformance_types_compatible(
    pool: &TypePoolOverlay,
    expected: TypeId,
    actual: TypeId,
    depth: usize,
) -> bool {
    if expected == actual {
        return true;
    }
    if depth >= 16 {
        return false;
    }
    let (Some(expected_row), Some(actual_row)) = (pool.row(expected), pool.row(actual)) else {
        return false;
    };
    if expected_row.kind == TypeKind::GenericParam || actual_row.kind == TypeKind::GenericParam {
        return true;
    }
    if expected_row.kind != actual_row.kind {
        return false;
    }
    match expected_row.kind {
        TypeKind::Reference => {
            expected_row.data_second == actual_row.data_second
                && TypeId::new(expected_row.data_first).is_some_and(|expected_inner| {
                    TypeId::new(actual_row.data_first).is_some_and(|actual_inner| {
                        conformance_types_compatible(pool, expected_inner, actual_inner, depth + 1)
                    })
                })
        }
        TypeKind::Slice => TypeId::new(expected_row.data_first).is_some_and(|expected_inner| {
            TypeId::new(actual_row.data_first).is_some_and(|actual_inner| {
                conformance_types_compatible(pool, expected_inner, actual_inner, depth + 1)
            })
        }),
        TypeKind::Array => {
            let extent_matches = match (pool.array_extent(expected), pool.array_extent(actual)) {
                (FixedArrayExtent::Literal(left), FixedArrayExtent::Literal(right)) => {
                    left == right
                }
                (FixedArrayExtent::Missing, FixedArrayExtent::Missing)
                | (
                    FixedArrayExtent::ConstParameter { .. } | FixedArrayExtent::Expression { .. },
                    _,
                )
                | (
                    _,
                    FixedArrayExtent::ConstParameter { .. } | FixedArrayExtent::Expression { .. },
                ) => true,
                (FixedArrayExtent::Missing, FixedArrayExtent::Literal(_))
                | (FixedArrayExtent::Literal(_), FixedArrayExtent::Missing) => false,
            };
            extent_matches
                && TypeId::new(expected_row.data_first).is_some_and(|expected_inner| {
                    TypeId::new(actual_row.data_first).is_some_and(|actual_inner| {
                        conformance_types_compatible(pool, expected_inner, actual_inner, depth + 1)
                    })
                })
        }
        TypeKind::Tuple => {
            let expected_elems =
                pool.arguments_slice(expected_row.data_first, expected_row.data_second);
            let actual_elems = pool.arguments_slice(actual_row.data_first, actual_row.data_second);
            expected_elems.len() == actual_elems.len()
                && expected_elems.iter().zip(actual_elems.iter()).all(
                    |(&expected_raw, &actual_raw)| {
                        TypeId::new(expected_raw).is_some_and(|expected_elem| {
                            TypeId::new(actual_raw).is_some_and(|actual_elem| {
                                conformance_types_compatible(
                                    pool,
                                    expected_elem,
                                    actual_elem,
                                    depth + 1,
                                )
                            })
                        })
                    },
                )
        }
        TypeKind::GenericInstance => {
            if expected_row.data_first != actual_row.data_first {
                return false;
            }
            let expected_arguments =
                pool.arguments_slice(expected_row.data_second, expected_row.data_third);
            let actual_arguments =
                pool.arguments_slice(actual_row.data_second, actual_row.data_third);
            expected_arguments.len() == actual_arguments.len()
                && expected_arguments.iter().zip(actual_arguments.iter()).all(
                    |(&expected_raw, &actual_raw)| {
                        TypeId::new(expected_raw).is_some_and(|expected_arg| {
                            TypeId::new(actual_raw).is_some_and(|actual_arg| {
                                conformance_types_compatible(
                                    pool,
                                    expected_arg,
                                    actual_arg,
                                    depth + 1,
                                )
                            })
                        })
                    },
                )
        }
        TypeKind::ClassifiedScalar => {
            expected_row.data_second == actual_row.data_second
                && expected_row.data_third == actual_row.data_third
                && TypeId::new(expected_row.data_first).is_some_and(|expected_inner| {
                    TypeId::new(actual_row.data_first).is_some_and(|actual_inner| {
                        conformance_types_compatible(pool, expected_inner, actual_inner, depth + 1)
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
        | TypeKind::Machine
        | TypeKind::MathematicalSort
        | TypeKind::MathematicalInteger
        | TypeKind::PolicyInteger
        | TypeKind::ConstInteger => false,
    }
}
