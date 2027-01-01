// Secret data formation, public-case normalization, carrier & storage checks,
// static modality refinement, classified operators, `select`, `declassify`, and `as` casts.

use super::*;

/// Scoped static refinement of a `const S: Secrecy` parameter inside an arm or `requires`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum SecrecyRefinement {
    Public,
    Secret,
    SameAs(u32),
}

/// Extracted modality for a classified or public scalar operand (`None` = `Public`).
pub(super) type ScalarModality = Option<ClassifiedModality>;

/// Finds the canonical `(Public, Secret)` variant symbols of `{omega}/language/core/secret.omg`'s
/// `Secrecy` enum by exact `IntrinsicDeclaration::Secrecy` identity.
pub(super) fn secrecy_variant_symbols(resolved: &ResolvedSideTable) -> Option<(u32, u32)> {
    let secrecy_owner = resolved
        .intrinsics
        .iter()
        .find_map(|&(sym, kind)| (kind == IntrinsicDeclaration::Secrecy).then_some(sym))?;
    let mut public_sym = None;
    let mut secret_sym = None;
    for &(variant, owner, ordinal) in resolved.all_variant_owners() {
        if owner == secrecy_owner {
            if ordinal == 0 {
                public_sym = Some(variant.raw());
            } else if ordinal == 1 {
                secret_sym = Some(variant.raw());
            } else {
                return None;
            }
        }
    }
    Some((public_sym?, secret_sym?))
}

impl<'input> SideTableTyper<'input> {
    /// Returns `true` when `type_id` is `{omega}/language/core/secret.omg`'s `Secrecy` data type.
    pub(super) fn is_secrecy_enum_type(&self, type_id: TypeId) -> bool {
        self.typed.type_pool.row(type_id).is_some_and(|row| {
            row.kind == TypeKind::Data
                && self.resolved.intrinsic(row.data_first) == Some(IntrinsicDeclaration::Secrecy)
        })
    }

    /// Returns `true` when `param` is a `const S: Secrecy` generic parameter.
    pub(super) fn is_secrecy_const_param(&self, entry: &GenericParamEntry) -> bool {
        entry.is_const
            && !entry.is_value_param
            && entry
                .const_type
                .is_some_and(|ty| self.is_secrecy_enum_type(ty))
    }

    /// Returns `Some(false)` for `Secrecy::Public`, `Some(true)` for `Secrecy::Secret`,
    /// or `None` for any other symbol.
    pub(super) fn secrecy_variant_from_symbol(&self, symbol: SymbolId) -> Option<bool> {
        let (owner, ordinal) = self.resolved.variant_owner(symbol)?;
        if self.resolved.intrinsic(owner.raw()) != Some(IntrinsicDeclaration::Secrecy) {
            return None;
        }
        match ordinal {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }

    /// Resolves a `const C: Secrecy = ...` constant item to `Some(false)` (`Public`) or
    /// `Some(true)` (`Secret`) when its initializer names a `Secrecy` case.
    pub(super) fn secrecy_variant_from_const_symbol(&self, symbol: SymbolId) -> Option<bool> {
        let Item::Const(definition) = self.root_declaration(symbol)? else {
            return None;
        };
        let value_symbol = self
            .resolved
            .expression_symbol(self.dense_index, definition.value())?;
        self.secrecy_variant_from_symbol(value_symbol)
    }

    /// Resolves active secrecy refinements for `param_symbol` (with bounded cycle protection).
    /// Returns `None` for `Public`, `Some(Secret)` for `Secret`, or `Some(Param(canonical))`.
    pub(super) fn resolve_active_secrecy_param(&self, param_symbol: u32) -> ScalarModality {
        let mut current = param_symbol;
        for _ in 0..16 {
            let refinement = self
                .active_secrecy_refinements
                .iter()
                .rev()
                .find_map(|&(sym, ref_kind)| (sym == current).then_some(ref_kind));
            match refinement {
                Some(SecrecyRefinement::Public) => return None,
                Some(SecrecyRefinement::Secret) => return Some(ClassifiedModality::Secret),
                Some(SecrecyRefinement::SameAs(other)) if other != current => {
                    current = other;
                }
                Some(SecrecyRefinement::SameAs(_)) | None => {
                    return Some(ClassifiedModality::Param(current));
                }
            }
        }
        Some(ClassifiedModality::Param(current))
    }

    /// Canonicalizes a non-public modality against `active_secrecy_refinements`.
    pub(super) fn canonicalize_modality(&self, modality: ScalarModality) -> ScalarModality {
        match modality {
            None => None,
            Some(ClassifiedModality::Secret) => Some(ClassifiedModality::Secret),
            Some(ClassifiedModality::Param(sym)) => self.resolve_active_secrecy_param(sym),
        }
    }

    /// Returns `(carrier, modality)` for any scalar type, normalizing active refinements.
    pub(super) fn split_scalar_modality(&self, type_id: TypeId) -> (TypeId, ScalarModality) {
        match self.typed.type_pool.classified_scalar_parts(type_id) {
            Some((carrier, modality)) => (carrier, self.canonicalize_modality(Some(modality))),
            None => (type_id, None),
        }
    }

    /// Refines `type_id` by applying any active `active_secrecy_refinements` (zero-cost fast path
    /// when no secrecy refinements are active).
    pub(super) fn refine_type_with_active_secrecy(&mut self, type_id: TypeId) -> TypeId {
        if self.active_secrecy_refinements.is_empty() {
            return type_id;
        }
        self.refine_type_with_active_secrecy_bounded(type_id, 0)
    }

    fn refine_type_with_active_secrecy_bounded(&mut self, type_id: TypeId, depth: usize) -> TypeId {
        if depth >= 16 {
            return type_id;
        }
        let Some(row) = self.typed.type_pool.row(type_id) else {
            return type_id;
        };
        match row.kind {
            TypeKind::ClassifiedScalar => {
                let Some((carrier, modality)) =
                    self.typed.type_pool.classified_scalar_parts(type_id)
                else {
                    return type_id;
                };
                let refined_modality = self.canonicalize_modality(Some(modality));
                if refined_modality == Some(modality) {
                    type_id
                } else {
                    self.typed
                        .type_pool
                        .intern_classified(carrier, refined_modality)
                }
            }
            TypeKind::Reference => {
                let Some(inner) = TypeId::new(row.data_first) else {
                    return type_id;
                };
                let next = self.refine_type_with_active_secrecy_bounded(inner, depth + 1);
                if next == inner {
                    type_id
                } else {
                    self.typed.type_pool.intern_reference(next, row.data_second)
                }
            }
            TypeKind::Slice => {
                let Some(elem) = TypeId::new(row.data_first) else {
                    return type_id;
                };
                let next = self.refine_type_with_active_secrecy_bounded(elem, depth + 1);
                if next == elem {
                    type_id
                } else {
                    self.typed.type_pool.intern_slice(next)
                }
            }
            TypeKind::Array => {
                let Some(elem) = TypeId::new(row.data_first) else {
                    return type_id;
                };
                let next = self.refine_type_with_active_secrecy_bounded(elem, depth + 1);
                if next == elem {
                    type_id
                } else {
                    let extent = self.typed.type_pool.array_extent(type_id);
                    self.typed
                        .type_pool
                        .intern_array(next, extent)
                        .unwrap_or(type_id)
                }
            }
            TypeKind::Tuple => {
                let raw_elems = self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_first, row.data_second)
                    .to_vec();
                let mut changed = false;
                let mut next_elems = Vec::with_capacity(raw_elems.len());
                for raw in raw_elems {
                    let elem = TypeId::new(raw).unwrap_or(TypeId::UNIT);
                    let next = self.refine_type_with_active_secrecy_bounded(elem, depth + 1);
                    if next != elem {
                        changed = true;
                    }
                    next_elems.push(next);
                }
                if changed {
                    self.typed.type_pool.intern_tuple(&next_elems)
                } else {
                    type_id
                }
            }
            TypeKind::GenericInstance => {
                let raw_args = self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third)
                    .to_vec();
                let mut changed = false;
                let mut next_args = Vec::with_capacity(raw_args.len());
                for raw in raw_args {
                    if let Some(arg) = TypeId::new(raw) {
                        let next = self.refine_type_with_active_secrecy_bounded(arg, depth + 1);
                        if next != arg {
                            changed = true;
                        }
                        next_args.push(next.raw());
                    } else {
                        next_args.push(raw);
                    }
                }
                if changed {
                    self.typed
                        .type_pool
                        .intern_generic_instance(row.data_first, &next_args)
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
            | TypeKind::Machine
            | TypeKind::MathematicalSort
            | TypeKind::MathematicalInteger
            | TypeKind::PolicyInteger
            | TypeKind::ConstInteger => type_id,
        }
    }

    /// Validates that a concrete `ClassifiedScalar` carries an admitted scalar type
    /// (plain fixed-width signed/unsigned integer or Boolean, never nested, never record/float/etc.).
    pub(super) fn validate_classified_carrier(
        &mut self,
        carrier: TypeId,
        span: SourceSpan,
    ) -> bool {
        let is_open_carrier = self.is_generic_parameter_type(carrier)
            || self.is_generic_width_integer(carrier).is_some()
            || self.is_open_boolean(carrier);
        if is_open_carrier {
            return true;
        }
        if self.typed.type_pool.is_admitted_classified_carrier(carrier) {
            return true;
        }
        let message = if self.typed.type_pool.is_classified_scalar(carrier) {
            "cannot nest `Classified` or `Secret` inside another classification".to_owned()
        } else {
            "`Classified` and `Secret` admit only plain fixed-width integer and Boolean scalar carriers"
                .to_owned()
        };
        self.record_diagnostic(
            TypeRefusalKind::TypeMismatch,
            span,
            None,
            Some(carrier),
            message,
        );
        false
    }

    /// Validates any `ClassifiedScalar` produced during alias or generic substitution.
    pub(super) fn validate_classified_scalar_type(&mut self, ty: TypeId, span: SourceSpan) {
        if let Some((carrier, _)) = self.typed.type_pool.classified_scalar_parts(ty) {
            let _ = self.validate_classified_carrier(carrier, span);
        }
    }

    /// Resolves a `Secrecy` static argument `TypeId` (from a lowered type/static argument) into
    /// `Ok(None)` (`Public`), `Ok(Some(Secret))`, or `Ok(Some(Param(sym)))`.
    pub(super) fn resolve_secrecy_modality_from_type(
        &self,
        modality_ty: TypeId,
    ) -> Result<ScalarModality, ()> {
        if let Some(is_secret) = self.typed.type_pool.secrecy_variant_kind(modality_ty) {
            return Ok(is_secret.then_some(ClassifiedModality::Secret));
        }
        let Some(row) = self.typed.type_pool.row(modality_ty) else {
            return Err(());
        };
        match row.kind {
            TypeKind::Data => {
                let sym = SymbolId::new(row.data_first).ok_or(())?;
                if let Some(is_secret) = self
                    .secrecy_variant_from_symbol(sym)
                    .or_else(|| self.secrecy_variant_from_const_symbol(sym))
                {
                    return Ok(is_secret.then_some(ClassifiedModality::Secret));
                }
                Err(())
            }
            TypeKind::GenericParam => {
                let sym = SymbolId::new(row.data_first).ok_or(())?;
                let is_secrecy_param = self
                    .generic_params
                    .by_param_symbol(sym)
                    .is_some_and(|entry| self.is_secrecy_const_param(entry))
                    || self.active_generic_params.iter().any(|active| {
                        active.is_const
                            && active.param_symbol == Some(sym)
                            && active
                                .const_type
                                .is_some_and(|ty| self.is_secrecy_enum_type(ty))
                    });
                if !is_secrecy_param {
                    return Err(());
                }
                Ok(self.resolve_active_secrecy_param(sym.raw()))
            }
            TypeKind::Unit
            | TypeKind::Bool
            | TypeKind::Never
            | TypeKind::Str
            | TypeKind::Int
            | TypeKind::Float
            | TypeKind::UntypedInt
            | TypeKind::UntypedFloat
            | TypeKind::Reference
            | TypeKind::Slice
            | TypeKind::Array
            | TypeKind::Tuple
            | TypeKind::GenericInstance
            | TypeKind::Machine
            | TypeKind::MathematicalSort
            | TypeKind::MathematicalInteger
            | TypeKind::PolicyInteger
            | TypeKind::ConstInteger
            | TypeKind::ClassifiedScalar => Err(()),
        }
    }

    /// Lowers `Classified<T, S>` given its two already-lowered arguments and optional carrier AST
    /// reference (to reject domain-qualified carriers like `Classified<u32 where Wrapping, S>`).
    pub(super) fn lower_classified_application(
        &mut self,
        carrier: TypeId,
        carrier_ref: Option<TypeReferenceHandle>,
        modality_ty: TypeId,
        span: SourceSpan,
    ) -> Option<TypeId> {
        if carrier_ref.is_some_and(|href| {
            href.is_valid()
                && matches!(
                    self.ast.type_references.type_reference(href),
                    TypeReferenceNode::Constrained { .. }
                )
        }) {
            self.record_diagnostic(
                TypeRefusalKind::TypeMismatch,
                span,
                None,
                Some(carrier),
                "`Classified` and `Secret` require a plain scalar carrier without domain qualification"
                    .to_owned(),
            );
            return None;
        }
        if !self.validate_classified_carrier(carrier, span) {
            return None;
        }
        let Ok(modality) = self.resolve_secrecy_modality_from_type(modality_ty) else {
            self.record_diagnostic(
                TypeRefusalKind::TypeMismatch,
                span,
                None,
                Some(modality_ty),
                "`Classified` requires a static `Secrecy` modality argument (`Secrecy::Public`, `Secrecy::Secret`, or a `const S: Secrecy` parameter)".to_owned(),
            );
            return None;
        };
        Some(self.typed.type_pool.intern_classified(carrier, modality))
    }

    /// Rejects unsized computational `bool` and `Classified<bool, _>` in storage positions
    /// (record fields, variant payloads, array/slice elements, `Atomic`, `LayoutStorage`, `Accessor`,
    /// `size_of`, `align_of`).
    pub(super) fn reject_unsized_boolean_storage(
        &mut self,
        type_id: TypeId,
        context_label: &str,
        span: SourceSpan,
    ) -> bool {
        if !self
            .typed
            .type_pool
            .is_truth_only_boolean_or_classified(type_id)
        {
            return false;
        }
        let is_classified = self.typed.type_pool.is_classified_scalar(type_id);
        let message = if is_classified {
            format!(
                "`Secret<bool>` / `Classified<bool, S>` is unsized and cannot be used in {context_label}; use a sized Boolean such as `Secret<bool8>` or `Classified<bool8, S>`"
            )
        } else {
            format!(
                "computational `bool` is unsized and cannot be used in {context_label}; use a sized Boolean such as `bool8` or `bool1`"
            )
        };
        self.record_diagnostic(
            TypeRefusalKind::TypeMismatch,
            span,
            None,
            Some(type_id),
            message,
        );
        true
    }

    fn type_mentions_unsized_boolean(&self, type_id: TypeId, depth: usize) -> bool {
        if depth >= 16 {
            return true;
        }
        if self
            .typed
            .type_pool
            .is_truth_only_boolean_or_classified(type_id)
        {
            return true;
        }
        let Some(row) = self.typed.type_pool.row(type_id) else {
            return false;
        };
        match row.kind {
            TypeKind::Bool => false,
            TypeKind::ClassifiedScalar => TypeId::new(row.data_first)
                .is_some_and(|carrier| self.type_mentions_unsized_boolean(carrier, depth + 1)),
            TypeKind::Array | TypeKind::Slice => TypeId::new(row.data_first)
                .is_some_and(|element| self.type_mentions_unsized_boolean(element, depth + 1)),
            TypeKind::GenericInstance | TypeKind::Tuple => {
                let count = row.data_third as usize;
                for offset in 0..count {
                    let arg = self
                        .typed
                        .type_pool
                        .arguments_slice(row.data_second, row.data_third)[offset];
                    if let Some(arg_type) = TypeId::new(arg)
                        && self.type_mentions_unsized_boolean(arg_type, depth + 1)
                    {
                        return true;
                    }
                }
                false
            }
            TypeKind::Unit
            | TypeKind::Never
            | TypeKind::Str
            | TypeKind::Int
            | TypeKind::Float
            | TypeKind::UntypedInt
            | TypeKind::UntypedFloat
            | TypeKind::Data
            | TypeKind::GenericParam
            | TypeKind::Reference
            | TypeKind::Machine
            | TypeKind::MathematicalSort
            | TypeKind::MathematicalInteger
            | TypeKind::PolicyInteger
            | TypeKind::ConstInteger => false,
        }
    }

    /// Defers generic data/container unsized-Boolean storage checks until all
    /// declaration field tables are registered, then checks body uses directly.
    pub(super) fn validate_unsized_boolean_generic_instantiation(
        &mut self,
        application: TypeId,
        span: SourceSpan,
    ) {
        if self.in_contract || self.in_mathematical_definition {
            return;
        }
        if !self.type_mentions_unsized_boolean(application, 0) {
            return;
        }
        if let Some(pending) = &mut self.pending_generic_storage_checks {
            pending.push((application, span));
        } else {
            self.check_generic_data_unsized_boolean_storage(application, span);
        }
    }

    /// Rejects any generic data instantiation, storage container (`LayoutStorage`,
    /// `Atomic`, `Accessor`), array, or slice whose non-erased storage transitively
    /// requires layout for unsized `bool` or `Classified<bool, _>`.
    pub(super) fn check_generic_data_unsized_boolean_storage(
        &mut self,
        application: TypeId,
        span: SourceSpan,
    ) {
        if !self.type_mentions_unsized_boolean(application, 0) {
            return;
        }
        let mut visited = Vec::new();
        if let Some((unsized_type, context_label)) =
            self.find_unsized_boolean_storage_violation(application, &mut visited, 0)
        {
            self.reject_unsized_boolean_storage(unsized_type, &context_label, span);
        }
    }

    fn find_unsized_boolean_storage_violation(
        &mut self,
        type_id: TypeId,
        visited: &mut Vec<TypeId>,
        depth: usize,
    ) -> Option<(TypeId, String)> {
        if depth >= 16 || visited.contains(&type_id) {
            return None;
        }
        let row = self.typed.type_pool.row(type_id)?;
        match row.kind {
            TypeKind::Array => {
                let element_type = TypeId::new(row.data_first)?;
                if self
                    .typed
                    .type_pool
                    .is_truth_only_boolean_or_classified(element_type)
                {
                    return Some((element_type, "array element storage".to_owned()));
                }
                visited.push(type_id);
                self.find_unsized_boolean_storage_violation(element_type, visited, depth + 1)
            }
            TypeKind::Slice => {
                let element_type = TypeId::new(row.data_first)?;
                if self
                    .typed
                    .type_pool
                    .is_truth_only_boolean_or_classified(element_type)
                {
                    return Some((element_type, "slice element storage".to_owned()));
                }
                visited.push(type_id);
                self.find_unsized_boolean_storage_violation(element_type, visited, depth + 1)
            }
            TypeKind::GenericInstance => {
                let owner_symbol_id = row.data_first;
                let args: Vec<u32> = self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third)
                    .to_vec();
                if matches!(
                    self.resolved.intrinsic(owner_symbol_id),
                    Some(
                        IntrinsicDeclaration::Atomic
                            | IntrinsicDeclaration::LayoutStorage
                            | IntrinsicDeclaration::Accessor
                    )
                ) {
                    let first_arg = args.first().copied().and_then(TypeId::new)?;
                    if self
                        .typed
                        .type_pool
                        .is_truth_only_boolean_or_classified(first_arg)
                    {
                        return Some((first_arg, "storage container".to_owned()));
                    }
                    visited.push(type_id);
                    return self.find_unsized_boolean_storage_violation(
                        first_arg,
                        visited,
                        depth + 1,
                    );
                }
                let owner_symbol = SymbolId::new(owner_symbol_id)?;
                let data_definition = self.data_definition_by_symbol(owner_symbol)?;
                if data_definition.properties.erased {
                    return None;
                }
                let data_name = data_definition.name.as_str(self.ast);
                let bindings =
                    generic_bindings_for_owner(&self.generic_params, owner_symbol_id, &args);
                if bindings.is_empty() {
                    return None;
                }
                visited.push(type_id);
                let mut field_ordinal: u32 = 0;
                let mut variant_ordinal: u32 = 0;
                for member in self.ast.items.data_members(data_definition.members) {
                    match member {
                        syntax_trees::item::DataMember::Field(field) => {
                            let current_field = field_ordinal;
                            field_ordinal = field_ordinal.saturating_add(1);
                            if field.relevance == language_core::BindingRelevance::Erased
                                || field.mathematical_type.is_some()
                            {
                                continue;
                            }
                            let Some(&entry_index) = self
                                .data_field_by_position
                                .get((owner_symbol_id, current_field))
                            else {
                                continue;
                            };
                            let raw_field_type = self.data_fields[entry_index].field_type;
                            let substituted = substitute_type(
                                &mut self.typed.type_pool,
                                raw_field_type,
                                &bindings,
                            );
                            if self
                                .typed
                                .type_pool
                                .is_truth_only_boolean_or_classified(substituted)
                            {
                                return Some((
                                    substituted,
                                    format!("generic storage instantiation `{data_name}`"),
                                ));
                            }
                            if let Some(violation) = self.find_unsized_boolean_storage_violation(
                                substituted,
                                visited,
                                depth + 1,
                            ) {
                                return Some(violation);
                            }
                        }
                        syntax_trees::item::DataMember::Variant(variant) => {
                            let current_variant = variant_ordinal;
                            variant_ordinal = variant_ordinal.saturating_add(1);
                            let Some(&variant_index) = self
                                .data_variant_by_ordinal
                                .get((owner_symbol_id, current_variant))
                            else {
                                continue;
                            };
                            let recorded_payloads: Vec<TypeId> = self.data_variants[variant_index]
                                .fields
                                .iter()
                                .map(|payload| payload.field_type)
                                .collect();
                            for (payload_field, raw_payload_type) in self
                                .ast
                                .items
                                .data_payload_fields(variant.payload)
                                .iter()
                                .zip(recorded_payloads)
                            {
                                if payload_field.relevance
                                    == language_core::BindingRelevance::Erased
                                {
                                    continue;
                                }
                                let substituted = substitute_type(
                                    &mut self.typed.type_pool,
                                    raw_payload_type,
                                    &bindings,
                                );
                                if self
                                    .typed
                                    .type_pool
                                    .is_truth_only_boolean_or_classified(substituted)
                                {
                                    return Some((
                                        substituted,
                                        format!("generic storage instantiation `{data_name}`"),
                                    ));
                                }
                                if let Some(violation) = self
                                    .find_unsized_boolean_storage_violation(
                                        substituted,
                                        visited,
                                        depth + 1,
                                    )
                                {
                                    return Some(violation);
                                }
                            }
                        }
                        syntax_trees::item::DataMember::Retired(_) => {}
                    }
                }
                None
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
            | TypeKind::Reference
            | TypeKind::Tuple
            | TypeKind::Machine
            | TypeKind::MathematicalSort
            | TypeKind::MathematicalInteger
            | TypeKind::PolicyInteger
            | TypeKind::ConstInteger
            | TypeKind::ClassifiedScalar => None,
        }
    }

    /// Combines two scalar modalities under `secret_data.md` rules:
    /// - Public + Public -> Public
    /// - Public + M | M + Public -> M
    /// - M + M (after active refinement) -> M
    /// - Distinct unrelated non-public modalities -> Error (require refinement or `as`).
    pub(super) fn combine_scalar_modalities(
        &self,
        left: ScalarModality,
        right: ScalarModality,
    ) -> Result<ScalarModality, &'static str> {
        let left = self.canonicalize_modality(left);
        let right = self.canonicalize_modality(right);
        match (left, right) {
            (None, None) => Ok(None),
            (Some(m), None) | (None, Some(m)) => Ok(Some(m)),
            (Some(m1), Some(m2)) if m1 == m2 => Ok(Some(m1)),
            (Some(_), Some(_)) => Err(
                "cannot combine scalars with distinct unrelated secrecy modalities; prove equality, refine them, or explicitly promote with `as`",
            ),
        }
    }

    /// Returns the `const S: Secrecy` parameter symbol if `expr` is a direct reference to one.
    pub(super) fn secrecy_param_symbol_of_expression(&self, expr: ExpressionHandle) -> Option<u32> {
        if !expr.is_valid() {
            return None;
        }
        let ExpressionNode::Name {
            application: None, ..
        } = self.ast.expressions.expression(expr)
        else {
            return None;
        };
        let sym = self.resolved.expression_symbol(self.dense_index, expr)?;
        let is_secrecy_param = self
            .generic_params
            .by_param_symbol(sym)
            .is_some_and(|entry| self.is_secrecy_const_param(entry))
            || self.active_generic_params.iter().any(|active| {
                active.is_const
                    && active.param_symbol == Some(sym)
                    && active
                        .const_type
                        .is_some_and(|ty| self.is_secrecy_enum_type(ty))
            });
        is_secrecy_param.then_some(sym.raw())
    }

    /// Extracts a secrecy refinement fact from a static boolean expression such as
    /// `S == Secrecy::Public`, `S != Secrecy::Public`, `S == Secrecy::Secret`, `S1 == S2`.
    /// When `truth_value` is `false`, negates the comparison where deterministic (since `Secrecy`
    /// has exactly two cases, `!(S == Public)` refines `S` to `Secret` and vice versa).
    pub(super) fn extract_secrecy_refinement_from_bool_expr(
        &self,
        expr: ExpressionHandle,
        truth_value: bool,
    ) -> Option<(u32, SecrecyRefinement)> {
        if !expr.is_valid() {
            return None;
        }
        match self.ast.expressions.expression(expr) {
            ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
                self.extract_secrecy_refinement_from_bool_expr(unary.operand, !truth_value)
            }
            ExpressionNode::Binary(binary)
                if matches!(
                    binary.operator,
                    BinaryOperator::Equal | BinaryOperator::NotEqual
                ) =>
            {
                let effective_equal = if binary.operator == BinaryOperator::Equal {
                    truth_value
                } else {
                    !truth_value
                };
                let left_param = self.secrecy_param_symbol_of_expression(binary.left);
                let right_param = self.secrecy_param_symbol_of_expression(binary.right);
                let left_case = self
                    .resolved
                    .expression_symbol(self.dense_index, binary.left)
                    .and_then(|sym| {
                        self.secrecy_variant_from_symbol(sym)
                            .or_else(|| self.secrecy_variant_from_const_symbol(sym))
                    });
                let right_case = self
                    .resolved
                    .expression_symbol(self.dense_index, binary.right)
                    .and_then(|sym| {
                        self.secrecy_variant_from_symbol(sym)
                            .or_else(|| self.secrecy_variant_from_const_symbol(sym))
                    });
                if let (Some(param), Some(is_secret)) = (left_param, right_case) {
                    let target_secret = if effective_equal {
                        is_secret
                    } else {
                        !is_secret
                    };
                    let refinement = if target_secret {
                        SecrecyRefinement::Secret
                    } else {
                        SecrecyRefinement::Public
                    };
                    return Some((param, refinement));
                }
                if let (Some(is_secret), Some(param)) = (left_case, right_param) {
                    let target_secret = if effective_equal {
                        is_secret
                    } else {
                        !is_secret
                    };
                    let refinement = if target_secret {
                        SecrecyRefinement::Secret
                    } else {
                        SecrecyRefinement::Public
                    };
                    return Some((param, refinement));
                }
                if effective_equal
                    && let (Some(p1), Some(p2)) = (left_param, right_param)
                    && p1 != p2
                {
                    return Some((p1, SecrecyRefinement::SameAs(p2)));
                }
                None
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
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        }
    }

    /// Pushes any secrecy refinements implied by a `requires` or guard expression (supporting `&&`).
    pub(super) fn push_secrecy_refinements_from_condition(&mut self, expr: ExpressionHandle) {
        if !expr.is_valid() {
            return;
        }
        if let ExpressionNode::Binary(binary) = self.ast.expressions.expression(expr)
            && binary.operator == BinaryOperator::And
        {
            self.push_secrecy_refinements_from_condition(binary.left);
            self.push_secrecy_refinements_from_condition(binary.right);
            return;
        }
        if let Some(refinement) = self.extract_secrecy_refinement_from_bool_expr(expr, true) {
            self.active_secrecy_refinements.push(refinement);
        }
    }

    /// Pushes secrecy refinements implied by matching `subject` against `pattern`, tracking
    /// previously matched cases `(seen_public, seen_secret)` so wildcard `_` refines to the
    /// complementary case.
    pub(super) fn push_secrecy_refinement_for_match_pattern(
        &mut self,
        subject: ExpressionHandle,
        pattern: MatchPattern,
        seen_cases: &mut (bool, bool),
    ) {
        if !subject.is_valid() {
            return;
        }
        let pattern_expr = match pattern {
            MatchPattern::Wildcard => None,
            MatchPattern::Value(expr) if expr.is_valid() => Some(expr),
            MatchPattern::Value(_) => None,
            MatchPattern::Destructure(destructure) if destructure.head.is_valid() => {
                Some(destructure.head)
            }
            MatchPattern::Destructure(_) => None,
        };
        // Case 1: direct match on `const S: Secrecy`
        if let Some(param_sym) = self.secrecy_param_symbol_of_expression(subject) {
            if let Some(head) = pattern_expr
                && let Some(pat_sym) = self.resolved.expression_symbol(self.dense_index, head)
                && let Some(is_secret) = self.secrecy_variant_from_symbol(pat_sym)
            {
                if is_secret {
                    seen_cases.1 = true;
                    self.active_secrecy_refinements
                        .push((param_sym, SecrecyRefinement::Secret));
                } else {
                    seen_cases.0 = true;
                    self.active_secrecy_refinements
                        .push((param_sym, SecrecyRefinement::Public));
                }
            } else if pattern_expr.is_none() {
                // Wildcard `_` arm complements whichever case was already handled.
                if seen_cases.0 && !seen_cases.1 {
                    self.active_secrecy_refinements
                        .push((param_sym, SecrecyRefinement::Secret));
                } else if seen_cases.1 && !seen_cases.0 {
                    self.active_secrecy_refinements
                        .push((param_sym, SecrecyRefinement::Public));
                }
            }
            return;
        }
        // Case 2: match on a static boolean test like `S == Secrecy::Public`
        if let Some(head) = pattern_expr
            && let ExpressionNode::Boolean(flag) = self.ast.expressions.expression(head)
        {
            if *flag {
                seen_cases.0 = true;
            } else {
                seen_cases.1 = true;
            }
            if let Some(refinement) = self.extract_secrecy_refinement_from_bool_expr(subject, *flag)
            {
                self.active_secrecy_refinements.push(refinement);
            }
        } else if pattern_expr.is_none() {
            if seen_cases.0
                && !seen_cases.1
                && let Some(refinement) =
                    self.extract_secrecy_refinement_from_bool_expr(subject, false)
            {
                self.active_secrecy_refinements.push(refinement);
            } else if seen_cases.1
                && !seen_cases.0
                && let Some(refinement) =
                    self.extract_secrecy_refinement_from_bool_expr(subject, true)
            {
                self.active_secrecy_refinements.push(refinement);
            }
        }
    }

    /// Rejects runtime `match`, `transition`, or `dispatch` on a classified scalar subject.
    pub(super) fn reject_classified_match_subject(
        &mut self,
        subject_handle: ExpressionHandle,
        subject_type: TypeId,
    ) -> bool {
        let refined = self.refine_type_with_active_secrecy(subject_type);
        if !self.typed.type_pool.is_classified_scalar(refined) {
            return false;
        }
        self.record_diagnostic(
            TypeRefusalKind::TypeMismatch,
            self.ast.expressions.source_span(subject_handle),
            None,
            Some(refined),
            "cannot branch with `match` or `transition` on a classified scalar; use `select` or explicitly `declassify` first".to_owned(),
        );
        true
    }

    /// Types `|secret|::select(flag, when_true, when_false)`.
    pub(super) fn type_secret_select_call(
        &mut self,
        argument_handles: &[ExpressionHandle],
        span: SourceSpan,
        expected: Option<TypeId>,
    ) -> Option<TypeId> {
        if argument_handles.len() != 3 {
            self.record_refusal(TypeRefusalKind::ArityMismatch, span, None, None);
            return None;
        }
        let flag_handle = argument_handles[0];
        let true_handle = argument_handles[1];
        let false_handle = argument_handles[2];

        let flag_raw = self.type_expression(flag_handle, None)?;
        let flag_type = self.refine_type_with_active_secrecy(flag_raw);
        let (flag_carrier, flag_modality) = self.split_scalar_modality(flag_type);
        if !self.is_boolean_carrier(flag_carrier) && flag_carrier != TypeId::NEVER {
            self.record_diagnostic(
                TypeRefusalKind::TypeMismatch,
                self.ast.expressions.source_span(flag_handle),
                Some(TypeId::BOOL),
                Some(flag_type),
                "`select` flag must be a Boolean or classified Boolean".to_owned(),
            );
            return None;
        }

        // Propagate expected carrier (not secrecy) to untyped literals / fresh truths in alternatives.
        let expected_refined = expected.map(|ty| self.refine_type_with_active_secrecy(ty));
        let expected_carrier_hint = expected_refined
            .map(|ty| self.typed.type_pool.peel_classified_carrier(ty))
            .filter(|&carrier| self.typed.type_pool.is_admitted_classified_carrier(carrier));

        let true_raw = self.type_expression(true_handle, None)?;
        let false_raw = self.type_expression(false_handle, None)?;
        let true_type = self.refine_type_with_active_secrecy(true_raw);
        let false_type = self.refine_type_with_active_secrecy(false_raw);

        let (true_carrier, true_modality) = self.split_scalar_modality(true_type);
        let (false_carrier, false_modality) = self.split_scalar_modality(false_type);

        let unified_carrier = self
            .typed
            .type_pool
            .unify_types(true_carrier, false_carrier)
            .or_else(|| {
                if self.is_boolean_carrier(true_carrier) && false_carrier == TypeId::BOOL {
                    Some(true_carrier)
                } else if self.is_boolean_carrier(false_carrier) && true_carrier == TypeId::BOOL {
                    Some(false_carrier)
                } else {
                    None
                }
            })
            .map(|carrier| {
                if carrier == TypeId::UNTYPED_INT
                    && let Some(hint) = expected_carrier_hint
                    && self.typed.type_pool.kind(hint) == Some(TypeKind::Int)
                {
                    hint
                } else if carrier == TypeId::BOOL
                    && let Some(hint) = expected_carrier_hint
                    && self.is_boolean_carrier(hint)
                {
                    hint
                } else {
                    carrier
                }
            });
        let Some(carrier) = unified_carrier else {
            self.record_diagnostic(
                TypeRefusalKind::TypeMismatch,
                span,
                Some(true_type),
                Some(false_type),
                "`select` alternatives must have the same underlying scalar carrier".to_owned(),
            );
            return None;
        };
        if !self.validate_classified_carrier(carrier, span) {
            return None;
        }
        // Materialize untyped integer literals in either alternative against the concrete carrier.
        if true_carrier == TypeId::UNTYPED_INT
            && self.typed.type_pool.kind(carrier) == Some(TypeKind::Int)
        {
            let _ = self.apply_expected_type(true_handle, carrier, true_carrier);
        }
        if false_carrier == TypeId::UNTYPED_INT
            && self.typed.type_pool.kind(carrier) == Some(TypeKind::Int)
        {
            let _ = self.apply_expected_type(false_handle, carrier, false_carrier);
        }

        let combined_ft = match self.combine_scalar_modalities(flag_modality, true_modality) {
            Ok(modality) => modality,
            Err(message) => {
                self.record_diagnostic(
                    TypeRefusalKind::TypeMismatch,
                    span,
                    Some(flag_type),
                    Some(true_type),
                    message.to_owned(),
                );
                return None;
            }
        };
        let combined = match self.combine_scalar_modalities(combined_ft, false_modality) {
            Ok(modality) => modality,
            Err(message) => {
                self.record_diagnostic(
                    TypeRefusalKind::TypeMismatch,
                    span,
                    Some(true_type),
                    Some(false_type),
                    message.to_owned(),
                );
                return None;
            }
        };
        Some(self.typed.type_pool.intern_classified(carrier, combined))
    }

    /// Types `|secret|::declassify(value)`. Requires `Secret<T>` and returns public `T`.
    pub(super) fn type_secret_declassify_call(
        &mut self,
        argument_handles: &[ExpressionHandle],
        span: SourceSpan,
    ) -> Option<TypeId> {
        if argument_handles.len() != 1 {
            self.record_refusal(TypeRefusalKind::ArityMismatch, span, None, None);
            return None;
        }
        let arg_handle = argument_handles[0];
        let raw_arg_ty = self.type_expression(arg_handle, None)?;
        let arg_ty = self.refine_type_with_active_secrecy(raw_arg_ty);
        match self.typed.type_pool.classified_scalar_parts(arg_ty) {
            Some((carrier, ClassifiedModality::Secret)) => Some(carrier),
            _ => {
                self.record_diagnostic(
                    TypeRefusalKind::TypeMismatch,
                    self.ast.expressions.source_span(arg_handle),
                    None,
                    Some(arg_ty),
                    "`declassify` requires a `Secret<T>` scalar value".to_owned(),
                );
                None
            }
        }
    }

    /// Validates an `as` cast (`CastForm::Value` or recast) when either source or target involves
    /// a `ClassifiedScalar`. Returns `true` if a refusal was recorded.
    pub(super) fn validate_classified_cast(
        &mut self,
        source_type: TypeId,
        target_type: TypeId,
        is_recast: bool,
        span: SourceSpan,
    ) -> bool {
        let src = self.refine_type_with_active_secrecy(source_type);
        let dst = self.refine_type_with_active_secrecy(target_type);
        if src == dst {
            return false;
        }

        // 1. Direct scalar classification / same-modality conversion / stripping check.
        let src_classified = self.typed.type_pool.classified_scalar_parts(src);
        let dst_classified = self.typed.type_pool.classified_scalar_parts(dst);
        if src_classified.is_some() || dst_classified.is_some() {
            if is_recast {
                self.record_diagnostic(
                    TypeRefusalKind::InvalidCast,
                    span,
                    Some(dst),
                    Some(src),
                    "cannot strip or alter scalar classification with a storage recast".to_owned(),
                );
                return true;
            }
            let (src_carrier, src_mod) = self.split_scalar_modality(src);
            let (dst_carrier, dst_mod) = self.split_scalar_modality(dst);

            let modality_allowed = match (src_mod, dst_mod) {
                // Public -> Classified<_, M> (classify scalar)
                (None, Some(_)) => true,
                // Generic Param(S) -> Secret (strengthen classification)
                (Some(ClassifiedModality::Param(_)), Some(ClassifiedModality::Secret)) => true,
                // Same modality (permitted scalar conversion preserving classification)
                (Some(m1), Some(m2)) if m1 == m2 => true,
                // Classified -> Public (stripping secrecy)
                (Some(_), None) => {
                    self.record_diagnostic(
                        TypeRefusalKind::InvalidCast,
                        span,
                        Some(dst),
                        Some(src),
                        "cannot strip classification with `as`; use explicit `|secret|::declassify`"
                            .to_owned(),
                    );
                    return true;
                }
                // Distinct unrelated modalities (e.g. Secret -> Classified<_, S> or S1 -> S2)
                (Some(_), Some(_)) => {
                    self.record_diagnostic(
                        TypeRefusalKind::InvalidCast,
                        span,
                        Some(dst),
                        Some(src),
                        "cannot cast between unrelated secrecy modalities; refine them or promote to `Secret`"
                            .to_owned(),
                    );
                    return true;
                }
                (None, None) => true,
            };
            if !modality_allowed {
                return true;
            }
            let src_valid_scalar = src_carrier == TypeId::UNTYPED_INT
                || self
                    .typed
                    .type_pool
                    .is_admitted_classified_carrier(src_carrier)
                || self.is_generic_parameter_type(src_carrier)
                || self.is_generic_width_integer(src_carrier).is_some()
                || self.is_open_boolean(src_carrier);
            let dst_valid_scalar = self
                .typed
                .type_pool
                .is_admitted_classified_carrier(dst_carrier)
                || self.is_generic_parameter_type(dst_carrier)
                || self.is_generic_width_integer(dst_carrier).is_some()
                || self.is_open_boolean(dst_carrier);
            if !src_valid_scalar || !dst_valid_scalar {
                self.record_diagnostic(
                    TypeRefusalKind::InvalidCast,
                    span,
                    Some(dst),
                    Some(src),
                    "classified `as` cast requires plain fixed-width integer or Boolean scalar carriers"
                        .to_owned(),
                );
                return true;
            }
            return false;
        }

        // 2. Reference / slice / array casts involving classified elements.
        let (Some(src_row), Some(dst_row)) =
            (self.typed.type_pool.row(src), self.typed.type_pool.row(dst))
        else {
            return false;
        };

        // Shared/mutable reference casts (e.g. `@[u8] as @[Secret<u8>]`, `@mutable [u8] as @mutable [Secret<u8>]`).
        if src_row.kind == TypeKind::Reference && dst_row.kind == TypeKind::Reference {
            let (Some(src_ref), Some(dst_ref)) = (
                TypeId::new(src_row.data_first),
                TypeId::new(dst_row.data_first),
            ) else {
                return false;
            };
            let (Some(src_inner_row), Some(dst_inner_row)) = (
                self.typed.type_pool.row(src_ref),
                self.typed.type_pool.row(dst_ref),
            ) else {
                return false;
            };
            let (src_elem, dst_elem) = match (src_inner_row.kind, dst_inner_row.kind) {
                (TypeKind::Slice, TypeKind::Slice) | (TypeKind::Array, TypeKind::Array) => {
                    let (Some(se), Some(de)) = (
                        TypeId::new(src_inner_row.data_first),
                        TypeId::new(dst_inner_row.data_first),
                    ) else {
                        return false;
                    };
                    (se, de)
                }
                _ => (src_ref, dst_ref),
            };
            let src_mod = self.split_scalar_modality(src_elem).1;
            let dst_mod = self.split_scalar_modality(dst_elem).1;
            if src_mod.is_none() && dst_mod.is_none() {
                return false;
            }
            let src_elem_carrier = self.typed.type_pool.peel_classified_carrier(src_elem);
            let dst_elem_carrier = self.typed.type_pool.peel_classified_carrier(dst_elem);
            // Reject stripping classification through any reference/slice view.
            if src_mod.is_some() && dst_mod.is_none() {
                self.record_diagnostic(
                    TypeRefusalKind::InvalidCast,
                    span,
                    Some(dst),
                    Some(src),
                    "cannot strip classification from a borrowed slice or reference with `as`"
                        .to_owned(),
                );
                return true;
            }
            // Reject mutable public-to-secret (or strengthening) borrow cast: handback would expose writes.
            if dst_row.data_second == REFERENCE_ACCESS_MUTABLE && src_mod != dst_mod {
                self.record_diagnostic(
                    TypeRefusalKind::InvalidCast,
                    span,
                    Some(dst),
                    Some(src),
                    "cannot cast a mutable public borrow to a mutable classified borrow; handback would expose secret writes as public".to_owned(),
                );
                return true;
            }
            let upgrade_ok = matches!(
                (src_mod, dst_mod),
                (None, Some(_))
                    | (
                        Some(ClassifiedModality::Param(_)),
                        Some(ClassifiedModality::Secret)
                    )
            ) || src_mod == dst_mod;
            if !upgrade_ok || src_elem_carrier != dst_elem_carrier {
                self.record_diagnostic(
                    TypeRefusalKind::InvalidCast,
                    span,
                    Some(dst),
                    Some(src),
                    "invalid classified view cast: element carriers must match and modality may only be preserved or strengthened on a shared view".to_owned(),
                );
                return true;
            }
            return false;
        }

        // Owned array elementwise reclassification (`[T; N] as [Classified<T, M>; N]`).
        if src_row.kind == TypeKind::Array && dst_row.kind == TypeKind::Array {
            let (Some(src_elem), Some(dst_elem)) = (
                TypeId::new(src_row.data_first),
                TypeId::new(dst_row.data_first),
            ) else {
                return false;
            };
            let (src_carrier, src_mod) = self.split_scalar_modality(src_elem);
            let (dst_carrier, dst_mod) = self.split_scalar_modality(dst_elem);
            if src_mod.is_none() && dst_mod.is_none() {
                return false;
            }
            if src_mod.is_some() && dst_mod.is_none() {
                self.record_diagnostic(
                    TypeRefusalKind::InvalidCast,
                    span,
                    Some(dst),
                    Some(src),
                    "cannot strip classification from an array with `as`".to_owned(),
                );
                return true;
            }
            let upgrade_ok = matches!(
                (src_mod, dst_mod),
                (None, Some(_))
                    | (
                        Some(ClassifiedModality::Param(_)),
                        Some(ClassifiedModality::Secret)
                    )
            ) || src_mod == dst_mod;
            let same_extent =
                self.typed.type_pool.array_extent(src) == self.typed.type_pool.array_extent(dst);
            if !upgrade_ok || src_carrier != dst_carrier || !same_extent {
                self.record_diagnostic(
                    TypeRefusalKind::InvalidCast,
                    span,
                    Some(dst),
                    Some(src),
                    "classified array reclassification requires matching element carrier and extent without stripping secrecy".to_owned(),
                );
                return true;
            }
        }
        false
    }

    /// Checks a binary arithmetic/bitwise/shift expression when either operand is classified.
    /// Returns `Some(result)` if handled (with `result = None` when a refusal was emitted),
    /// or `None` if neither operand is classified (fall through to ordinary public typing).
    pub(super) fn try_type_classified_arithmetic_binary(
        &mut self,
        left_handle: ExpressionHandle,
        operator: BinaryOperator,
        right_handle: ExpressionHandle,
        span: SourceSpan,
        left_raw: TypeId,
        right_raw: TypeId,
    ) -> Option<Option<TypeId>> {
        let left_type = self.refine_type_with_active_secrecy(left_raw);
        let right_type = self.refine_type_with_active_secrecy(right_raw);
        let (left_carrier, left_mod) = self.split_scalar_modality(left_type);
        let (right_carrier, right_mod) = self.split_scalar_modality(right_type);
        if left_mod.is_none() && right_mod.is_none() {
            return None;
        }
        if matches!(operator, BinaryOperator::Divide | BinaryOperator::Modulo) {
            self.record_diagnostic(
                TypeRefusalKind::InvalidOperator,
                span,
                Some(left_type),
                Some(right_type),
                "division and remainder are rejected on classified scalars".to_owned(),
            );
            return Some(None);
        }
        if matches!(
            operator,
            BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight
        ) {
            if right_mod.is_some() {
                self.record_diagnostic(
                    TypeRefusalKind::InvalidOperator,
                    self.ast.expressions.source_span(right_handle),
                    None,
                    Some(right_type),
                    "shift count cannot be classified; shift counts must be public".to_owned(),
                );
                return Some(None);
            }
            if !self.typed.type_pool.is_integer(left_carrier)
                && !self.is_generic_parameter_type(left_carrier)
                && self.is_generic_width_integer(left_carrier).is_none()
            {
                self.record_refusal(
                    TypeRefusalKind::InvalidOperator,
                    span,
                    Some(left_type),
                    Some(right_type),
                );
                return Some(None);
            }
            if !self.typed.type_pool.is_integer(right_carrier)
                && !self.is_generic_parameter_type(right_carrier)
                && self.is_generic_width_integer(right_carrier).is_none()
            {
                self.record_refusal(
                    TypeRefusalKind::InvalidOperator,
                    span,
                    Some(left_type),
                    Some(right_type),
                );
                return Some(None);
            }
            return Some(Some(
                self.typed
                    .type_pool
                    .intern_classified(left_carrier, left_mod),
            ));
        }

        let combined_mod = match self.combine_scalar_modalities(left_mod, right_mod) {
            Ok(modality) => modality,
            Err(message) => {
                self.record_diagnostic(
                    TypeRefusalKind::TypeMismatch,
                    span,
                    Some(left_type),
                    Some(right_type),
                    message.to_owned(),
                );
                return Some(None);
            }
        };

        let left_is_int = self.typed.type_pool.is_integer(left_carrier)
            || self.is_generic_parameter_type(left_carrier)
            || self.is_generic_width_integer(left_carrier).is_some();
        let right_is_int = self.typed.type_pool.is_integer(right_carrier)
            || self.is_generic_parameter_type(right_carrier)
            || self.is_generic_width_integer(right_carrier).is_some();
        if !left_is_int || !right_is_int {
            self.record_refusal(
                TypeRefusalKind::InvalidOperator,
                span,
                Some(left_type),
                Some(right_type),
            );
            return Some(None);
        }

        let unified_carrier =
            if let Some(unified) = self.unify_binary_types(left_carrier, right_carrier) {
                if left_carrier == TypeId::UNTYPED_INT {
                    let _ = self.apply_expected_type(left_handle, unified, left_carrier);
                }
                if right_carrier == TypeId::UNTYPED_INT {
                    let _ = self.apply_expected_type(right_handle, unified, right_carrier);
                }
                unified
            } else if self.is_generic_parameter_type(left_carrier) {
                left_carrier
            } else if self.is_generic_parameter_type(right_carrier) {
                right_carrier
            } else {
                self.record_diagnostic(
                    TypeRefusalKind::TypeMismatch,
                    self.ast.expressions.source_span(right_handle),
                    Some(left_type),
                    Some(right_type),
                    "classified operands must share the same underlying scalar carrier".to_owned(),
                );
                return Some(None);
            };
        Some(Some(
            self.typed
                .type_pool
                .intern_classified(unified_carrier, combined_mod),
        ))
    }

    /// Checks a comparison (`==`, `!=`, `<`, `<=`, `>`, `>=`) when either operand is classified.
    /// Returns `Some(Ok(modality))` when handled, `Some(Err(()))` on refusal, or `None` when public.
    pub(super) fn try_type_classified_comparison(
        &mut self,
        left_handle: ExpressionHandle,
        operator: BinaryOperator,
        right_handle: ExpressionHandle,
        span: SourceSpan,
        left_raw: TypeId,
        right_raw: TypeId,
    ) -> Option<Result<ClassifiedModality, ()>> {
        let left_type = self.refine_type_with_active_secrecy(left_raw);
        let right_type = self.refine_type_with_active_secrecy(right_raw);
        let (left_carrier, left_mod) = self.split_scalar_modality(left_type);
        let (right_carrier, right_mod) = self.split_scalar_modality(right_type);
        if left_mod.is_none() && right_mod.is_none() {
            return None;
        }
        let combined_mod = match self.combine_scalar_modalities(left_mod, right_mod) {
            Ok(Some(modality)) => modality,
            Ok(None) => return None,
            Err(message) => {
                self.record_diagnostic(
                    TypeRefusalKind::TypeMismatch,
                    span,
                    Some(left_type),
                    Some(right_type),
                    message.to_owned(),
                );
                return Some(Err(()));
            }
        };
        if let Some(unified) = self.unify_binary_types(left_carrier, right_carrier) {
            if left_carrier == TypeId::UNTYPED_INT {
                let _ = self.apply_expected_type(left_handle, unified, left_carrier);
            }
            if right_carrier == TypeId::UNTYPED_INT {
                let _ = self.apply_expected_type(right_handle, unified, right_carrier);
            }
            return Some(Ok(combined_mod));
        }
        let compatible = (matches!(operator, BinaryOperator::Equal | BinaryOperator::NotEqual)
            && self.is_boolean_carrier(left_carrier)
            && self.is_boolean_carrier(right_carrier))
            || self.is_generic_parameter_type(left_carrier)
            || self.is_generic_parameter_type(right_carrier);
        if compatible {
            Some(Ok(combined_mod))
        } else {
            self.record_diagnostic(
                TypeRefusalKind::TypeMismatch,
                span,
                Some(left_type),
                Some(right_type),
                "classified comparison operands must share the same underlying scalar carrier"
                    .to_owned(),
            );
            Some(Err(()))
        }
    }

    /// Computes the classified Boolean result type for a fresh classified truth expression
    /// (`left == right` or `!secret_flag`), landing into an expected `Classified<boolN, M>`
    /// when the modalities match.
    pub(super) fn classified_truth_type(
        &mut self,
        modality: ClassifiedModality,
        expected: Option<TypeId>,
    ) -> TypeId {
        let canonical_mod = self.canonicalize_modality(Some(modality));
        if let Some(expected_ty) = expected {
            let refined_expected = self.refine_type_with_active_secrecy(expected_ty);
            let (exp_carrier, exp_mod) = self.split_scalar_modality(refined_expected);
            if exp_mod == canonical_mod && self.is_boolean_carrier(exp_carrier) {
                return self.typed.type_pool.intern_classified(exp_carrier, exp_mod);
            }
        }
        self.typed
            .type_pool
            .intern_classified(TypeId::BOOL, canonical_mod)
    }
}
