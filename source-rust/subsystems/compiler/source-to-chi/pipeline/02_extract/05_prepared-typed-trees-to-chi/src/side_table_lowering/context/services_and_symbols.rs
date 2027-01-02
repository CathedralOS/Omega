// Support file for `side_table_lowering::context`: canonicalizes generic arguments, evaluates const extents, resolves trait/service satisfaction, and maintains dense symbol-to-item/record/machine binding tables.

use super::*;

const LOCAL_EVALUATED_CONST_ARG_BIT: u32 = 0x2000_0000;
const LOCAL_EVALUATED_CONST_BOOL_FALSE: u32 = prepared_source::side_table::SPEC_ARG_CONST_VALUE_TAG
    | LOCAL_EVALUATED_CONST_ARG_BIT
    | 0x1FFF_FFFE;
const LOCAL_EVALUATED_CONST_BOOL_TRUE: u32 = prepared_source::side_table::SPEC_ARG_CONST_VALUE_TAG
    | LOCAL_EVALUATED_CONST_ARG_BIT
    | 0x1FFF_FFFF;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum EvaluatedConstArg {
    U64(u64),
    Bool(bool),
    Machine(u32),
}

#[test]
fn service_constants_agree_across_syntax_and_prepared_arguments() {
    let mut syntax = syntax_trees::SyntaxTrees::new(source_text::SourceId(1));
    let references = [17, 17, 18, 1].map(|value| {
        let expression =
            syntax
                .expressions
                .insert(syntax_trees::expression::ExpressionNode::Integer(
                    numeric_literals::IntegerLiteral::from_value(value),
                ));
        syntax
            .type_references
            .insert(syntax_trees::types::TypeReferenceNode::ConstExpression(
                expression,
            ))
    });
    let dense = syntax.dense_index();
    let resolved = ResolvedSideTable::from_dense_index(&dense);
    let typed = TypedSideTable::default();
    let prepared = PreparedSideTable::new();
    let mut context = SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
    let number = context.intern_evaluated_const_u64_arg(17);
    let flag = context.intern_evaluated_const_bool_arg(true);
    let keys =
        references.map(|reference| context.canonical_service_arg_from_ref(reference, &[], &[], 0));
    assert_eq!(keys[0], keys[1]);
    assert_eq!(
        keys[0],
        context.canonical_service_arg_from_type_id(number, 0)
    );
    assert_ne!(keys[0], keys[2]);
    assert_ne!(keys[3], context.canonical_service_arg_from_type_id(flag, 0));
}

impl<'a> SideTableContext<'a> {
    /// Resolves both Stage 04 `PreparedConstValue` handles (`SPEC_ARG_CONST_VALUE_TAG`)
    /// and Stage 05 locally interned `u64`/`bool` const arguments (`LOCAL_EVALUATED_CONST_ARG_BIT`).
    pub(in super::super) fn resolve_spec_const_value(
        &self,
        raw_argument: u32,
    ) -> Option<PreparedConstValue> {
        if raw_argument == LOCAL_EVALUATED_CONST_BOOL_TRUE {
            return Some(PreparedConstValue::Bool(true));
        }
        if raw_argument == LOCAL_EVALUATED_CONST_BOOL_FALSE {
            return Some(PreparedConstValue::Bool(false));
        }
        if (raw_argument & 0xE000_0000)
            == (prepared_source::side_table::SPEC_ARG_CONST_VALUE_TAG
                | LOCAL_EVALUATED_CONST_ARG_BIT)
        {
            return self
                .evaluated_const_u64_args
                .get((raw_argument & 0x1fff_ffff) as usize)
                .copied()
                .map(PreparedConstValue::Uint);
        }
        let const_id = prepared_source::side_table::decode_spec_const_value(raw_argument)?;
        self.prepared.const_value(const_id)
    }

    pub(super) fn intern_evaluated_const_bool_arg(&self, value: bool) -> u32 {
        if value {
            LOCAL_EVALUATED_CONST_BOOL_TRUE
        } else {
            LOCAL_EVALUATED_CONST_BOOL_FALSE
        }
    }

    pub(in super::super) fn resolve_raw_const_arg_bool(&self, raw_argument: u32) -> Option<bool> {
        if raw_argument == LOCAL_EVALUATED_CONST_BOOL_TRUE {
            return Some(true);
        }
        if raw_argument == LOCAL_EVALUATED_CONST_BOOL_FALSE {
            return Some(false);
        }
        if let Some(const_id) = prepared_source::side_table::decode_spec_const_value(raw_argument)
            && let Some(PreparedConstValue::Bool(flag)) = self.prepared.const_value(const_id)
        {
            return Some(flag);
        }
        if let Some(arg_ty) = TypeId::new(raw_argument)
            && let Some(row) = self.typed.type_pool.row(arg_ty)
        {
            match row.kind {
                TypeKind::ConstInteger if row.data_first == TypeId::BOOL.raw() => {
                    return Some(row.data_second != 0);
                }
                TypeKind::Data => {
                    if let Some(PreparedConstValue::Bool(flag)) =
                        self.prepared.symbol_const_value(row.data_first)
                    {
                        return Some(flag);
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
                | TypeKind::Slice
                | TypeKind::Array
                | TypeKind::Tuple
                | TypeKind::GenericInstance
                | TypeKind::Machine
                | TypeKind::MathematicalSort
                | TypeKind::MathematicalInteger
                | TypeKind::PolicyInteger
                | TypeKind::ConstInteger
                | TypeKind::ClassifiedScalar => {}
            }
        }
        None
    }

    pub(super) fn intern_evaluated_const_u64_arg(&mut self, value: u64) -> u32 {
        let index = if let Some(existing) = self
            .evaluated_const_u64_args
            .iter()
            .position(|&candidate| candidate == value)
        {
            existing
        } else {
            let next = self.evaluated_const_u64_args.len();
            self.evaluated_const_u64_args.push(value);
            next
        };
        prepared_source::side_table::SPEC_ARG_CONST_VALUE_TAG
            | LOCAL_EVALUATED_CONST_ARG_BIT
            | (index as u32)
    }

    pub(in super::super) fn resolve_raw_const_arg_u64(&self, raw_argument: u32) -> Option<u64> {
        if raw_argument == LOCAL_EVALUATED_CONST_BOOL_TRUE
            || raw_argument == LOCAL_EVALUATED_CONST_BOOL_FALSE
        {
            return None;
        }
        if (raw_argument & 0xE000_0000)
            == (prepared_source::side_table::SPEC_ARG_CONST_VALUE_TAG
                | LOCAL_EVALUATED_CONST_ARG_BIT)
        {
            return self
                .evaluated_const_u64_args
                .get((raw_argument & 0x1fff_ffff) as usize)
                .copied();
        }
        if let Some(const_id) = prepared_source::side_table::decode_spec_const_value(raw_argument) {
            return match self.prepared.const_value(const_id)? {
                PreparedConstValue::Uint(uint_value) => Some(uint_value),
                PreparedConstValue::Int(int_value) if int_value >= 0 => Some(int_value as u64),
                _ => None,
            };
        }
        let argument_type = TypeId::new(raw_argument)?;
        self.resolve_const_type_arg_u64(argument_type)
    }

    fn canonicalize_conformance_value(
        &self,
        owner_symbol: u32,
        conformance_arguments: &[u32],
        depth: u8,
    ) -> Option<CanonicalGenericArg> {
        use syntax_trees::item::ConformanceMember;
        let item_handle = self.item_for_symbol(owner_symbol)?;
        let Item::Conformance(conformance) = self.syntax.items.item(item_handle) else {
            return None;
        };
        let conf_sym = SymbolId::new(owner_symbol)?;
        let trait_symbol = self.resolved.conformance_trait(conf_sym)?.raw();
        let conf_tparams = self
            .syntax
            .items
            .type_parameters(conformance.type_parameters);
        let conf_tparam_syms: Vec<u32> = conf_tparams
            .iter()
            .map(|parameter| {
                self.resolved
                    .parameter_symbol(parameter.name.source_span())
                    .map_or(0, SymbolId::raw)
            })
            .collect();
        let mut trait_args = Vec::new();
        for &arg_ref in self
            .syntax
            .type_references
            .type_reference_handles(conformance.trait_arguments)
        {
            if let Some(arg_ty) = self.type_reference_type(arg_ref) {
                let resolved_raw = if let Some(row) = self.typed.type_pool.row(arg_ty)
                    && row.kind == TypeKind::GenericParam
                {
                    conf_tparam_syms
                        .iter()
                        .position(|&sym| sym != 0 && sym == row.data_first)
                        .and_then(|position| conformance_arguments.get(position).copied())
                        .or_else(|| conformance_arguments.get(row.data_second as usize).copied())
                        .unwrap_or(arg_ty.raw())
                } else {
                    arg_ty.raw()
                };
                let (canonical, _) =
                    self.canonicalize_generic_arg(resolved_raw, conformance_arguments, depth + 1);
                trait_args.push(canonical);
            }
        }
        let mut members = Vec::new();
        for (ordinal, member) in self
            .syntax
            .items
            .conformance_members(conformance.members)
            .iter()
            .enumerate()
        {
            match member {
                ConformanceMember::Selection { requirement, .. } => {
                    let req_name: std::sync::Arc<str> =
                        std::sync::Arc::from(requirement.as_str(self.syntax));
                    let id = self
                        .resolved
                        .conformance_member_symbol(owner_symbol, ordinal)
                        .and_then(|member_symbol| self.resolved.selected_machine(member_symbol))
                        .map(|selected_symbol| {
                            super::CanonicalConformanceMember::Selected(selected_symbol.raw())
                        })
                        .unwrap_or(super::CanonicalConformanceMember::OwnMember(
                            owner_symbol,
                            ordinal,
                        ));
                    members.push((req_name, id));
                }
                ConformanceMember::TraitDefault {
                    declaring_trait,
                    requirement_ordinal,
                    machine,
                } => {
                    members.push((
                        std::sync::Arc::from(machine.name.as_str(self.syntax)),
                        super::CanonicalConformanceMember::TraitDefault {
                            declaring_trait: std::sync::Arc::from(
                                declaring_trait.as_str(self.syntax),
                            ),
                            requirement_ordinal: *requirement_ordinal,
                        },
                    ));
                }
                ConformanceMember::Machine(machine) | ConformanceMember::Synthesized(machine) => {
                    members.push((
                        std::sync::Arc::from(machine.name.as_str(self.syntax)),
                        super::CanonicalConformanceMember::OwnMember(owner_symbol, ordinal),
                    ));
                }
            }
        }
        members.sort_by(|left, right| left.0.cmp(&right.0));
        Some(CanonicalGenericArg::ConformanceValue {
            trait_symbol,
            trait_args: std::sync::Arc::from(trait_args),
            members: std::sync::Arc::from(members),
        })
    }

    pub(in super::super) fn canonicalize_generic_arg(
        &self,
        raw_argument: u32,
        spec_type_arguments: &[u32],
        depth: u8,
    ) -> (CanonicalGenericArg, bool) {
        // Bound recursion depth so malformed or cyclic generic arguments fall back to raw IDs.
        if depth > 8 {
            return (CanonicalGenericArg::Raw(raw_argument), false);
        }
        if let Some(const_value) = self.resolve_raw_const_arg_u64(raw_argument) {
            return (CanonicalGenericArg::ConstU64(const_value), false);
        }
        if let Some(flag) = self.resolve_raw_const_arg_bool(raw_argument) {
            return (CanonicalGenericArg::ConstBool(flag), false);
        }
        // A type argument may still refer to a named constant. Its case
        // has the same identity as the corresponding literal specialization.
        let prepared = prepared_source::side_table::decode_spec_const_value(raw_argument)
            .and_then(|id| self.prepared.const_value(id))
            .or_else(|| {
                let row = self.typed.type_pool.row(TypeId::new(raw_argument)?)?;
                (row.kind == TypeKind::Data)
                    .then(|| self.prepared.symbol_const_value(row.data_first))?
            });
        if let Some(PreparedConstValue::NullaryCase { symbol_id }) = prepared
            && let Some(encoded) = prepared_source::side_table::encode_spec_symbol(symbol_id)
        {
            return (CanonicalGenericArg::Raw(encoded), false);
        }
        if let Some(sym_id) = prepared_source::side_table::decode_spec_symbol(raw_argument)
            && let Some(conf_val) = self.canonicalize_conformance_value(sym_id, &[], depth)
        {
            return (conf_val, false);
        }
        if let Some(arg_type) = TypeId::new(raw_argument)
            && let Some(arg_row) = self.typed.type_pool.row(arg_type)
        {
            match arg_row.kind {
                // A static machine or variant in a type application carries its declaration
                // symbol. Match the tagged operand of the same explicit specialization.
                TypeKind::Data
                    if self.machine_source_for_symbol(arg_row.data_first).is_some()
                        || SymbolId::new(arg_row.data_first)
                            .and_then(|symbol| self.resolved.variant_owner(symbol))
                            .is_some() =>
                {
                    if let Some(encoded) =
                        prepared_source::side_table::encode_spec_symbol(arg_row.data_first)
                    {
                        return (CanonicalGenericArg::Raw(encoded), false);
                    }
                }
                TypeKind::Data => {
                    if let Some(conf_val) =
                        self.canonicalize_conformance_value(arg_row.data_first, &[], depth)
                    {
                        return (conf_val, false);
                    }
                }
                TypeKind::GenericParam => {
                    if let Some(witness) = self
                        .active_some_witness_for_param(arg_row.data_second as usize)
                        .or_else(|| {
                            self.some_witness_for_owner_param(
                                arg_row.data_first,
                                arg_row.data_second as usize,
                            )
                        })
                    {
                        return (CanonicalGenericArg::Witness(witness), false);
                    }
                    if let Some(spec_index) = self
                        .matched_generic_param_spec_index(None, arg_row, spec_type_arguments.len())
                        .or_else(|| {
                            self.outer_spec_type_args
                                .spans
                                .is_empty()
                                .then_some(self.active_machine_type_parameters)
                                .flatten()
                                .and_then(|params| {
                                    self.spec_index_in_params(
                                        params,
                                        arg_row.data_first,
                                        spec_type_arguments.len(),
                                    )
                                })
                        })
                        .or_else(|| {
                            self.active_type_parameters
                                .is_none()
                                .then_some(arg_row.data_second as usize)
                        })
                        && let Some(&concrete_raw) = spec_type_arguments.get(spec_index)
                        && concrete_raw != raw_argument
                    {
                        let (canonical, _) =
                            self.canonicalize_generic_arg(concrete_raw, &[], depth + 1);
                        return (canonical, true);
                    }
                    if let Some(concrete_raw) =
                        self.resolve_raw_arg_in_outer_frames(arg_row.data_first)
                        && concrete_raw != raw_argument
                    {
                        let (canonical, _) =
                            self.canonicalize_generic_arg(concrete_raw, &[], depth + 1);
                        return (canonical, true);
                    }
                }
                TypeKind::GenericInstance => {
                    let owner_symbol = arg_row.data_first;
                    let nested_raw = self
                        .typed
                        .type_pool
                        .arguments_slice(arg_row.data_second, arg_row.data_third);
                    let owner_type_parameters =
                        self.item_for_symbol(owner_symbol).and_then(|item| {
                            match self.syntax.items.item(item) {
                                syntax_trees::item::Item::Data(def) => {
                                    Some(self.syntax.items.type_parameters(def.type_parameters))
                                }
                                _ => None,
                            }
                        });
                    let mut concrete_nested_raw = Vec::with_capacity(nested_raw.len());
                    let mut nested_arguments = Vec::with_capacity(nested_raw.len());
                    let mut substituted_any = false;
                    for (nested_index, &nested_arg) in nested_raw.iter().enumerate() {
                        let resolved_nested = if let Some(nt) = TypeId::new(nested_arg)
                            && let Some(nrow) = self.typed.type_pool.row(nt)
                            && nrow.kind == TypeKind::GenericParam
                            && let Some(concrete_raw) = self
                                .matched_generic_param_spec_index(
                                    None,
                                    nrow,
                                    spec_type_arguments.len(),
                                )
                                .or_else(|| {
                                    self.outer_spec_type_args
                                        .spans
                                        .is_empty()
                                        .then_some(self.active_machine_type_parameters)
                                        .flatten()
                                        .and_then(|params| {
                                            self.spec_index_in_params(
                                                params,
                                                nrow.data_first,
                                                spec_type_arguments.len(),
                                            )
                                        })
                                })
                                .or_else(|| {
                                    self.active_type_parameters
                                        .is_none()
                                        .then_some(nrow.data_second as usize)
                                })
                                .and_then(|spec_index| spec_type_arguments.get(spec_index).copied())
                                .or_else(|| self.resolve_raw_arg_in_outer_frames(nrow.data_first))
                        {
                            substituted_any = true;
                            concrete_raw
                        } else {
                            nested_arg
                        };
                        concrete_nested_raw.push(resolved_nested);
                        if owner_type_parameters
                            .and_then(|params| params.get(nested_index))
                            .is_some_and(|parameter| {
                                matches!(
                                    parameter.kind,
                                    syntax_trees::item::TypeParameterKind::Value { .. }
                                )
                            })
                        {
                            nested_arguments.push(CanonicalGenericArg::ValueIndex);
                            substituted_any = true;
                        } else {
                            let (canonical, substituted) = self.canonicalize_generic_arg(
                                resolved_nested,
                                spec_type_arguments,
                                depth + 1,
                            );
                            nested_arguments.push(canonical);
                            substituted_any |= substituted;
                        }
                    }
                    if let Some(conf_val) = self.canonicalize_conformance_value(
                        owner_symbol,
                        &concrete_nested_raw,
                        depth,
                    ) {
                        return (conf_val, substituted_any);
                    }
                    return (
                        CanonicalGenericArg::GenericInstance {
                            owner_symbol,
                            args: std::sync::Arc::from(nested_arguments),
                        },
                        substituted_any,
                    );
                }
                TypeKind::Reference => {
                    let (inner, substituted) = self.canonicalize_generic_arg(
                        arg_row.data_first,
                        spec_type_arguments,
                        depth + 1,
                    );
                    return (
                        CanonicalGenericArg::Reference {
                            access: arg_row.data_second,
                            inner: std::sync::Arc::new(inner),
                        },
                        substituted,
                    );
                }
                TypeKind::Slice => {
                    let (inner, substituted) = self.canonicalize_generic_arg(
                        arg_row.data_first,
                        spec_type_arguments,
                        depth + 1,
                    );
                    return (
                        CanonicalGenericArg::Slice(std::sync::Arc::new(inner)),
                        substituted,
                    );
                }
                TypeKind::Unit
                | TypeKind::Bool
                | TypeKind::Never
                | TypeKind::Str
                | TypeKind::Int
                | TypeKind::Float
                | TypeKind::UntypedInt
                | TypeKind::UntypedFloat
                | TypeKind::Array
                | TypeKind::Tuple
                | TypeKind::Machine
                | TypeKind::MathematicalSort
                | TypeKind::MathematicalInteger
                | TypeKind::PolicyInteger
                | TypeKind::ConstInteger
                | TypeKind::ClassifiedScalar => {}
            }
        }
        (CanonicalGenericArg::Raw(raw_argument), false)
    }

    pub(in super::super) fn spec_index_in_params(
        &self,
        params_span: arena::HandleSpan<syntax_trees::item::TypeParameter>,
        parameter_symbol: u32,
        spec_type_args_len: usize,
    ) -> Option<usize> {
        let parameters = self.syntax.items.type_parameters(params_span);
        // Existential `some` parameters are opened as witnesses and omitted from
        // specialization argument lists; index only the supplied public parameters.
        let public_count = parameters
            .iter()
            .filter(|param| !matches!(param.kind, syntax_trees::item::TypeParameterKind::SomeType))
            .count();
        if public_count == 0 || spec_type_args_len < public_count {
            return None;
        }
        let own_pos = parameters
            .iter()
            .filter(|param| !matches!(param.kind, syntax_trees::item::TypeParameterKind::SomeType))
            .position(|param| {
                self.resolved
                    .parameter_symbol(param.name.source_span())
                    .is_some_and(|sym| sym.raw() == parameter_symbol)
            })?;
        Some(spec_type_args_len - public_count + own_pos)
    }

    pub(in super::super) fn resolve_raw_arg_in_outer_frames(
        &self,
        parameter_symbol: u32,
    ) -> Option<u32> {
        for frame_index in (0..self.outer_spec_type_args.spans.len()).rev() {
            let Some(params_span) = self
                .outer_spec_type_args
                .frame_params
                .get(frame_index)
                .copied()
                .flatten()
                .or(self.active_machine_type_parameters)
            else {
                continue;
            };
            let span = *self.outer_spec_type_args.spans.get(frame_index)?;
            let frame_arguments = self.outer_spec_type_args.slice(span);
            if let Some(index) =
                self.spec_index_in_params(params_span, parameter_symbol, frame_arguments.len())
            {
                return frame_arguments.get(index).copied();
            }
        }
        None
    }

    pub(super) fn canonicalize_generic_args(
        &self,
        raw_arguments: &[u32],
        spec_type_arguments: &[u32],
    ) -> (Vec<CanonicalGenericArg>, bool) {
        let mut canonical = Vec::with_capacity(raw_arguments.len());
        let mut substituted_any = false;
        for &raw_arg in raw_arguments {
            let (argument, substituted) =
                self.canonicalize_generic_arg(raw_arg, spec_type_arguments, 0);
            canonical.push(argument);
            substituted_any |= substituted;
        }
        (canonical, substituted_any)
    }

    pub(crate) fn resolve_const_type_arg_u64(&self, argument_type: TypeId) -> Option<u64> {
        if let Some(length) = self.typed.type_pool.const_u64_value(argument_type) {
            return Some(length);
        }
        let row = self.typed.type_pool.row(argument_type)?;
        match row.kind {
            // `TypePool` packs 64-bit const integers across `data_second` (low 32) and `data_third` (high 32).
            // Exclude `bool` const arguments (`data_first == TypeId::BOOL`) so they canonicalize as `ConstBool`.
            TypeKind::ConstInteger
                if TypeId::new(row.data_first)
                    .and_then(|carrier| self.typed.type_pool.kind(carrier))
                    == Some(TypeKind::Int) =>
            {
                Some(u64::from(row.data_second) | (u64::from(row.data_third) << 32))
            }
            TypeKind::GenericParam => self
                .active_const_overrides
                .iter()
                .find_map(|&(slot, value)| (slot == row.data_second as usize).then_some(value)),
            TypeKind::Data => {
                let symbol_id = row.data_first;
                if let Some(const_value) = self.prepared.symbol_const_value(symbol_id) {
                    return match const_value {
                        PreparedConstValue::Uint(uint_value) => Some(uint_value),
                        PreparedConstValue::Int(int_value) if int_value >= 0 => {
                            Some(int_value as u64)
                        }
                        _ => None,
                    };
                }
                if let Some(item_handle) = self.item_for_symbol(symbol_id)
                    && let Item::Const(const_def) = self.syntax.items.item(item_handle)
                    && let syntax_trees::expression::ExpressionNode::Integer(lit) =
                        self.syntax.expressions.expression(const_def.value())
                {
                    return lit.value_u64();
                }
                None
            }
            _ => None,
        }
    }

    pub(crate) fn evaluate_const_u64_expression(
        &self,
        expression_handle: syntax_trees::expression::ExpressionHandle,
        use_alias_const_parameters: bool,
        depth: usize,
    ) -> Option<u64> {
        self.evaluate_extent_expression(expression_handle, use_alias_const_parameters, depth, None)
    }

    pub(super) fn evaluate_extent_expression(
        &self,
        expression_handle: syntax_trees::expression::ExpressionHandle,
        use_alias_const_parameters: bool,
        depth: usize,
        specialization: Option<(MachineId, &[u32])>,
    ) -> Option<u64> {
        if depth >= 16 {
            return None;
        }
        let from_prepared = |const_value: PreparedConstValue| match const_value {
            PreparedConstValue::Uint(length) => Some(length),
            PreparedConstValue::Int(length) if length >= 0 => Some(length as u64),
            _ => None,
        };
        if let Some(expr_slot) = self.dense_index.expression_slot(expression_handle)
            && let Some(extent_value) = self
                .prepared
                .expression_const_value(expr_slot)
                .and_then(from_prepared)
        {
            return Some(extent_value);
        }
        match self.syntax.expressions.expression(expression_handle) {
            syntax_trees::expression::ExpressionNode::Integer(lit) => lit.value_u64(),
            syntax_trees::expression::ExpressionNode::Name { .. } => {
                let symbol = self
                    .resolved
                    .expression_symbol(self.dense_index, expression_handle)?;
                if let Some(value) = self.prepared.symbol_const_value(symbol.raw()) {
                    return from_prepared(value);
                }
                if let Some(item) = self.item_for_symbol(symbol.raw())
                    && let Item::Const(constant) = self.syntax.items.item(item)
                {
                    return self.evaluate_const_u64_expression(constant.value(), false, depth + 1);
                }
                if use_alias_const_parameters
                    && let Some(&(_, value)) = self
                        .active_alias_const_params
                        .iter()
                        .find(|&&(parameter, _)| parameter == symbol)
                {
                    return Some(value);
                }
                let (machine, arguments) = specialization?;
                self.extent_for_symbol(machine, symbol, arguments)
            }
            syntax_trees::expression::ExpressionNode::Binary(binary) => {
                let left_operand = self.evaluate_extent_expression(
                    binary.left,
                    use_alias_const_parameters,
                    depth + 1,
                    specialization,
                )?;
                let right_operand = self.evaluate_extent_expression(
                    binary.right,
                    use_alias_const_parameters,
                    depth + 1,
                    specialization,
                )?;
                match binary.operator {
                    syntax_trees::expression::BinaryOperator::Add => {
                        left_operand.checked_add(right_operand)
                    }
                    syntax_trees::expression::BinaryOperator::Subtract => {
                        left_operand.checked_sub(right_operand)
                    }
                    syntax_trees::expression::BinaryOperator::Multiply => {
                        left_operand.checked_mul(right_operand)
                    }
                    syntax_trees::expression::BinaryOperator::Divide => {
                        left_operand.checked_div(right_operand)
                    }
                    syntax_trees::expression::BinaryOperator::Modulo => {
                        left_operand.checked_rem(right_operand)
                    }
                    syntax_trees::expression::BinaryOperator::BitwiseAnd => {
                        Some(left_operand & right_operand)
                    }
                    syntax_trees::expression::BinaryOperator::BitwiseOr => {
                        Some(left_operand | right_operand)
                    }
                    syntax_trees::expression::BinaryOperator::BitwiseXor => {
                        Some(left_operand ^ right_operand)
                    }
                    syntax_trees::expression::BinaryOperator::ShiftLeft => {
                        u32::try_from(right_operand)
                            .ok()
                            .and_then(|shift_amount| left_operand.checked_shl(shift_amount))
                    }
                    syntax_trees::expression::BinaryOperator::ShiftRight => {
                        u32::try_from(right_operand)
                            .ok()
                            .and_then(|shift_amount| left_operand.checked_shr(shift_amount))
                    }
                    _ => None,
                }
            }
            syntax_trees::expression::ExpressionNode::Call(_) => {
                match self.evaluate_const_arg_in_env(
                    expression_handle,
                    use_alias_const_parameters,
                    depth,
                    specialization,
                    &[],
                )? {
                    EvaluatedConstArg::U64(uint_value) => Some(uint_value),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(super) fn evaluate_const_arg_expression(
        &self,
        expression_handle: syntax_trees::expression::ExpressionHandle,
        use_alias_const_parameters: bool,
        depth: usize,
        specialization: Option<(MachineId, &[u32])>,
    ) -> Option<EvaluatedConstArg> {
        self.evaluate_const_arg_in_env(
            expression_handle,
            use_alias_const_parameters,
            depth,
            specialization,
            &[],
        )
    }

    fn evaluate_const_arg_in_env(
        &self,
        expression_handle: syntax_trees::expression::ExpressionHandle,
        use_alias_const_parameters: bool,
        depth: usize,
        specialization: Option<(MachineId, &[u32])>,
        env: &[(Option<SymbolId>, &str, EvaluatedConstArg)],
    ) -> Option<EvaluatedConstArg> {
        if depth >= 16 || !expression_handle.is_valid() {
            return None;
        }
        let from_prepared = |const_value: PreparedConstValue| match const_value {
            PreparedConstValue::Uint(uint_value) => Some(EvaluatedConstArg::U64(uint_value)),
            PreparedConstValue::Int(int_value) if int_value >= 0 => {
                Some(EvaluatedConstArg::U64(int_value as u64))
            }
            PreparedConstValue::Bool(bool_value) => Some(EvaluatedConstArg::Bool(bool_value)),
            PreparedConstValue::NullaryCase { symbol_id } => {
                Some(EvaluatedConstArg::Machine(symbol_id))
            }
            _ => None,
        };
        if env.is_empty()
            && let Some(expr_slot) = self.dense_index.expression_slot(expression_handle)
            && let Some(evaluated_arg) = self
                .prepared
                .expression_const_value(expr_slot)
                .and_then(from_prepared)
        {
            return Some(evaluated_arg);
        }
        if let Some(sym) = self
            .resolved
            .expression_symbol(self.dense_index, expression_handle)
            && self.resolved.variant_owner(sym).is_some()
        {
            return Some(EvaluatedConstArg::Machine(sym.raw()));
        }
        match self.syntax.expressions.expression(expression_handle) {
            syntax_trees::expression::ExpressionNode::Integer(lit) => {
                lit.value_u64().map(EvaluatedConstArg::U64)
            }
            syntax_trees::expression::ExpressionNode::Boolean(flag) => {
                Some(EvaluatedConstArg::Bool(*flag))
            }
            syntax_trees::expression::ExpressionNode::Name { members, .. } => {
                let symbol = self
                    .resolved
                    .expression_symbol(self.dense_index, expression_handle);
                if let Some(sym) = symbol
                    && let Some(&(_, _, bound)) =
                        env.iter().rev().find(|&&(param, _, _)| param == Some(sym))
                {
                    return Some(bound);
                }
                if let Some(sym) = symbol
                    && self.resolved.variant_owner(sym).is_some()
                {
                    return Some(EvaluatedConstArg::Machine(sym.raw()));
                }
                if let [single] = self.syntax.expressions.identifier_path_members(*members) {
                    let name = single.as_str(self.syntax);
                    if let Some(&(_, _, bound)) = env
                        .iter()
                        .rev()
                        .find(|&&(_, bound_name, _)| bound_name == name)
                    {
                        return Some(bound);
                    }
                }
                let symbol = symbol?;
                if let Some(value) = self.prepared.symbol_const_value(symbol.raw()) {
                    return from_prepared(value);
                }
                if let Some(item) = self.item_for_symbol(symbol.raw()) {
                    match self.syntax.items.item(item) {
                        Item::Const(constant) => {
                            return self.evaluate_const_arg_in_env(
                                constant.value(),
                                false,
                                depth + 1,
                                None,
                                &[],
                            );
                        }
                        Item::Machine(_) => return Some(EvaluatedConstArg::Machine(symbol.raw())),
                        Item::Conformance(_)
                        | Item::Data(_)
                        | Item::Domain(_)
                        | Item::Measure(_)
                        | Item::Package(_)
                        | Item::Use(_)
                        | Item::Trait(_)
                        | Item::TypeAlias(_) => {}
                    }
                }
                if use_alias_const_parameters
                    && let Some(&(_, value)) = self
                        .active_alias_const_params
                        .iter()
                        .find(|&&(parameter, _)| parameter == symbol)
                {
                    return Some(EvaluatedConstArg::U64(value));
                }
                let (machine, arguments) = specialization?;
                self.const_arg_for_symbol(machine, symbol, arguments)
            }
            syntax_trees::expression::ExpressionNode::Binary(binary) => {
                let left_operand = self.evaluate_const_arg_in_env(
                    binary.left,
                    use_alias_const_parameters,
                    depth + 1,
                    specialization,
                    env,
                )?;
                let right_operand = self.evaluate_const_arg_in_env(
                    binary.right,
                    use_alias_const_parameters,
                    depth + 1,
                    specialization,
                    env,
                )?;
                match (left_operand, right_operand) {
                    (
                        EvaluatedConstArg::U64(left_operand),
                        EvaluatedConstArg::U64(right_operand),
                    ) => match binary.operator {
                        syntax_trees::expression::BinaryOperator::Add => left_operand
                            .checked_add(right_operand)
                            .map(EvaluatedConstArg::U64),
                        syntax_trees::expression::BinaryOperator::Subtract => left_operand
                            .checked_sub(right_operand)
                            .map(EvaluatedConstArg::U64),
                        syntax_trees::expression::BinaryOperator::Multiply => left_operand
                            .checked_mul(right_operand)
                            .map(EvaluatedConstArg::U64),
                        syntax_trees::expression::BinaryOperator::Divide => left_operand
                            .checked_div(right_operand)
                            .map(EvaluatedConstArg::U64),
                        syntax_trees::expression::BinaryOperator::Modulo => left_operand
                            .checked_rem(right_operand)
                            .map(EvaluatedConstArg::U64),
                        syntax_trees::expression::BinaryOperator::BitwiseAnd => {
                            Some(EvaluatedConstArg::U64(left_operand & right_operand))
                        }
                        syntax_trees::expression::BinaryOperator::BitwiseOr => {
                            Some(EvaluatedConstArg::U64(left_operand | right_operand))
                        }
                        syntax_trees::expression::BinaryOperator::BitwiseXor => {
                            Some(EvaluatedConstArg::U64(left_operand ^ right_operand))
                        }
                        syntax_trees::expression::BinaryOperator::ShiftLeft => {
                            u32::try_from(right_operand)
                                .ok()
                                .and_then(|shift_amount| left_operand.checked_shl(shift_amount))
                                .map(EvaluatedConstArg::U64)
                        }
                        syntax_trees::expression::BinaryOperator::ShiftRight => {
                            u32::try_from(right_operand)
                                .ok()
                                .and_then(|shift_amount| left_operand.checked_shr(shift_amount))
                                .map(EvaluatedConstArg::U64)
                        }
                        syntax_trees::expression::BinaryOperator::Equal => {
                            Some(EvaluatedConstArg::Bool(left_operand == right_operand))
                        }
                        syntax_trees::expression::BinaryOperator::NotEqual => {
                            Some(EvaluatedConstArg::Bool(left_operand != right_operand))
                        }
                        syntax_trees::expression::BinaryOperator::Less => {
                            Some(EvaluatedConstArg::Bool(left_operand < right_operand))
                        }
                        syntax_trees::expression::BinaryOperator::LessOrEqual => {
                            Some(EvaluatedConstArg::Bool(left_operand <= right_operand))
                        }
                        syntax_trees::expression::BinaryOperator::Greater => {
                            Some(EvaluatedConstArg::Bool(left_operand > right_operand))
                        }
                        syntax_trees::expression::BinaryOperator::GreaterOrEqual => {
                            Some(EvaluatedConstArg::Bool(left_operand >= right_operand))
                        }
                        _ => None,
                    },
                    (
                        EvaluatedConstArg::Bool(left_operand),
                        EvaluatedConstArg::Bool(right_operand),
                    ) => match binary.operator {
                        syntax_trees::expression::BinaryOperator::And => {
                            Some(EvaluatedConstArg::Bool(left_operand && right_operand))
                        }
                        syntax_trees::expression::BinaryOperator::Or => {
                            Some(EvaluatedConstArg::Bool(left_operand || right_operand))
                        }
                        syntax_trees::expression::BinaryOperator::Equal => {
                            Some(EvaluatedConstArg::Bool(left_operand == right_operand))
                        }
                        syntax_trees::expression::BinaryOperator::NotEqual => {
                            Some(EvaluatedConstArg::Bool(left_operand != right_operand))
                        }
                        _ => None,
                    },
                    _ => None,
                }
            }
            syntax_trees::expression::ExpressionNode::Member(member_handle) => {
                let member = self.syntax.expressions.member(*member_handle);
                if let syntax_trees::expression::ExpressionNode::Call(call) =
                    self.syntax.expressions.expression(member.receiver)
                    && self
                        .resolved
                        .expression_symbol(self.dense_index, member.receiver)
                        .and_then(|sym| self.resolved.intrinsic(sym.raw()))
                        == Some(
                            symbol_resolved_trees::side_table::IntrinsicDeclaration::IntegerCarrier,
                        )
                    && member.member.as_str(self.syntax) == "width_bits"
                {
                    let first_static_argument = call.machine_arguments.first().or_else(|| {
                        if call.callee.is_valid()
                            && let syntax_trees::expression::ExpressionNode::Name {
                                application: Some(app),
                                ..
                            } = self.syntax.expressions.expression(call.callee)
                        {
                            app.arguments.first()
                        } else {
                            None
                        }
                    });
                    if let Some(arg) = first_static_argument
                        && let Some(ty) = if arg.type_reference.is_valid() {
                            self.type_reference_type(arg.type_reference)
                        } else {
                            None
                        }
                    {
                        let resolved_type = if let Some((_, spec_args)) = specialization {
                            super::super::declarations::substitute_generic_param_type(
                                self, ty, spec_args,
                            )
                        } else {
                            ty
                        };
                        if let Some(row) = self.typed.type_pool.row(resolved_type)
                            && row.kind == TypeKind::Int
                            && row.data_second > 0
                        {
                            return Some(EvaluatedConstArg::U64(u64::from(row.data_second)));
                        }
                    }
                    if let Some(&(_, _, EvaluatedConstArg::U64(bits))) = env
                        .iter()
                        .rev()
                        .find(|&&(_, bound_name, _)| bound_name == "__carrier_width")
                    {
                        return Some(EvaluatedConstArg::U64(bits));
                    }
                }
                None
            }
            syntax_trees::expression::ExpressionNode::Call(call) => {
                if !call.evidence_arguments.is_empty() {
                    return None;
                }
                let callee_sym = if call.callee.is_valid()
                    && let Some(sym) = self
                        .resolved
                        .expression_symbol(self.dense_index, call.callee)
                {
                    if let Some(&(_, _, EvaluatedConstArg::Machine(bound_machine))) =
                        env.iter().rev().find(|&&(param, _, _)| param == Some(sym))
                    {
                        bound_machine
                    } else {
                        sym.raw()
                    }
                } else if call.callee.is_valid()
                    && let syntax_trees::expression::ExpressionNode::Name { members, .. } =
                        self.syntax.expressions.expression(call.callee)
                    && let [single] = self.syntax.expressions.identifier_path_members(*members)
                    && let Some(&(_, _, EvaluatedConstArg::Machine(bound_machine))) = env
                        .iter()
                        .rev()
                        .find(|&&(_, bound_name, _)| bound_name == single.as_str(self.syntax))
                {
                    bound_machine
                } else {
                    self.resolved
                        .expression_symbol(self.dense_index, expression_handle)?
                        .raw()
                };
                let item = self.item_for_symbol(callee_sym)?;
                let Item::Machine(machine) = self.syntax.items.item(item) else {
                    return None;
                };
                let has_non_ensures_contract = self
                    .syntax
                    .items
                    .capability_contracts(machine.contracts)
                    .iter()
                    .any(|contract| {
                        !matches!(
                            contract.kind,
                            syntax_trees::item::CapabilityContractKind::Ensures
                                | syntax_trees::item::CapabilityContractKind::Requires
                        )
                    });
                if machine.bodyless
                    || machine.boundary
                    || machine.blocks
                    || machine.suspends
                    || !machine.invokes.is_empty()
                    || !machine.service_reaches.is_empty()
                    || has_non_ensures_contract
                {
                    return None;
                }
                let [entry] = self.syntax.items.state_handles(machine.states) else {
                    return None;
                };
                let state = self.syntax.items.state(*entry);
                let state_has_non_ensures = self
                    .syntax
                    .items
                    .capability_contracts(state.contracts)
                    .iter()
                    .any(|contract| {
                        !matches!(
                            contract.kind,
                            syntax_trees::item::CapabilityContractKind::Ensures
                                | syntax_trees::item::CapabilityContractKind::Requires
                        )
                    });
                if state_has_non_ensures {
                    return None;
                }
                let [statement] = self.syntax.items.statements(state.statements) else {
                    return None;
                };
                let body_expression = match self.syntax.statements.statement(*statement) {
                    syntax_trees::statement::StatementNode::Expression(value) => *value,
                    syntax_trees::statement::StatementNode::Transition(transition_handle)
                        if {
                            let transition = self.syntax.statements.transition(*transition_handle);
                            matches!(
                                transition.guard,
                                syntax_trees::statement::TransitionGuardNode::Always
                            ) && transition.patterns.is_empty()
                                && !transition.continuation.is_valid()
                        } =>
                    {
                        let transition = self.syntax.statements.transition(*transition_handle);
                        match self.syntax.statements.transition_target(transition.target) {
                            syntax_trees::statement::TransitionTargetNode::Value(value) => *value,
                            _ => return None,
                        }
                    }
                    _ => return None,
                };
                let mut callee_env: Vec<(Option<SymbolId>, &str, EvaluatedConstArg)> = Vec::new();
                let static_arguments: &[syntax_trees::expression::StaticMachineArgument] =
                    if !call.machine_arguments.is_empty() {
                        &call.machine_arguments
                    } else if call.callee.is_valid()
                        && let syntax_trees::expression::ExpressionNode::Name {
                            application: Some(application),
                            ..
                        } = self.syntax.expressions.expression(call.callee)
                    {
                        &application.arguments
                    } else {
                        &[]
                    };
                if machine.name.as_str(self.syntax) == "width_bits"
                    && let [arg] = static_arguments
                {
                    let argument_type = if arg.type_reference.is_valid() {
                        self.type_reference_type(arg.type_reference)
                    } else {
                        self.dense_index
                            .expression_slot(expression_handle)
                            .and_then(|slot| self.typed.applied_call_argument(slot, 0))
                    };
                    if let Some(raw_ty) = argument_type {
                        let concrete_type = if let Some((_, spec_args)) = specialization {
                            super::super::declarations::substitute_generic_param_type(
                                self, raw_ty, spec_args,
                            )
                        } else {
                            raw_ty
                        };
                        if let Some(row) = self.typed.type_pool.row(concrete_type)
                            && row.kind == TypeKind::Int
                            && row.data_second > 0
                        {
                            return Some(EvaluatedConstArg::U64(u64::from(row.data_second)));
                        }
                    }
                }
                let type_parameters = self.syntax.items.type_parameters(machine.type_parameters);
                for (param, static_argument) in type_parameters.iter().zip(static_arguments.iter())
                {
                    if matches!(param.kind, syntax_trees::item::TypeParameterKind::Type)
                        && static_argument.type_reference.is_valid()
                        && let Some(raw_ty) =
                            self.type_reference_type(static_argument.type_reference)
                    {
                        let concrete_type = if let Some((_, spec_args)) = specialization {
                            super::super::declarations::substitute_generic_param_type(
                                self, raw_ty, spec_args,
                            )
                        } else {
                            raw_ty
                        };
                        if let Some(row) = self.typed.type_pool.row(concrete_type)
                            && row.kind == TypeKind::Int
                            && row.data_second > 0
                        {
                            callee_env.push((
                                None,
                                "__carrier_width",
                                EvaluatedConstArg::U64(u64::from(row.data_second)),
                            ));
                        }
                    }
                    if let Some(param_sym) =
                        self.resolved.parameter_symbol(param.name.source_span())
                    {
                        if let Some(lit) = &static_argument.const_literal {
                            if let Some(literal_value) = lit.value_u64() {
                                callee_env.push((
                                    Some(param_sym),
                                    param.name.as_str(self.syntax),
                                    EvaluatedConstArg::U64(literal_value),
                                ));
                            }
                        } else if static_argument.type_reference.is_valid() {
                            if let syntax_trees::types::TypeReferenceNode::ConstExpression(arg_expr) =
                                self.syntax
                                    .type_references
                                    .type_reference(static_argument.type_reference)
                                && let Some(evaluated_arg) = self.evaluate_const_arg_in_env(
                                    *arg_expr,
                                    use_alias_const_parameters,
                                    depth + 1,
                                    specialization,
                                    env,
                                )
                            {
                                callee_env.push((
                                    Some(param_sym),
                                    param.name.as_str(self.syntax),
                                    evaluated_arg,
                                ));
                            } else if let Some(sym) = self
                                .resolved
                                .type_symbol(self.dense_index, static_argument.type_reference)
                            {
                                if let Some(&(_, _, bound)) = env
                                    .iter()
                                    .rev()
                                    .find(|&&(bound_symbol, _, _)| bound_symbol == Some(sym))
                                {
                                    callee_env.push((
                                        Some(param_sym),
                                        param.name.as_str(self.syntax),
                                        bound,
                                    ));
                                } else if use_alias_const_parameters
                                    && let Some(&(_, value)) = self
                                        .active_alias_const_params
                                        .iter()
                                        .find(|&&(param_symbol, _)| param_symbol == sym)
                                {
                                    callee_env.push((
                                        Some(param_sym),
                                        param.name.as_str(self.syntax),
                                        EvaluatedConstArg::U64(value),
                                    ));
                                } else if let Some((machine, arguments)) = specialization
                                    && let Some(const_arg) =
                                        self.const_arg_for_symbol(machine, sym, arguments)
                                {
                                    callee_env.push((
                                        Some(param_sym),
                                        param.name.as_str(self.syntax),
                                        const_arg,
                                    ));
                                } else if let Some(bound_item) = self.item_for_symbol(sym.raw())
                                    && matches!(
                                        self.syntax.items.item(bound_item),
                                        Item::Machine(_)
                                    )
                                {
                                    callee_env.push((
                                        Some(param_sym),
                                        param.name.as_str(self.syntax),
                                        EvaluatedConstArg::Machine(sym.raw()),
                                    ));
                                }
                            }
                        } else if let [single] = static_argument.path.as_ref() {
                            let argument_name = single.as_str(self.syntax);
                            let argument_source = single.source_span().source_id;
                            if let Some(&(_, _, bound)) = env
                                .iter()
                                .rev()
                                .find(|&&(_, bound_name, _)| bound_name == argument_name)
                            {
                                callee_env.push((
                                    Some(param_sym),
                                    param.name.as_str(self.syntax),
                                    bound,
                                ));
                            } else if use_alias_const_parameters
                                && let Some(active_span) = self.active_type_parameters
                                && let Some(alias_param_sym) = self
                                    .syntax
                                    .items
                                    .type_parameters(active_span)
                                    .iter()
                                    .find(|type_param| {
                                        type_param.name.as_str(self.syntax) == argument_name
                                    })
                                    .and_then(|type_param| {
                                        self.resolved
                                            .parameter_symbol(type_param.name.source_span())
                                    })
                                && let Some(&(_, value)) = self
                                    .active_alias_const_params
                                    .iter()
                                    .find(|&&(param_symbol, _)| param_symbol == alias_param_sym)
                            {
                                callee_env.push((
                                    Some(param_sym),
                                    param.name.as_str(self.syntax),
                                    EvaluatedConstArg::U64(value),
                                ));
                            } else if let Some((machine, arguments)) = specialization
                                && let Some(active_span) = self.active_type_parameters
                                && let Some(active_sym) = self
                                    .syntax
                                    .items
                                    .type_parameters(active_span)
                                    .iter()
                                    .find(|type_param| {
                                        type_param.name.as_str(self.syntax) == argument_name
                                    })
                                    .and_then(|type_param| {
                                        self.resolved
                                            .parameter_symbol(type_param.name.source_span())
                                    })
                                && let Some(const_arg) =
                                    self.const_arg_for_symbol(machine, active_sym, arguments)
                            {
                                callee_env.push((
                                    Some(param_sym),
                                    param.name.as_str(self.syntax),
                                    const_arg,
                                ));
                            } else if let Some(sym) = self
                                .root_machine_symbol_in_source(argument_source, argument_name)
                                .map(SymbolId::raw)
                            {
                                callee_env.push((
                                    Some(param_sym),
                                    param.name.as_str(self.syntax),
                                    EvaluatedConstArg::Machine(sym),
                                ));
                            }
                        }
                    }
                }
                let argument_handles = self.syntax.expressions.expression_handles(call.arguments);
                let state_parameters = self.syntax.items.state_parameters(state.parameters);
                if argument_handles.len() != state_parameters.len() {
                    return None;
                }
                for (&param_handle, &arg_handle) in
                    state_parameters.iter().zip(argument_handles.iter())
                {
                    let param = self.syntax.items.state_parameter(param_handle);
                    let param_sym = self.resolved.parameter_symbol(param.name.source_span());
                    let evaluated_arg = self.evaluate_const_arg_in_env(
                        arg_handle,
                        use_alias_const_parameters,
                        depth + 1,
                        specialization,
                        env,
                    )?;
                    callee_env.push((param_sym, param.name.as_str(self.syntax), evaluated_arg));
                }
                self.evaluate_const_arg_in_env(body_expression, false, depth + 1, None, &callee_env)
            }
            _ => None,
        }
    }

    pub(crate) fn trait_record(&self, record_id: StructuralTypeId) -> Option<(SymbolId, &str)> {
        self.trait_records
            .iter()
            .find_map(|(id, owner, name)| (*id == record_id).then_some((*owner, name.as_ref())))
    }

    pub(crate) fn trait_field_is_machine_requirement(
        &self,
        owner: SymbolId,
        field_name: &str,
    ) -> bool {
        self.typed
            .qualifications
            .ancestry(owner.raw())
            .any(|symbol| {
                SymbolId::new(symbol)
                    .and_then(|parent| self.trait_definition(parent))
                    .is_some_and(|definition| {
                        self.syntax
                            .items
                            .state_signatures(definition.machines)
                            .iter()
                            .any(|&signature| {
                                self.syntax
                                    .items
                                    .state_signature(signature)
                                    .name
                                    .as_str(self.syntax)
                                    == field_name
                            })
                    })
            })
    }

    pub(crate) fn qualified_trait_owner(
        &self,
        owner: SymbolId,
        qualifier: Option<&str>,
    ) -> Option<SymbolId> {
        let Some(name) = qualifier else {
            return Some(owner);
        };
        let mut candidates = self
            .typed
            .qualifications
            .ancestry(owner.raw())
            .filter_map(SymbolId::new)
            .filter(|&symbol| {
                self.trait_definition(symbol)
                    .is_some_and(|definition| definition.name.as_str(self.syntax) == name)
            });
        let selected = candidates.next()?;
        candidates.next().is_none().then_some(selected)
    }

    pub(in super::super) fn conformance_owner(&self, handle: ItemHandle) -> Option<SymbolId> {
        self.resolved
            .conformance_trait(self.resolved.item_symbol(self.dense_index, handle)?)
    }

    pub(in super::super) fn trait_satisfies(&self, supplied: SymbolId, required: SymbolId) -> bool {
        self.typed
            .qualifications
            .satisfies(supplied.raw(), required.raw())
    }

    pub(in super::super) fn conformance_satisfies_trait(
        &self,
        handle: ItemHandle,
        required: SymbolId,
    ) -> bool {
        self.conformance_owner(handle)
            .is_some_and(|owner| self.trait_satisfies(owner, required))
    }

    /// Connect a lowered body to the exact requirement selected by typing.
    /// The receiver owning the calling policy may inherit this declaration.
    pub(in super::super) fn conformance_requirement(
        &self,
        source: MachineSource,
    ) -> Option<(SymbolId, Option<super::super::BoundaryRequirement>)> {
        let item = source.conformance()?;
        let symbol = self.resolved.item_symbol(self.dense_index, item)?;
        let name = self.machine_decl(source)?.name.as_str(self.syntax);
        let requirement = match source {
            MachineSource::ConformanceMember { member_index, .. } => {
                self.boundary_requirement_for_member(item, symbol.raw(), member_index, name)
            }
            MachineSource::TraitDefault { .. } => self.boundary_requirement(item, name),
            MachineSource::Item(_) | MachineSource::MathematicalEquation { .. } => return None,
        };
        Some((symbol, requirement))
    }

    pub(in super::super) fn boundary_requirement_for_member(
        &self,
        conformance_item: ItemHandle,
        conformance_symbol: u32,
        member_ordinal: usize,
        method: &str,
    ) -> Option<super::super::BoundaryRequirement> {
        if let Some(member_sym) = self
            .resolved
            .conformance_member_symbol(conformance_symbol, member_ordinal)
            && let Some(projected) = self.typed.projected_method(member_sym.raw())
            && let Some(owner) = SymbolId::new(projected.trait_symbol)
            && let Some(trait_item) = self.item_for_symbol(owner.raw())
            && let Item::Trait(definition) = self.syntax.items.item(trait_item)
            && definition.is_boundary
            && let Some(&signature) = self
                .syntax
                .items
                .state_signatures(definition.machines)
                .get(projected.signature_index as usize)
        {
            return Some(super::super::BoundaryRequirement { owner, signature });
        }
        self.boundary_requirement(conformance_item, method)
    }

    pub(in super::super) fn boundary_requirement(
        &self,
        conformance: ItemHandle,
        method: &str,
    ) -> Option<super::super::BoundaryRequirement> {
        let owner = self.conformance_owner(conformance)?;
        let mut visited = Vec::new();
        let mut found = None;
        self.find_boundary_requirement_in_trait(owner, method, &mut visited, &mut found)?;
        found
    }

    pub(super) fn find_boundary_requirement_in_trait(
        &self,
        owner: SymbolId,
        method: &str,
        visited: &mut Vec<SymbolId>,
        found: &mut Option<super::super::BoundaryRequirement>,
    ) -> Option<()> {
        if visited.contains(&owner) {
            return Some(());
        }
        visited.push(owner);
        let item = self.item_for_symbol(owner.raw())?;
        let Item::Trait(definition) = self.syntax.items.item(item) else {
            return None;
        };
        if !definition.is_boundary {
            return None;
        }
        for &handle in self.syntax.items.state_signatures(definition.machines) {
            if self
                .syntax
                .items
                .state_signature(handle)
                .name
                .as_str(self.syntax)
                == method
            {
                let candidate = super::super::BoundaryRequirement {
                    owner,
                    signature: handle,
                };
                match found {
                    None => *found = Some(candidate),
                    Some(existing) if *existing == candidate => {}
                    Some(_) => return None,
                }
            }
        }
        for &parent in self
            .syntax
            .type_references
            .type_reference_handles(definition.parents)
        {
            let Some(parent_symbol) = self.resolved.type_symbol(self.dense_index, parent) else {
                continue;
            };
            let Some(parent_item) = self.item_for_symbol(parent_symbol.raw()) else {
                continue;
            };
            let Item::Trait(parent_def) = self.syntax.items.item(parent_item) else {
                continue;
            };
            if parent_def.name.as_str(self.syntax) == "Calling" {
                continue;
            }
            if parent_def.is_boundary {
                self.find_boundary_requirement_in_trait(parent_symbol, method, visited, found)?;
            } else {
                self.find_inherited_ordinary_requirement_in_trait(
                    owner,
                    parent_symbol,
                    method,
                    visited,
                    found,
                )?;
            }
        }
        Some(())
    }

    fn find_inherited_ordinary_requirement_in_trait(
        &self,
        boundary_owner: SymbolId,
        current_trait: SymbolId,
        method: &str,
        visited: &mut Vec<SymbolId>,
        found: &mut Option<super::super::BoundaryRequirement>,
    ) -> Option<()> {
        if visited.contains(&current_trait) {
            return Some(());
        }
        visited.push(current_trait);
        let item = self.item_for_symbol(current_trait.raw())?;
        let Item::Trait(definition) = self.syntax.items.item(item) else {
            return Some(());
        };
        for &handle in self.syntax.items.state_signatures(definition.machines) {
            if self
                .syntax
                .items
                .state_signature(handle)
                .name
                .as_str(self.syntax)
                == method
            {
                let candidate = super::super::BoundaryRequirement {
                    owner: boundary_owner,
                    signature: handle,
                };
                match found {
                    None => *found = Some(candidate),
                    Some(existing) if existing.signature == candidate.signature => {}
                    Some(_) => return None,
                }
            }
        }
        for &parent in self
            .syntax
            .type_references
            .type_reference_handles(definition.parents)
        {
            let Some(parent_symbol) = self.resolved.type_symbol(self.dense_index, parent) else {
                continue;
            };
            let Some(parent_item) = self.item_for_symbol(parent_symbol.raw()) else {
                continue;
            };
            let Item::Trait(parent_def) = self.syntax.items.item(parent_item) else {
                continue;
            };
            if parent_def.name.as_str(self.syntax) == "Calling" {
                continue;
            }
            self.find_inherited_ordinary_requirement_in_trait(
                boundary_owner,
                parent_symbol,
                method,
                visited,
                found,
            )?;
        }
        Some(())
    }

    pub(in super::super) fn boundary_service(
        &self,
        reference: TypeReferenceHandle,
    ) -> Option<SymbolId> {
        let symbol = self.resolved.type_symbol(self.dense_index, reference)?;
        let item = self.item_for_symbol(symbol.raw())?;
        match self.syntax.items.item(item) {
            syntax_trees::item::Item::Trait(definition)
                if definition.is_boundary
                    && (definition.type_parameters.is_empty()
                        || matches!(
                            self.syntax.type_references.type_reference(reference),
                            syntax_trees::types::TypeReferenceNode::Generic { arguments, .. }
                                if self.syntax.type_references.type_reference_handles(*arguments).len()
                                    == self.syntax.items.type_parameters(definition.type_parameters).len()
                        )) =>
            {
                Some(symbol)
            }
            _ => None,
        }
    }

    // A product and a dependency can each import the same toolchain marker.
    // Only identical authenticated declarations share the published service.
    fn core_marker(&self, key: &ServiceKey) -> Option<(&std::path::Path, &str, source_text::Span)> {
        let ServiceKey::Declaration(owner) = key else {
            return None;
        };
        let Item::Trait(declaration) = self.syntax.items.item(self.item_for_symbol(owner.raw())?)
        else {
            return None;
        };
        let span = declaration.name.source_span();
        let file = self.sources?.get(span.source_id)?;
        (file.origin == source_admission::SourceOrigin::Toolchain
            && declaration.is_boundary
            && declaration.is_public
            && declaration.machines.is_empty()
            && declaration.type_parameters.is_empty())
        .then_some((file.path.as_ref(), file.source.as_ref(), span.span))
    }

    pub(in super::super) fn resolve_assembly_service_key(
        &self,
        service: IntrinsicService,
    ) -> ServiceKey {
        use symbol_resolved_trees::side_table::IntrinsicDeclaration as Intrinsic;
        let kind = match service {
            IntrinsicService::MachineControl => Intrinsic::AssemblyMachineControl,
            IntrinsicService::PortIo => Intrinsic::AssemblyPortIo,
            IntrinsicService::InterruptControl => Intrinsic::AssemblyInterruptControl,
            IntrinsicService::Declassification => Intrinsic::DeclassificationService,
        };
        // A product and one of its dependencies can resolve distinct symbols
        // for the same service. Apply the identity used for authored reaches.
        let mut keys = self
            .resolved
            .intrinsics
            .iter()
            .filter_map(|&(symbol, item)| {
                (item == kind).then_some(ServiceKey::Declaration(symbol))
            });
        let Some(first) = keys.next() else {
            return ServiceKey::Intrinsic(service);
        };
        let marker = self.core_marker(&first);
        if keys.all(|key| marker.is_some() && self.core_marker(&key) == marker) {
            first
        } else {
            ServiceKey::Intrinsic(service)
        }
    }

    pub(in super::super) fn lookup_service_key(
        &self,
        key: &ServiceKey,
    ) -> Option<semantic_vocabulary::ServiceId> {
        if let ServiceKey::Declaration(owner) = key
            && let Some(marker) = self.core_marker(key)
            && let Some(position) = self
                .service_keys
                .iter()
                .position(|candidate| self.core_marker(candidate) == Some(marker))
        {
            let id = semantic_vocabulary::ServiceId::new(position as u64 + 1)
                .expect("nonzero service id");
            if self.service_keys[position] != *key && !self.service_aliases.contains(&(*owner, id))
            {
                return None;
            }
            return Some(id);
        }
        let position = self.service_keys.iter().position(|entry| entry == key)?;
        semantic_vocabulary::ServiceId::new((position + 1) as u64)
    }

    pub(in super::super) fn intern_service_key(
        &mut self,
        key: ServiceKey,
    ) -> semantic_vocabulary::ServiceId {
        if let ServiceKey::Declaration(owner) = &key
            && let Some(marker) = self.core_marker(&key)
            && let Some(position) = self
                .service_keys
                .iter()
                .position(|candidate| self.core_marker(candidate) == Some(marker))
        {
            let id = semantic_vocabulary::ServiceId::new(position as u64 + 1)
                .expect("nonzero service id");
            if self.service_keys[position] != key && !self.service_aliases.contains(&(*owner, id)) {
                self.service_aliases.push((*owner, id));
            }
            return id;
        }
        let position = self
            .service_keys
            .iter()
            .position(|entry| *entry == key)
            .unwrap_or_else(|| {
                self.service_keys.push(key);
                self.service_keys.len() - 1
            });
        semantic_vocabulary::ServiceId::new((position + 1) as u64).expect("nonzero service id")
    }

    pub(crate) fn lookup_service_reaches(
        &self,
        reaches: arena::HandleSpan<TypeReferenceHandle>,
    ) -> Option<Vec<semantic_vocabulary::ServiceId>> {
        self.lookup_service_reaches_in_scope(reaches, &[], &[])
    }

    pub(crate) fn lower_service_reaches(
        &mut self,
        reaches: arena::HandleSpan<TypeReferenceHandle>,
    ) -> Vec<semantic_vocabulary::ServiceId> {
        self.lower_service_reaches_in_scope(reaches, &[], &[])
    }

    pub(in super::super) fn canonical_service_arg_from_type_id(
        &self,
        ty_raw: u32,
        depth: u32,
    ) -> ServiceArgKey {
        if depth > 16 {
            return ServiceArgKey::Type(ty_raw);
        }
        if let Some(value) = self.resolve_raw_const_arg_bool(ty_raw) {
            return ServiceArgKey::Boolean(value);
        }
        if let Some(value) = self.resolve_raw_const_arg_u64(ty_raw) {
            return ServiceArgKey::Integer(value);
        }
        let Some(ty) = TypeId::new(ty_raw) else {
            return ServiceArgKey::Type(ty_raw);
        };
        let Some(row) = self.typed.type_pool.row(ty) else {
            return ServiceArgKey::Type(ty_raw);
        };
        match row.kind {
            typed_trees::side_table::TypeKind::Data => SymbolId::new(row.data_first)
                .map(ServiceArgKey::Symbol)
                .unwrap_or(ServiceArgKey::Type(ty_raw)),
            typed_trees::side_table::TypeKind::GenericInstance => {
                let Some(sym) = SymbolId::new(row.data_first) else {
                    return ServiceArgKey::Type(ty_raw);
                };
                let arguments: std::sync::Arc<[ServiceArgKey]> = self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third)
                    .iter()
                    .map(|&arg| self.canonical_service_arg_from_type_id(arg, depth + 1))
                    .collect();
                if arguments.is_empty() {
                    ServiceArgKey::Symbol(sym)
                } else {
                    ServiceArgKey::Applied(sym, arguments)
                }
            }
            _ => ServiceArgKey::Type(ty_raw),
        }
    }

    fn type_reference_arg_handles(&self, handle: TypeReferenceHandle) -> Vec<TypeReferenceHandle> {
        match self.syntax.type_references.type_reference(handle) {
            syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } => self
                .syntax
                .type_references
                .type_reference_handles(*arguments)
                .to_vec(),
            syntax_trees::types::TypeReferenceNode::StaticSelection(selection)
            | syntax_trees::types::TypeReferenceNode::ConstructorCarrier(selection) => selection
                .application
                .as_ref()
                .map(|app| {
                    app.arguments
                        .iter()
                        .filter(|arg| arg.type_reference.is_valid())
                        .map(|arg| arg.type_reference)
                        .collect()
                })
                .unwrap_or_default(),
            _ => Vec::new(),
        }
    }

    pub(in crate::side_table_lowering) fn pre_evaluate_trait_parent_const_args(&mut self) {
        let mut worklist = Vec::new();
        for &item_handle in self.syntax.root_item_handles() {
            if let syntax_trees::item::Item::Trait(trait_def) = self.syntax.items.item(item_handle)
                && !trait_def.parents.is_empty()
            {
                worklist.extend_from_slice(
                    self.syntax
                        .type_references
                        .type_reference_handles(trait_def.parents),
                );
            }
        }
        let mut results = Vec::new();
        let mut depth_budget = worklist.len().saturating_mul(16).max(64);
        while let Some(reference) = worklist.pop() {
            if depth_budget == 0 {
                break;
            }
            depth_budget -= 1;
            if let syntax_trees::types::TypeReferenceNode::ConstExpression(expression) =
                self.syntax.type_references.type_reference(reference)
            {
                if !results.iter().any(|(handle, _)| *handle == *expression)
                    && let Some(evaluated) =
                        self.evaluate_const_arg_expression(*expression, false, 0, None)
                {
                    results.push((*expression, evaluated));
                }
            } else {
                worklist.extend(self.type_reference_arg_handles(reference));
            }
        }
        self.pre_evaluated_parent_const_args = results;
    }

    fn canonical_service_arg_from_ref(
        &self,
        argument_ref: TypeReferenceHandle,
        parameter_names: &[&str],
        type_arguments: &[ServiceArgKey],
        depth: u32,
    ) -> ServiceArgKey {
        if depth > 16 {
            return ServiceArgKey::Unresolved(argument_ref);
        }
        if let syntax_trees::types::TypeReferenceNode::Named(ident) =
            self.syntax.type_references.type_reference(argument_ref)
        {
            let name = ident.as_str(self.syntax);
            if let Some(position) = parameter_names.iter().position(|&param| param == name)
                && let Some(bound) = type_arguments.get(position)
            {
                return bound.clone();
            }
        }
        // The same closed argument has a different syntax handle at each
        // reach clause. Use the same value key as the selected requirement.
        if let syntax_trees::types::TypeReferenceNode::ConstExpression(expression) =
            self.syntax.type_references.type_reference(argument_ref)
        {
            let evaluated = self
                .pre_evaluated_parent_const_args
                .iter()
                .find_map(|&(handle, value)| (handle == *expression).then_some(value))
                .or_else(|| self.evaluate_const_arg_expression(*expression, false, 0, None));
            return match evaluated {
                Some(EvaluatedConstArg::U64(value)) => ServiceArgKey::Integer(value),
                Some(EvaluatedConstArg::Bool(value)) => ServiceArgKey::Boolean(value),
                Some(EvaluatedConstArg::Machine(_)) | None => {
                    ServiceArgKey::Unresolved(argument_ref)
                }
            };
        }
        if let Some(sym) = self.resolved.type_symbol(self.dense_index, argument_ref) {
            let nested = self.type_reference_arg_handles(argument_ref);
            if nested.is_empty() {
                return ServiceArgKey::Symbol(sym);
            }
            let arguments = nested
                .into_iter()
                .map(|child| {
                    self.canonical_service_arg_from_ref(
                        child,
                        parameter_names,
                        type_arguments,
                        depth + 1,
                    )
                })
                .collect();
            return ServiceArgKey::Applied(sym, arguments);
        }
        if let Some(raw_ty) = self.type_reference_type(argument_ref) {
            return self.canonical_service_arg_from_type_id(raw_ty.raw(), depth + 1);
        }
        ServiceArgKey::Unresolved(argument_ref)
    }

    fn applied_service_args(
        &self,
        handle: TypeReferenceHandle,
        parameter_names: &[&str],
        type_arguments: &[ServiceArgKey],
    ) -> Option<std::sync::Arc<[ServiceArgKey]>> {
        let argument_handles = self.type_reference_arg_handles(handle);
        if argument_handles.is_empty() {
            return None;
        }
        Some(
            argument_handles
                .into_iter()
                .map(|arg_ref| {
                    self.canonical_service_arg_from_ref(arg_ref, parameter_names, type_arguments, 0)
                })
                .collect(),
        )
    }

    pub(in super::super) fn parent_service_key(
        &self,
        parent_ref: TypeReferenceHandle,
        trait_param_names: &[&str],
        parent_env: &[ServiceArgKey],
    ) -> Option<(SymbolId, ServiceKey)> {
        let parent_sym = self.resolved.type_symbol(self.dense_index, parent_ref)?;
        let parent_arguments = self.applied_service_args(parent_ref, trait_param_names, parent_env);
        let key = match parent_arguments {
            Some(args) if !args.is_empty() => ServiceKey::Applied(parent_sym, args),
            _ => ServiceKey::Declaration(parent_sym),
        };
        Some((parent_sym, key))
    }

    fn collect_service_reach_keys(
        &self,
        reaches: arena::HandleSpan<TypeReferenceHandle>,
        parameter_names: &[&str],
        type_arguments: &[u32],
    ) -> Vec<ServiceKey> {
        let canonical_env: Vec<ServiceArgKey> = type_arguments
            .iter()
            .map(|&arg| self.canonical_service_arg_from_type_id(arg, 0))
            .collect();
        let handles = self.syntax.type_references.type_reference_handles(reaches);
        let mut keys = Vec::with_capacity(handles.len());
        for &handle in handles {
            if let Some(owner) = self.resolved.type_symbol(self.dense_index, handle) {
                // Only the resolved builtin grants the intrinsic assembly authority.
                if self.resolved.intrinsic(owner.raw())
                    == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::MachineControl)
                {
                    keys.push(self.resolve_assembly_service_key(IntrinsicService::MachineControl));
                    continue;
                }
                let applied_arguments =
                    self.applied_service_args(handle, parameter_names, &canonical_env);
                let mut stack = vec![(owner, applied_arguments)];
                let mut depth = 0usize;
                while let Some((sym, sym_args)) = stack.pop()
                    && depth < 16
                {
                    depth += 1;
                    let key = match sym_args.as_ref() {
                        Some(args) if !args.is_empty() => ServiceKey::Applied(sym, args.clone()),
                        _ => ServiceKey::Declaration(sym),
                    };
                    keys.push(key);
                    if let Some(item) = self.item_for_symbol(sym.raw())
                        && let syntax_trees::item::Item::Trait(trait_def) =
                            self.syntax.items.item(item)
                        && trait_def.is_boundary
                    {
                        let parent_refs = self
                            .syntax
                            .type_references
                            .type_reference_handles(trait_def.parents);
                        let trait_param_names: Vec<&str> = self
                            .syntax
                            .items
                            .type_parameters(trait_def.type_parameters)
                            .iter()
                            .map(|param| param.name.as_str(self.syntax))
                            .collect();
                        let parent_env = sym_args.as_deref().unwrap_or(&[]);
                        for &parent_ref in parent_refs {
                            if let Some((parent_sym, parent_key)) =
                                self.parent_service_key(parent_ref, &trait_param_names, parent_env)
                            {
                                let parent_arguments = match parent_key {
                                    ServiceKey::Applied(_, args) => Some(args),
                                    _ => None,
                                };
                                stack.push((parent_sym, parent_arguments));
                            }
                        }
                    }
                }
            } else {
                // An unbound term must not grant authority to any declared service.
                keys.push(ServiceKey::Unresolved(handle));
            }
        }
        keys
    }

    pub(crate) fn lookup_service_reaches_in_scope(
        &self,
        reaches: arena::HandleSpan<TypeReferenceHandle>,
        parameter_names: &[&str],
        type_arguments: &[u32],
    ) -> Option<Vec<semantic_vocabulary::ServiceId>> {
        let keys = self.collect_service_reach_keys(reaches, parameter_names, type_arguments);
        let mut services = Vec::with_capacity(keys.len());
        for key in &keys {
            services.push(self.lookup_service_key(key)?);
        }
        services.sort_unstable();
        services.dedup();
        Some(services)
    }

    pub(crate) fn lower_service_reaches_in_scope(
        &mut self,
        reaches: arena::HandleSpan<TypeReferenceHandle>,
        parameter_names: &[&str],
        type_arguments: &[u32],
    ) -> Vec<semantic_vocabulary::ServiceId> {
        let keys = self.collect_service_reach_keys(reaches, parameter_names, type_arguments);
        let mut services = Vec::with_capacity(keys.len());
        for key in keys {
            services.push(self.intern_service_key(key));
        }
        services.sort_unstable();
        services.dedup();
        services
    }

    // A finite family is stored as a record of closed callable rows. Its
    // declared invocation permission follows precisely those field paths.
    pub(in super::super) fn parameter_invocations<Service>(
        &self,
        parameters: &[ValueType],
        positions: Vec<u32>,
    ) -> Vec<semantic_vocabulary::SynchronousInvocation<Service>> {
        use semantic_vocabulary::{InvocationPathSegment, SynchronousInvocation};
        let mut invocations = Vec::new();
        for parameter in positions {
            if let Some(ValueType::Record(record, ..)) = parameters.get(parameter as usize)
                && self
                    .finite_contracts
                    .iter()
                    .any(|&(family, _, _)| family == *record)
                && let Some(row) = self.records.get(*record)
            {
                for field in row.fields() {
                    invocations.push(SynchronousInvocation::ProjectedParameter {
                        parameter,
                        path: vec![InvocationPathSegment::Field(std::sync::Arc::clone(
                            &field.identity,
                        ))],
                    });
                }
            } else {
                invocations.push(SynchronousInvocation::Parameter(parameter));
            }
        }
        invocations
    }

    pub(in super::super) fn authored_invocations(
        &mut self,
        invokes: arena::HandleSpan<TypeReferenceHandle>,
        parameters: arena::HandleSpan<syntax_trees::item::StateParameterHandle>,
    ) -> Option<AuthoredInvocations> {
        let syntax = self.syntax;
        let mut entries = AuthoredInvocations::default();
        for &reference in syntax.type_references.type_reference_handles(invokes) {
            if let syntax_trees::types::TypeReferenceNode::Named(name) =
                syntax.type_references.type_reference(reference)
            {
                let mut position = 0u32;
                let mut matched = false;
                for &handle in syntax.items.state_parameters(parameters) {
                    let parameter = syntax.items.state_parameter(handle);
                    let runtime = parameter.relevance == language_core::BindingRelevance::Relevant;
                    if parameter.name.as_str(syntax) == name.as_str(syntax) {
                        if !runtime {
                            return None;
                        }
                        entries.parameters.push(position);
                        matched = true;
                        break;
                    }
                    position = position.checked_add(u32::from(runtime))?;
                }
                if matched {
                    continue;
                }
            }
            let owner = self.boundary_service(reference)?;
            entries
                .services
                .push(self.intern_service_key(ServiceKey::Declaration(owner)));
        }
        entries.parameters.sort_unstable();
        entries.parameters.dedup();
        entries.services.sort_unstable();
        entries.services.dedup();
        Some(entries)
    }

    #[inline]
    pub(super) fn is_ordinary_symbol(symbol_id: u32) -> bool {
        symbol_id != 0
            && prepared_source::side_table::decode_conformance_method_symbol(symbol_id).is_none()
    }

    pub(crate) fn bind_symbol_item(&mut self, symbol_id: u32, item_handle: ItemHandle) {
        if Self::is_ordinary_symbol(symbol_id) {
            self.symbol_to_item.insert(symbol_id, item_handle);
        }
    }

    #[inline]
    pub(crate) fn item_for_symbol(&self, symbol_id: u32) -> Option<ItemHandle> {
        if symbol_id == 0 {
            return None;
        }
        self.symbol_to_item.get(symbol_id).copied().or_else(|| {
            self.prelude_symbol_to_item
                .and_then(|map| map.get(symbol_id).copied())
        })
    }

    pub(crate) fn bind_conformance_member(
        &mut self,
        symbol_id: u32,
        conformance_item: ItemHandle,
        member_index: usize,
    ) {
        if Self::is_ordinary_symbol(symbol_id) {
            self.symbol_to_conformance_member
                .insert(symbol_id, (conformance_item, member_index));
        }
    }

    pub(crate) fn machine_source_for_symbol(&self, symbol_id: u32) -> Option<MachineSource> {
        if let Some((conformance_symbol_id, member_index)) =
            prepared_source::side_table::decode_conformance_method_symbol(symbol_id)
        {
            let conformance_item = self.item_for_symbol(conformance_symbol_id)?;
            if let Some(index) = self
                .defaults
                .iter()
                .position(|entry| entry.symbol == symbol_id)
            {
                return Some(MachineSource::TraitDefault {
                    conformance_item,
                    index,
                });
            }
            if let Item::Conformance(conformance) = self.syntax.items.item(conformance_item)
                && member_index
                    < self
                        .syntax
                        .items
                        .conformance_members(conformance.members)
                        .len()
            {
                return Some(MachineSource::ConformanceMember {
                    conformance_item,
                    member_index,
                });
            }
            return None;
        }
        if let Some(item_handle) = self.item_for_symbol(symbol_id)
            && matches!(self.syntax.items.item(item_handle), Item::Machine(_))
        {
            return Some(MachineSource::Item(item_handle));
        }
        if symbol_id == 0 {
            return None;
        }
        if let Some(index) = self
            .equations
            .iter()
            .position(|equation| equation.symbol.raw() == symbol_id)
        {
            return Some(MachineSource::MathematicalEquation { index });
        }
        self.symbol_to_conformance_member
            .get(symbol_id)
            .copied()
            .or_else(|| {
                self.prelude_symbol_to_conformance_member
                    .and_then(|map| map.get(symbol_id).copied())
            })
            .map(
                |(conformance_item, member_index)| MachineSource::ConformanceMember {
                    conformance_item,
                    member_index,
                },
            )
    }

    pub(in super::super) fn machine_state(
        &self,
        source: MachineSource,
        index: usize,
    ) -> Option<&'a syntax_trees::item::State> {
        if let MachineSource::TraitDefault {
            index: default_index,
            ..
        } = source
        {
            return (index == 0).then(|| &self.defaults[default_index].state);
        }
        if let MachineSource::MathematicalEquation {
            index: equation_index,
        } = source
        {
            return (index == 0).then(|| &self.equations[equation_index].state);
        }
        let machine = self.machine_decl(source)?;
        let handle = *self.syntax.items.state_handles(machine.states).get(index)?;
        Some(self.syntax.items.state(handle))
    }

    pub(crate) fn machine_decl(&self, source: MachineSource) -> Option<&'a Machine> {
        match source {
            MachineSource::TraitDefault { index, .. } => Some(&self.defaults.get(index)?.machine),
            MachineSource::MathematicalEquation { index } => {
                Some(&self.equations.get(index)?.machine)
            }
            MachineSource::Item(item_handle) => match self.syntax.items.item(item_handle) {
                Item::Machine(machine_decl) => Some(machine_decl),
                _ => None,
            },
            MachineSource::ConformanceMember {
                conformance_item,
                member_index,
            } => {
                let Item::Conformance(conformance) = self.syntax.items.item(conformance_item)
                else {
                    return None;
                };
                let members = self.syntax.items.conformance_members(conformance.members);
                match members.get(member_index)? {
                    ConformanceMember::Machine(machine_decl)
                    | ConformanceMember::TraitDefault {
                        machine: machine_decl,
                        ..
                    }
                    | ConformanceMember::Synthesized(machine_decl) => Some(machine_decl),
                    ConformanceMember::Selection { .. } => None,
                }
            }
        }
    }

    pub(crate) fn bind_symbol_record(&mut self, symbol_id: u32, record_id: StructuralTypeId) {
        if Self::is_ordinary_symbol(symbol_id) {
            self.symbol_to_record.insert(symbol_id, Some(record_id));
        }
    }

    pub(crate) fn unbind_record(&mut self, symbol_id: u32) {
        if symbol_id == 0 {
            return;
        }
        if let Some(slot) = self.symbol_to_record.get_mut(symbol_id) {
            *slot = None;
        }
    }

    #[inline]
    pub(crate) fn record_for_symbol(&self, symbol_id: u32) -> Option<StructuralTypeId> {
        if symbol_id == 0 {
            return None;
        }
        self.symbol_to_record.get(symbol_id).copied().flatten()
    }

    pub(crate) fn bind_symbol_machine(&mut self, symbol_id: u32, machine_id: MachineId) {
        if prepared_source::side_table::decode_conformance_method_symbol(symbol_id).is_some() {
            self.conformance_method_symbol_to_machine
                .insert(symbol_id, machine_id);
            return;
        }
        if Self::is_ordinary_symbol(symbol_id) {
            self.symbol_to_machine.insert(symbol_id, machine_id);
        }
    }

    pub(crate) fn bind_item_machine(&mut self, item_handle: ItemHandle, machine_id: MachineId) {
        self.item_to_machine
            .insert(DeclarationItem(item_handle), machine_id);
    }

    pub(crate) fn machine_for_item_handle(&self, item_handle: ItemHandle) -> Option<MachineId> {
        self.item_to_machine
            .get(DeclarationItem(item_handle))
            .copied()
    }

    pub(in super::super) fn static_machine_source(&self, argument: u32) -> Option<MachineSource> {
        let symbol =
            if let Some(target) = prepared_source::side_table::decode_spec_callable(argument) {
                self.prepared.specialization(target)?.declaration_symbol_id
            } else if let Some(
                prepared_source::side_table::StaticSyntaxArgument::RequirementBinding {
                    machine_symbol,
                    ..
                },
            ) = self.prepared.decode_syntax_argument(argument)
            {
                machine_symbol
            } else {
                prepared_source::side_table::decode_spec_symbol(argument)?
            };
        let target = SymbolId::new(symbol)
            .and_then(|member| self.resolved.selected_machine(member))
            .map_or(symbol, SymbolId::raw);
        self.machine_source_for_symbol(target)
    }

    // A bare Trait::method resolves to the member itself. With
    // Trait<Args>::method the resolved symbol is the applied trait and
    // the member stays on the static argument's application.
    pub(in super::super) fn callback_requirement(
        &self,
        reference: TypeReferenceHandle,
    ) -> Option<super::super::BoundaryRequirement> {
        let symbol = self.resolved.type_symbol(self.dense_index, reference)?;
        if let Some((owner, ordinal)) = self.resolved.trait_method(symbol) {
            let definition = self.trait_definition(owner)?;
            let signature = *self
                .syntax
                .items
                .state_signatures(definition.machines)
                .get(ordinal as usize)?;
            return Some(super::super::BoundaryRequirement { owner, signature });
        }
        let syntax_trees::types::TypeReferenceNode::StaticSelection(selection) =
            self.syntax.type_references.type_reference(reference)
        else {
            return None;
        };
        let member = self
            .syntax
            .expressions
            .static_member(selection.application.as_ref()?.member)?;
        let [name] = member.path.as_ref() else {
            return None;
        };
        if member.application.is_some() {
            return None;
        }
        let mut found = None;
        self.find_boundary_requirement_in_trait(
            symbol,
            name.as_str(self.syntax),
            &mut Vec::new(),
            &mut found,
        )?;
        found
    }

    pub(in super::super) fn trait_definition(
        &self,
        symbol: SymbolId,
    ) -> Option<&'a syntax_trees::item::TraitDefinition> {
        let Item::Trait(definition) = self.syntax.items.item(self.item_for_symbol(symbol.raw())?)
        else {
            return None;
        };
        Some(definition)
    }

    pub(in super::super) fn static_conformance(&self, argument: u32) -> Option<ItemHandle> {
        let symbol = prepared_source::side_table::decode_spec_symbol(argument).or_else(|| {
            let row = self.typed.type_pool.row(TypeId::new(argument)?)?;
            (row.kind == TypeKind::Data).then_some(row.data_first)
        })?;
        let item = self.item_for_symbol(symbol)?;
        matches!(self.syntax.items.item(item), Item::Conformance(_)).then_some(item)
    }

    pub(in super::super) fn callback_machine(
        &self,
        argument: u32,
        spec_arguments: &[u32],
    ) -> Option<MachineId> {
        if let Some(target) = prepared_source::side_table::decode_spec_callable(argument) {
            return self.machine_for_spec(target);
        }
        let source = self.static_machine_source(argument)?;
        let candidates: Vec<&LoweredMachinePlan> = self
            .machine_plans
            .iter()
            .filter(|plan| plan.state_index == 0 && plan.source == source)
            .collect();
        if candidates.len() == 1 {
            return Some(candidates[0].machine_id);
        }
        // Strip high-bit-tagged callable/symbol arguments (`0x4000_0000`) so we match only
        // the enclosing machine's concrete type/const arguments against the candidate plan.
        let enclosing_non_cb_arguments: Vec<u32> = spec_arguments
            .iter()
            .copied()
            .filter(|&arg| (arg & 0x4000_0000) == 0)
            .collect();
        candidates
            .iter()
            .find(|plan| {
                plan.spec_id.is_some_and(|plan_spec| {
                    self.prepared.specialization_type_args(plan_spec)
                        == enclosing_non_cb_arguments.as_slice()
                })
            })
            .map(|plan| plan.machine_id)
    }
}
