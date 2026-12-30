// Core `TypeId` lowering for `SideTableContext`.
//
// Submodules (`type_lowering/`):
// - `generic_qualification.rs`: qualified scalar/generic record synthesis and resident applications
// - `reference_lowering.rs`: parameter carrier, reference storage, and `TypeReference` lowering
// - `callable_and_collections.rs`: callable rows, const-extent resolution, fixed arrays, and slices

use super::*;

mod callable_and_collections;
mod generic_qualification;
mod reference_lowering;

impl<'a> SideTableContext<'a> {
    /// Read-only fast lookup mirroring `lower_type` for already-interned types.
    /// Returns `Ok(Some(value))` when resolved without mutating `self`, or
    /// `Ok(None)` when the caller must defer to serial interning.
    pub(crate) fn lookup_type_read_only(
        &self,
        machine_id: MachineId,
        type_id: TypeId,
        spec_type_arguments: &[u32],
        active_type_parameters: Option<arena::HandleSpan<syntax_trees::item::TypeParameter>>,
    ) -> Checked<Option<Option<ValueType>>> {
        let Some(row) = self.typed.type_pool.row(type_id) else {
            return Err(
                Unserved::Type("unknown type id in TypedSideTable::type_pool")
                    .at_machine(machine_id),
            );
        };
        match row.kind {
            TypeKind::Unit | TypeKind::Never => Ok(Some(None)),
            TypeKind::Bool => self
                .boolean_scalar(type_id)
                .map(|scalar| Some(Some(ValueType::plain(scalar))))
                .ok_or_else(|| {
                    Unserved::Type("unsupported Boolean storage width in scalar lowering")
                        .at_machine(machine_id)
                }),
            TypeKind::Int => {
                let scalar = self.integer_type(type_id).ok_or_else(|| {
                    let message = if row.data_second > u32::from(u16::MAX) {
                        "fixed-width integer width exceeds the compiler resource limit"
                    } else {
                        "unsupported integer carrier in TypePool"
                    };
                    Unserved::Type(message).at_machine(machine_id)
                })?;
                Ok(Some(Some(ValueType::plain(ScalarType::Integer(scalar)))))
            }
            TypeKind::Float => {
                let format = match type_id {
                    TypeId::F32 => IeeeFloatFormat::Binary32,
                    TypeId::F64 => IeeeFloatFormat::Binary64,
                    _ if row.data_first == 32 => IeeeFloatFormat::Binary32,
                    _ if row.data_first == 64 => IeeeFloatFormat::Binary64,
                    _ => {
                        return Err(Unserved::Type("unsupported float format in TypePool")
                            .at_machine(machine_id));
                    }
                };
                Ok(Some(Some(ValueType::plain(ScalarType::IeeeFloat(format)))))
            }
            TypeKind::UntypedInt => {
                let default_u64 = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
                Ok(Some(Some(ValueType::plain(ScalarType::Integer(
                    default_u64,
                )))))
            }
            TypeKind::UntypedFloat => Ok(Some(Some(ValueType::plain(ScalarType::IeeeFloat(
                IeeeFloatFormat::Binary64,
            ))))),
            TypeKind::ConstInteger => {
                let carrier_type_id = TypeId::new(row.data_first).ok_or_else(|| {
                    Unserved::Type("missing carrier for ConstInteger").at_machine(machine_id)
                })?;
                self.lookup_type_read_only(
                    machine_id,
                    carrier_type_id,
                    spec_type_arguments,
                    active_type_parameters,
                )
            }
            TypeKind::PolicyInteger => {
                let carrier_type_id = TypeId::new(row.data_first).ok_or_else(|| {
                    Unserved::Type("missing carrier for PolicyInteger").at_machine(machine_id)
                })?;
                let Some(base_value) = self.lookup_type_read_only(
                    machine_id,
                    carrier_type_id,
                    spec_type_arguments,
                    active_type_parameters,
                )?
                else {
                    return Ok(None);
                };
                let policy = self.policy_for_symbol(row.data_second);
                if let (Some(base), Some(policy)) = (base_value, policy) {
                    Ok(Some(base.qualified(Qualification::of_policy(policy))))
                } else {
                    Ok(Some(base_value))
                }
            }
            TypeKind::Data => {
                if let Some(record_id) = self.record_for_symbol(row.data_first) {
                    Ok(Some(Some(ValueType::Record(
                        record_id,
                        Qualification::NONE,
                        Regions::NONE,
                    ))))
                } else {
                    Ok(None)
                }
            }
            TypeKind::Str => Ok(self
                .shared_byte_view_record
                .map(|id| Some(ValueType::Record(id, Qualification::NONE, Regions::NONE)))),
            TypeKind::GenericParam => {
                let spec_index = active_type_parameters
                    .and_then(|span| {
                        self.spec_index_in_params(span, row.data_first, spec_type_arguments.len())
                    })
                    .unwrap_or_else(|| {
                        self.generic_param_spec_index(
                            Some(machine_id),
                            row,
                            spec_type_arguments.len(),
                        )
                    });
                let Some(&raw_arg) = spec_type_arguments.get(spec_index) else {
                    return Ok(None);
                };
                if let Some(prepared_source::side_table::StaticSyntaxArgument::FixedWidthInt {
                    signed,
                    bits,
                }) = self.prepared.decode_syntax_argument(raw_arg)
                {
                    let sign = if signed {
                        IntegerSign::Signed
                    } else {
                        IntegerSign::Unsigned
                    };
                    if let Ok(int_ty) = IntegerType::new(sign, bits) {
                        return Ok(Some(Some(ValueType::plain(ScalarType::Integer(int_ty)))));
                    }
                }
                if (raw_arg & 0xC000_0000) != 0 {
                    return Ok(Some(None));
                }
                let Some(arg_type) = TypeId::new(raw_arg) else {
                    return Ok(None);
                };
                if self.typed.type_pool.kind(arg_type) == Some(TypeKind::GenericParam) {
                    return Ok(None);
                }
                self.lookup_type_read_only(machine_id, arg_type, &[], None)
            }
            TypeKind::GenericInstance | TypeKind::Array | TypeKind::Slice | TypeKind::Tuple => {
                if spec_type_arguments.is_empty()
                    && let Some(existing_id) = self.record_for_type(type_id)
                {
                    return Ok(Some(Some(ValueType::record(existing_id))));
                }
                Ok(None)
            }
            TypeKind::Reference => {
                let inner_type_id = TypeId::new(row.data_first).ok_or_else(|| {
                    Unserved::Type("reference type missing referent").at_machine(machine_id)
                })?;
                if let Some(inner_row) = self.typed.type_pool.row(inner_type_id)
                    && inner_row.kind == TypeKind::Slice
                {
                    if spec_type_arguments.is_empty()
                        && let Some(existing_id) = self.record_for_type(type_id)
                    {
                        return Ok(Some(Some(ValueType::record(existing_id))));
                    }
                    return Ok(None);
                }
                let Some(lowered) = self.lookup_type_read_only(
                    machine_id,
                    inner_type_id,
                    spec_type_arguments,
                    active_type_parameters,
                )?
                else {
                    return Ok(None);
                };
                let (Some(access), Some(value)) = (self.reference_access(inner_type_id), lowered)
                else {
                    return Ok(Some(lowered));
                };
                let Some(descriptor) = self.lookup_reference_record(
                    machine_id,
                    value,
                    crate::lower::places::borrowed_access(access),
                )?
                else {
                    return Ok(None);
                };
                Ok(Some(Some(ValueType::record(descriptor))))
            }
            TypeKind::Machine => Ok(None),
            TypeKind::MathematicalSort | TypeKind::MathematicalInteger => {
                Err(Unserved::Type("unlowered TypePool kind on side-table path")
                    .at_machine(machine_id))
            }
        }
    }

    pub(crate) fn lookup_type_for_reference_read_only(
        &self,
        machine_id: MachineId,
        type_reference: TypeReferenceHandle,
        type_id: TypeId,
        spec_type_arguments: &[u32],
        active_type_parameters: Option<arena::HandleSpan<syntax_trees::item::TypeParameter>>,
        active_spec_type_arg_refs: &[TypeReferenceHandle],
    ) -> Checked<Option<Option<ValueType>>> {
        let is_plain_generic_ref = type_reference.is_valid()
            && self.typed.type_pool.kind(type_id) == Some(TypeKind::GenericParam)
            && matches!(
                self.syntax.type_references.type_reference(type_reference),
                syntax_trees::types::TypeReferenceNode::Named(_)
            )
            && self
                .resolved
                .type_symbol(self.dense_index, type_reference)
                .and_then(|sym| self.item_for_symbol(sym.raw()))
                .is_none();
        if (!type_reference.is_valid() || is_plain_generic_ref)
            && active_spec_type_arg_refs.is_empty()
            && self.policy_for_type_reference(type_reference).is_none()
        {
            return self.lookup_type_read_only(
                machine_id,
                type_id,
                spec_type_arguments,
                active_type_parameters,
            );
        }
        Ok(None)
    }

    pub(crate) fn lookup_qualified_scalar_carrier_record(
        &self,
        base_id: StructuralTypeId,
        scalar: ScalarType,
        qualification: Qualification,
    ) -> Option<StructuralTypeId> {
        if qualification.is_none() {
            return Some(base_id);
        }
        let base = self.records.get(base_id)?;
        let qualified_identity = format!(
            "{}[{}]",
            base.identity,
            self.scalar_identity(scalar, qualification)
        );
        self.records
            .iter()
            .find(|(_, row)| row.identity.as_ref() == qualified_identity.as_str())
            .map(|(existing_id, _)| existing_id)
    }

    pub(crate) fn lower_type(
        &mut self,
        machine_id: MachineId,
        type_id: TypeId,
        spec_type_arguments: &[u32],
    ) -> Checked<Option<ValueType>> {
        let Some(row) = self.typed.type_pool.row(type_id) else {
            return Err(
                Unserved::Type("unknown type id in TypedSideTable::type_pool")
                    .at_machine(machine_id),
            );
        };
        match row.kind {
            TypeKind::Unit | TypeKind::Never => Ok(None),
            TypeKind::Bool => self
                .boolean_scalar(type_id)
                .map(|scalar| Some(ValueType::plain(scalar)))
                .ok_or_else(|| {
                    Unserved::Type("unsupported Boolean storage width in scalar lowering")
                        .at_machine(machine_id)
                }),
            TypeKind::Int => {
                let scalar = self.integer_type(type_id).ok_or_else(|| {
                    let message = if row.data_second > u32::from(u16::MAX) {
                        "fixed-width integer width exceeds the compiler resource limit"
                    } else {
                        "unsupported integer carrier in TypePool"
                    };
                    Unserved::Type(message).at_machine(machine_id)
                })?;
                Ok(Some(ValueType::plain(ScalarType::Integer(scalar))))
            }
            TypeKind::Float => {
                let format = match type_id {
                    TypeId::F32 => IeeeFloatFormat::Binary32,
                    TypeId::F64 => IeeeFloatFormat::Binary64,
                    _ if row.data_first == 32 => IeeeFloatFormat::Binary32,
                    _ if row.data_first == 64 => IeeeFloatFormat::Binary64,
                    _ => {
                        return Err(Unserved::Type("unsupported float format in TypePool")
                            .at_machine(machine_id));
                    }
                };
                Ok(Some(ValueType::plain(ScalarType::IeeeFloat(format))))
            }
            TypeKind::UntypedInt => {
                let default_u64 = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
                Ok(Some(ValueType::plain(ScalarType::Integer(default_u64))))
            }
            TypeKind::UntypedFloat => Ok(Some(ValueType::plain(ScalarType::IeeeFloat(
                IeeeFloatFormat::Binary64,
            )))),
            TypeKind::ConstInteger => {
                let carrier_type_id = TypeId::new(row.data_first).ok_or_else(|| {
                    Unserved::Type("missing carrier for ConstInteger").at_machine(machine_id)
                })?;
                self.lower_type(machine_id, carrier_type_id, spec_type_arguments)
            }
            TypeKind::PolicyInteger => {
                let carrier_type_id = TypeId::new(row.data_first).ok_or_else(|| {
                    Unserved::Type("missing carrier for PolicyInteger").at_machine(machine_id)
                })?;
                let base_value =
                    self.lower_type(machine_id, carrier_type_id, spec_type_arguments)?;
                let policy = self.policy_for_symbol(row.data_second);
                if let (Some(base), Some(policy)) = (base_value, policy) {
                    Ok(base.qualified(Qualification::of_policy(policy)))
                } else {
                    Ok(base_value)
                }
            }
            TypeKind::GenericParam => {
                self.lower_generic_param_type(machine_id, row, spec_type_arguments)
            }
            TypeKind::Data => self.lower_data_type(machine_id, type_id, row),
            TypeKind::GenericInstance => {
                self.lower_generic_instance_type(machine_id, type_id, row, spec_type_arguments)
            }
            TypeKind::Str => self.lower_str_type(type_id),
            TypeKind::Array => self.lower_fixed_array(
                machine_id,
                type_id,
                row.data_first,
                None,
                spec_type_arguments,
            ),
            TypeKind::Slice => self.lower_slice_type(
                machine_id,
                type_id,
                row.data_first,
                None,
                spec_type_arguments,
            ),
            TypeKind::Tuple => self.lower_tuple_type(machine_id, type_id, row, spec_type_arguments),
            TypeKind::Reference => {
                let inner_type_id = TypeId::new(row.data_first).ok_or_else(|| {
                    Unserved::Type("reference type missing referent").at_machine(machine_id)
                })?;
                let access = if row.data_second == typed_trees::side_table::REFERENCE_ACCESS_MUTABLE
                {
                    StructuralAccess::MutableBorrow
                } else {
                    StructuralAccess::SharedBorrow
                };
                if let Some(inner_row) = self.typed.type_pool.row(inner_type_id)
                    && inner_row.kind == TypeKind::Slice
                {
                    return self.lower_slice_type(
                        machine_id,
                        type_id,
                        inner_row.data_first,
                        Some(access),
                        spec_type_arguments,
                    );
                }
                let lowered = self.lower_type(machine_id, inner_type_id, spec_type_arguments)?;
                self.reference_storage(machine_id, inner_type_id, None, lowered)
            }
            TypeKind::Machine => self.lower_machine_type(machine_id, type_id, spec_type_arguments),
            _ => {
                Err(Unserved::Type("unlowered TypePool kind on side-table path")
                    .at_machine(machine_id))
            }
        }
    }

    #[inline(never)]
    fn lower_generic_param_type(
        &mut self,
        machine_id: MachineId,
        row: typed_trees::side_table::TypeRow,
        spec_type_arguments: &[u32],
    ) -> Checked<Option<ValueType>> {
        let spec_index =
            self.generic_param_spec_index(Some(machine_id), row, spec_type_arguments.len());
        if let Some(&raw_arg) = spec_type_arguments.get(spec_index) {
            if let Some(prepared_source::side_table::StaticSyntaxArgument::FixedWidthInt {
                signed,
                bits,
            }) = self.prepared.decode_syntax_argument(raw_arg)
            {
                let sign = if signed {
                    IntegerSign::Signed
                } else {
                    IntegerSign::Unsigned
                };
                if let Ok(int_ty) = IntegerType::new(sign, bits) {
                    return Ok(Some(ValueType::plain(ScalarType::Integer(int_ty))));
                }
            }
            if (raw_arg & 0xC000_0000) != 0 {
                return Ok(None);
            }
            if let Some(arg_type) = TypeId::new(raw_arg) {
                if let Some(arg_row) = self.typed.type_pool.row(arg_type)
                    && arg_row.kind == TypeKind::GenericParam
                    && let Some(witness_id) =
                        self.active_some_witness_for_param(arg_row.data_second as usize)
                {
                    return Ok(Some(ValueType::record(witness_id)));
                }
                // Pop the outer specialization frame while lowering `arg_type` so any
                // nested `GenericParam` inside the argument resolves in the caller's
                // frame rather than re-indexing the callee's `spec_type_args`.
                // Copy up to 8 args onto the stack to avoid a heap allocation on the common path.
                const INLINE_OUTER_SPEC_ARGS: usize = 8;
                let target_frame_index = if let Some(arg_row) = self.typed.type_pool.row(arg_type)
                    && arg_row.kind == TypeKind::GenericParam
                {
                    self.outer_frame_index_for_param(machine_id, arg_row.data_first)
                } else {
                    self.outer_spec_type_args.spans.len().checked_sub(1)
                };
                let mut popped = Vec::new();
                if let Some(target_idx) = target_frame_index {
                    while self.outer_spec_type_args.spans.len() > target_idx {
                        if let Some(frame) = self.outer_spec_type_args.pop_frame_span() {
                            popped.push(frame);
                        } else {
                            break;
                        }
                    }
                } else if let Some(frame) = self.outer_spec_type_args.pop_frame_span() {
                    popped.push(frame);
                }
                // A nested argument belongs to the same parameter scope as
                // the argument slice. Using the inner record's parameters
                // would intern an unresolved generic as a second sum type.
                let inner_parameters = self.active_type_parameters;
                let lowered = match popped.last() {
                    Some(&(span, parameters)) => {
                        self.active_type_parameters = parameters;
                        let len = span.1 as usize;
                        if len <= INLINE_OUTER_SPEC_ARGS {
                            let mut inline = [0u32; INLINE_OUTER_SPEC_ARGS];
                            inline[..len].copy_from_slice(self.outer_spec_type_args.slice(span));
                            self.lower_type(machine_id, arg_type, &inline[..len])
                        } else {
                            let enclosing = self.outer_spec_type_args.slice(span).to_vec();
                            self.lower_type(machine_id, arg_type, &enclosing)
                        }
                    }
                    None => self.lower_type(machine_id, arg_type, &[]),
                };
                self.active_type_parameters = inner_parameters;
                while let Some(frame) = popped.pop() {
                    self.outer_spec_type_args.restore_frame_span(frame);
                }
                return lowered;
            }
        }
        if let Some(witness_id) = self
            .active_some_witness_for_param(row.data_second as usize)
            .or_else(|| self.some_witness_for_owner_param(row.data_first, row.data_second as usize))
        {
            return Ok(Some(ValueType::record(witness_id)));
        }
        Err(Unserved::Type("uninstantiated GenericParam on side-table path").at_machine(machine_id))
    }

    #[inline(never)]
    fn lower_data_type(
        &mut self,
        machine_id: MachineId,
        type_id: TypeId,
        row: typed_trees::side_table::TypeRow,
    ) -> Checked<Option<ValueType>> {
        if let Some(record_id) = self.record_for_symbol(row.data_first) {
            return Ok(Some(ValueType::Record(
                record_id,
                Qualification::NONE,
                Regions::NONE,
            )));
        }
        let Some(item_handle) = self.item_for_symbol(row.data_first) else {
            return Err(
                Unserved::Type("data declaration not lowered to RecordType").at_machine(machine_id)
            );
        };
        match self.syntax.items.item(item_handle) {
            Item::Data(definition)
                if definition.type_parameters.is_empty()
                    || self.data_all_type_params_existential(definition) =>
            {
                let record_id = self.materialize_data_record(
                    machine_id,
                    row.data_first,
                    definition,
                    &[],
                    &[],
                    Some(type_id),
                )?;
                self.bind_symbol_record(row.data_first, record_id);
                Ok(Some(ValueType::Record(
                    record_id,
                    Qualification::NONE,
                    Regions::NONE,
                )))
            }
            Item::TypeAlias(alias) if alias.type_parameters.is_empty() => {
                if self.expanding_aliases.contains(&row.data_first) {
                    return Err(Unserved::Type(
                        "recursive type alias cannot be lowered on side-table path",
                    )
                    .at_machine(machine_id));
                }
                let target_ref = if alias.expansion.is_valid() {
                    alias.expansion
                } else {
                    alias.authored_expansion
                };
                let target_type = self.type_reference_type(target_ref).ok_or_else(|| {
                    Unserved::Type("type alias expansion missing TypeId").at_machine(machine_id)
                })?;
                self.expanding_aliases.push(row.data_first);
                let result =
                    self.lower_type_for_reference(machine_id, target_ref, target_type, &[]);
                self.expanding_aliases.pop();
                result
            }
            Item::Trait(trait_def) if trait_def.type_parameters.is_empty() => {
                let record_id = self.materialize_trait_record(
                    machine_id,
                    row.data_first,
                    trait_def,
                    &[],
                    Some(type_id),
                )?;
                self.bind_symbol_record(row.data_first, record_id);
                Ok(Some(ValueType::Record(
                    record_id,
                    Qualification::NONE,
                    Regions::NONE,
                )))
            }
            _ => {
                Err(Unserved::Type("data declaration not lowered to RecordType")
                    .at_machine(machine_id))
            }
        }
    }

    #[inline(never)]
    fn lower_generic_instance_type(
        &mut self,
        machine_id: MachineId,
        type_id: TypeId,
        row: typed_trees::side_table::TypeRow,
        spec_type_arguments: &[u32],
    ) -> Checked<Option<ValueType>> {
        if spec_type_arguments.is_empty()
            && self.active_const_overrides.is_empty()
            && self.active_some_witnesses.is_empty()
            && let Some(existing_id) = self.record_for_type(type_id)
        {
            return Ok(Some(ValueType::record(existing_id)));
        }
        let owner_symbol = row.data_first;
        let raw_instance_arguments: Vec<u32> = self
            .typed
            .type_pool
            .arguments_slice(row.data_second, row.data_third)
            .to_vec();
        let mut instance_arguments = Vec::with_capacity(raw_instance_arguments.len());
        let (_, mut substituted_any) =
            self.canonicalize_generic_args(&raw_instance_arguments, spec_type_arguments);
        for raw_argument in raw_instance_arguments {
            if let Some(arg_type) = TypeId::new(raw_argument)
                && let Some(arg_row) = self.typed.type_pool.row(arg_type)
                && arg_row.kind == TypeKind::GenericParam
                && let Some(spec_index) = self
                    .matched_generic_param_spec_index(
                        Some(machine_id),
                        arg_row,
                        spec_type_arguments.len(),
                    )
                    .or_else(|| {
                        self.active_type_parameters
                            .is_none()
                            .then_some(arg_row.data_second as usize)
                    })
                && let Some(&concrete_raw) = spec_type_arguments.get(spec_index)
            {
                instance_arguments.push(concrete_raw);
                substituted_any = true;
            } else {
                instance_arguments.push(raw_argument);
            }
        }
        if !substituted_any && let Some(existing_id) = self.record_for_type(type_id) {
            return Ok(Some(ValueType::record(existing_id)));
        }
        if let Some(special) = self.try_lower_builtin_generic_instance(
            machine_id,
            type_id,
            row,
            &instance_arguments,
            spec_type_arguments,
            substituted_any,
        )? {
            return Ok(special);
        }
        let Some(item_handle) = self.item_for_symbol(owner_symbol) else {
            return Err(
                Unserved::Type("generic data declaration missing ItemHandle")
                    .at_machine(machine_id),
            );
        };
        match self.syntax.items.item(item_handle) {
            Item::Data(definition) => {
                let type_parameters = self
                    .syntax
                    .items
                    .type_parameters(definition.type_parameters);
                let has_some_parameters = type_parameters.iter().any(|param| {
                    matches!(param.kind, syntax_trees::item::TypeParameterKind::SomeType)
                });
                if has_some_parameters {
                    let public_arguments: Vec<u32> = type_parameters
                        .iter()
                        .enumerate()
                        .filter(|(_, param)| {
                            !matches!(param.kind, syntax_trees::item::TypeParameterKind::SomeType)
                        })
                        .filter_map(|(param_index, _)| instance_arguments.get(param_index).copied())
                        .collect();
                    if public_arguments.is_empty() {
                        if let Some(record_id) = self.record_for_symbol(owner_symbol) {
                            return Ok(Some(ValueType::record(record_id)));
                        }
                        let record_id = self.materialize_data_record(
                            machine_id,
                            owner_symbol,
                            definition,
                            &[],
                            &[],
                            None,
                        )?;
                        self.bind_symbol_record(owner_symbol, record_id);
                        return Ok(Some(ValueType::record(record_id)));
                    }
                    let record_id = self.materialize_data_record(
                        machine_id,
                        owner_symbol,
                        definition,
                        &public_arguments,
                        spec_type_arguments,
                        None,
                    )?;
                    return Ok(Some(ValueType::record(record_id)));
                }
                let cache_key = (!substituted_any).then_some(type_id);
                let record_id = self.materialize_data_record(
                    machine_id,
                    owner_symbol,
                    definition,
                    &instance_arguments,
                    spec_type_arguments,
                    cache_key,
                )?;
                Ok(Some(ValueType::record(record_id)))
            }
            Item::TypeAlias(alias) => self.lower_generic_type_alias_instance(
                machine_id,
                owner_symbol,
                alias,
                &instance_arguments,
            ),
            Item::Trait(trait_def) if !trait_def.is_boundary => {
                let cache_key = (!substituted_any).then_some(type_id);
                let record_id = self.materialize_trait_record(
                    machine_id,
                    owner_symbol,
                    trait_def,
                    &instance_arguments,
                    cache_key,
                )?;
                Ok(Some(ValueType::record(record_id)))
            }
            _ => {
                Err(Unserved::Type("generic instance owner is not Item::Data")
                    .at_machine(machine_id))
            }
        }
    }

    #[inline(never)]
    fn try_lower_builtin_generic_instance(
        &mut self,
        machine_id: MachineId,
        type_id: TypeId,
        row: typed_trees::side_table::TypeRow,
        instance_arguments: &[u32],
        spec_type_arguments: &[u32],
        substituted_any: bool,
    ) -> Checked<Option<Option<ValueType>>> {
        let owner_symbol = row.data_first;
        if self.is_builtin_atomic_generic_symbol(owner_symbol) && instance_arguments.len() == 1 {
            let inner_type_id = TypeId::new(instance_arguments[0]).ok_or_else(|| {
                Unserved::Type("Atomic<T> missing inner TypeId").at_machine(machine_id)
            })?;
            let lowered_inner = self
                .lower_type(machine_id, inner_type_id, spec_type_arguments)?
                .ok_or_else(|| {
                    Unserved::Type("Atomic<T> cannot wrap unit type").at_machine(machine_id)
                })?;
            let ValueType::Scalar(scalar, qualification) = lowered_inner else {
                return Err(
                    Unserved::Type("Atomic<T> requires a supported scalar carrier")
                        .at_machine(machine_id),
                );
            };
            let record_id = self.atomic_record(machine_id, scalar, qualification)?;
            if !substituted_any {
                self.bind_type_record(type_id, record_id);
            }
            return Ok(Some(Some(ValueType::record(record_id))));
        }
        if self.resolved.intrinsic(owner_symbol)
            == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Boolean)
        {
            let width = match instance_arguments {
                &[arg] => self.resolve_raw_const_arg_u64(arg),
                _ => None,
            };
            return width
                .and_then(ScalarType::boolean_storage_type)
                .map(|scalar| Some(Some(ValueType::plain(scalar))))
                .ok_or_else(|| {
                    Unserved::Type("unsupported Boolean storage width in scalar lowering")
                        .at_machine(machine_id)
                });
        }
        if let Some(sign) = self.integer_family_sign(owner_symbol)
            && instance_arguments.len() == 1
        {
            let width_bits =
                prepared_source::side_table::decode_spec_const_value(instance_arguments[0])
                    .and_then(|const_id| match self.prepared.const_value(const_id)? {
                        PreparedConstValue::Uint(bits) => Some(bits),
                        PreparedConstValue::Int(bits) if bits >= 0 => Some(bits as u64),
                        _ => None,
                    })
                    .or_else(|| {
                        TypeId::new(instance_arguments[0])
                            .and_then(|arg_ty| self.resolve_const_type_arg_u64(arg_ty))
                    })
                    .or_else(|| {
                        spec_type_arguments.iter().find_map(|&raw_arg| {
                            if let Some(const_id) =
                                prepared_source::side_table::decode_spec_const_value(raw_arg)
                            {
                                return match self.prepared.const_value(const_id)? {
                                    PreparedConstValue::Uint(bits) => Some(bits),
                                    PreparedConstValue::Int(bits) if bits >= 0 => Some(bits as u64),
                                    _ => None,
                                };
                            }
                            let arg_ty = TypeId::new(raw_arg)?;
                            self.resolve_const_type_arg_u64(arg_ty)
                        })
                    })
                    .or_else(|| self.active_const_overrides.first().map(|&(_, value)| value))
                    .and_then(|bits| u16::try_from(bits).ok())
                    .ok_or_else(|| {
                        Unserved::Type("fixed-width integer type missing concrete width")
                            .at_machine(machine_id)
                    })?;
            let Ok(int_ty) = IntegerType::new(sign, width_bits) else {
                let message = if row.data_second > u32::from(u16::MAX) {
                    "fixed-width integer width exceeds the compiler resource limit"
                } else {
                    "fixed-width integer type has invalid bit width"
                };
                return Err(Unserved::Type(message).at_machine(machine_id));
            };
            return Ok(Some(Some(ValueType::plain(ScalarType::Integer(int_ty)))));
        }
        if matches!(
            self.resolved.intrinsic(owner_symbol),
            Some(
                symbol_resolved_trees::side_table::IntrinsicDeclaration::TypeWitness
                    | symbol_resolved_trees::side_table::IntrinsicDeclaration::Proposition
                    | symbol_resolved_trees::side_table::IntrinsicDeclaration::UniverseLevel
                    | symbol_resolved_trees::side_table::IntrinsicDeclaration::Identity
                    | symbol_resolved_trees::side_table::IntrinsicDeclaration::Strict
            )
        ) {
            return Ok(Some(None));
        }
        Ok(None)
    }

    #[inline(never)]
    fn lower_generic_type_alias_instance(
        &mut self,
        machine_id: MachineId,
        owner_symbol: u32,
        alias: &syntax_trees::item::TypeAliasDefinition,
        instance_arguments: &[u32],
    ) -> Checked<Option<ValueType>> {
        if self.expanding_aliases.contains(&owner_symbol) {
            return Err(Unserved::Type(
                "recursive generic type alias cannot be lowered on side-table path",
            )
            .at_machine(machine_id));
        }
        let target_ref = if alias.expansion.is_valid() {
            alias.expansion
        } else {
            alias.authored_expansion
        };
        let target_type = self.type_reference_type(target_ref).ok_or_else(|| {
            Unserved::Type("generic type alias expansion missing TypeId").at_machine(machine_id)
        })?;
        let mut alias_const_parameters = Vec::new();
        for (parameter_index, param) in self
            .syntax
            .items
            .type_parameters(alias.type_parameters)
            .iter()
            .enumerate()
        {
            if matches!(
                param.kind,
                syntax_trees::item::TypeParameterKind::Const { .. }
                    | syntax_trees::item::TypeParameterKind::Value { .. }
            ) && let Some(&raw_arg) = instance_arguments.get(parameter_index)
                && let Some(value) = self.resolve_raw_const_arg_u64(raw_arg)
                && let Some(parameter) = self.resolved.parameter_symbol(param.name.source_span())
            {
                alias_const_parameters.push((parameter, value));
            }
        }
        let saved_alias_const_parameters =
            std::mem::replace(&mut self.active_alias_const_params, alias_const_parameters);
        self.expanding_aliases.push(owner_symbol);
        let result =
            self.lower_type_for_reference(machine_id, target_ref, target_type, instance_arguments);
        self.expanding_aliases.pop();
        self.active_alias_const_params = saved_alias_const_parameters;
        result
    }

    #[inline(never)]
    fn lower_str_type(&mut self, type_id: TypeId) -> Checked<Option<ValueType>> {
        if let Some(existing_id) = self.record_for_type(type_id) {
            return Ok(Some(ValueType::record(existing_id)));
        }
        let record_id = if let Some(shared_id) = self.shared_byte_view_record {
            shared_id
        } else {
            let id = self.push_derived_record(RecordType::structural(
                std::sync::Arc::from("str"),
                StructuralMultiplicity::Unrestricted,
                StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::SharedBorrow),
                }),
            ));
            self.shared_byte_view_record = Some(id);
            id
        };
        self.bind_type_record(type_id, record_id);
        Ok(Some(ValueType::record(record_id)))
    }

    #[inline(never)]
    fn lower_tuple_type(
        &mut self,
        machine_id: MachineId,
        type_id: TypeId,
        row: typed_trees::side_table::TypeRow,
        spec_type_arguments: &[u32],
    ) -> Checked<Option<ValueType>> {
        if spec_type_arguments.is_empty()
            && let Some(existing_id) = self.record_for_type(type_id)
        {
            return Ok(Some(ValueType::record(existing_id)));
        }
        let element_raw_ids: Vec<u32> = self
            .typed
            .type_pool
            .arguments_slice(row.data_first, row.data_second)
            .to_vec();
        if element_raw_ids.is_empty() {
            return Ok(None);
        }
        let mut fields = Vec::with_capacity(element_raw_ids.len());
        let mut field_names = Vec::with_capacity(element_raw_ids.len());
        for (index, raw_element_id) in element_raw_ids.into_iter().enumerate() {
            let element_type_id = TypeId::new(raw_element_id).ok_or_else(|| {
                Unserved::Type("tuple element missing TypeId").at_machine(machine_id)
            })?;
            let value_type = self
                .lower_type(machine_id, element_type_id, spec_type_arguments)?
                .ok_or_else(|| {
                    Unserved::Type("unit element in tuple type").at_machine(machine_id)
                })?;
            let field_id = self.allocate_field_id();
            let field_name: std::sync::Arc<str> = std::sync::Arc::from(index.to_string());
            field_names.push(field_name.clone());
            fields.push(RecordField {
                id: field_id,
                identity: field_name,
                value_type,
                byte_predicates: ByteSequencePredicateSet::EMPTY,
            });
        }
        if !spec_type_arguments.is_empty() {
            for &existing_id in &self.tuple_records {
                let Some(rec) = self.records.get(existing_id) else {
                    continue;
                };
                if rec.multiplicity == StructuralMultiplicity::Affine
                    && rec.requires.is_empty()
                    && rec.authored_layout.is_none()
                    && rec.erased.is_empty()
                    && let StorageShape::Record(existing_fields) = &rec.shape
                    && existing_fields.len() == fields.len()
                    && existing_fields
                        .iter()
                        .zip(&fields)
                        .all(|(existing, field)| existing.value_type == field.value_type)
                {
                    return Ok(Some(ValueType::record(existing_id)));
                }
            }
        }
        let identity = if spec_type_arguments.is_empty() {
            format!("tuple#{}", type_id.raw())
        } else {
            format!("tuple#{}#{}", type_id.raw(), self.records.len() + 1)
        };
        let record_id = self.records.push(RecordType::structural(
            std::sync::Arc::from(identity),
            StructuralMultiplicity::Affine,
            StorageShape::Record(std::sync::Arc::from(fields)),
        ));
        self.tuple_records.push(record_id);
        self.record_metadata.push(LoweredRecordMetadata {
            field_names,
            ..Default::default()
        });
        if spec_type_arguments.is_empty() {
            self.bind_type_record(type_id, record_id);
        }
        Ok(Some(ValueType::record(record_id)))
    }

    #[inline(never)]
    fn lower_machine_type(
        &mut self,
        machine_id: MachineId,
        type_id: TypeId,
        spec_type_arguments: &[u32],
    ) -> Checked<Option<ValueType>> {
        if let Some(contract_id) = self.callable_contract_for_type(type_id) {
            return Ok(Some(ValueType::plain(ScalarType::Callable(contract_id))));
        }
        if let Some(existing) = self.record_for_type(type_id) {
            return Ok(Some(ValueType::record(existing)));
        }
        let rows: Vec<_> = self
            .prepared
            .finite_callable_rows
            .iter()
            .filter_map(|&(raw, value, argument)| {
                (raw == type_id.raw()).then_some((value, argument))
            })
            .collect();
        // Finite callable families lower to an unrestricted record of per-row
        // `Callable` fields rather than a single `Callable` scalar.
        if !rows.is_empty() {
            let mut fields = Vec::with_capacity(rows.len());
            let mut field_names = Vec::with_capacity(rows.len());
            let mut contracts = Vec::with_capacity(rows.len());
            for (value, argument) in rows {
                let contract = self.lower_callable_row(machine_id, type_id, &[argument])?;
                contracts.push((value, contract));
                field_names.push(std::sync::Arc::from(value.to_string()));
                fields.push(RecordField {
                    id: self.allocate_field_id(),
                    identity: std::sync::Arc::from(format!("row_{value}")),
                    value_type: ValueType::plain(ScalarType::Callable(contract)),
                    byte_predicates: ByteSequencePredicateSet::EMPTY,
                });
            }
            let record_id = self.records.push(RecordType::structural(
                std::sync::Arc::from(format!("family#{}", type_id.raw())),
                StructuralMultiplicity::Unrestricted,
                StorageShape::Record(std::sync::Arc::from(fields)),
            ));
            self.record_metadata.push(LoweredRecordMetadata {
                field_names,
                ..Default::default()
            });
            self.finite_contracts.extend(
                contracts
                    .into_iter()
                    .map(|(value, contract)| (record_id, value, contract)),
            );
            self.bind_type_record(type_id, record_id);
            return Ok(Some(ValueType::record(record_id)));
        }
        let contract_id = self.lower_callable_row(machine_id, type_id, spec_type_arguments)?;
        self.bind_type_callable_contract(type_id, contract_id);
        Ok(Some(ValueType::plain(ScalarType::Callable(contract_id))))
    }
}
