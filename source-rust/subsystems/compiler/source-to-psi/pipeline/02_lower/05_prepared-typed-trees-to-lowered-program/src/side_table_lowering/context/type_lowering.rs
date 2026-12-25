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
    pub(crate) fn lower_type(
        &mut self,
        machine_id: MachineId,
        type_id: TypeId,
        spec_type_args: &[u32],
    ) -> Checked<Option<ValueType>> {
        let Some(row) = self.typed.type_pool.row(type_id) else {
            return Err(refuse(
                machine_id,
                Construct::Machine,
                Unserved::Type("unknown type id in TypedSideTable::type_pool"),
            ));
        };
        match row.kind {
            TypeKind::Unit | TypeKind::Never => Ok(None),
            TypeKind::Bool => self
                .boolean_scalar(type_id)
                .map(|scalar| Some(ValueType::plain(scalar)))
                .ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("unsupported Boolean storage width in scalar lowering"),
                    )
                }),
            TypeKind::Int => {
                let scalar = self.integer_type(type_id).ok_or_else(|| {
                    let message = if row.data_second > u32::from(u16::MAX) {
                        "fixed-width integer width exceeds the compiler resource limit"
                    } else {
                        "unsupported integer carrier in TypePool"
                    };
                    refuse(machine_id, Construct::Machine, Unserved::Type(message))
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
                        return Err(refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Type("unsupported float format in TypePool"),
                        ));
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
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("missing carrier for ConstInteger"),
                    )
                })?;
                self.lower_type(machine_id, carrier_type_id, spec_type_args)
            }
            TypeKind::PolicyInteger => {
                let carrier_type_id = TypeId::new(row.data_first).ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("missing carrier for PolicyInteger"),
                    )
                })?;
                let base_value = self.lower_type(machine_id, carrier_type_id, spec_type_args)?;
                let policy = self.policy_for_symbol(row.data_second);
                if let (Some(base), Some(policy)) = (base_value, policy) {
                    Ok(base.qualified(Qualification::of_policy(policy)))
                } else {
                    Ok(base_value)
                }
            }
            TypeKind::GenericParam => {
                let spec_index =
                    self.generic_param_spec_index(Some(machine_id), row, spec_type_args.len());
                if let Some(&raw_arg) = spec_type_args.get(spec_index) {
                    if let Some(
                        prepared_source::side_table::StaticSyntaxArgument::FixedWidthInt {
                            signed,
                            bits,
                        },
                    ) = self.prepared.decode_syntax_argument(raw_arg)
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
                        let target_frame_index = if let Some(arg_row) =
                            self.typed.type_pool.row(arg_type)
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
                                    inline[..len]
                                        .copy_from_slice(self.outer_spec_type_args.slice(span));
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
                    .or_else(|| {
                        self.some_witness_for_owner_param(row.data_first, row.data_second as usize)
                    })
                {
                    return Ok(Some(ValueType::record(witness_id)));
                }
                Err(refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Type("uninstantiated GenericParam on side-table path"),
                ))
            }
            TypeKind::Data => {
                if let Some(record_id) = self.record_for_symbol(row.data_first) {
                    return Ok(Some(ValueType::Record(
                        record_id,
                        Qualification::NONE,
                        Regions::NONE,
                    )));
                }
                let Some(item_handle) = self.item_for_symbol(row.data_first) else {
                    return Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("data declaration not lowered to RecordType"),
                    ));
                };
                match self.syntax.items.item(item_handle).clone() {
                    Item::Data(definition)
                        if definition.type_parameters.is_empty()
                            || self.data_all_type_params_existential(&definition) =>
                    {
                        let record_id = self.materialize_data_record(
                            machine_id,
                            row.data_first,
                            &definition,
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
                            return Err(refuse(
                                machine_id,
                                Construct::Machine,
                                Unserved::Type(
                                    "recursive type alias cannot be lowered on side-table path",
                                ),
                            ));
                        }
                        let target_ref = if alias.expansion.is_valid() {
                            alias.expansion
                        } else {
                            alias.authored_expansion
                        };
                        let target_ty = self.type_reference_type(target_ref).ok_or_else(|| {
                            refuse(
                                machine_id,
                                Construct::Machine,
                                Unserved::Type("type alias expansion missing TypeId"),
                            )
                        })?;
                        self.expanding_aliases.push(row.data_first);
                        let result =
                            self.lower_type_for_reference(machine_id, target_ref, target_ty, &[]);
                        self.expanding_aliases.pop();
                        result
                    }
                    Item::Trait(trait_def) if trait_def.type_parameters.is_empty() => {
                        let record_id = self.materialize_trait_record(
                            machine_id,
                            row.data_first,
                            &trait_def,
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
                    _ => Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("data declaration not lowered to RecordType"),
                    )),
                }
            }
            TypeKind::GenericInstance => {
                if spec_type_args.is_empty()
                    && self.active_const_overrides.is_empty()
                    && self.active_some_witnesses.is_empty()
                    && let Some(existing_id) = self.record_for_type(type_id)
                {
                    return Ok(Some(ValueType::record(existing_id)));
                }
                let owner_symbol = row.data_first;
                let raw_instance_args: Vec<u32> = self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third)
                    .to_vec();
                let mut instance_args = Vec::with_capacity(raw_instance_args.len());
                let (_, mut substituted_any) =
                    self.canonicalize_generic_args(&raw_instance_args, spec_type_args);
                for raw_arg in raw_instance_args {
                    if let Some(arg_type) = TypeId::new(raw_arg)
                        && let Some(arg_row) = self.typed.type_pool.row(arg_type)
                        && arg_row.kind == TypeKind::GenericParam
                        && let Some(spec_index) = self
                            .matched_generic_param_spec_index(
                                Some(machine_id),
                                arg_row,
                                spec_type_args.len(),
                            )
                            .or_else(|| {
                                self.active_type_parameters
                                    .is_none()
                                    .then_some(arg_row.data_second as usize)
                            })
                        && let Some(&concrete_raw) = spec_type_args.get(spec_index)
                    {
                        instance_args.push(concrete_raw);
                        substituted_any = true;
                    } else {
                        instance_args.push(raw_arg);
                    }
                }
                if !substituted_any && let Some(existing_id) = self.record_for_type(type_id) {
                    return Ok(Some(ValueType::record(existing_id)));
                }
                if self.builtin_atomic_generic_symbols.contains(&owner_symbol)
                    && instance_args.len() == 1
                {
                    let inner_type_id = TypeId::new(instance_args[0]).ok_or_else(|| {
                        refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Type("Atomic<T> missing inner TypeId"),
                        )
                    })?;
                    let lowered_inner = self
                        .lower_type(machine_id, inner_type_id, spec_type_args)?
                        .ok_or_else(|| {
                            refuse(
                                machine_id,
                                Construct::Machine,
                                Unserved::Type("Atomic<T> cannot wrap unit type"),
                            )
                        })?;
                    let ValueType::Scalar(scalar, qualification) = lowered_inner else {
                        return Err(refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Type("Atomic<T> requires a supported scalar carrier"),
                        ));
                    };
                    let record_id = self.atomic_record(machine_id, scalar, qualification)?;
                    if !substituted_any {
                        self.bind_type_record(type_id, record_id);
                    }
                    return Ok(Some(ValueType::record(record_id)));
                }
                if self.resolved.intrinsic(owner_symbol)
                    == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Boolean)
                {
                    // Only this application's substituted argument determines its width.
                    // Another const in the same signature may name a different carrier.
                    let width = match instance_args.as_slice() {
                        &[arg] => self.resolve_raw_const_arg_u64(arg),
                        _ => None,
                    };
                    return width
                        .and_then(ScalarType::boolean_storage_type)
                        .map(|scalar| Some(ValueType::plain(scalar)))
                        .ok_or_else(|| {
                            refuse(
                                machine_id,
                                Construct::Machine,
                                Unserved::Type(
                                    "unsupported Boolean storage width in scalar lowering",
                                ),
                            )
                        });
                }
                if let Some(sign) = self.integer_family_sign(owner_symbol)
                    && instance_args.len() == 1
                {
                    let width_bits =
                        prepared_source::side_table::decode_spec_const_value(instance_args[0])
                            .and_then(|const_id| match self.prepared.const_value(const_id)? {
                                PreparedConstValue::Uint(bits) => Some(bits),
                                PreparedConstValue::Int(bits) if bits >= 0 => Some(bits as u64),
                                _ => None,
                            })
                            .or_else(|| {
                                TypeId::new(instance_args[0])
                                    .and_then(|arg_ty| self.resolve_const_type_arg_u64(arg_ty))
                            })
                            .or_else(|| {
                                spec_type_args.iter().find_map(|&raw_arg| {
                                    if let Some(const_id) =
                                        prepared_source::side_table::decode_spec_const_value(
                                            raw_arg,
                                        )
                                    {
                                        return match self.prepared.const_value(const_id)? {
                                            PreparedConstValue::Uint(bits) => Some(bits),
                                            PreparedConstValue::Int(bits) if bits >= 0 => {
                                                Some(bits as u64)
                                            }
                                            _ => None,
                                        };
                                    }
                                    let arg_ty = TypeId::new(raw_arg)?;
                                    self.resolve_const_type_arg_u64(arg_ty)
                                })
                            })
                            .or_else(|| {
                                self.active_const_overrides.first().map(|&(_, value)| value)
                            })
                            .and_then(|bits| u16::try_from(bits).ok())
                            .ok_or_else(|| {
                                refuse(
                                    machine_id,
                                    Construct::Machine,
                                    Unserved::Type(
                                        "fixed-width integer type missing concrete width",
                                    ),
                                )
                            })?;
                    let Ok(int_ty) = IntegerType::new(sign, width_bits) else {
                        let message = if row.data_second > u32::from(u16::MAX) {
                            "fixed-width integer width exceeds the compiler resource limit"
                        } else {
                            "fixed-width integer type has invalid bit width"
                        };
                        return Err(refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Type(message),
                        ));
                    };
                    return Ok(Some(ValueType::plain(ScalarType::Integer(int_ty))));
                }
                if matches!(
                    self.resolved.intrinsic(owner_symbol),
                    Some(
                        symbol_resolved_trees::side_table::IntrinsicDeclaration::TypeWitness
                            | symbol_resolved_trees::side_table::IntrinsicDeclaration::Proposition
                            | symbol_resolved_trees::side_table::IntrinsicDeclaration::Identity
                            | symbol_resolved_trees::side_table::IntrinsicDeclaration::Strict
                    )
                ) {
                    return Ok(None);
                }
                let Some(item_handle) = self.item_for_symbol(owner_symbol) else {
                    return Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("generic data declaration missing ItemHandle"),
                    ));
                };
                match self.syntax.items.item(item_handle).clone() {
                    Item::Data(definition) => {
                        let type_params = self
                            .syntax
                            .items
                            .type_parameters(definition.type_parameters);
                        let has_some_params = type_params.iter().any(|param| {
                            matches!(param.kind, syntax_trees::item::TypeParameterKind::SomeType)
                        });
                        if has_some_params {
                            let public_args: Vec<u32> = type_params
                                .iter()
                                .enumerate()
                                .filter(|(_, param)| {
                                    !matches!(
                                        param.kind,
                                        syntax_trees::item::TypeParameterKind::SomeType
                                    )
                                })
                                .filter_map(|(param_index, _)| {
                                    instance_args.get(param_index).copied()
                                })
                                .collect();
                            if public_args.is_empty() {
                                if let Some(record_id) = self.record_for_symbol(owner_symbol) {
                                    return Ok(Some(ValueType::record(record_id)));
                                }
                                let record_id = self.materialize_data_record(
                                    machine_id,
                                    owner_symbol,
                                    &definition,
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
                                &definition,
                                &public_args,
                                spec_type_args,
                                None,
                            )?;
                            return Ok(Some(ValueType::record(record_id)));
                        }
                        let cache_key = (!substituted_any).then_some(type_id);
                        let record_id = self.materialize_data_record(
                            machine_id,
                            owner_symbol,
                            &definition,
                            &instance_args,
                            spec_type_args,
                            cache_key,
                        )?;
                        Ok(Some(ValueType::record(record_id)))
                    }
                    Item::TypeAlias(alias) => {
                        if self.expanding_aliases.contains(&owner_symbol) {
                            return Err(refuse(
                                machine_id,
                                Construct::Machine,
                                Unserved::Type(
                                    "recursive generic type alias cannot be lowered on side-table path",
                                ),
                            ));
                        }
                        let target_ref = if alias.expansion.is_valid() {
                            alias.expansion
                        } else {
                            alias.authored_expansion
                        };
                        let target_ty = self.type_reference_type(target_ref).ok_or_else(|| {
                            refuse(
                                machine_id,
                                Construct::Machine,
                                Unserved::Type("generic type alias expansion missing TypeId"),
                            )
                        })?;
                        let mut alias_const_params = Vec::new();
                        for (param_index, param) in self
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
                            ) && let Some(&raw_arg) = instance_args.get(param_index)
                                && let Some(value) = self.resolve_raw_const_arg_u64(raw_arg)
                                && let Some(parameter) =
                                    self.resolved.parameter_symbol(param.name.source_span())
                            {
                                alias_const_params.push((parameter, value));
                            }
                        }
                        let saved_alias_const_params = std::mem::replace(
                            &mut self.active_alias_const_params,
                            alias_const_params,
                        );
                        self.expanding_aliases.push(owner_symbol);
                        let result = self.lower_type_for_reference(
                            machine_id,
                            target_ref,
                            target_ty,
                            &instance_args,
                        );
                        self.expanding_aliases.pop();
                        self.active_alias_const_params = saved_alias_const_params;
                        result
                    }
                    Item::Trait(trait_def) if !trait_def.is_boundary => {
                        let cache_key = (!substituted_any).then_some(type_id);
                        let record_id = self.materialize_trait_record(
                            machine_id,
                            owner_symbol,
                            &trait_def,
                            &instance_args,
                            cache_key,
                        )?;
                        Ok(Some(ValueType::record(record_id)))
                    }
                    _ => Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("generic instance owner is not Item::Data"),
                    )),
                }
            }
            TypeKind::Str => {
                if let Some(existing_id) = self.record_for_type(type_id) {
                    return Ok(Some(ValueType::record(existing_id)));
                }
                let record_id = if let Some(shared_id) = self.shared_byte_view_record {
                    shared_id
                } else {
                    let id = self.push_derived_record(
                        RecordType {
                            declaration_identity: crate::body::RecordIdentity::Structural,
                            multiplicity: StructuralMultiplicity::Unrestricted,
                            cleanup: None,
                            identity: std::sync::Arc::from("str"),
                            shape: StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                                access: Some(StructuralAccess::SharedBorrow),
                            }),
                            requires: Vec::new(),
                            authored_layout: None,
                            has_erased_lifetimes: false,
                            erased: Vec::new(),
                        },
                        LoweredRecordMetadata {
                            owner: None,
                            field_names: Vec::new(),
                            case_names: Vec::new(),
                            case_field_names: CaseFieldNames::new(),
                        },
                    );
                    self.shared_byte_view_record = Some(id);
                    id
                };
                self.bind_type_record(type_id, record_id);
                Ok(Some(ValueType::record(record_id)))
            }
            TypeKind::Array => {
                self.lower_fixed_array(machine_id, type_id, row.data_first, None, spec_type_args)
            }
            TypeKind::Slice => {
                self.lower_slice_type(machine_id, type_id, row.data_first, None, spec_type_args)
            }
            TypeKind::Tuple => {
                if spec_type_args.is_empty()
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
                        refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Type("tuple element missing TypeId"),
                        )
                    })?;
                    let value_type = self
                        .lower_type(machine_id, element_type_id, spec_type_args)?
                        .ok_or_else(|| {
                            refuse(
                                machine_id,
                                Construct::Machine,
                                Unserved::Type("unit element in tuple type"),
                            )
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
                if !spec_type_args.is_empty() {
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
                let identity = if spec_type_args.is_empty() {
                    format!("tuple#{}", type_id.raw())
                } else {
                    format!("tuple#{}#{}", type_id.raw(), self.records.len() + 1)
                };
                let record_id = self.records.push(RecordType {
                    declaration_identity: crate::body::RecordIdentity::Structural,
                    multiplicity: StructuralMultiplicity::Affine,
                    cleanup: None,
                    identity: std::sync::Arc::from(identity),
                    shape: StorageShape::Record(fields),
                    requires: Vec::new(),
                    authored_layout: None,
                    has_erased_lifetimes: false,
                    erased: Vec::new(),
                });
                self.tuple_records.push(record_id);
                self.record_metadata.push(LoweredRecordMetadata {
                    owner: None,
                    field_names,
                    case_names: Vec::new(),
                    case_field_names: CaseFieldNames::new(),
                });
                if spec_type_args.is_empty() {
                    self.bind_type_record(type_id, record_id);
                }
                Ok(Some(ValueType::record(record_id)))
            }
            TypeKind::Reference => {
                let inner_type_id = TypeId::new(row.data_first).ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("reference type missing referent"),
                    )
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
                        spec_type_args,
                    );
                }
                let lowered = self.lower_type(machine_id, inner_type_id, spec_type_args)?;
                self.reference_storage(machine_id, inner_type_id, None, lowered)
            }
            TypeKind::Machine => {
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
                    let record_id = self.records.push(RecordType {
                        declaration_identity: crate::body::RecordIdentity::Structural,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        cleanup: None,
                        identity: std::sync::Arc::from(format!("family#{}", type_id.raw())),
                        shape: StorageShape::Record(fields),
                        requires: Vec::new(),
                        authored_layout: None,
                        has_erased_lifetimes: false,
                        erased: Vec::new(),
                    });
                    self.record_metadata.push(LoweredRecordMetadata {
                        owner: None,
                        field_names,
                        case_names: Vec::new(),
                        case_field_names: CaseFieldNames::new(),
                    });
                    self.finite_contracts.push((record_id, contracts));
                    self.bind_type_record(type_id, record_id);
                    return Ok(Some(ValueType::record(record_id)));
                }
                let contract_id = self.lower_callable_row(machine_id, type_id, spec_type_args)?;
                self.bind_type_callable_contract(type_id, contract_id);
                Ok(Some(ValueType::plain(ScalarType::Callable(contract_id))))
            }
            _ => Err(refuse(
                machine_id,
                Construct::Machine,
                Unserved::Type("unlowered TypePool kind on side-table path"),
            )),
        }
    }
}
