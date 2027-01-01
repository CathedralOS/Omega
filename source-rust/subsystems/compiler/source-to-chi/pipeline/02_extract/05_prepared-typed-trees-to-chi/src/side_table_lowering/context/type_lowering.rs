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

#[cfg(test)]
#[test]
fn specialized_records_reuse_exact_interned_shapes() {
    use crate::side_table_lowering::test_inputs::*;
    use syntax_trees::item::{DataField, DataMember, TypeParameter};
    let mut syntax = SyntaxTrees::new(source_text::SourceId(1));
    let reference = make_named_type(&mut syntax, "T");
    let parameter = syntax.items.append_type_parameter(TypeParameter {
        name: make_identifier("T", 1),
        ..Default::default()
    });
    let members = push_data_members(
        &mut syntax,
        vec![DataMember::Field(DataField {
            name: make_identifier("inner", 4),
            type_reference: reference,
            ..Default::default()
        })],
    );
    let item = syntax.push_root_item(Item::Data(DataDefinition {
        type_parameters: arena::HandleSpan::from_parts(parameter, 1),
        ..data_definition(make_identifier("Boxed", 1), members)
    }));
    let mut bundle = SideTableBundle::new(&syntax, 8);
    let pool = &mut bundle.typed.type_pool;
    let generic = pool.intern(TypeKind::GenericParam, 3, 0, 0);
    let boxed = pool.intern_generic_instance(2, &[generic.raw()]);
    let array = pool
        .intern_array(generic, FixedArrayExtent::Literal(4))
        .unwrap();
    let slice = pool.intern_slice(generic);
    let view = pool.intern_reference(slice, typed_trees::side_table::REFERENCE_ACCESS_SHARED);
    let callable = pool.intern_machine(&[TypeId::U64], TypeId::U64);
    bundle.bind_type(reference, generic);
    let mut context = bundle.context(&syntax);
    context.bind_symbol_item(2, item);
    let machine = MachineId::new(1).unwrap();
    let arguments = [TypeId::U64.raw()];
    for ty in [boxed, array, slice, view, callable] {
        assert_eq!(
            context
                .lookup_type_read_only(machine, ty, &arguments, None)
                .unwrap(),
            None
        );
        let value = context.lower_type(machine, ty, &arguments).unwrap();
        assert!(value.is_some());
        assert_eq!(
            context
                .lookup_type_read_only(machine, ty, &arguments, None)
                .unwrap(),
            Some(value)
        );
    }
}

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
            TypeKind::ClassifiedScalar => {
                let carrier_type_id = TypeId::new(row.data_first).ok_or_else(|| {
                    Unserved::Type("missing carrier for ClassifiedScalar").at_machine(machine_id)
                })?;
                let mut is_public = false;
                if row.data_second == typed_trees::side_table::SECRECY_MODALITY_PARAM
                    && let Some(parameters_span) = active_type_parameters
                {
                    let parameters = self.syntax.items.type_parameters(parameters_span);
                    if let Some(ordinal) = parameters.iter().rposition(|param| {
                        self.resolved
                            .parameter_symbol(param.name.source_span())
                            .is_some_and(|sym| sym.raw() == row.data_third)
                    }) && let Some(&raw_arg) = spec_type_arguments.get(ordinal)
                    {
                        let variant_sym = prepared_source::side_table::decode_spec_symbol(raw_arg)
                            .or_else(|| {
                                TypeId::new(raw_arg)
                                    .and_then(|ty| self.typed.type_pool.row(ty))
                                    .filter(|r| r.kind == TypeKind::Data)
                                    .map(|r| r.data_first)
                            });
                        if let Some(sym_raw) = variant_sym
                            && let Some(sym) = SymbolId::new(sym_raw)
                            && let Some((owner, variant_index)) = self.resolved.variant_owner(sym)
                            && self.resolved.intrinsic(owner.raw())
                                == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Secrecy)
                            && variant_index == 0
                        {
                            is_public = true;
                        }
                    }
                }
                let Some(base_value) = self.lookup_type_read_only(
                    machine_id,
                    carrier_type_id,
                    spec_type_arguments,
                    active_type_parameters,
                )?
                else {
                    return Ok(None);
                };
                if is_public {
                    Ok(Some(base_value))
                } else if let Some(ValueType::Scalar(scalar, qualification)) = base_value {
                    Ok(Some(Some(ValueType::Scalar(
                        scalar,
                        qualification.with_secrecy(semantic_vocabulary::ScalarSecrecy::Secret),
                    ))))
                } else {
                    Err(
                        Unserved::Type("classified scalar carrier must lower to a scalar type")
                            .at_machine(machine_id),
                    )
                }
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
            TypeKind::GenericInstance => {
                if spec_type_arguments.is_empty()
                    && let Some(record) = self.record_for_type(type_id)
                {
                    return Ok(Some(Some(ValueType::record(record))));
                }
                let arguments = self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third);
                let mut concrete = Vec::with_capacity(arguments.len());
                for &argument in arguments {
                    let mut raw = argument;
                    if let Some(argument_type) = TypeId::new(argument) {
                        if let Some(parameter) = self.typed.type_pool.row(argument_type)
                            && parameter.kind == TypeKind::GenericParam
                        {
                            let Some(index) = active_type_parameters
                                .and_then(|span| {
                                    self.spec_index_in_params(
                                        span,
                                        parameter.data_first,
                                        spec_type_arguments.len(),
                                    )
                                })
                                .or_else(|| {
                                    self.matched_generic_param_spec_index(
                                        Some(machine_id),
                                        parameter,
                                        spec_type_arguments.len(),
                                    )
                                })
                                .or_else(|| {
                                    active_type_parameters
                                        .is_none()
                                        .then_some(parameter.data_second as usize)
                                })
                            else {
                                return Ok(None);
                            };
                            let Some(&value) = spec_type_arguments.get(index) else {
                                return Ok(None);
                            };
                            raw = value;
                        } else if self.type_contains_generic_param(argument_type) {
                            return Ok(None);
                        }
                    }
                    concrete.push(self.canonicalize_generic_arg(raw, &[], 0).0);
                }
                Ok(self
                    .data_instances
                    .find_by_owner_args(row.data_first, &concrete)
                    .map(|id| Some(ValueType::record(id))))
            }
            TypeKind::Tuple => {
                if row.data_second == 0 {
                    return Ok(Some(None));
                }
                Ok(self
                    .record_for_type(type_id)
                    .filter(|_| spec_type_arguments.is_empty())
                    .map(|id| Some(ValueType::record(id))))
            }
            TypeKind::Array | TypeKind::Slice => {
                if spec_type_arguments.is_empty()
                    && let Some(record) = self.record_for_type(type_id)
                {
                    return Ok(Some(Some(ValueType::record(record))));
                }
                let extent = if row.kind == TypeKind::Array {
                    let FixedArrayExtent::Literal(length) =
                        self.typed.type_pool.array_extent(type_id)
                    else {
                        return Ok(None);
                    };
                    Some(length)
                } else {
                    None
                };
                self.lookup_collection_type(
                    machine_id,
                    row.data_first,
                    spec_type_arguments,
                    active_type_parameters,
                    extent,
                    None,
                )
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
                    let access =
                        if row.data_second == typed_trees::side_table::REFERENCE_ACCESS_MUTABLE {
                            StructuralAccess::MutableBorrow
                        } else {
                            StructuralAccess::SharedBorrow
                        };
                    return self.lookup_collection_type(
                        machine_id,
                        inner_row.data_first,
                        spec_type_arguments,
                        active_type_parameters,
                        None,
                        Some(access),
                    );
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
                    chi_internal::borrowed_access(access),
                )?
                else {
                    return Ok(None);
                };
                Ok(Some(Some(ValueType::record(descriptor))))
            }
            TypeKind::Machine => Ok(self
                .callable_contract_for_type(type_id)
                .map(|contract| ValueType::plain(ScalarType::Callable(contract)))
                .or_else(|| self.record_for_type(type_id).map(ValueType::record))
                .map(Some)),
            TypeKind::MathematicalSort | TypeKind::MathematicalInteger => {
                Err(Unserved::Type("unlowered TypePool kind on side-table path")
                    .at_machine(machine_id))
            }
        }
    }

    fn lookup_collection_type(
        &self,
        machine: MachineId,
        element_raw: u32,
        arguments: &[u32],
        parameters: Option<arena::HandleSpan<syntax_trees::item::TypeParameter>>,
        length: Option<u64>,
        access: Option<StructuralAccess>,
    ) -> Checked<Option<Option<ValueType>>> {
        let Some(element) = TypeId::new(element_raw) else {
            return Ok(None);
        };
        let Some(Some(mut value)) =
            self.lookup_type_read_only(machine, element, arguments, parameters)?
        else {
            return Ok(None);
        };
        if length.is_some() {
            let mut stored = element;
            if let Some(row) = self.typed.type_pool.row(element)
                && row.kind == TypeKind::GenericParam
            {
                let Some(concrete) = parameters
                    .and_then(|span| {
                        self.spec_index_in_params(span, row.data_first, arguments.len())
                    })
                    .or_else(|| {
                        Some(self.generic_param_spec_index(Some(machine), row, arguments.len()))
                    })
                    .and_then(|index| arguments.get(index))
                    .copied()
                    .and_then(TypeId::new)
                else {
                    return Ok(None);
                };
                stored = concrete;
            }
            if let Some(borrow) = self.reference_access(stored) {
                let Some(descriptor) = self.lookup_reference_record(
                    machine,
                    value,
                    chi_internal::borrowed_access(borrow),
                )?
                else {
                    return Ok(None);
                };
                value = ValueType::record(descriptor);
            }
        }
        let (record, qualification) = match value {
            ValueType::Scalar(scalar, qual) => {
                if length.is_none()
                    && qual.is_none()
                    && matches!(scalar, ScalarType::Integer(integer) if integer.sign()==IntegerSign::Unsigned && integer.bits()==Some(8))
                {
                    let id = match access {
                        Some(StructuralAccess::SharedBorrow) => self.shared_byte_view_record,
                        _ => self.derived_records.get(DerivedRecordKey::ByteView {
                            access,
                            multiplicity: if access.is_some() {
                                StructuralMultiplicity::Affine
                            } else {
                                StructuralMultiplicity::Unrestricted
                            },
                        }),
                    };
                    return Ok(id.map(|id| Some(ValueType::record(id))));
                }
                let (carrier, outer) = if length.is_some() {
                    (
                        Qualification {
                            secrecy: qual.secrecy,
                            policy: qual.policy,
                            domains: crate::body::DomainSet::EMPTY,
                        },
                        Qualification {
                            secrecy: semantic_vocabulary::ScalarSecrecy::Public,
                            policy: None,
                            domains: qual.domains,
                        },
                    )
                } else {
                    (qual, Qualification::NONE)
                };
                let Some(record) = self.lookup_scalar_element_record(scalar, carrier) else {
                    return Ok(None);
                };
                (record, outer)
            }
            ValueType::Record(record, qual, _) => (record, qual),
        };
        let id = if let Some(length) = length {
            self.lookup_fixed_array_record(record, qualification, length)
        } else if let Some(access) = access {
            self.lookup_collection_view_record(record, qualification, access)
        } else {
            self.lookup_unborrowed_slice_record(record, qualification)
        };
        Ok(id.map(|id| Some(ValueType::record(id))))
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
        use syntax_trees::types::{FixedArrayLength, TypeReferenceNode};
        if type_reference.is_valid() {
            let node = self.syntax.type_references.type_reference(type_reference);
            if self.policy_for_type_reference(type_reference).is_some()
                || self
                    .resolved
                    .type_symbol(self.dense_index, type_reference)
                    .and_then(|symbol| self.item_for_symbol(symbol.raw()))
                    .is_some_and(|item| matches!(self.syntax.items.item(item), Item::TypeAlias(_)))
            {
                return Ok(None);
            }
            match node {
                TypeReferenceNode::Named(name) => {
                    if !active_spec_type_arg_refs.is_empty()
                        && let Some(span) = active_type_parameters
                    {
                        let symbol = self.resolved.type_symbol(self.dense_index, type_reference);
                        if let Some(index) = self
                            .syntax
                            .items
                            .type_parameters(span)
                            .iter()
                            .position(|parameter| {
                                matches!(
                                    parameter.kind,
                                    syntax_trees::item::TypeParameterKind::Type
                                ) && match symbol {
                                    Some(symbol) => {
                                        self.resolved.parameter_symbol(parameter.name.source_span())
                                            == Some(symbol)
                                    }
                                    None => {
                                        parameter.name.as_str(self.syntax)
                                            == name.as_str(self.syntax)
                                    }
                                }
                            })
                            && let Some(&argument) = active_spec_type_arg_refs.get(index)
                            && argument.is_valid()
                            && argument != type_reference
                        {
                            let concrete = spec_type_arguments
                                .get(index)
                                .copied()
                                .and_then(TypeId::new)
                                .unwrap_or(type_id);
                            return self.lookup_type_for_reference_read_only(
                                machine_id,
                                argument,
                                concrete,
                                &[],
                                active_type_parameters,
                                &[],
                            );
                        }
                    }
                }
                TypeReferenceNode::Reference { referee, .. } => {
                    if let Some(row) = self.typed.type_pool.row(type_id)
                        && row.kind == TypeKind::Reference
                        && let Some(inner) = TypeId::new(row.data_first)
                        && self.typed.type_pool.kind(inner) != Some(TypeKind::Slice)
                    {
                        let Some(lowered) = self.lookup_type_for_reference_read_only(
                            machine_id,
                            *referee,
                            inner,
                            spec_type_arguments,
                            active_type_parameters,
                            active_spec_type_arg_refs,
                        )?
                        else {
                            return Ok(None);
                        };
                        let (Some(mut access), Some(value)) =
                            (self.reference_access(inner), lowered)
                        else {
                            return Ok(Some(lowered));
                        };
                        if referee.is_valid()
                            && let TypeReferenceNode::Reference {
                                access: written, ..
                            } = self.syntax.type_references.type_reference(*referee)
                        {
                            access = *written;
                        }
                        return Ok(self
                            .lookup_reference_record(
                                machine_id,
                                value,
                                chi_internal::borrowed_access(access),
                            )?
                            .map(|id| Some(ValueType::record(id))));
                    }
                    if self.type_reference_has_constrained_descendant(*referee) {
                        return Ok(None);
                    }
                }
                TypeReferenceNode::FixedArray {
                    length: FixedArrayLength::ConstParameter(_) | FixedArrayLength::Expression(_),
                    ..
                } => return Ok(None),
                TypeReferenceNode::Generic { arguments, .. }
                    if self
                        .syntax
                        .type_references
                        .type_reference_handles(*arguments)
                        .iter()
                        .any(|&argument| {
                            argument.is_valid()
                                && matches!(
                                    self.syntax.type_references.type_reference(argument),
                                    TypeReferenceNode::ConstExpression(_)
                                        | TypeReferenceNode::StaticSelection(_)
                                )
                        }) =>
                {
                    return Ok(None);
                }
                TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::Generic { .. }
                | TypeReferenceNode::ConstructorCarrier(_) => {
                    if self.type_reference_has_constrained_descendant(type_reference)
                        || active_spec_type_arg_refs.iter().any(|&reference| {
                            reference.is_valid()
                                && self.type_reference_has_constrained_descendant(reference)
                        })
                    {
                        return Ok(None);
                    }
                }
                TypeReferenceNode::Unit => {}
                TypeReferenceNode::Constrained { .. }
                | TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::StaticSelection(_) => return Ok(None),
            }
        }
        self.lookup_type_read_only(
            machine_id,
            type_id,
            spec_type_arguments,
            active_type_parameters,
        )
    }

    // Verify identities once when freezing the body inputs. Generic record
    // specialization also writes qualified_record_bases, so a changed field
    // alone cannot identify a scalar carrier.
    pub(in crate::side_table_lowering) fn qualified_scalar_carriers(
        &self,
    ) -> Box<[super::super::bodies::QualifiedCarrier]> {
        use super::super::bodies::QualifiedCarrier;
        let mut entries = Vec::new();
        for &(base_id, id) in &self.qualified_record_bases {
            let (Some(base), Some(record)) = (self.records.get(base_id), self.records.get(id))
            else {
                continue;
            };
            let changed = |fields: &[RecordField], specialized: &[RecordField]| {
                fields.iter().zip(specialized).find_map(|(before, after)| {
                    if let ValueType::Scalar(scalar, qualification) = after.value_type
                        && !qualification.is_none()
                        && before.value_type == ValueType::plain(scalar)
                    {
                        Some((scalar, qualification))
                    } else {
                        None
                    }
                })
            };
            let candidate = match (&base.shape, &record.shape) {
                (StorageShape::Record(fields), StorageShape::Record(specialized)) => {
                    changed(fields, specialized)
                }
                (StorageShape::Sum(cases), StorageShape::Sum(specialized)) => cases
                    .iter()
                    .zip(specialized.iter())
                    .find_map(|(before, after)| changed(&before.fields, &after.fields)),
                _ => None,
            };
            if let Some((scalar, qualification)) = candidate
                && record.identity.as_ref()
                    == format!(
                        "{}[{}]",
                        base.identity,
                        self.scalar_identity(scalar, qualification)
                    )
            {
                entries.push(QualifiedCarrier {
                    base: base_id,
                    scalar,
                    qualification,
                    id,
                });
            }
        }
        entries.sort_unstable_by_key(|entry| (entry.hash(), entry.id));
        entries.into_boxed_slice()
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
            TypeKind::ClassifiedScalar => {
                let carrier_type_id = TypeId::new(row.data_first).ok_or_else(|| {
                    Unserved::Type("missing carrier for ClassifiedScalar").at_machine(machine_id)
                })?;
                let mut is_public = false;
                if row.data_second == typed_trees::side_table::SECRECY_MODALITY_PARAM
                    && let Some(parameters_span) = self.active_type_parameters
                {
                    let parameters = self.syntax.items.type_parameters(parameters_span);
                    if let Some(ordinal) = parameters.iter().rposition(|param| {
                        self.resolved
                            .parameter_symbol(param.name.source_span())
                            .is_some_and(|sym| sym.raw() == row.data_third)
                    }) && let Some(&raw_arg) = spec_type_arguments.get(ordinal)
                    {
                        let variant_sym = prepared_source::side_table::decode_spec_symbol(raw_arg)
                            .or_else(|| {
                                TypeId::new(raw_arg)
                                    .and_then(|ty| self.typed.type_pool.row(ty))
                                    .filter(|r| r.kind == TypeKind::Data)
                                    .map(|r| r.data_first)
                            });
                        if let Some(sym_raw) = variant_sym
                            && let Some(sym) = SymbolId::new(sym_raw)
                            && let Some((owner, variant_index)) = self.resolved.variant_owner(sym)
                            && self.resolved.intrinsic(owner.raw())
                                == Some(
                                    symbol_resolved_trees::side_table::IntrinsicDeclaration::Secrecy,
                                )
                            && variant_index == 0
                        {
                            is_public = true;
                        }
                    }
                }
                let base_value =
                    self.lower_type(machine_id, carrier_type_id, spec_type_arguments)?;
                if is_public {
                    Ok(base_value)
                } else if let Some(ValueType::Scalar(scalar, qualification)) = base_value {
                    Ok(Some(ValueType::Scalar(
                        scalar,
                        qualification.with_secrecy(semantic_vocabulary::ScalarSecrecy::Secret),
                    )))
                } else {
                    Err(
                        Unserved::Type("classified scalar carrier must lower to a scalar type")
                            .at_machine(machine_id),
                    )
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
            TypeKind::MathematicalSort | TypeKind::MathematicalInteger => {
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
                    | symbol_resolved_trees::side_table::IntrinsicDeclaration::ProofEmpty
                    | symbol_resolved_trees::side_table::IntrinsicDeclaration::ProofAbsurd
                    | symbol_resolved_trees::side_table::IntrinsicDeclaration::ProofBoxIntro
                    | symbol_resolved_trees::side_table::IntrinsicDeclaration::ProofUnbox
                    | symbol_resolved_trees::side_table::IntrinsicDeclaration::ProofOpenBox
                    | symbol_resolved_trees::side_table::IntrinsicDeclaration::ProofSquashIntro
                    | symbol_resolved_trees::side_table::IntrinsicDeclaration::ProofOpenSquash
                    | symbol_resolved_trees::side_table::IntrinsicDeclaration::ProofReflexivity
                    | symbol_resolved_trees::side_table::IntrinsicDeclaration::ProofEliminateIdentity
                    | symbol_resolved_trees::side_table::IntrinsicDeclaration::ProofMaximumLevel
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
