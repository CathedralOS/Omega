// Data and trait record declaration, materialization, storage shape lowering, and parameter borrow metadata for `SideTableContext`.

use super::*;

impl<'a> SideTableContext<'a> {
    fn format_canonical_generic_arg(&self, argument: &CanonicalGenericArg) -> String {
        use application_identity::type_identity::encoding::{atom, compound};
        use application_identity::type_identity::vocabulary::{Label, TypeForm};
        match argument {
            CanonicalGenericArg::Witness(record) => self
                .records
                .get(*record)
                .expect("registered existential witness")
                .identity
                .as_ref()
                .to_owned(),
            CanonicalGenericArg::ValueIndex => {
                compound(TypeForm::Named, [atom(Label::Name, "value_index")])
            }
            CanonicalGenericArg::ConstU64(value) => {
                compound(TypeForm::Named, [atom(Label::Name, &value.to_string())])
            }
            CanonicalGenericArg::ConstBool(flag) => compound(
                TypeForm::Named,
                [atom(Label::Name, if *flag { "true" } else { "false" })],
            ),
            CanonicalGenericArg::Raw(raw_arg) => {
                if let Some(arg_ty) = TypeId::new(*raw_arg)
                    && let Some(scalar_name) = self.typed.type_pool.scalar_name(arg_ty)
                {
                    return compound(TypeForm::Named, [atom(Label::Name, &scalar_name)]);
                }
                if let Some(arg_ty) = TypeId::new(*raw_arg)
                    && let Some(row) = self.typed.type_pool.row(arg_ty)
                    && row.kind == TypeKind::Data
                {
                    if let Some(rec_id) = self.record_for_symbol(row.data_first)
                        && let Some(rec) = self.records.get(rec_id)
                    {
                        if rec.declaration_identity.is_type_application() {
                            return rec.identity.as_ref().to_owned();
                        }
                        return compound(TypeForm::Named, [atom(Label::Name, &rec.identity)]);
                    }
                    if let Some(name) = self.nominal_index_label(argument) {
                        return compound(
                            TypeForm::Named,
                            [atom(Label::Name, &format!("{name}@{}", row.data_first))],
                        );
                    }
                }
                compound(TypeForm::Named, [atom(Label::Name, &format!("#{raw_arg}"))])
            }
            CanonicalGenericArg::GenericInstance { owner_symbol, args } => {
                let parts = args
                    .iter()
                    .map(|child| self.format_canonical_generic_arg(child));
                compound(
                    TypeForm::Generic,
                    std::iter::once(atom(Label::Name, &format!("sym@{owner_symbol}"))).chain(parts),
                )
            }
            CanonicalGenericArg::ConformanceValue {
                trait_symbol,
                trait_args,
                members,
            } => {
                let parts = trait_args
                    .iter()
                    .map(|child| self.format_canonical_generic_arg(child))
                    .chain(members.iter().map(|(name, member)| {
                        compound(
                            TypeForm::Named,
                            [atom(Label::Name, &format!("{name}={member:?}"))],
                        )
                    }));
                compound(
                    TypeForm::Generic,
                    std::iter::once(atom(Label::Name, &format!("conf@{trait_symbol}")))
                        .chain(parts),
                )
            }
            CanonicalGenericArg::Reference { access, inner } => compound(
                TypeForm::Reference,
                [
                    atom(Label::Name, &format!("acc#{access}")),
                    self.format_canonical_generic_arg(inner),
                ],
            ),
            CanonicalGenericArg::Slice(inner) => {
                compound(TypeForm::Slice, [self.format_canonical_generic_arg(inner)])
            }
        }
    }

    /// Both eager declarations and on-demand instantiations use the resolved
    /// owner. The spelling alone can denote unrelated data in different files.
    pub(crate) fn declare_data_record(
        &mut self,
        machine_id: MachineId,
        owner_symbol: u32,
        definition: &DataDefinition,
        type_arguments: &[u32],
        spec_type_arguments: &[u32],
    ) -> Checked<StructuralTypeId> {
        let name = definition.name.as_str(self.syntax);
        // Closed applications cross compilation units. A symbol index is
        // only meaningful within the current resolution table.
        let base_name = if self.sources.is_some() && !type_arguments.is_empty() {
            let span = definition.name.source_span();
            let owner = self.nominal_source(span.source_id, name, machine_id)?;
            format!("{name}@{}#{}", owner.identity(None), span.span.start)
        } else {
            format!("{name}@{owner_symbol}")
        };
        let is_layout_storage = self
            .resolved
            .layout_storage_symbols
            .iter()
            .any(|symbol| symbol.raw() == owner_symbol);
        let record_name = if type_arguments.is_empty() {
            base_name.clone()
        } else {
            self.format_data_record_name(
                &base_name,
                definition,
                type_arguments,
                spec_type_arguments,
            )
        };
        if is_layout_storage
            && let Some(record_id) = self.try_declare_layout_storage_record(
                machine_id,
                owner_symbol,
                &base_name,
                &record_name,
                type_arguments,
                spec_type_arguments,
            )?
        {
            return Ok(record_id);
        }
        let multiplicity = if is_layout_storage {
            self.layout_storage_multiplicity(machine_id, type_arguments, spec_type_arguments)?
        } else {
            source_multiplicity(definition.properties.multiplicity)
        };
        // Existential `some` parameters materialize as linear opaque witness records
        // scoped to this declaration and drained into `package_schemas` once the shape is lowered.
        let prev_witnesses_len = self.active_some_witnesses.len();
        let type_parameters: Vec<syntax_trees::item::TypeParameter> = self
            .syntax
            .items
            .type_parameters(definition.type_parameters)
            .to_vec();
        for (parameter_index, param) in type_parameters.iter().enumerate() {
            if matches!(param.kind, syntax_trees::item::TypeParameterKind::SomeType) {
                use application_identity::type_identity::encoding::{atom, compound};
                use application_identity::type_identity::vocabulary::{Label, TypeForm};
                let witness_name = format!("{base_name}::{}", param.name.as_str(self.syntax));
                let witness_identity =
                    compound(TypeForm::Named, [atom(Label::Name, &witness_name)]);
                let witness_id = self.records.push(RecordType {
                    declaration_identity: crate::body::RecordIdentity::Named(std::sync::Arc::from(
                        witness_name,
                    )),
                    multiplicity: StructuralMultiplicity::Linear,
                    cleanup: None,
                    identity: std::sync::Arc::from(witness_identity),
                    shape: StorageShape::Opaque,
                    requires: std::sync::Arc::from([]),
                    authored_layout: None,
                    has_erased_lifetimes: false,
                    erased: std::sync::Arc::from([]),
                });
                self.record_metadata.push(LoweredRecordMetadata::default());
                self.active_some_witnesses
                    .push((parameter_index, witness_id));
                self.some_witnesses_by_owner
                    .push((owner_symbol, parameter_index, witness_id));
            }
        }
        let prev_active_tparams = self.active_type_parameters;
        let prev_active_arg_refs = std::mem::take(&mut self.active_spec_type_arg_refs);
        if !definition.type_parameters.is_empty() {
            self.active_type_parameters = Some(definition.type_parameters);
        }
        let mut erased = Vec::new();
        let mut selected_opaque_carrier: Option<(
            StructuralTypeId,
            application_identity::opaque_representations::SelectedOpaqueApplication,
        )> = None;
        let owner_intrinsic = self.resolved.intrinsic(owner_symbol);
        let is_core_activation_claim = definition.supply_mode
            == language_core::DataSupplyMode::BoundaryOpaque
            && owner_intrinsic
                == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::ActivationClaim);
        let mut erased_structural = Vec::new();
        let shape_result = if definition.supply_mode
            == language_core::DataSupplyMode::BoundaryOpaque
            && owner_intrinsic
                == Some(
                    symbol_resolved_trees::side_table::IntrinsicDeclaration::BorrowingOpaqueActivation,
                )
            && let Some(lifetime_count) =
                std::num::NonZeroU32::new(definition.lifetime_parameters.len() as u32)
        {
            Ok((
                StorageShape::BorrowingOpaque { lifetime_count },
                Vec::new(),
                Vec::new(),
                CaseFieldNames::new(),
            ))
        } else if is_core_activation_claim {
            Ok((
                StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::MutableBorrow),
                }),
                Vec::new(),
                Vec::new(),
                CaseFieldNames::new(),
            ))
        } else if definition.supply_mode == language_core::DataSupplyMode::BoundaryOpaque {
            self.lower_opaque_data_shape(
                machine_id,
                owner_symbol,
                type_arguments,
                &mut erased,
                &mut selected_opaque_carrier,
            )
        } else {
            self.lower_data_shape(
                machine_id,
                definition,
                type_arguments,
                &mut erased,
                &mut erased_structural,
            )
        };
        self.active_type_parameters = prev_active_tparams;
        self.active_spec_type_arg_refs = prev_active_arg_refs;
        let witnesses: Vec<_> = self
            .active_some_witnesses
            .drain(prev_witnesses_len..)
            .map(|(_, witness)| witness)
            .collect();
        let (shape, field_names, case_names, case_field_names) = shape_result?;
        if multiplicity == StructuralMultiplicity::Unrestricted
            || (!witnesses.is_empty() && multiplicity != StructuralMultiplicity::Linear)
        {
            let has_linear_field = match &shape {
                StorageShape::Record(fields) => fields.iter().any(|field| {
                    matches!(
                        field.value_type,
                        ValueType::Record(field_rec, ..)
                            if self
                                .records
                                .get(field_rec)
                                .is_some_and(|rec| rec.multiplicity == StructuralMultiplicity::Linear)
                    )
                }),
                StorageShape::Sum(cases) => cases.iter().any(|case| {
                    case.fields.iter().any(|field| {
                        matches!(
                            field.value_type,
                            ValueType::Record(field_rec, ..)
                                if self.records.get(field_rec).is_some_and(|rec| {
                                    rec.multiplicity == StructuralMultiplicity::Linear
                                })
                        )
                    })
                }),
                _ => false,
            };
            if has_linear_field {
                return Err(crate::reject(
                    machine_id,
                    crate::SourceOrigin::of(definition.name.source_span()),
                    if multiplicity == StructuralMultiplicity::Unrestricted {
                        "a [copy] declaration cannot contain a [linear] field because copying it would duplicate ownership"
                    } else {
                        "a linear field in an existential package requires a [linear] package"
                    },
                ));
            }
        }
        if let StorageShape::Record(fields) = &shape {
            for (ordinal, parameter) in type_parameters.iter().enumerate() {
                let syntax_trees::item::TypeParameterKind::Value { type_reference } =
                    parameter.kind
                else {
                    continue;
                };
                let name = parameter.name.as_str(self.syntax);
                let mut field = self.erased_scalar_field(
                    machine_id,
                    format!("value_index::{name}"),
                    type_reference,
                    type_arguments,
                    None,
                    fields.len() + erased.len(),
                )?;
                field.value_parameter = Some(ordinal);
                erased.push(field);
            }
        }
        let element_arg_index = match owner_intrinsic {
            Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Resident) => Some(2),
            Some(
                symbol_resolved_trees::side_table::IntrinsicDeclaration::EachQuantity
                | symbol_resolved_trees::side_table::IntrinsicDeclaration::Each
                | symbol_resolved_trees::side_table::IntrinsicDeclaration::EachAt
                | symbol_resolved_trees::side_table::IntrinsicDeclaration::SparseEach
                | symbol_resolved_trees::side_table::IntrinsicDeclaration::SparseEachAt,
            ) => Some(1),
            _ => None,
        };
        let has_erased_lifetimes = !matches!(shape, StorageShape::BorrowingOpaque { .. })
            && (self.data_has_erased_lifetimes(definition)
                || match element_arg_index {
                    Some(index) => self.element_arg_retains_borrowed_storage(
                        machine_id,
                        type_arguments,
                        spec_type_arguments,
                        index,
                    )?,
                    None => false,
                });
        let record_id = self.records.push(RecordType {
            declaration_identity: if type_arguments.is_empty() {
                crate::body::RecordIdentity::Structural
            } else {
                crate::body::RecordIdentity::Generic(std::sync::Arc::from(base_name.as_str()))
            },
            multiplicity,
            cleanup: None,
            identity: std::sync::Arc::from(record_name),
            shape,
            requires: std::sync::Arc::from([]),
            authored_layout: None,
            has_erased_lifetimes,
            erased: std::sync::Arc::from(erased),
        });
        if !erased_structural.is_empty() {
            self.erased_structural_fields
                .insert(record_id.get(), std::sync::Arc::from(erased_structural));
        }
        if let Some((carrier_id, application)) = selected_opaque_carrier {
            self.opaque_representations
                .push((record_id, carrier_id, application));
        }
        if !witnesses.is_empty() {
            self.package_schemas
                .push(terminal_psi::TerminalPackageSchema {
                    record: record_id,
                    witnesses,
                });
        }
        self.record_metadata.push(LoweredRecordMetadata {
            owner: SymbolId::new(owner_symbol),
            field_names: field_names.into_iter().map(std::sync::Arc::from).collect(),
            case_names: case_names.into_iter().map(std::sync::Arc::from).collect(),
            case_field_names,
        });
        if definition.access_policy.is_some() {
            self.register_data_access_policy(machine_id, owner_symbol, definition, record_id)?;
        }
        Ok(record_id)
    }

    #[inline(never)]
    fn format_data_record_name(
        &self,
        base_name: &str,
        definition: &DataDefinition,
        type_arguments: &[u32],
        spec_type_arguments: &[u32],
    ) -> String {
        use application_identity::type_identity::encoding::{atom, compound};
        use application_identity::type_identity::vocabulary::{Label, TypeForm};
        let definition_type_parameters = self
            .syntax
            .items
            .type_parameters(definition.type_parameters);
        let formatted_arguments: Vec<String> = type_arguments
            .iter()
            .enumerate()
            .map(|(arg_index, &raw_arg)| {
                if definition_type_parameters
                    .get(arg_index)
                    .is_some_and(|parameter| {
                        matches!(
                            parameter.kind,
                            syntax_trees::item::TypeParameterKind::Value { .. }
                        )
                    })
                {
                    return compound(TypeForm::Named, [atom(Label::Name, "value_index")]);
                }
                if let Some(const_val) = self.resolve_raw_const_arg_u64(raw_arg) {
                    return compound(TypeForm::Named, [atom(Label::Name, &const_val.to_string())]);
                }
                if let Some(flag) = self.resolve_raw_const_arg_bool(raw_arg) {
                    return compound(
                        TypeForm::Named,
                        [atom(Label::Name, if flag { "true" } else { "false" })],
                    );
                }
                if let Some(arg_ty) = TypeId::new(raw_arg)
                    && let Some(arg_row) = self.typed.type_pool.row(arg_ty)
                {
                    match arg_row.kind {
                        TypeKind::GenericParam => {
                            if let Some(witness_id) = self
                                .active_some_witness_for_param(arg_row.data_second as usize)
                                .or_else(|| {
                                    self.some_witness_for_owner_param(
                                        arg_row.data_first,
                                        arg_row.data_second as usize,
                                    )
                                })
                                && let Some(witness_rec) = self.records.get(witness_id)
                            {
                                return witness_rec.identity.as_ref().to_owned();
                            }
                        }
                        TypeKind::Data => {
                            if let Some(rec_id) = self.record_for_symbol(arg_row.data_first)
                                && let Some(rec) = self.records.get(rec_id)
                            {
                                if rec.declaration_identity.is_type_application() {
                                    return rec.identity.as_ref().to_owned();
                                }
                                return compound(
                                    TypeForm::Named,
                                    [atom(Label::Name, &rec.identity)],
                                );
                            }
                            if let Some(name) =
                                self.nominal_index_label(&CanonicalGenericArg::Raw(raw_arg))
                            {
                                return compound(
                                    TypeForm::Named,
                                    [atom(Label::Name, &format!("{name}@{}", arg_row.data_first))],
                                );
                            }
                        }
                        TypeKind::GenericInstance => {
                            if let Some(rec_id) = self.record_for_type(arg_ty)
                                && let Some(rec) = self.records.get(rec_id)
                                && rec.declaration_identity.is_type_application()
                            {
                                return rec.identity.as_ref().to_owned();
                            }
                        }
                        _ => {
                            if let Some(scalar_name) = self.typed.type_pool.scalar_name(arg_ty) {
                                return compound(
                                    TypeForm::Named,
                                    [atom(Label::Name, &scalar_name)],
                                );
                            }
                        }
                    }
                }
                let (canonical, substituted) =
                    self.canonicalize_generic_arg(raw_arg, spec_type_arguments, 0);
                if substituted || !matches!(canonical, CanonicalGenericArg::Raw(_)) {
                    return self.format_canonical_generic_arg(&canonical);
                }
                compound(TypeForm::Named, [atom(Label::Name, &format!("#{raw_arg}"))])
            })
            .collect();
        compound(
            TypeForm::Generic,
            std::iter::once(atom(Label::Name, base_name)).chain(formatted_arguments),
        )
    }

    // `LayoutStorage<Value, Policy>` clones the schema record's shape with freshly
    // allocated field/case IDs so its `AuthoredLayout` (`Overlay` vs `SeparateFields`)
    // does not alias the underlying schema record's structural paths.
    #[inline(never)]
    fn try_declare_layout_storage_record(
        &mut self,
        machine_id: MachineId,
        owner_symbol: u32,
        base_name: &str,
        record_name: &str,
        type_arguments: &[u32],
        spec_type_arguments: &[u32],
    ) -> Checked<Option<StructuralTypeId>> {
        let multiplicity =
            self.layout_storage_multiplicity(machine_id, type_arguments, spec_type_arguments)?;
        let &[value_raw, policy_raw] = type_arguments else {
            return Ok(None);
        };
        let Some(value_ty) = TypeId::new(value_raw) else {
            return Ok(None);
        };
        let Some(ValueType::Record(schema_record_id, _, _)) =
            self.lower_type(machine_id, value_ty, spec_type_arguments)?
        else {
            return Ok(None);
        };
        let (Some(schema_record), Some(schema_meta)) = (
            self.records.get(schema_record_id).cloned(),
            self.record_metadata_for(schema_record_id).cloned(),
        ) else {
            return Ok(None);
        };
        let mut field_pairs = Vec::new();
        let mut case_pairs = Vec::new();
        let shape = match schema_record.shape {
            StorageShape::Record(fields) => {
                let mut new_fields = Vec::with_capacity(fields.len());
                for field in fields.iter() {
                    let mut field = field.clone();
                    let old_id = field.id;
                    let new_id = self.allocate_field_id();
                    field.id = new_id;
                    field_pairs.push((new_id, old_id));
                    new_fields.push(field);
                }
                StorageShape::Record(std::sync::Arc::from(new_fields))
            }
            StorageShape::Sum(cases) => {
                let mut new_cases = Vec::with_capacity(cases.len());
                for case_ty in cases.iter() {
                    let mut case_ty = case_ty.clone();
                    let old_case_id = case_ty.id;
                    let new_case_id = self.allocate_case_id();
                    case_ty.id = new_case_id;
                    let mut payload_field_pairs = Vec::with_capacity(case_ty.fields.len());
                    let mut new_payload_fields = Vec::with_capacity(case_ty.fields.len());
                    for field in case_ty.fields.iter() {
                        let mut field = field.clone();
                        let old_id = field.id;
                        let new_id = self.allocate_field_id();
                        field.id = new_id;
                        payload_field_pairs.push((new_id, old_id));
                        new_payload_fields.push(field);
                    }
                    case_ty.fields = std::sync::Arc::from(new_payload_fields);
                    case_pairs.push(super::LoweredLayoutStorageCasePair {
                        record_case: new_case_id,
                        schema_case: old_case_id,
                        payload_field_pairs: std::sync::Arc::from(payload_field_pairs),
                    });
                    new_cases.push(case_ty);
                }
                StorageShape::Sum(std::sync::Arc::from(new_cases))
            }
            other => other,
        };
        let mut erased = Vec::with_capacity(schema_record.erased.len());
        for ef in schema_record.erased.iter() {
            let mut ef = ef.clone();
            ef.id = self.allocate_field_id();
            erased.push(ef);
        }
        let value_symbol_id = self
            .typed
            .type_pool
            .row(value_ty)
            .map_or(0, |row| row.data_first);
        let (policy_symbol_id, policy_const_args) = if let Some(sym) =
            prepared_source::side_table::decode_spec_symbol(policy_raw)
        {
            (sym, Vec::new())
        } else {
            TypeId::new(policy_raw)
                .and_then(|pt| self.typed.type_pool.row(pt))
                .map(|prow| {
                    let consts = if prow.kind == TypeKind::GenericInstance {
                        self.typed
                            .type_pool
                            .arguments_slice(prow.data_second, prow.data_third)
                            .iter()
                            .filter_map(|&raw| {
                                self.resolve_raw_const_arg_u64(raw).or_else(|| {
                                    let argument_type = TypeId::new(raw)?;
                                    let argument_row = self.typed.type_pool.row(argument_type)?;
                                    if argument_row.kind == TypeKind::GenericParam {
                                        let slot = argument_row.data_second as usize;
                                        spec_type_arguments.get(slot).and_then(|&spec_arg| {
                                            self.resolve_raw_const_arg_u64(spec_arg)
                                        })
                                    } else {
                                        None
                                    }
                                })
                            })
                            .collect()
                    } else {
                        Vec::new()
                    };
                    (prow.data_first, consts)
                })
                .unwrap_or((0, Vec::new()))
        };
        let mut layouts = self.prepared.fixed_layouts.iter().filter(|entry| {
            entry.value_symbol_id == value_symbol_id
                && entry.policy_symbol_id == policy_symbol_id
                && entry.policy_const_args == policy_const_args
        });
        let is_overlay = layouts.any(|entry| entry.is_overlay);
        let record_id = self.records.push(RecordType {
            declaration_identity: if type_arguments.is_empty() {
                crate::body::RecordIdentity::Structural
            } else {
                crate::body::RecordIdentity::Generic(std::sync::Arc::from(base_name))
            },
            multiplicity,
            cleanup: None,
            identity: std::sync::Arc::from(record_name),
            shape,
            requires: std::sync::Arc::from([]),
            authored_layout: Some(if is_overlay {
                crate::body::AuthoredLayout::Overlay
            } else {
                crate::body::AuthoredLayout::SeparateFields
            }),
            has_erased_lifetimes: schema_record.has_erased_lifetimes,
            erased: std::sync::Arc::from(erased),
        });
        self.record_metadata.push(LoweredRecordMetadata {
            owner: SymbolId::new(owner_symbol),
            field_names: schema_meta.field_names,
            case_names: schema_meta.case_names,
            case_field_names: schema_meta.case_field_names,
        });
        self.layout_storage_records
            .push(LoweredLayoutStorageRecord {
                record_id,
                schema_record_id,
                value_symbol_id,
                policy_symbol_id,
                policy_const_args: std::sync::Arc::from(policy_const_args),
                field_pairs: std::sync::Arc::from(field_pairs),
                case_pairs: std::sync::Arc::from(case_pairs),
            });
        Ok(Some(record_id))
    }

    #[inline(never)]
    fn register_data_access_policy(
        &mut self,
        machine_id: MachineId,
        owner_symbol: u32,
        definition: &DataDefinition,
        record_id: StructuralTypeId,
    ) -> Checked<()> {
        let Some(policy) = definition.access_policy.as_deref() else {
            return Ok(());
        };
        let policy_span = policy
            .path
            .last()
            .map_or(definition.name.source_span(), |member| member.source_span());
        let plan = super::super::access::policy_plan(self, policy).ok_or_else(|| {
            crate::reject(
                machine_id,
                crate::SourceOrigin::of(policy_span),
                "data access policy could not be resolved",
            )
        })?;
        if !plan.observations.is_empty() {
            return Err(crate::reject(
                machine_id,
                crate::SourceOrigin::of(policy_span),
                "data declaration access policies do not support field observations; attach observations to a placed view or named domain",
            ));
        }
        for (region, callers) in plan.readers.iter().chain(&plan.writers) {
            if let super::super::access::PolicyRegion::Field { owner, .. } = region
                && *owner != owner_symbol
            {
                return Err(crate::reject(
                    machine_id,
                    crate::SourceOrigin::of(policy_span),
                    "data access policy rule targets another type",
                ));
            }
            for &expr in callers {
                if super::super::access::callable_symbol(self, expr).is_none() {
                    return Err(crate::reject(
                        machine_id,
                        crate::SourceOrigin::of(policy_span),
                        "data access policy caller entry must resolve to a machine declaration",
                    ));
                }
            }
        }
        let auto_cleanup = plan
            .auto_cleanup
            .map(|expr| {
                super::super::access::callable_symbol(self, expr).ok_or_else(|| {
                    crate::reject(
                        machine_id,
                        crate::SourceOrigin::of(policy_span),
                        "auto_cleanup must resolve to a machine declaration",
                    )
                })
            })
            .transpose()?;
        let has_consumer_rules = !plan.consumers.is_empty();
        let mut consumer_symbols: Vec<SymbolId> = Vec::new();
        let mut current_row: Vec<SymbolId> = Vec::new();
        for (row_index, row) in plan.consumers.into_iter().enumerate() {
            current_row.clear();
            for expr in row {
                let (symbol, _) =
                    super::super::access::callable_symbol(self, expr).ok_or_else(|| {
                        crate::reject(
                            machine_id,
                            crate::SourceOrigin::of(policy_span),
                            "allow_consumers entry must resolve to a machine declaration",
                        )
                    })?;
                if !current_row.contains(&symbol) {
                    current_row.push(symbol);
                }
            }
            if row_index == 0 {
                consumer_symbols.extend_from_slice(&current_row);
            } else {
                consumer_symbols.retain(|symbol| current_row.contains(symbol));
            }
        }
        if let Some((cleanup_symbol, cleanup_span)) = auto_cleanup
            && (!has_consumer_rules || !consumer_symbols.contains(&cleanup_symbol))
        {
            return Err(crate::reject(
                machine_id,
                crate::SourceOrigin::of(cleanup_span),
                "auto_cleanup requires an explicit allow_consumers rule authorizing the cleanup machine",
            ));
        }
        if auto_cleanup.is_some() || has_consumer_rules {
            self.pending_cleanups.push(super::PendingRecordCleanup {
                record: record_id,
                auto_cleanup,
                consumer_symbols: std::sync::Arc::from(consumer_symbols),
                policy_span,
            });
        }
        Ok(())
    }

    /// A literal inferred at an unapplied declaration can acquire its contextual
    /// application. Two closed applications never coerce by matching field layout.
    pub(in super::super) fn specializes_literal(
        &self,
        source: StructuralTypeId,
        destination: StructuralTypeId,
    ) -> bool {
        let mut refined_cursor = destination;
        while let Some(&(base, _)) = self
            .qualified_record_bases
            .iter()
            .find(|&&(_, refined)| refined == refined_cursor)
        {
            if base == source {
                return true;
            }
            refined_cursor = base;
        }
        if self
            .data_instances
            .iter_owner_records()
            .any(|(owner, record)| {
                record == destination && self.record_for_symbol(owner) == Some(source)
            })
        {
            return true;
        }
        if let Some(owner) = self
            .record_metadata_for(destination)
            .and_then(|meta| meta.owner)
            && self.record_for_symbol(owner.raw()) == Some(source)
        {
            return true;
        }
        self.layout_storage_records.iter().any(|row| {
            row.record_id == destination
                && (row.schema_record_id == source
                    || self
                        .data_instances
                        .iter_owner_records()
                        .any(|(owner, record)| {
                            record == row.schema_record_id
                                && self.record_for_symbol(owner) == Some(source)
                        }))
        })
    }

    pub(in super::super) fn conflicting_applications(
        &self,
        actual: StructuralTypeId,
        expected: StructuralTypeId,
    ) -> bool {
        matches!(
            (
                self.data_instances.find_by_record(actual),
                self.data_instances.find_by_record(expected),
            ),
            (Some((left, arguments)), Some((right, parameters)))
                if left == right && arguments != parameters
        )
    }

    pub(in super::super) fn const_argument_mismatch(
        &self,
        expected: ValueType,
        actual: ValueType,
    ) -> Option<String> {
        let (ValueType::Record(required, ..), ValueType::Record(supplied, ..)) = (expected, actual)
        else {
            return None;
        };
        let (owner, parameters) = self.data_instances.find_by_record(required)?;
        let (other, arguments) = self.data_instances.find_by_record(supplied)?;
        if owner != other {
            return None;
        }
        let Item::Data(definition) = self.syntax.items.item(self.item_for_symbol(owner)?) else {
            return None;
        };
        let name = definition.name.as_str(self.syntax);
        let declarations = self
            .syntax
            .items
            .type_parameters(definition.type_parameters);
        for ((parameter, required), supplied) in declarations.iter().zip(parameters).zip(arguments)
        {
            if let (CanonicalGenericArg::Raw(left), CanonicalGenericArg::Raw(right)) =
                (required, supplied)
                && left != right
                && self.nullary_index_case(*left).is_some()
                && self.nullary_index_case(*right).is_some()
            {
                let parameter = parameter.name.as_str(self.syntax);
                let needs = self.nominal_index_label(required)?;
                let given = self.nominal_index_label(supplied)?;
                return Some(format!(
                    "type mismatch: `{name}` requires `{parameter} = {needs}` but this value supplies `{given}`"
                ));
            }
            match (required, supplied) {
                (
                    CanonicalGenericArg::ConstU64(required),
                    CanonicalGenericArg::ConstU64(supplied),
                ) if required != supplied => {
                    let parameter = parameter.name.as_str(self.syntax);
                    return Some(format!(
                        "type mismatch: the parameter it is passed for requires `{name}` with `{parameter} = {required}` but this value supplies {supplied}"
                    ));
                }
                (
                    CanonicalGenericArg::ConstBool(required),
                    CanonicalGenericArg::ConstBool(supplied),
                ) if required != supplied => {
                    let parameter = parameter.name.as_str(self.syntax);
                    return Some(format!(
                        "type mismatch: the parameter it is passed for requires `{name}` with `{parameter} = {required}` but this value supplies {supplied}"
                    ));
                }
                (
                    CanonicalGenericArg::Witness(..)
                    | CanonicalGenericArg::ValueIndex
                    | CanonicalGenericArg::Raw(..)
                    | CanonicalGenericArg::ConstU64(..)
                    | CanonicalGenericArg::ConstBool(..)
                    | CanonicalGenericArg::GenericInstance { .. }
                    | CanonicalGenericArg::ConformanceValue { .. }
                    | CanonicalGenericArg::Reference { .. }
                    | CanonicalGenericArg::Slice(..),
                    CanonicalGenericArg::Witness(..)
                    | CanonicalGenericArg::ValueIndex
                    | CanonicalGenericArg::Raw(..)
                    | CanonicalGenericArg::ConstU64(..)
                    | CanonicalGenericArg::ConstBool(..)
                    | CanonicalGenericArg::GenericInstance { .. }
                    | CanonicalGenericArg::ConformanceValue { .. }
                    | CanonicalGenericArg::Reference { .. }
                    | CanonicalGenericArg::Slice(..),
                ) => {}
            }
        }
        None
    }

    pub(in super::super) fn materialize_data_record(
        &mut self,
        machine_id: MachineId,
        owner_symbol: u32,
        definition: &DataDefinition,
        type_args: &[u32],
        spec_type_arguments: &[u32],
        cache_type_id: Option<TypeId>,
    ) -> Checked<StructuralTypeId> {
        // A layout policy can arrive as a static symbol or as the corresponding
        // type-pool declaration. Use one nominal key for the same closed policy.
        let layout_storage = self
            .resolved
            .layout_storage_symbols
            .iter()
            .any(|symbol| symbol.raw() == owner_symbol);
        let normalized;
        let type_args = if layout_storage
            && let &[value, policy] = type_args
            && let Some(row) = TypeId::new(policy).and_then(|ty| self.typed.type_pool.row(ty))
            && matches!(
                row.kind,
                TypeKind::Data | TypeKind::GenericParam | TypeKind::GenericInstance
            )
            && (row.kind != TypeKind::GenericInstance || row.data_third == 0)
            && let Some(item) = self.item_for_symbol(row.data_first)
            && let Item::Conformance(declaration) = self.syntax.items.item(item)
            && declaration.type_parameters.is_empty()
            && let Some(symbol) = prepared_source::side_table::encode_spec_symbol(row.data_first)
        {
            normalized = [value, symbol];
            &normalized[..]
        } else {
            type_args
        };
        let (mut canonical_args, _) =
            self.canonicalize_generic_args(type_args, spec_type_arguments);
        // Two applications of the same plan can implement the same trait for
        // the same schema while assigning different physical tags. Key storage
        // by the policy declaration and its full argument list.
        if layout_storage
            && let &[_, policy] = type_args
            && let Some(row) = TypeId::new(policy).and_then(|ty| self.typed.type_pool.row(ty))
            && row.kind == TypeKind::GenericInstance
        {
            let arguments = self
                .typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third);
            let (args, _) = self.canonicalize_generic_args(arguments, spec_type_arguments);
            canonical_args[1] = CanonicalGenericArg::GenericInstance {
                owner_symbol: row.data_first,
                args: std::sync::Arc::from(args),
            };
        }
        // Value indices travel as erased witnesses. The names of the caller and
        // callee slots that carry them do not distinguish the storage layout.
        for (argument, parameter) in canonical_args.iter_mut().zip(
            self.syntax
                .items
                .type_parameters(definition.type_parameters),
        ) {
            if matches!(
                parameter.kind,
                syntax_trees::item::TypeParameterKind::Value { .. }
            ) {
                *argument = CanonicalGenericArg::ValueIndex;
            }
        }
        if !canonical_args.is_empty()
            && let Some(id) = self
                .data_instances
                .find_by_owner_args(owner_symbol, &canonical_args)
        {
            if let Some(type_id) = cache_type_id {
                self.bind_type_record(type_id, id);
            }
            return Ok(id);
        }
        // A field of T can use the same wrapper with an unrelated argument.
        // Only a return to the same unfinished layout closes a cycle.
        if self.active_layouts.contains(owner_symbol, &canonical_args) {
            let reason = if canonical_args.is_empty() {
                "recursive data declaration cannot be lowered to RecordType"
            } else {
                "recursive generic data declaration cannot be lowered to RecordType"
            };
            return Err(Unserved::Type(reason).at_machine(machine_id));
        }
        self.active_layouts.push(owner_symbol, canonical_args);
        let frame_parameters = if self.outer_spec_type_args.spans.is_empty() {
            self.active_machine_type_parameters
        } else {
            self.active_type_parameters
        };
        self.outer_spec_type_args
            .push(spec_type_arguments, frame_parameters);
        let result: Checked<_> = (|| {
            if let Some(quotient) = &definition.quotient {
                let carrier = self.type_reference_type(quotient.carrier).ok_or_else(|| {
                    Unserved::Type("missing quotient carrier").at_machine(machine_id)
                })?;
                let prev_active_tparams = self.active_type_parameters;
                if !definition.type_parameters.is_empty() {
                    self.active_type_parameters = Some(definition.type_parameters);
                }
                let lowered = self.lower_type(machine_id, carrier, type_args);
                self.active_type_parameters = prev_active_tparams;
                let Some(ValueType::Record(record, _, _)) = lowered? else {
                    return Err(
                        Unserved::Type("quotient requires a record carrier").at_machine(machine_id)
                    );
                };
                if let Some(type_id) = cache_type_id {
                    self.bind_type_record(type_id, record);
                }
                return Ok(record);
            }
            let record_id = self.declare_data_record(
                machine_id,
                owner_symbol,
                definition,
                type_args,
                spec_type_arguments,
            )?;
            if let Some(type_id) = cache_type_id {
                self.bind_type_record(type_id, record_id);
            }
            let data_requires = if self
                .resolved
                .layout_storage_symbols
                .iter()
                .any(|symbol| symbol.raw() == owner_symbol)
                && let Some(&value_raw) = type_args.first()
                && let Some(value_ty) = TypeId::new(value_raw)
                && let Some(value_row) = self.typed.type_pool.row(value_ty)
                && let Some(value_item) = self.item_for_symbol(value_row.data_first)
                && let syntax_trees::item::Item::Data(value_def) =
                    self.syntax.items.item(value_item)
            {
                let value_args: Vec<u32> = if value_row.kind == TypeKind::GenericInstance {
                    self.typed
                        .type_pool
                        .arguments_slice(value_row.data_second, value_row.data_third)
                        .to_vec()
                } else {
                    Vec::new()
                };
                super::super::contracts::lower_data_requires(
                    self,
                    machine_id,
                    record_id,
                    value_def,
                    &value_args,
                )?
            } else {
                super::super::contracts::lower_data_requires(
                    self, machine_id, record_id, definition, type_args,
                )?
            };
            if let Some(record_row) = self.records.get_mut(record_id) {
                record_row.requires = std::sync::Arc::from(data_requires);
            }
            Ok(record_id)
        })();
        self.outer_spec_type_args.pop();
        match result {
            Ok(record_id) => {
                self.active_layouts
                    .pop_into(&mut self.data_instances, Some(record_id));
                Ok(record_id)
            }
            Err(error) => {
                self.active_layouts.pop_into(&mut self.data_instances, None);
                Err(error)
            }
        }
    }

    pub(crate) fn materialize_trait_record(
        &mut self,
        machine_id: MachineId,
        owner_symbol: u32,
        trait_def: &syntax_trees::item::TraitDefinition,
        type_arguments: &[u32],
        cache_type_id: Option<TypeId>,
    ) -> Checked<StructuralTypeId> {
        let owner = SymbolId::new(owner_symbol)
            .ok_or_else(|| Unserved::Type("missing trait record owner").at_machine(machine_id))?;
        let base_name = trait_def.name.as_str(self.syntax).to_owned();
        let trait_name = if type_arguments.is_empty() {
            base_name
        } else {
            let formatted_args: Vec<String> = type_arguments
                .iter()
                .map(|&raw_arg| {
                    let (canonical, _) = self.canonicalize_generic_arg(raw_arg, &[], 0);
                    match canonical {
                        super::CanonicalGenericArg::ConstU64(value) => value.to_string(),
                        super::CanonicalGenericArg::ConstBool(flag) => flag.to_string(),
                        super::CanonicalGenericArg::Raw(raw) => format!("#{raw}"),
                        other => format!("{other:?}"),
                    }
                })
                .collect();
            format!("{base_name}<{}>", formatted_args.join(", "))
        };
        if let Some(&(existing_id, _, _)) =
            self.trait_records
                .iter()
                .find(|(_, existing_owner, existing_name)| {
                    *existing_owner == owner && existing_name.as_ref() == trait_name.as_str()
                })
        {
            if let Some(type_id) = cache_type_id {
                self.bind_type_record(type_id, existing_id);
            }
            return Ok(existing_id);
        }

        // Collect all machine signatures declared on this trait and its parent traits,
        // carrying each trait's concrete type arguments along inheritance edges.
        let mut collected_signatures: Vec<(
            String,
            StateSignatureHandle,
            Vec<u32>,
            Option<bool>,
            Option<bool>,
        )> = Vec::new();
        let mut collected_data_fields: Vec<(syntax_trees::item::DataField, Vec<u32>)> = Vec::new();
        let mut collected_requires: Vec<(syntax_trees::item::ProofFact, Vec<u32>)> = Vec::new();
        let mut collected_refinements: Vec<syntax_trees::item::TraitRefinementClause> = Vec::new();
        let mut visited_traits: Vec<(u32, Vec<u32>)> = Vec::new();
        let mut worklist: Vec<(syntax_trees::item::TraitDefinition, Vec<u32>)> =
            vec![(trait_def.clone(), type_arguments.to_vec())];
        while let Some((current_trait, current_args)) = worklist.pop() {
            let current_trait_name = current_trait.name.as_str(self.syntax).to_owned();
            for &sig_handle in self.syntax.items.state_signatures(current_trait.machines) {
                let state_signature = self.syntax.items.state_signature(sig_handle);
                let signature_name = state_signature.name.as_str(self.syntax);
                if let Some((_, _, _, blocks_override, suspends_override)) = collected_signatures
                    .iter_mut()
                    .find(|(existing_origin, existing, _, _, _)| {
                        self.syntax
                            .items
                            .state_signature(*existing)
                            .name
                            .as_str(self.syntax)
                            == signature_name
                            && (existing_origin == &current_trait_name
                                || existing_origin == &trait_name)
                    })
                {
                    if blocks_override.is_none() && state_signature.blocks {
                        *blocks_override = Some(true);
                    }
                    if suspends_override.is_none() && state_signature.suspends {
                        *suspends_override = Some(true);
                    }
                } else {
                    let blocks_explicit = (!state_signature.blocks_keyword_source_spans.is_empty()
                        || state_signature.blocks)
                        .then_some(state_signature.blocks);
                    let suspends_explicit =
                        (!state_signature.suspends_keyword_source_spans.is_empty()
                            || state_signature.suspends)
                            .then_some(state_signature.suspends);
                    collected_signatures.push((
                        current_trait_name.clone(),
                        sig_handle,
                        current_args.clone(),
                        blocks_explicit,
                        suspends_explicit,
                    ));
                }
            }
            for field in self.syntax.items.trait_fields(current_trait.fields) {
                let fname = field.name.as_str(self.syntax);
                if !collected_data_fields
                    .iter()
                    .any(|(existing, _)| existing.name.as_str(self.syntax) == fname)
                {
                    collected_data_fields.push((field.clone(), current_args.clone()));
                }
            }
            for fact in self.syntax.items.proof_facts(current_trait.requires_facts) {
                collected_requires.push((fact.clone(), current_args.clone()));
            }
            for clause in &current_trait.refinement_clauses {
                collected_refinements.push(clause.clone());
            }
            let parent_refs: Vec<TypeReferenceHandle> = self
                .syntax
                .type_references
                .type_reference_handles(current_trait.parents)
                .iter()
                .copied()
                .chain(current_trait.refines)
                .collect();
            for parent_ref in parent_refs.into_iter().rev() {
                let Some(parent_ty) = self.type_reference_type(parent_ref) else {
                    continue;
                };
                let Some(parent_row) = self.typed.type_pool.row(parent_ty) else {
                    continue;
                };
                let (parent_symbol, parent_arguments) = match parent_row.kind {
                    TypeKind::Data => (parent_row.data_first, Vec::new()),
                    TypeKind::GenericInstance => {
                        let raw_arguments = self
                            .typed
                            .type_pool
                            .arguments_slice(parent_row.data_second, parent_row.data_third);
                        let substituted_arguments: Vec<u32> = raw_arguments
                            .iter()
                            .map(|&raw_arg| {
                                if let Some(arg_ty) = TypeId::new(raw_arg)
                                    && let Some(arg_row) = self.typed.type_pool.row(arg_ty)
                                    && arg_row.kind == TypeKind::GenericParam
                                    && let Some(&concrete_raw) =
                                        current_args.get(arg_row.data_second as usize)
                                {
                                    concrete_raw
                                } else {
                                    raw_arg
                                }
                            })
                            .collect();
                        (parent_row.data_first, substituted_arguments)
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
                    | TypeKind::Machine
                    | TypeKind::MathematicalSort
                    | TypeKind::MathematicalInteger
                    | TypeKind::PolicyInteger
                    | TypeKind::ConstInteger
                    | TypeKind::ClassifiedScalar => continue,
                };
                if visited_traits
                    .iter()
                    .any(|(sym, args)| *sym == parent_symbol && args == &parent_arguments)
                {
                    continue;
                }
                visited_traits.push((parent_symbol, parent_arguments.clone()));
                if let Some(parent_item) = self.item_for_symbol(parent_symbol)
                    && let Item::Trait(parent_def) = self.syntax.items.item(parent_item).clone()
                {
                    worklist.push((parent_def, parent_arguments));
                }
            }
        }

        let mut fields =
            Vec::with_capacity(collected_signatures.len() + collected_data_fields.len());
        let mut field_names =
            Vec::with_capacity(collected_signatures.len() + collected_data_fields.len());
        let mut erased_fields = Vec::new();
        let short_name_counts: Vec<String> = collected_signatures
            .iter()
            .map(|(_, sig_handle, _, _, _)| {
                self.syntax
                    .items
                    .state_signature(*sig_handle)
                    .name
                    .as_str(self.syntax)
                    .to_owned()
            })
            .collect();

        for (origin_trait_name, sig_handle, sig_type_args, blocks_effective, suspends_effective) in
            collected_signatures
        {
            let state_signature = self.syntax.items.state_signature(sig_handle);
            let method_name = state_signature.name.as_str(self.syntax).to_owned();
            let ambiguous_short_name = short_name_counts
                .iter()
                .filter(|name| name.as_str() == method_name.as_str())
                .count()
                > 1;
            let field_key = if ambiguous_short_name {
                format!("{origin_trait_name}::{method_name}")
            } else {
                method_name.clone()
            };
            if !state_signature.type_parameters.is_empty() {
                return Err(Unserved::Type(
                    "generic trait machine field cannot be lowered to RecordType",
                )
                .at_machine(machine_id));
            }
            let parameter_handles: Vec<syntax_trees::item::StateParameterHandle> = self
                .syntax
                .items
                .state_parameters(state_signature.parameters)
                .to_vec();
            let mut parameters = Vec::with_capacity(parameter_handles.len());
            let mut borrowed = Vec::new();
            for parameter_handle in parameter_handles {
                let param = self.syntax.items.state_parameter(parameter_handle);
                if param.relevance == language_core::BindingRelevance::Erased {
                    continue;
                }
                let parameter_type_id =
                    self.type_reference_type(param.type_reference)
                        .ok_or_else(|| {
                            Unserved::Type("trait machine parameter missing TypeId")
                                .at_machine(machine_id)
                        })?;
                let carrier_type_id = self.parameter_carrier_type(parameter_type_id);
                if let Some(value_type) = self.lower_type_for_reference(
                    machine_id,
                    param.type_reference,
                    carrier_type_id,
                    &sig_type_args,
                )? {
                    let position = parameters.len();
                    if let Some((access, referent)) =
                        self.borrowed_parameter_info(parameter_type_id)
                    {
                        let home = if referent == BorrowedReferent::Slice {
                            None
                        } else {
                            match value_type {
                                ValueType::Scalar(scalar, qualification) => {
                                    if qualification.policy.is_some() {
                                        self.intern_scalar_element_record(scalar, qualification);
                                    }
                                    Some(self.scalar_home_identity(scalar, qualification))
                                }
                                ValueType::Record(..) => None,
                            }
                        };
                        borrowed.push(Borrowed {
                            position,
                            proof_fields: std::sync::Arc::from([]),
                            access,
                            referent,
                            regions: Regions::NONE,
                            home,
                        });
                    }
                    parameters.push(value_type);
                }
            }
            let result = if state_signature.return_type.is_valid() {
                let ret_type_id = self
                    .type_reference_type(state_signature.return_type)
                    .ok_or_else(|| {
                        Unserved::Type("trait machine return type missing TypeId")
                            .at_machine(machine_id)
                    })?;
                self.lower_type_for_reference(
                    machine_id,
                    state_signature.return_type,
                    ret_type_id,
                    &sig_type_args,
                )?
            } else {
                None
            };
            let reaches_span = self
                .syntax
                .items
                .state_signature(sig_handle)
                .service_reaches;
            let mut effective_blocks = blocks_effective.unwrap_or(state_signature.blocks);
            let mut effective_suspends = suspends_effective.unwrap_or(state_signature.suspends);
            let mut effective_reaches_span = reaches_span;
            for clause in collected_refinements.iter().rev() {
                let matches_method = clause
                    .requirement
                    .as_ref()
                    .is_none_or(|req| req.as_str(self.syntax) == method_name);
                if !matches_method {
                    continue;
                }
                if !clause.signature.blocks_keyword_source_spans.is_empty() {
                    effective_blocks = clause.signature.blocks;
                }
                if !clause.signature.suspends_keyword_source_spans.is_empty() {
                    effective_suspends = clause.signature.suspends;
                }
                if !clause
                    .signature
                    .service_reach_keyword_source_spans
                    .is_empty()
                {
                    effective_reaches_span = clause.signature.service_reaches;
                }
            }
            let reaches = if !effective_reaches_span.is_empty() {
                Ceiling::Authored(self.lower_service_reaches(effective_reaches_span))
            } else {
                Ceiling::Authored(Vec::new())
            };
            let mut contract_sig = Signature {
                operational: OperationalCeilings {
                    suspension: Some(effective_suspends),
                    blocking: Some(effective_blocks),
                    must_suspend: false,
                    must_block: false,
                    must_crash: false,
                },
                parameters: std::sync::Arc::from(parameters),
                erased: std::sync::Arc::from([]),
                borrowed: std::sync::Arc::from(borrowed),
                result,
                membership_requires: std::sync::Arc::from([]),
                membership_ensures: std::sync::Arc::from([]),
                termination_premises: std::sync::Arc::from([]),
                content_ensures: std::sync::Arc::from([]),
                requires: std::sync::Arc::from([]),
                ensures: std::sync::Arc::from([]),
                crashes: CrashCeiling::Authored(Vec::new()),
                reaches,
                invokes: Ceiling::Authored(Vec::new()),
                termination: if state_signature.terminates_guarantee {
                    Termination::Promised
                } else {
                    Termination::Silent
                },
                ranking: None,
            };
            let requires_origins = super::super::contracts::lower_state_signature_contracts(
                self,
                super::super::contracts::StateSignatureContractTarget {
                    signatures: None,
                    type_param_names: &[],
                    machine_id,
                    spec_type_args: &sig_type_args,
                    state_sig_handle: sig_handle,
                },
                &mut contract_sig,
                None,
            )?;
            let contract_id = self.intern_callable_contract(
                format!("{trait_name}::{method_name}"),
                contract_sig,
                requires_origins,
                Vec::new(),
            );
            let field_id = self.allocate_field_id();
            fields.push(RecordField {
                id: field_id,
                identity: std::sync::Arc::from(field_key.as_str()),
                value_type: ValueType::plain(ScalarType::Callable(contract_id)),
                byte_predicates: ByteSequencePredicateSet::EMPTY,
            });
            field_names.push(field_key);
        }

        for (field, field_arguments) in collected_data_fields {
            let field_name = field.name.as_str(self.syntax).to_owned();
            if field.relevance == language_core::BindingRelevance::Erased {
                let field_position = fields.len() + erased_fields.len();
                if field.mathematical_type.is_some() {
                    erased_fields.push(self.erased_evidence_field(
                        field_name,
                        None,
                        field_position,
                    ));
                } else {
                    erased_fields.push(self.erased_scalar_field(
                        machine_id,
                        field_name,
                        field.type_reference,
                        &field_arguments,
                        None,
                        field_position,
                    )?);
                }
                continue;
            }
            let field_type_id =
                self.type_reference_type(field.type_reference)
                    .ok_or_else(|| {
                        Unserved::Type("trait data field missing TypeId").at_machine(machine_id)
                    })?;
            let Some(value_type) = self.lower_type_for_reference(
                machine_id,
                field.type_reference,
                field_type_id,
                &field_arguments,
            )?
            else {
                continue;
            };
            let field_id = self.allocate_field_id();
            fields.push(RecordField {
                id: field_id,
                identity: std::sync::Arc::from(field_name.as_str()),
                value_type,
                byte_predicates: ByteSequencePredicateSet::EMPTY,
            });
            field_names.push(field_name);
        }

        let trait_name: std::sync::Arc<str> = std::sync::Arc::from(trait_name);
        let record_id = self.records.push(RecordType {
            declaration_identity: crate::body::RecordIdentity::Structural,
            multiplicity: StructuralMultiplicity::Unrestricted,
            cleanup: None,
            identity: trait_name.clone(),
            shape: StorageShape::Record(std::sync::Arc::from(fields)),
            requires: std::sync::Arc::from([]),
            authored_layout: None,
            has_erased_lifetimes: !trait_def.lifetime_parameters.is_empty(),
            erased: std::sync::Arc::from(erased_fields),
        });
        self.record_metadata.push(LoweredRecordMetadata {
            field_names: field_names.into_iter().map(std::sync::Arc::from).collect(),
            ..Default::default()
        });
        self.trait_records.push((record_id, owner, trait_name));
        if let Some(type_id) = cache_type_id {
            self.bind_type_record(type_id, record_id);
        }
        if !collected_requires.is_empty() {
            let lowered_requires = super::super::contracts::lower_record_requires_facts(
                self,
                machine_id,
                record_id,
                &collected_requires,
            )?;
            if !lowered_requires.is_empty()
                && let Some(record) = self.records.get_mut(record_id)
            {
                record.requires = std::sync::Arc::from(lowered_requires);
            }
        }
        Ok(record_id)
    }

    /// Regions of nested implementation arguments are independent of the
    /// enclosing record's storage and of its caller's other lifetime binders.
    pub(in super::super) fn implementation_regions(
        &self,
        reference: TypeReferenceHandle,
    ) -> Vec<std::sync::Arc<str>> {
        let mut regions = Vec::new();
        if reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } =
                self.syntax.type_references.type_reference(reference)
        {
            for &argument in self
                .syntax
                .type_references
                .type_reference_handles(*arguments)
            {
                if let Some(symbol) = self.resolved.type_symbol(self.dense_index, argument)
                    && let Some(handle) = self.item_for_symbol(symbol.raw())
                    && matches!(self.syntax.items.item(handle), Item::Conformance(_))
                {
                    Self::collect_type_reference_lifetimes(self.syntax, argument, &mut regions);
                }
            }
        }
        regions.into_iter().map(std::sync::Arc::from).collect()
    }

    pub(super) fn collect_type_reference_lifetimes<'syntax>(
        syntax: &'syntax SyntaxTrees,
        reference: TypeReferenceHandle,
        out: &mut Vec<&'syntax str>,
    ) {
        match syntax.type_references.type_reference(reference) {
            syntax_trees::types::TypeReferenceNode::Reference {
                referee, lifetime, ..
            } => {
                if let Some(lt) = lifetime {
                    out.push(lt.as_str(syntax));
                }
                Self::collect_type_reference_lifetimes(syntax, *referee, out);
            }
            syntax_trees::types::TypeReferenceNode::Constrained { base_type, .. } => {
                Self::collect_type_reference_lifetimes(syntax, *base_type, out);
            }
            syntax_trees::types::TypeReferenceNode::FixedArray { element_type, .. }
            | syntax_trees::types::TypeReferenceNode::Slice { element_type } => {
                Self::collect_type_reference_lifetimes(syntax, *element_type, out);
            }
            syntax_trees::types::TypeReferenceNode::Generic {
                lifetime_arguments,
                arguments,
                ..
            } => {
                for lt in lifetime_arguments {
                    out.push(lt.as_str(syntax));
                }
                for &arg in syntax.type_references.type_reference_handles(*arguments) {
                    Self::collect_type_reference_lifetimes(syntax, arg, out);
                }
            }
            syntax_trees::types::TypeReferenceNode::StaticSelection(path)
            | syntax_trees::types::TypeReferenceNode::ConstructorCarrier(path) => {
                if let Some(app) = path.application.as_deref() {
                    for lt in app.lifetime_arguments.iter() {
                        out.push(lt.as_str(syntax));
                    }
                    for arg in app.arguments.iter() {
                        if arg.type_reference != TypeReferenceHandle::default() {
                            Self::collect_type_reference_lifetimes(syntax, arg.type_reference, out);
                        }
                    }
                }
            }
            syntax_trees::types::TypeReferenceNode::Callable { .. }
            | syntax_trees::types::TypeReferenceNode::ConstExpression(_)
            | syntax_trees::types::TypeReferenceNode::Named(_)
            | syntax_trees::types::TypeReferenceNode::SomeOpening(_)
            | syntax_trees::types::TypeReferenceNode::Unit => {}
        }
    }

    // A run owns its elements outside its inline storage and count fields.
    // Keep their lenders in the run's erased lifetime slot so the ordinary
    // boundary lifetime relation transfers them on initialization and move-out.
    #[inline(never)]
    fn element_arg_retains_borrowed_storage(
        &mut self,
        machine_id: MachineId,
        type_arguments: &[u32],
        spec_type_arguments: &[u32],
        element_index: usize,
    ) -> Checked<bool> {
        let missing = || {
            Unserved::Type("custody carrier has no resolved element type").at_machine(machine_id)
        };
        let Some(&element) = type_arguments.get(element_index) else {
            return Err(missing());
        };
        let element = self
            .lower_type(
                machine_id,
                TypeId::new(element).ok_or_else(missing)?,
                spec_type_arguments,
            )?
            .ok_or_else(missing)?;
        let mut pending = vec![element];
        let mut visited = arena::IdSet::new();
        while let Some(value) = pending.pop() {
            let record = match value {
                ValueType::Scalar(..) => continue,
                ValueType::Record(record, ..) => record,
            };
            if !visited.insert(record) {
                continue;
            }
            let declaration = self.records.get(record).ok_or_else(missing)?;
            if declaration.has_erased_lifetimes {
                return Ok(true);
            }
            match &declaration.shape {
                StorageShape::Reference { .. }
                | StorageShape::ElementView { .. }
                | StorageShape::BorrowingOpaque { .. } => return Ok(true),
                StorageShape::ByteSequence(carrier) => {
                    if carrier.is_borrowed() {
                        return Ok(true);
                    }
                }
                StorageShape::Record(fields) => {
                    pending.extend(fields.iter().map(|field| field.value_type))
                }
                StorageShape::Sum(cases) => pending.extend(
                    cases
                        .iter()
                        .flat_map(|case| case.fields.iter())
                        .map(|field| field.value_type),
                ),
                StorageShape::FixedArray {
                    element,
                    qualification,
                    length,
                } => {
                    if length.literal() != Some(0) {
                        pending.push(ValueType::Record(
                            *element,
                            *qualification,
                            crate::body::Regions::NONE,
                        ));
                    }
                }
                StorageShape::Opaque
                | StorageShape::PrimitiveScalar { .. }
                | StorageShape::AtomicCell(..) => {}
            }
        }
        Ok(false)
    }

    pub(super) fn data_has_erased_lifetimes(&self, definition: &DataDefinition) -> bool {
        if definition.lifetime_parameters.is_empty() {
            return false;
        }
        let mut used_lifetimes = Vec::new();
        for member in self.syntax.items.data_members(definition.members) {
            match member {
                DataMember::Field(field) => {
                    if field.relevance != language_core::BindingRelevance::Erased {
                        Self::collect_type_reference_lifetimes(
                            self.syntax,
                            field.type_reference,
                            &mut used_lifetimes,
                        );
                    }
                }
                DataMember::Variant(variant) => {
                    for field in self.syntax.items.data_payload_fields(variant.payload) {
                        if field.relevance != language_core::BindingRelevance::Erased {
                            Self::collect_type_reference_lifetimes(
                                self.syntax,
                                field.type_reference,
                                &mut used_lifetimes,
                            );
                        }
                    }
                }
                syntax_trees::item::DataMember::Retired { .. } => {}
            }
        }
        definition.lifetime_parameters.iter().any(|param| {
            let name = param.as_str(self.syntax);
            !used_lifetimes.contains(&name)
        })
    }

    pub(super) fn erased_evidence_field(
        &mut self,
        identity: String,
        case: Option<usize>,
        position: usize,
    ) -> crate::body::ErasedField {
        crate::body::ErasedField {
            id: self.allocate_field_id(),
            type_identity: std::sync::Arc::from(format!("evidence:{identity}")),
            identity: std::sync::Arc::from(identity),
            value_type: ValueType::plain(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
            evidence: true,
            value_parameter: None,
            case,
            position,
        }
    }

    #[inline(never)]
    pub(super) fn erased_scalar_field(
        &mut self,
        machine_id: MachineId,
        identity: String,
        reference: TypeReferenceHandle,
        type_arguments: &[u32],
        case: Option<usize>,
        position: usize,
    ) -> Checked<crate::body::ErasedField> {
        let unsupported = || {
            Unserved::Type("erased field requires a plain scalar carrier").at_machine(machine_id)
        };
        let type_id = self
            .type_reference_type(reference)
            .ok_or_else(unsupported)?;
        let value_type = self
            .lower_type_for_reference(machine_id, reference, type_id, type_arguments)?
            .ok_or_else(unsupported)?;
        if !matches!(
            value_type,
            ValueType::Scalar(
                ScalarType::Integer(_) | ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_),
                Qualification::NONE
            )
        ) {
            return Err(unsupported());
        }
        Ok(crate::body::ErasedField {
            id: self.allocate_field_id(),
            identity: std::sync::Arc::from(identity),
            type_identity: super::super::scalar_identity(value_type).ok_or_else(unsupported)?,
            value_type,
            evidence: false,
            value_parameter: None,
            case,
            position,
        })
    }

    #[inline(never)]
    pub(super) fn lower_opaque_data_shape(
        &mut self,
        machine_id: MachineId,
        owner_symbol: u32,
        type_arguments: &[u32],
        _erased: &mut Vec<crate::body::ErasedField>,
        selected_carrier: &mut Option<(
            StructuralTypeId,
            application_identity::opaque_representations::SelectedOpaqueApplication,
        )>,
    ) -> Checked<(StorageShape, Vec<String>, Vec<String>, CaseFieldNames)> {
        let Some(selection) = type_arguments
            .is_empty()
            .then(|| {
                self.target
                    .opaque_representations
                    .iter()
                    .find(|row| row.opaque_symbol_id == owner_symbol)
            })
            .flatten()
            .cloned()
        else {
            return Ok((
                StorageShape::Opaque,
                Vec::new(),
                Vec::new(),
                CaseFieldNames::new(),
            ));
        };
        let carrier_reference = selection.carrier_type_reference;
        let carrier_type_id = self.type_reference_type(carrier_reference).ok_or_else(|| {
            Unserved::Type("opaque carrier missing TypeId in TypedSideTable").at_machine(machine_id)
        })?;
        let carrier_id = match self.lower_type_for_reference(
            machine_id,
            carrier_reference,
            carrier_type_id,
            &[],
        )? {
            Some(ValueType::Record(record, ..)) => record,
            _ => {
                return Err(Unserved::Type(
                    "opaque carrier did not lower to a structural storage type",
                )
                .at_machine(machine_id));
            }
        };
        // Keep `StorageShape::Opaque` during body lowering so guest operations
        // never project or split into carrier fields. The physical carrier shape
        // is attached to `TerminalModule` after `lower_side_table_program`.
        *selected_carrier = Some((carrier_id, selection.application));
        Ok((
            StorageShape::Opaque,
            Vec::new(),
            Vec::new(),
            CaseFieldNames::new(),
        ))
    }

    pub(crate) fn is_erased_structural_record(&self, record_id: StructuralTypeId) -> bool {
        if let Some(owner) = self
            .record_metadata_for(record_id)
            .and_then(|metadata| metadata.owner)
            .and_then(|symbol| self.item_for_symbol(symbol.raw()))
            && let syntax_trees::item::Item::Data(definition) = self.syntax.items.item(owner)
            && definition.properties.erased
        {
            return true;
        }
        self.records.get(record_id).is_some_and(
            |record| matches!(&record.shape, StorageShape::Record(fields) if fields.is_empty()),
        )
    }

    #[inline(never)]
    pub(super) fn lower_data_shape(
        &mut self,
        machine_id: MachineId,
        definition: &DataDefinition,
        type_arguments: &[u32],
        erased: &mut Vec<crate::body::ErasedField>,
        erased_structural: &mut Vec<semantic_vocabulary::StructuralFieldId>,
    ) -> Checked<(StorageShape, Vec<String>, Vec<String>, CaseFieldNames)> {
        let members = self.syntax.items.data_members(definition.members);
        let has_variants = members
            .iter()
            .any(|member| matches!(member, DataMember::Variant(_)));
        if has_variants {
            self.lower_sum_data_shape(
                machine_id,
                definition,
                type_arguments,
                erased,
                erased_structural,
            )
        } else {
            self.lower_record_data_shape(
                machine_id,
                definition,
                type_arguments,
                erased,
                erased_structural,
            )
        }
    }

    #[inline(never)]
    fn lower_sum_data_shape(
        &mut self,
        machine_id: MachineId,
        definition: &DataDefinition,
        type_arguments: &[u32],
        erased: &mut Vec<crate::body::ErasedField>,
        erased_structural: &mut Vec<semantic_vocabulary::StructuralFieldId>,
    ) -> Checked<(StorageShape, Vec<String>, Vec<String>, CaseFieldNames)> {
        let members = self.syntax.items.data_members(definition.members);
        let mut cases = Vec::new();
        let mut case_names = Vec::new();
        let mut case_field_names = CaseFieldNames::new();

        for member in members {
            let DataMember::Variant(variant) = member else {
                continue;
            };
            let case_id = self.allocate_case_id();
            let case_name = variant.name.as_str(self.syntax).to_owned();
            let mut payload_fields = Vec::new();

            for (position, field) in self
                .syntax
                .items
                .data_payload_fields(variant.payload)
                .iter()
                .enumerate()
            {
                if field.relevance == language_core::BindingRelevance::Erased {
                    if let Some(field_type_id) = self.type_reference_type(field.type_reference)
                        && let Some(lowered_value) = self.lower_type_for_reference(
                            machine_id,
                            field.type_reference,
                            field_type_id,
                            type_arguments,
                        )?
                        && let ValueType::Record(inner_record, ..) = lowered_value
                        && self.is_erased_structural_record(inner_record)
                    {
                        let effective_field_type =
                            self.substitute_generic_field_type(field_type_id, type_arguments);
                        let value_type = self.stored_field_type(
                            machine_id,
                            field.type_reference,
                            effective_field_type,
                            lowered_value,
                        )?;
                        let field_id = self.allocate_field_id();
                        let field_name = field.name.as_str(self.syntax).to_owned();
                        erased_structural.push(field_id);
                        case_field_names.push_field(field_name.clone());
                        payload_fields.push(RecordField {
                            id: field_id,
                            identity: std::sync::Arc::from(field_name),
                            value_type,
                            byte_predicates: ByteSequencePredicateSet::EMPTY,
                        });
                        continue;
                    }
                    erased.push(self.erased_scalar_field(
                        machine_id,
                        field.name.as_str(self.syntax).to_owned(),
                        field.type_reference,
                        type_arguments,
                        Some(cases.len()),
                        position,
                    )?);
                    continue;
                }
                let field_type_id =
                    self.type_reference_type(field.type_reference)
                        .ok_or_else(|| {
                            Unserved::Type("sum variant field missing TypeId in TypedSideTable")
                                .at_machine(machine_id)
                        })?;
                let lowered_value = self
                    .lower_type_for_reference(
                        machine_id,
                        field.type_reference,
                        field_type_id,
                        type_arguments,
                    )?
                    .ok_or_else(|| {
                        Unserved::Type("unit payload field in sum variant").at_machine(machine_id)
                    })?;
                let effective_field_type =
                    self.substitute_generic_field_type(field_type_id, type_arguments);
                let value_type = self.stored_field_type(
                    machine_id,
                    field.type_reference,
                    effective_field_type,
                    lowered_value,
                )?;
                let field_id = self.allocate_field_id();
                let field_name = field.name.as_str(self.syntax).to_owned();
                case_field_names.push_field(field_name.clone());
                payload_fields.push(RecordField {
                    id: field_id,
                    identity: std::sync::Arc::from(field_name),
                    value_type,
                    byte_predicates: ByteSequencePredicateSet::EMPTY,
                });
            }

            case_names.push(case_name.clone());
            case_field_names.finish_case();
            cases.push(CaseType {
                id: case_id,
                identity: std::sync::Arc::from(case_name),
                fields: std::sync::Arc::from(payload_fields),
            });
        }

        Ok((
            StorageShape::Sum(std::sync::Arc::from(cases)),
            Vec::new(),
            case_names,
            case_field_names,
        ))
    }

    #[inline(never)]
    fn lower_record_data_shape(
        &mut self,
        machine_id: MachineId,
        definition: &DataDefinition,
        type_arguments: &[u32],
        erased: &mut Vec<crate::body::ErasedField>,
        erased_structural: &mut Vec<semantic_vocabulary::StructuralFieldId>,
    ) -> Checked<(StorageShape, Vec<String>, Vec<String>, CaseFieldNames)> {
        let members = self.syntax.items.data_members(definition.members);
        let mut fields = Vec::new();
        let mut field_names = Vec::new();

        for member in members {
            let DataMember::Field(field) = member else {
                continue;
            };
            if field.relevance == language_core::BindingRelevance::Erased {
                let field_name = field.name.as_str(self.syntax).to_owned();
                let field_position = fields.len() + erased.len();
                if field.mathematical_type.is_some() {
                    erased.push(self.erased_evidence_field(field_name, None, field_position));
                    continue;
                }
                if let Some(field_type_id) = self.type_reference_type(field.type_reference)
                    && let Some(lowered_value) = self.lower_type_for_reference(
                        machine_id,
                        field.type_reference,
                        field_type_id,
                        type_arguments,
                    )?
                    && let ValueType::Record(inner_record, ..) = lowered_value
                    && self.is_erased_structural_record(inner_record)
                {
                    let effective_field_type =
                        self.substitute_generic_field_type(field_type_id, type_arguments);
                    let value_type = self.stored_field_type(
                        machine_id,
                        field.type_reference,
                        effective_field_type,
                        lowered_value,
                    )?;
                    let field_id = self.allocate_field_id();
                    erased_structural.push(field_id);
                    field_names.push(field_name.clone());
                    fields.push(RecordField {
                        id: field_id,
                        identity: std::sync::Arc::from(field_name),
                        value_type,
                        byte_predicates: ByteSequencePredicateSet::EMPTY,
                    });
                    continue;
                }
                erased.push(self.erased_scalar_field(
                    machine_id,
                    field_name,
                    field.type_reference,
                    type_arguments,
                    None,
                    field_position,
                )?);
                continue;
            }
            let field_type_id =
                self.type_reference_type(field.type_reference)
                    .ok_or_else(|| {
                        Unserved::Type("record field missing TypeId in TypedSideTable")
                            .at_machine(machine_id)
                    })?;
            let lowered_value = self
                .lower_type_for_reference(
                    machine_id,
                    field.type_reference,
                    field_type_id,
                    type_arguments,
                )?
                .ok_or_else(|| {
                    Unserved::Type("unit field in data record").at_machine(machine_id)
                })?;
            let effective_field_type =
                self.substitute_generic_field_type(field_type_id, type_arguments);
            let value_type = self.stored_field_type(
                machine_id,
                field.type_reference,
                effective_field_type,
                lowered_value,
            )?;
            let field_id = self.allocate_field_id();
            let field_name = field.name.as_str(self.syntax).to_owned();
            field_names.push(field_name.clone());
            fields.push(RecordField {
                id: field_id,
                identity: std::sync::Arc::from(field_name),
                value_type,
                byte_predicates: ByteSequencePredicateSet::EMPTY,
            });
        }

        Ok((
            StorageShape::Record(std::sync::Arc::from(fields)),
            field_names,
            Vec::new(),
            CaseFieldNames::new(),
        ))
    }

    pub(super) fn substitute_generic_field_type(
        &self,
        field_type_id: TypeId,
        type_arguments: &[u32],
    ) -> TypeId {
        let spec_type_arguments = self
            .outer_spec_type_args
            .spans
            .last()
            .map(|&span| self.outer_spec_type_args.slice(span))
            .unwrap_or(&[]);
        let mut current = field_type_id;
        if let Some(row) = self.typed.type_pool.row(current)
            && row.kind == TypeKind::GenericParam
            && let Some(substituted) = type_arguments
                .get(row.data_second as usize)
                .copied()
                .and_then(TypeId::new)
        {
            current = substituted;
        }
        if let Some(row) = self.typed.type_pool.row(current)
            && row.kind == TypeKind::GenericParam
            && let Some(substituted) = spec_type_arguments
                .get(row.data_second as usize)
                .copied()
                .and_then(TypeId::new)
        {
            current = substituted;
        }
        current
    }

    pub(crate) fn stored_field_type(
        &mut self,
        machine: MachineId,
        reference: TypeReferenceHandle,
        field_type: TypeId,
        lowered: ValueType,
    ) -> Checked<ValueType> {
        if matches!(lowered, ValueType::Scalar(ScalarType::UnsizedBoolean, _)) {
            return Err(Unserved::Type(
                "stored field cannot use unsized `bool` (no observable storage layout); use an explicit sized Boolean such as `bool8` or `bool1`",
            )
            .at_machine(machine));
        }
        // A projected field needs its own persistent byte contract. A
        // standalone cast instead carries its predicate on the arrival edge.
        if let ValueType::Record(carrier, mut qualification, regions) = lowered
            && reference.is_valid()
            && self.typed.type_pool.kind(field_type) == Some(TypeKind::Array)
            && let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } =
                *self.syntax.type_references.type_reference(reference)
        {
            for ordinal in 0..constraints.len() {
                if let Some(domain) = self
                    .constraint_definition(reference, ordinal)
                    .and_then(|definition| super::super::access::domain_symbol(self, definition))
                    .and_then(SymbolId::new)
                    && let Some(predicate) = self.whole_byte_predicate(machine, domain)?
                    && let Some(instance) = self.structural_instance(
                        machine,
                        carrier,
                        domain,
                        arena::HandleSpan::empty(),
                        &[],
                        crate::qualifications::NominalPredicate::Bytes(predicate),
                    )?
                    && !qualification.domains.contains(instance)
                {
                    qualification.domains =
                        qualification.domains.with(instance).ok_or_else(|| {
                            Unserved::Type("invalid byte domain set").at_machine(machine)
                        })?;
                }
            }
            return Ok(ValueType::Record(carrier, qualification, regions));
        }
        // A foreign mutable loan can replace the stored value. Keep the
        // scalar predicate on the leaf so a fresh read has the same contract
        // even when the original construction no longer reaches it.
        if let ValueType::Scalar(scalar, Qualification::NONE) = lowered
            && reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } =
                *self.syntax.type_references.type_reference(reference)
            && !constraints.is_empty()
            && (0..constraints.len()).all(|ordinal| {
                self.constraint_definition(reference, ordinal)
                    .is_some_and(|definition| {
                        let has_concrete_const_arguments = definition.type_parameters.is_empty()
                            || (self
                                .syntax
                                .items
                                .type_parameters(definition.type_parameters)
                                .iter()
                                .all(|param| {
                                    matches!(
                                        param.kind,
                                        syntax_trees::item::TypeParameterKind::Const { .. }
                                    )
                                })
                                && self
                                    .syntax
                                    .type_references
                                    .constraints(constraints)
                                    .get(ordinal)
                                    .is_some_and(|constraint| {
                                        self.literal_arguments(constraint.arguments).is_some()
                                    }));
                        !definition.facts.is_empty()
                            && has_concrete_const_arguments
                            && definition.access_policy.is_none()
                            && definition.alias.is_none()
                    })
            })
        {
            return self
                .resident_qualification(machine, scalar, reference, &[])
                .map(|qualification| ValueType::Scalar(scalar, qualification));
        }
        let Some(access) = self.reference_access(field_type) else {
            return Ok(lowered);
        };
        if let ValueType::Record(existing, _, _) = lowered
            && matches!(
                self.records.get(existing).map(|row| &row.shape),
                Some(StorageShape::Reference { .. })
            )
        {
            return Ok(lowered);
        }
        // The type pool groups both exclusive modes together. Keep the
        // declared permission when materializing a reference descriptor.
        let access = match self.syntax.type_references.type_reference(reference) {
            syntax_trees::types::TypeReferenceNode::Reference { access, .. } => *access,
            _ => access,
        };
        let descriptor = self.intern_reference_record(
            machine,
            lowered,
            crate::lower::places::borrowed_access(access),
        )?;
        let qualification = lowered.qualification();
        let regions = match lowered {
            ValueType::Record(_, _, regions) => regions,
            _ => Default::default(),
        };
        Ok(ValueType::Record(descriptor, qualification, regions))
    }

    /// Returns reference access if `type_id` is a `TypeKind::Reference` (and not a slice
    /// view whose access is carried directly on `StorageShape::ByteSequence`/`ElementView`).
    pub(crate) fn reference_access(
        &self,
        type_id: TypeId,
    ) -> Option<language_core::ReferenceAccess> {
        let row = self.typed.type_pool.row(type_id)?;
        if row.kind != TypeKind::Reference {
            return None;
        }
        if let Some(inner_type_id) = TypeId::new(row.data_first)
            && let Some(inner_row) = self.typed.type_pool.row(inner_type_id)
            && inner_row.kind == TypeKind::Slice
        {
            return None;
        }
        if row.data_second == typed_trees::side_table::REFERENCE_ACCESS_MUTABLE {
            Some(language_core::ReferenceAccess::Mutable)
        } else {
            Some(language_core::ReferenceAccess::Shared)
        }
    }

    /// Returns reference access if `type_id` is a `TypeKind::Reference` to a `TypeKind::Slice`.
    pub(crate) fn slice_reference_access(
        &self,
        type_id: TypeId,
    ) -> Option<language_core::ReferenceAccess> {
        let row = self.typed.type_pool.row(type_id)?;
        if row.kind != TypeKind::Reference {
            return None;
        }
        let inner_type_id = TypeId::new(row.data_first)?;
        let inner_row = self.typed.type_pool.row(inner_type_id)?;
        if inner_row.kind != TypeKind::Slice {
            return None;
        }
        if row.data_second == typed_trees::side_table::REFERENCE_ACCESS_MUTABLE {
            Some(language_core::ReferenceAccess::Mutable)
        } else {
            Some(language_core::ReferenceAccess::Shared)
        }
    }

    // For `@mutable [T]` parameters we lower the inner `[T]` slice carrier so the
    // slice view record holds the access while `BorrowedReferent::Slice` tracks the loan.
    pub(crate) fn parameter_carrier_type(&self, concrete_type_id: TypeId) -> TypeId {
        if self.slice_reference_access(concrete_type_id)
            == Some(language_core::ReferenceAccess::Mutable)
            && let Some(ref_row) = self.typed.type_pool.row(concrete_type_id)
            && let Some(inner_slice_id) = TypeId::new(ref_row.data_first)
        {
            inner_slice_id
        } else {
            concrete_type_id
        }
    }

    pub(crate) fn borrowed_parameter_info(
        &self,
        type_id: TypeId,
    ) -> Option<(language_core::ReferenceAccess, BorrowedReferent)> {
        self.reference_access(type_id)
            .map(|access| (access, BorrowedReferent::Value))
            .or_else(|| {
                self.slice_reference_access(type_id)
                    .map(|access| (access, BorrowedReferent::Slice))
            })
    }
}

impl SideTableContext<'_> {
    /// Follow the application arguments retained when each nominal record was
    /// materialized. Only the package's own existential parameters can bind.
    pub(in super::super) fn package_witnesses(
        &self,
        formal: StructuralTypeId,
        actual: StructuralTypeId,
        binders: &[StructuralTypeId],
    ) -> Option<Vec<(usize, ValueType)>> {
        let mut matches = Vec::new();
        let (Some((owner, parameters)), Some((supplied_owner, arguments))) = (
            self.data_instances.find_by_record(formal),
            self.data_instances.find_by_record(actual),
        ) else {
            return Some(matches);
        };
        if owner != supplied_owner || parameters.len() != arguments.len() {
            return Some(matches);
        }
        let mut pending: Vec<_> = parameters.iter().zip(arguments).collect();
        while let Some((parameter, argument)) = pending.pop() {
            use CanonicalGenericArg as Argument;
            match (parameter, argument) {
                (Argument::Witness(witness), supplied) => {
                    let Some(index) = binders.iter().position(|binder| binder == witness) else {
                        continue;
                    };
                    let value = match supplied {
                        Argument::Witness(record) => ValueType::record(*record),
                        Argument::Raw(actual) => {
                            let ty = TypeId::new(*actual)?;
                            if let Some(scalar) = self.domain_scalar(ty) {
                                ValueType::plain(scalar)
                            } else {
                                let row = self.typed.type_pool.row(ty)?;
                                let record = match row.kind {
                                    TypeKind::Data => self.record_for_symbol(row.data_first),
                                    TypeKind::GenericParam => self.some_witness_for_owner_param(
                                        row.data_first,
                                        row.data_second as usize,
                                    ),
                                    _ => self.record_for_type(ty),
                                }?;
                                ValueType::record(record)
                            }
                        }
                        Argument::GenericInstance { owner_symbol, args } => ValueType::record(
                            self.data_instances
                                .find_by_owner_args(*owner_symbol, args)?,
                        ),
                        _ => return None,
                    };
                    matches.push((index, value));
                }
                (
                    Argument::GenericInstance { owner_symbol, args },
                    Argument::GenericInstance {
                        owner_symbol: other,
                        args: supplied,
                    },
                ) if owner_symbol == other && args.len() == supplied.len() => {
                    pending.extend(args.iter().zip(supplied.iter()))
                }
                (
                    Argument::Reference { access, inner },
                    Argument::Reference {
                        access: other,
                        inner: supplied,
                    },
                ) if access == other => pending.push((inner, supplied)),
                (Argument::Slice(inner), Argument::Slice(supplied)) => {
                    pending.push((inner, supplied))
                }
                (expected, actual) if expected == actual => continue,
                _ => return None,
            }
        }
        Some(matches)
    }
}

#[test]
fn nested_package_witness_uses_the_supplied_integer_type() {
    use source_text::SourceId;
    let syntax = SyntaxTrees::new(SourceId(1));
    let dense = syntax.dense_index();
    let resolved = ResolvedSideTable::from_dense_index(&dense);
    let mut typed = TypedSideTable::from_counts(Default::default());
    let integer = typed.type_pool.intern(TypeKind::Int, 1, 33, 0);
    let prepared = PreparedSideTable::new();
    let mut context = SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
    let witness = StructuralTypeId::new(1).unwrap();
    let formal = StructuralTypeId::new(2).unwrap();
    let actual = StructuralTypeId::new(3).unwrap();
    let nested = |argument| CanonicalGenericArg::GenericInstance {
        owner_symbol: 2,
        args: std::sync::Arc::from([argument]),
    };
    context
        .data_instances
        .push(1, [nested(CanonicalGenericArg::Witness(witness))], formal);
    context
        .data_instances
        .push(1, [nested(CanonicalGenericArg::Raw(integer.raw()))], actual);
    let scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 33).unwrap());
    assert_eq!(
        context.package_witnesses(formal, actual, &[witness]),
        Some(vec![(0, ValueType::plain(scalar))])
    );
    assert_eq!(
        context.package_witnesses(formal, actual, &[actual]),
        Some(Vec::new())
    );
}
