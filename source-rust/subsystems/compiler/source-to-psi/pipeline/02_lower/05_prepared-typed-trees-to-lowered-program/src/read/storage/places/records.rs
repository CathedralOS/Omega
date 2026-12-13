use super::members::foreign;
use super::*;

impl Program<'_> {
    /// Inserts a structural type and its source metadata under the same ID.
    pub(in crate::read) fn push_record_row(
        &mut self,
        record: RecordType,
        source: RecordSource,
    ) -> StructuralTypeId {
        let identity_key = record.identity.clone();
        let synthetic_primitive = match &record.shape {
            StorageShape::PrimitiveScalar {
                scalar_type,
                qualification,
            } => Some((*scalar_type, *qualification)),
            _ => None,
        };
        let synthetic_bytes = if !source.declaration.is_valid() {
            match &record.shape {
                StorageShape::ByteSequence(carrier) => Some(*carrier),
                _ => None,
            }
        } else {
            None
        };
        let synthetic_element_view = match &record.shape {
            StorageShape::ElementView {
                element,
                qualification,
                access,
            } => Some((*element, *qualification, *access)),
            _ => None,
        };
        let synthetic_fixed_array = match &record.shape {
            StorageShape::FixedArray {
                element,
                qualification,
                length,
            } => Some((*element, *qualification, *length)),
            _ => None,
        };
        let id = self.records.push(record);
        self.records_by_identity
            .entry(identity_key)
            .or_default()
            .push(id);
        if let Some((scalar_type, qualification)) = synthetic_primitive {
            self.primitive_scalar_records
                .push((scalar_type, qualification, id));
        }
        if let Some(carrier) = synthetic_bytes {
            self.byte_sequence_records.push((carrier, id));
        }
        if let Some((element, qualification, access)) = synthetic_element_view {
            self.element_view_records
                .push((element, qualification, access, id));
        }
        if let Some((element, qualification, length)) = synthetic_fixed_array {
            self.fixed_array_records
                .push((element, qualification, length, id));
        }
        if source.declaration.is_valid() {
            let decl_index = source.declaration.arena_index() as usize;
            self.records_by_declaration
                .entry(decl_index)
                .or_default()
                .push(id);
            let identity = source
                .application
                .as_ref()
                .map(|applied| applied.storage_type_identity(self.typed));
            self.record_applications
                .entry((decl_index, identity))
                .or_default()
                .push(id);
        }
        self.record_sources.push(source);
        id
    }

    /// Returns the storage row for `record`, reporting missing rows under `machine`.
    pub(in crate::read) fn record_type(
        &self,
        machine: MachineId,
        record: StructuralTypeId,
    ) -> Checked<&crate::body::RecordType> {
        self.records
            .get(record)
            .ok_or_else(|| missing_record(machine))
    }

    /// Returns the source declaration and application stored alongside `record`.
    pub(in crate::read) fn record_source(
        &self,
        machine: MachineId,
        record: StructuralTypeId,
    ) -> Checked<&RecordSource> {
        self.record_sources
            .get(record)
            .ok_or_else(|| missing_record(machine))
    }

    /// Resolves a `Named` symbol to its `DataDefinition`, if one exists in the typed trees.
    pub(in crate::read) fn data_declaration(
        &self,
        symbol: SymbolHandle,
    ) -> Option<&DataDefinition> {
        if !symbol.is_valid()
            || !matches!(
                self.typed.symbols.get(symbol).kind,
                SymbolKind::Data | SymbolKind::Trait
            )
        {
            return None;
        }
        self.typed.data_definition_by_symbol(symbol)
    }

    /// Reads a bare declaration without explicit type args (generics use their saved application).
    pub(in crate::read) fn record(
        &mut self,
        id: MachineId,
        symbol: SymbolHandle,
    ) -> Checked<ValueType> {
        let typed = self.typed;
        let data = typed
            .unique_data_definition_by_symbol(symbol)
            .ok_or_else(|| foreign(id, "nominal type without a unique declaration"))?;
        if let Some(reference) = data.generic_instance {
            return self.record_at(id, reference);
        }
        // Bare declarations use their own lifetime parameters as elided regions.
        let elided = self.elided_regions(id, data.symbol)?;
        let regions = self.intern_regions(elided);
        self.record_definition(id, data, None)
            .map(|value_type| with_regions(value_type, regions))
    }

    pub(in crate::read) fn record_at(
        &mut self,
        id: MachineId,
        reference: crate::source_state::types::TypeReferenceHandle,
    ) -> Checked<ValueType> {
        let typed = self.typed;
        let semantic = self.semantic_reference(reference, id)?;
        // Read the underlying semantic record first so its identity and fields exist.
        if semantic != reference {
            self.record_at(id, semantic)?;
        }
        let data = typed
            .data_application_definition(semantic)
            .or_else(|| typed.closed_data_definition(semantic))
            .ok_or_else(|| foreign(id, "record without its exact retained application"))?;
        // A generic quotient instance is already a closed declaration (`quotients`).
        if data.quotient.is_some() && data.generic_instance.is_some() {
            return self.record_definition(id, data, None);
        }
        let application = self.source_record_application(data, reference, semantic, id)?;
        let regions = self.applied_record_regions(id, data, semantic, &application)?;
        self.record_definition(id, data, Some(application))
            .map(|value_type| with_regions(value_type, regions))
    }

    pub(super) fn applied_record_regions(
        &mut self,
        id: MachineId,
        data: &DataDefinition,
        semantic: crate::source_state::types::TypeReferenceHandle,
        application: &crate::source_state::SourceTypeApplication,
    ) -> Checked<crate::body::Regions> {
        let typed = self.typed;
        if application.substitutions.iter().all(|(_, argument)| {
            application
                .scope
                .region_free_type_identity(typed, *argument)
                .is_some()
        }) {
            return self.occurrence_regions(id, data, semantic);
        }
        let declared = self.occurrence_regions(id, data, semantic)?;
        // Shared applications may come from sites with different lifetimes; read this site's args.
        let TypeReferenceNode::Generic {
            base_symbol,
            arguments,
            ..
        } = typed.type_reference_table.type_reference(semantic)
        else {
            return Err(foreign(
                id,
                "record occurrence lost its borrowed type argument",
            ));
        };
        let supplied = typed
            .type_reference_table
            .type_reference_handles(*arguments);
        if supplied.len() != application.substitutions.len() {
            return Err(foreign(
                id,
                "record occurrence lost its borrowed argument tuple",
            ));
        }
        let mut tuple = self.region_tuple(declared).to_vec();
        let mut next_ordinal = self.own_regions(data.symbol).len();
        for ((binder, original), supplied) in application.substitutions.iter().zip(supplied) {
            if typed.symbols.get(*binder).parent != *base_symbol
                || application.scope.type_identity(typed, *original)
                    != application.scope.type_identity(typed, *supplied)
            {
                return Err(foreign(id, "record occurrence changed its template binder"));
            }
            let regions =
                crate::read::source_records::retained_regions(typed, &application.scope, *supplied)
                    .ok_or_else(|| foreign(id, "record occurrence lost its borrow regions"))?;
            let original =
                crate::read::source_records::retained_regions(typed, &application.scope, *original)
                    .ok_or_else(|| foreign(id, "record template lost its borrow regions"))?;
            if regions.len() != original.len() {
                return Err(foreign(
                    id,
                    "record occurrence changed its borrowed argument tuple",
                ));
            }
            for region in regions {
                match region {
                    crate::read::source_records::RetainedRegion::Named(parameter) => {
                        tuple.push(crate::read::regions::Region::Parameter(parameter));
                    }
                    crate::read::source_records::RetainedRegion::Elided(handle, slot) => {
                        let ordinal = next_ordinal;
                        next_ordinal += 1;
                        let bound = self.elided_member_regions.iter().rev().find_map(
                            |(bound_handle, bound_slot, region)| {
                                (*bound_handle == handle && *bound_slot == slot).then_some(*region)
                            },
                        );
                        let resolved = match bound {
                            Some(region) => region,
                            None => match self.elided_region(id)? {
                                Some(region) => region,
                                None => crate::read::regions::Region::Parameter(
                                    crate::source_state::type_identity::LifetimeParameterIdentity {
                                        declaration: data.symbol,
                                        ordinal,
                                    },
                                ),
                            },
                        };
                        tuple.push(resolved);
                    }
                }
            }
        }
        Ok(self.intern_regions(tuple))
    }

    /// Resolves the regions applied to `data` at `reference` (`lifetimes.md`: arguments must
    /// use binders declared in the lexical owner). Elided lifetimes use `data`'s own regions.
    pub(super) fn occurrence_regions(
        &mut self,
        id: MachineId,
        data: &DataDefinition,
        reference: crate::source_state::types::TypeReferenceHandle,
    ) -> Checked<crate::body::Regions> {
        use crate::source_state::type_identity::lifetime_parameter_identity;
        if data.lifetime_parameters.is_empty() {
            return Ok(crate::body::Regions::NONE);
        }
        let typed = self.typed;
        let table = &typed.type_reference_table;
        let arguments: &[Identifier] = match table.type_reference(reference) {
            TypeReferenceNode::Generic {
                lifetime_arguments, ..
            } => lifetime_arguments,
            _ => &[],
        };
        if arguments.is_empty() {
            let bound: Option<Vec<_>> = if self.elided_member_regions.is_empty() {
                None
            } else {
                (0..data.lifetime_parameters.len())
                    .map(|slot| {
                        self.elided_member_regions.iter().rev().find_map(
                            |(bound_handle, bound_slot, region)| {
                                (*bound_handle == reference && *bound_slot == slot)
                                    .then_some(*region)
                            },
                        )
                    })
                    .collect()
            };
            let elided = match bound {
                Some(regions) => regions,
                None => self.elided_regions(id, data.symbol)?,
            };
            return Ok(self.intern_regions(elided));
        }
        let retained = table.operand_lifetimes(reference);
        let owner = match table.operand_lifetime_owner(reference) {
            owner if owner.is_valid() => owner,
            _ => self.lifetime_owner,
        };
        let mut tuple = Vec::with_capacity(arguments.len());
        for (slot, argument) in arguments.iter().enumerate() {
            let parameter = match retained.get(slot) {
                Some(region) if region.declaration.is_valid() => Some(*region),
                _ if owner.is_valid() => {
                    let parameter = lifetime_parameter_identity(typed, owner, argument.as_str());
                    // Reject an explicit lifetime tag that the owner does not declare
                    // (`reference_lifetime_declared`).
                    if parameter.is_none() && !argument.as_str().is_empty() {
                        return Err(crate::reject(
                            id,
                            SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                            undeclared_lifetime_rule(argument.as_str()),
                        ));
                    }
                    parameter
                }
                _ => None,
            };
            let parameter = parameter.ok_or_else(|| {
                if !argument.as_str().is_empty() {
                    crate::reject(
                        id,
                        SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                        undeclared_lifetime_rule(argument.as_str()),
                    )
                } else {
                    foreign(id, "lifetime argument its owner does not declare")
                }
            })?;
            tuple.push(crate::read::regions::Region::Parameter(parameter));
        }
        Ok(self.intern_regions(tuple))
    }

    /// Returns the source declaration for `record`, or an invalid handle for synthetic rows.
    pub(crate) fn source_declaration(
        &self,
        id: MachineId,
        record: StructuralTypeId,
    ) -> Checked<SymbolHandle> {
        Ok(self.source(id, record)?.declaration)
    }

    /// Computes the owning checking machine for constant inputs in `shape` from read children.
    pub(in crate::read) fn storage_constant_input_owner(
        &self,
        machine: MachineId,
        shape: &StorageShape,
    ) -> Checked<Option<MachineId>> {
        let mut owner = match shape {
            StorageShape::FixedArray {
                length: terminal_psi::ArrayExtent::Parameter { owner, .. },
                ..
            } => Some(*owner),
            _ => None,
        };
        let mut include = |child| -> Checked<()> {
            let child_owner = self.source(machine, child)?.constant_input_owner;
            match (owner, child_owner) {
                (Some(left), Some(right)) if left != right => Err(foreign(
                    machine,
                    "storage combines constants from different checking machines",
                )),
                (None, child) => {
                    owner = child;
                    Ok(())
                }
                _ => Ok(()),
            }
        };
        match shape {
            StorageShape::Reference { referent, .. } => include(*referent)?,
            StorageShape::ElementView { element, .. }
            | StorageShape::FixedArray { element, .. } => include(*element)?,
            StorageShape::Record(fields) => {
                for field in fields {
                    if let ValueType::Record(child, ..) = field.value_type {
                        include(child)?;
                    }
                }
            }
            StorageShape::Sum(cases) => {
                for field in cases.iter().flat_map(|case| &case.fields) {
                    if let ValueType::Record(child, ..) = field.value_type {
                        include(child)?;
                    }
                }
            }
            StorageShape::Opaque
            | StorageShape::BorrowingOpaque { .. }
            | StorageShape::TypeParameter(_)
            | StorageShape::ByteSequence(_)
            | StorageShape::AtomicCell(..)
            | StorageShape::PrimitiveScalar { .. } => {}
        }
        Ok(owner)
    }

    pub(super) fn record_definition(
        &mut self,
        id: MachineId,
        data: &DataDefinition,
        application: Option<crate::source_state::SourceTypeApplication>,
    ) -> Checked<ValueType> {
        let typed = self.typed;
        if data.package_parameters.is_empty() {
            return self.read_record_definition(id, data, application);
        }
        let hidden = typed
            .data_type_parameters
            .span(data.package_parameters)
            .ok_or_else(|| foreign(id, "package declaration lost its hidden type roster"))?;
        if hidden.iter().any(|parameter| {
            parameter.kind != crate::source_state::data::TypeParameterKind::Type
                || !typed.symbols.symbols().nodes().is_valid(parameter.symbol)
                || typed.symbols.get(parameter.symbol).kind != SymbolKind::TypeParameter
                || typed.symbols.get(parameter.symbol).parent != data.symbol
        }) {
            return Err(foreign(
                id,
                "package field scope contains a foreign or non-type parameter",
            ));
        }
        // Bind hidden package type parameters S for both field types and ownership predicates.
        let scope = std::sync::Arc::new(crate::source_state::SourceTypeScope {
            parent: Some(self.source_scope.clone()),
            substitutions: Vec::new(),
            rigid_parameters: hidden.iter().map(|parameter| parameter.symbol).collect(),
        });
        let outer = std::mem::replace(&mut self.source_scope, scope);
        let read = self.read_record_definition(id, data, application);
        self.source_scope = outer;
        read
    }

    pub(super) fn read_record_definition(
        &mut self,
        id: MachineId,
        data: &DataDefinition,
        application: Option<crate::source_state::SourceTypeApplication>,
    ) -> Checked<ValueType> {
        let typed = self.typed;
        let symbol = data.symbol;
        self.served(id, symbol)?;
        let same =
            |owner: SymbolHandle, retained: &Option<crate::source_state::SourceTypeApplication>| {
                owner == symbol
                    && match (retained, &application) {
                        (Some(retained), Some(application)) => {
                            crate::read::source_records::same_application(
                                typed,
                                retained,
                                application,
                            )
                        }
                        (None, None) => true,
                        (None, Some(application)) | (Some(application), None) => {
                            data.generic_instance.is_none()
                            && data.type_parameters.is_empty()
                            && application.substitutions.is_empty()
                            // Match a parameterless declaration against its bare type identity.
                            && typed.normalized_nominal_type_identity(symbol).is_some_and(|identity| {
                                identity == typed.normalized_type_identity(application.reference)
                            })
                        }
                    }
            };
        // The mathematical signature checks the selected relation and its four laws.
        if self.mathematical && data.quotient.is_some() {
            return self.quotient_record(id, symbol, data);
        }
        // Only mathematical data and opaque provider types take static machine binders.
        if !self.mathematical
            && data.supply_mode != language_core::DataSupplyMode::BoundaryOpaque
            && self.has_machine_binder(data)
        {
            let origin = crate::SourceOrigin::of(
                typed
                    .symbols
                    .symbol_provenance_source_span(symbol)
                    .unwrap_or_default(),
            );
            return Err(crate::reject(
                id,
                origin,
                "finite-layout data cannot take a static machine binder",
            ));
        }
        if data.quotient.is_some() {
            return self.executable_quotient_record(id, symbol, data);
        }
        // Value-indexed data forms one signature type across applications (`families`).
        if self.mathematical && self.is_family(data) {
            return self.family_record(id, data);
        }
        let members = typed.data_members(data);
        // Check shape rules before reusing cached rows so descriptor-only types stay non-values.
        record_shape_for(id, data, application.as_ref(), self.type_purpose, members).map_err(
            |mut refusal| {
                // Attach the declaration's span when the caller lacks a body span.
                if refusal.source_span.is_none() {
                    refusal.source_span = typed
                        .symbols
                        .symbol_provenance_source_span(symbol)
                        .filter(|span| *span != source_text::SourceSpan::default());
                }
                refusal
            },
        )?;
        let matches = |source: &RecordSource| {
            source.constant_input_owner.is_none_or(|owner| owner == id)
                && same(source.declaration, &source.application)
        };
        let known = if let Some(applied) = application.as_ref().filter(|_| symbol.is_valid()) {
            // Check both bare and applied buckets since bare rows can gain an application later.
            [None, Some(applied.storage_type_identity(typed))]
                .into_iter()
                .filter_map(|identity| {
                    self.record_applications
                        .get(&(symbol.arena_index() as usize, identity))?
                        .iter()
                        .copied()
                        .find(|record| self.record_sources.get(*record).is_some_and(&matches))
                })
                .min()
        } else if symbol.is_valid() {
            self.records_by_declaration
                .get(&(symbol.arena_index() as usize))
                .and_then(|records| {
                    records
                        .iter()
                        .copied()
                        .find(|&record| self.record_sources.get(record).is_some_and(&matches))
                })
        } else {
            self.record_sources
                .iter()
                .find_map(|(record, source)| matches(source).then_some(record))
        };
        if let Some(record) = known {
            // Self-containing mathematical records reuse their reserved ID without re-checking.
            if self.self_containing.contains(record) {
                return Ok(ValueType::record(record));
            }
            // Re-check cached descriptor-only records when first used as executable values.
            if self.type_purpose == crate::read::storage_metadata::TypePurpose::Value
                && !self.value_records.contains(record)
            {
                if self
                    .resolving
                    .iter()
                    .any(|(owner, retained)| same(*owner, retained))
                {
                    return Err(crate::reject(
                        id,
                        self.declared_at(symbol),
                        "data application that contains itself",
                    ));
                }
                record_shape_for(id, data, application.as_ref(), self.type_purpose, members)?;
                self.resolving.push((symbol, application.clone()));
                let enclosing = std::mem::replace(&mut self.lifetime_owner, symbol);
                let elision = std::mem::replace(
                    &mut self.elision,
                    crate::read::regions::Elision::Declaration,
                );
                let elided_bindings = application.as_ref().map_or_else(Vec::new, |application| {
                    crate::read::source_records::bind_elided_member_regions(
                        typed,
                        data,
                        application,
                        self.own_regions(symbol).len(),
                    )
                });
                let prev_elided =
                    std::mem::replace(&mut self.elided_member_regions, elided_bindings);
                let read = (|| {
                    if let Some(application) = &application {
                        self.admit_record_argument_types(id, symbol, application)?;
                    }
                    self.elision = crate::read::regions::Elision::Members(symbol);
                    self.declared_members(id, members)
                })();
                self.elided_member_regions = prev_elided;
                self.elision = elision;
                self.lifetime_owner = enclosing;
                self.resolving.pop();
                read?;
                self.value_records.insert(record);
            }
            if let Some(application) = application {
                if std::sync::Arc::ptr_eq(&application.scope, &self.source_scope) {
                    // Attach this complete application to an earlier bare row to avoid copies.
                    let source = self.record_sources.get_mut(record).expect("matched record");
                    if source.application.is_none() {
                        source.application = Some(application);
                    }
                } else {
                    self.record_application(id, record, application.reference)?;
                }
            }
            return Ok(ValueType::record(record));
        }
        let unserved = |what| refuse_at(id, Unserved::Type(what));
        let fault = |what| foreign(id, what);
        let declared_at = self.declared_at(symbol);
        if self
            .resolving
            .iter()
            .any(|(owner, retained)| same(*owner, retained))
        {
            return Err(crate::reject(
                id,
                declared_at,
                "data application that contains itself",
            ));
        }
        lifetime_binders(id, &data.lifetime_parameters, declared_at)?;
        // Terminal Psi requires a rendered type identity from the typed trees.
        let identity = match &application {
            Some(application) => Some(application.storage_type_identity(typed)),
            None => typed.normalized_nominal_type_identity(symbol),
        }
        .and_then(|identity| typed.type_identity_text(identity))
        .filter(|identity| !identity.is_empty())
        .ok_or_else(|| fault("data without a complete application identity"))?;
        // Reserve the record ID first for self-containing data so recursive fields resolve.
        let reserved = if self.mathematical && self.contains_itself(data) {
            // Generic self-containing data (`Seq<u64>`) lowers via `signature::generic_data`.
            if application.as_ref().is_some_and(|application| {
                !application.substitutions.is_empty() && !self.type_arguments_only(data)
            }) || !data.type_parameters.is_empty()
                || !data.requires_facts.is_empty()
                || data.cleanup_selection.is_some()
                || data.supply_mode == language_core::DataSupplyMode::BoundaryOpaque
            {
                return Err(unserved(
                    "applied, constrained or boundary data that contains itself",
                ));
            }
            let record_type = RecordType {
                multiplicity: crate::body::source_multiplicity(data.properties.multiplicity),
                cleanup: None,
                identity: identity.clone(),
                shape: crate::StorageShape::Sum(Vec::new()),
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            };
            let source = RecordSource {
                constant_input_owner: None,
                declaration: symbol,
                cleanup: None,
                application: application.clone(),
                region_owner: SymbolHandle::invalid(),
                fields: Vec::new(),
                cases: Vec::new(),
                erased: Vec::new(),
            };
            let record = self.push_record_row(record_type, source);
            self.self_containing.insert(record);
            Some(record)
        } else {
            None
        };
        self.resolving.push((symbol, application.clone()));
        // Read field types with this declaration as the lifetime owner (`lifetimes.md`),
        // then restore the enclosing owner.
        let enclosing = std::mem::replace(&mut self.lifetime_owner, symbol);
        let elision = std::mem::replace(
            &mut self.elision,
            crate::read::regions::Elision::Declaration,
        );
        let elided_bindings = application.as_ref().map_or_else(Vec::new, |application| {
            crate::read::source_records::bind_elided_member_regions(
                typed,
                data,
                application,
                self.own_regions(symbol).len(),
            )
        });
        let prev_elided = std::mem::replace(&mut self.elided_member_regions, elided_bindings);
        let read = (|| {
            // Validate every type argument on this route rather than trusting cached metadata.
            if let Some(application) = &application {
                let template = typed
                    .unique_data_definition_by_symbol(symbol)
                    .ok_or_else(|| fault("applied data lost its template"))?;
                // Check `Run` placement and schema once the application's arguments are closed.
                if typed.core_vocabulary(template.symbol)
                    == Some(language_core::core_vocabulary::CoreVocabulary::Run)
                {
                    let [(_, placement), (_, schema)] = application.substitutions.as_slice() else {
                        return Err(crate::reject(
                            id,
                            declared_at,
                            "run needs its placement and value type",
                        ));
                    };
                    if application.scope.argument_is_closed(typed, *placement) {
                        let at = self.declared_at(symbol);
                        if application.scope.argument_is_closed(typed, *schema) {
                            self.resident_index(id, at, *placement, *schema)?;
                        } else {
                            self.qualified_storage_placement(id, at, *placement)?;
                        }
                    }
                }
                self.admit_record_argument_types(id, symbol, application)?;
            }
            // Arguments are checked above; read fields using member lifetime elision.
            self.elision = crate::read::regions::Elision::Members(symbol);
            self.declared_members(id, members)
        })();
        self.elided_member_regions = prev_elided;
        self.lifetime_owner = enclosing;
        self.elision = elision;
        self.resolving.pop();
        let members = read.map_err(|mut refusal| {
            refusal.detail.push_str(&format!(
                " while reading the record application `{identity}`"
            ));
            refusal
        })?;
        let (fields, field_symbols, cases, case_symbols, erased) = members;
        // Assign field IDs in source order (including erased fields) to match Terminal Psi.
        let mut erased = erased.into_iter().peekable();
        let mut erased_fields = Vec::new();
        let mut erased_symbols = Vec::new();
        let mut mint = |fields: Vec<(String, ValueType)>, case: Option<usize>| {
            let mut declared = Vec::with_capacity(fields.len());
            let mut fields = fields.into_iter();
            for position in 0.. {
                self.fields_minted += 1;
                let field = StructuralFieldId::new(self.fields_minted)
                    .ok_or_else(|| fault("field identity overflow"))?;
                if let Some(next) =
                    erased.next_if(|next| next.case == case && next.position == position)
                {
                    erased_fields.push(crate::body::ErasedField {
                        id: field,
                        identity: next.identity,
                        type_identity: next.type_identity,
                        value_type: next.value_type,
                        evidence: next.evidence,
                        mathematical_type: next.mathematical_type,
                        value_index: false,
                        case: next.case,
                        position: next.position,
                    });
                    erased_symbols.push(next.symbol);
                    continue;
                }
                let Some((identity, value_type)) = fields.next() else {
                    self.fields_minted -= 1;
                    break;
                };
                let byte_predicates = self.view_predicates(id, value_type)?;
                declared.push(RecordField {
                    id: field,
                    identity,
                    value_type,
                    byte_predicates,
                });
            }
            Ok(declared)
        };
        let declared = mint(fields, None)?;
        let mut declared_cases = Vec::with_capacity(cases.len());
        for (position, (identity, payload)) in cases.into_iter().enumerate() {
            declared_cases.push((identity, mint(payload, Some(position))?));
        }
        if erased.next().is_some() {
            return Err(fault("erased field outside its record's authored order"));
        }
        if declared_cases.is_empty()
            && application.is_some()
            && let Some(template) = typed.unique_data_definition_by_symbol(symbol)
        {
            for parameter in typed.data_type_parameters(template) {
                if !crate::read::source_records::is_erased_value_index(typed, template, parameter) {
                    continue;
                }
                let crate::source_state::data::TypeParameterKind::Value { type_reference } =
                    parameter.kind
                else {
                    continue;
                };
                let scalar_type = self.scalar_type(id, type_reference)?;
                let type_identity = typed
                    .type_identity_text(typed.normalized_type_identity(type_reference))
                    .filter(|identity| !identity.is_empty())
                    .ok_or_else(|| fault("value index without a type identity"))?;
                self.fields_minted += 1;
                let field = StructuralFieldId::new(self.fields_minted)
                    .ok_or_else(|| fault("field identity overflow"))?;
                let position = declared.len() + erased_fields.len();
                erased_fields.push(crate::body::ErasedField {
                    id: field,
                    identity: format!("value_index::{}", parameter.name.as_str()),
                    type_identity,
                    value_type: ValueType::plain(scalar_type),
                    evidence: false,
                    mathematical_type: None,
                    value_index: true,
                    case: None,
                    position,
                });
                erased_symbols.push(parameter.symbol);
            }
        }
        let mut case_types = Vec::with_capacity(declared_cases.len());
        for (identity, fields) in declared_cases {
            self.cases_minted += 1;
            let case = StructuralCaseId::new(self.cases_minted)
                .ok_or_else(|| fault("case identity overflow"))?;
            case_types.push(CaseType {
                id: case,
                identity,
                fields,
            });
        }
        if let Some(record) = reserved {
            if !declared.is_empty() || case_types.is_empty() {
                return Err(crate::reject(
                    id,
                    declared_at,
                    "data that contains itself outside a case",
                ));
            }
            if !erased_fields.is_empty() {
                return Err(unserved("data that contains itself with an erased field"));
            }
            self.records
                .get_mut(record)
                .ok_or_else(|| fault("record identity"))?
                .shape = crate::StorageShape::Sum(case_types);
            let source = self
                .record_sources
                .get_mut(record)
                .ok_or_else(|| fault("record identity"))?;
            source.fields = field_symbols;
            source.cases = case_symbols;
            self.admitted_declarations.include(symbol);
            self.value_records.insert(record);
            return Ok(ValueType::record(record));
        }
        let copyable = data.properties.multiplicity == language_core::Multiplicity::Unrestricted;
        if copyable
            && !declared
                .iter()
                .chain(case_types.iter().flat_map(|case| &case.fields))
                .all(|field| copy_field_is_unrestricted(field.value_type, &self.records))
        {
            return Err(crate::reject(
                id,
                declared_at,
                "copy data with an owned field",
            ));
        }
        // Core `ActivationClaim` is the exclusive byte descriptor of one live
        // activation-storage claim (resources/activation_storage.md). Its
        // storage is a mutable byte view that no source lifetime bounds: the
        // claim itself is the loan's owner.
        let activation_claim = typed.symbols.sealed_intrinsic(symbol)
            == Some(language_core::sealed_intrinsics::SealedIntrinsic::ActivationClaimData);
        let shape = if activation_claim {
            crate::StorageShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
                access: Some(terminal_psi::StructuralAccess::MutableBorrow),
            })
        } else if data.supply_mode == language_core::DataSupplyMode::BoundaryOpaque {
            match std::num::NonZeroU32::new(
                u32::try_from(data.lifetime_parameters.len())
                    .map_err(|_| fault("opaque lifetime binder count exceeds u32"))?,
            ) {
                None => crate::StorageShape::Opaque,
                Some(lifetime_count) => crate::StorageShape::BorrowingOpaque { lifetime_count },
            }
        } else if case_types.is_empty() {
            crate::StorageShape::Record(declared)
        } else {
            crate::StorageShape::Sum(case_types)
        };
        // Rigid `const`/value arguments bind the record to this checking machine (like
        // parameterized arrays). Only convert static operands to proof terms for `requires_facts`.
        let (bound, bound_owner) = if data.requires_facts.is_empty() {
            (Vec::new(), None)
        } else {
            self.application_values(
                id,
                symbol,
                application.as_ref(),
                &erased_fields,
                &erased_symbols,
            )?
        };
        let storage_owner = self.storage_constant_input_owner(id, &shape)?;
        let constant_input_owner = match (storage_owner, bound_owner) {
            (Some(left), Some(right)) if left != right => {
                return Err(fault(
                    "storage combines constants from different checking machines",
                ));
            }
            (left, right) => left.or(right),
        };
        let has_erased_lifetimes = matches!(
            shape,
            crate::StorageShape::Record(_) | crate::StorageShape::Sum(_)
        ) && {
            let own = self.own_regions(symbol);
            !own.is_empty() && {
                let mut used_regions = Vec::new();
                for field in match &shape {
                    crate::StorageShape::Record(fields) => fields.as_slice(),
                    _ => &[],
                }
                .iter()
                .chain(
                    match &shape {
                        crate::StorageShape::Sum(cases) => cases.as_slice(),
                        _ => &[],
                    }
                    .iter()
                    .flat_map(|case| &case.fields),
                ) {
                    if let ValueType::Record(_, _, regions) = field.value_type {
                        used_regions.extend_from_slice(self.region_tuple(regions));
                    }
                }
                own.iter().any(|region| !used_regions.contains(region))
            }
        };
        let identity = storage_identity_for_inputs(identity, constant_input_owner);
        let record_type = RecordType {
            multiplicity: crate::body::source_multiplicity(data.properties.multiplicity),
            cleanup: None,
            identity,
            shape,
            requires: Vec::new(),
            authored_layout: application.as_ref().and_then(|application| {
                let storage = typed.layout_storage_arguments(application.reference)?;
                let overlay = self
                    .layout_plan(storage.application)
                    .is_some_and(|(_, plan)| {
                        plan.geometries(typed).any(|geometry| {
                            matches!(
                                geometry.validated_layout,
                                crate::source_state::FixedStoragePlan::Overlay { .. }
                            )
                        })
                    });
                Some(if overlay {
                    crate::body::AuthoredLayout::Overlay
                } else {
                    crate::body::AuthoredLayout::SeparateFields
                })
            }),
            has_erased_lifetimes,
            erased: erased_fields,
        };
        let source = RecordSource {
            constant_input_owner,
            declaration: symbol,
            cleanup: data.cleanup_selection,
            application: application.clone(),
            region_owner: SymbolHandle::invalid(),
            fields: field_symbols,
            cases: case_symbols,
            erased: erased_symbols,
        };
        let record = self.push_record_row(record_type, source);
        self.retain_package_schema(id, record, data)?;
        if application.is_none() && data.predicate_subject_type.is_valid() {
            self.record_application(id, record, data.predicate_subject_type)?;
        }
        // Read declaration `requires` clauses once fields and cases have IDs.
        let root = crate::body::self_place().ok_or_else(|| fault("self place identity"))?;
        let own_regions = self.record_region_parameters(id, record)?;
        let subject_type =
            with_regions(ValueType::record(record), self.intern_regions(own_regions));
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &bound,
            owner: symbol,
            result: ResultTerm::Absent("result in a data clause"),
            formal_fields: false,
            logical: None,
            subject: Some(DataSubject {
                value_type: subject_type,
                symbol: data.predicate_subject_symbol,
                root,
                path: &[],
                bare_fields: true,
            }),
        };
        let facts = crate::read::span(
            |span| typed.proof_facts.span(span),
            data.requires_facts,
            id,
            "data requires span",
        )?;
        // Substitute application arguments into `requires` using the application's source scope.
        let mut requires = if facts.is_empty() {
            Vec::new()
        } else {
            let clause_frame = application.as_ref().map(|application| {
                std::sync::Arc::new(crate::source_state::SourceTypeScope {
                    parent: Some(application.scope.clone()),
                    substitutions: application.substitutions.clone(),
                    rigid_parameters: Vec::new(),
                })
            });
            let outer_frame =
                clause_frame.map(|frame| std::mem::replace(&mut self.source_scope, frame));
            let read = self.with_subject_clause_calls(id, vec![subject_type], |program| {
                let mut requires = Vec::with_capacity(facts.len());
                for fact in facts.iter() {
                    let clause = program.data_requirement(id, &scope, fact)?;
                    program.enclosing_requires.push(clause.clone());
                    requires.push(clause);
                }
                Ok(requires)
            });
            if let Some(outer) = outer_frame {
                self.source_scope = outer;
            }
            read?
        };
        // Add each field's domain predicates as clauses of this record (`dependent_values.md`).
        let declared = self
            .records
            .get(record)
            .ok_or_else(|| fault("record identity"))?;
        let fields: Vec<_> = declared
            .fields()
            .iter()
            .map(|field| (field.id, field.value_type))
            .collect();
        let cases: Vec<(StructuralCaseId, Vec<(StructuralFieldId, ValueType)>)> = declared
            .cases()
            .iter()
            .map(|case| {
                (
                    case.id,
                    case.fields
                        .iter()
                        .map(|field| (field.id, field.value_type))
                        .collect(),
                )
            })
            .collect();
        if !fields.is_empty() {
            self.with_subject_clause_calls(id, vec![subject_type], |program| {
                for &(field, value_type) in &fields {
                    let path = [semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                        field,
                    )];
                    requires.extend(program.field_predicates(id, &path, value_type)?);
                }
                Ok(())
            })?;
            if fields
                .iter()
                .any(|(_, value_type)| matches!(value_type, ValueType::Record(..)))
            {
                let member_field_types: Vec<crate::source_state::types::TypeReferenceHandle> =
                    typed
                        .data_members(data)
                        .iter()
                        .filter_map(|member| match member {
                            DataMember::Field(field) if !is_erased(field) => {
                                Some(field.type_reference)
                            }
                            _ => None,
                        })
                        .collect();
                for ((field_id, value_type), type_reference) in
                    fields.into_iter().zip(member_field_types)
                {
                    if let ValueType::Record(child_record, _, _) = value_type {
                        let path = [semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                            field_id,
                        )];
                        requires.extend(self.field_value_index_clauses(
                            id,
                            &scope,
                            root,
                            &path,
                            child_record,
                            type_reference,
                        )?);
                    }
                }
            }
        }
        // Case payload predicates hold only in that case (`data_and_literals.md`),
        // emitted as `(in_case && payload_predicates) || other_cases` for construction and tests.
        if cases.iter().any(|(_, fields)| !fields.is_empty()) {
            self.with_subject_clause_calls(id, vec![subject_type], |program| {
                let in_case = |case| semantic_vocabulary::Proposition::StructuralCaseMembership {
                    subject: semantic_vocabulary::StructuralCaseSubject::new(root, Vec::new()),
                    case,
                };
                for (position, (case, fields)) in cases.iter().enumerate() {
                    if fields.is_empty() {
                        continue;
                    }
                    let saved = program.enclosing_requires.len();
                    program.enclosing_requires.push(in_case(*case));
                    let mut owed = Vec::new();
                    let read = (|| -> Checked<()> {
                        for &(field, value_type) in fields {
                            let path = [
                                semantic_vocabulary::CanonicalStructuralPathSegment::Case(*case),
                                semantic_vocabulary::CanonicalStructuralPathSegment::Field(field),
                            ];
                            owed.extend(program.field_predicates(id, &path, value_type)?);
                        }
                        Ok(())
                    })();
                    program.enclosing_requires.truncate(saved);
                    read?;
                    if owed.is_empty() {
                        continue;
                    }
                    owed.push(in_case(*case));
                    let mut disjuncts = Vec::with_capacity(cases.len());
                    disjuncts.push(canonical::conjunction(owed, id)?);
                    disjuncts.extend(
                        cases
                            .iter()
                            .enumerate()
                            .filter(|(other, _)| *other != position)
                            .map(|(_, (other, _))| in_case(*other)),
                    );
                    requires.push(match disjuncts.len() {
                        1 => disjuncts.remove(0),
                        _ => semantic_vocabulary::Proposition::Disjunction(canonical::clauses(
                            disjuncts,
                            Repeated::Refuse,
                            id,
                        )?),
                    });
                }
                Ok(())
            })?;
        }
        self.records
            .get_mut(record)
            .ok_or_else(|| fault("record identity"))?
            .requires = requires;
        self.admitted_declarations.include(symbol);
        if self.type_purpose == crate::read::storage_metadata::TypePurpose::Value {
            self.value_records.insert(record);
        }
        if let Some(selection) = data.cleanup_selection {
            let executable = self.cleanup_application_target(id, selection.application)?;
            self.pending_cleanup.push((record, executable));
        }
        Ok(ValueType::record(record))
    }
}

#[cfg(test)]
mod tests {
    use semantic_vocabulary::StructuralTypeId;

    #[test]
    fn value_records_idset_tracks_duplicates_and_cross_word_ids() {
        let mut records: arena::IdSet<StructuralTypeId> = arena::IdSet::new();
        let r1 = StructuralTypeId::new(1).unwrap();
        let r5 = StructuralTypeId::new(5).unwrap();
        let r65 = StructuralTypeId::new(65).unwrap();
        let r130 = StructuralTypeId::new(130).unwrap();

        records.insert(r5);
        records.insert(r130);
        records.insert(r1);
        records.insert(r65);
        records.insert(r5);

        for record in [r1, r5, r65, r130] {
            assert!(records.contains(record));
        }
        assert!(!records.contains(StructuralTypeId::new(2).unwrap()));
        assert!(!records.contains(StructuralTypeId::new(64).unwrap()));
        assert!(!records.contains(StructuralTypeId::new(129).unwrap()));
    }

    #[test]
    fn self_containing_idset_iterates_in_ascending_id_order() {
        let mut self_containing: arena::IdSet<StructuralTypeId> = arena::IdSet::new();
        let r2 = StructuralTypeId::new(2).unwrap();
        let r64 = StructuralTypeId::new(64).unwrap();
        let r65 = StructuralTypeId::new(65).unwrap();
        let r131 = StructuralTypeId::new(131).unwrap();

        for record in [r131, r64, r2, r65, r64] {
            self_containing.insert(record);
        }

        let ordered: Vec<StructuralTypeId> = self_containing.iter().collect();
        assert_eq!(ordered, vec![r2, r64, r65, r131]);
        assert!(self_containing.contains(r64));
        assert!(!self_containing.contains(StructuralTypeId::new(63).unwrap()));
    }
}
