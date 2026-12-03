use super::*;

impl Program<'_> {
    /// A structural type and its source share the identity used for field and case lookups.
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

    /// The storage row at `record`, with `machine` anchoring a missing-row refusal.
    pub(in crate::read) fn record_type(
        &self,
        machine: MachineId,
        record: StructuralTypeId,
    ) -> Checked<&crate::body::RecordType> {
        self.records
            .get(record)
            .ok_or_else(|| missing_record(machine))
    }

    /// The source declaration and application pushed beside `record`.
    pub(in crate::read) fn record_source(
        &self,
        machine: MachineId,
        record: StructuralTypeId,
    ) -> Checked<&RecordSource> {
        self.record_sources
            .get(record)
            .ok_or_else(|| missing_record(machine))
    }

    /// The data declaration a `Named` type's symbol resolves to, when it is
    /// one. A symbol of kind `Data` with no declaration in the typed trees is
    /// not a record this route can read and stays with the scalar route's
    /// refusal.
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

    /// A declaration root with no explicit application. Generic declarations
    /// need their actual retained application, never a guessed empty tuple.
    pub(in crate::read) fn record(
        &mut self,
        id: MachineId,
        symbol: SymbolHandle,
    ) -> Checked<ValueType> {
        let typed = self.typed;
        let data = typed
            .unique_data_definition_by_symbol(symbol)
            .ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Type("nominal type without a unique declaration"),
                )
            })?;
        if let Some(reference) = data.generic_instance {
            return self.record_at(id, reference);
        }
        // Named with no application, the declaration is at its own regions:
        // a value of it holds views of whatever regions its declaration's
        // parameters stand for (`regions`).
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
        // The canonical layout links to a natural semantic schema. Discover
        // that same record first, with its own identity and field namespace.
        if semantic != reference {
            self.record_at(id, semantic)?;
        }
        let data = typed
            .data_application_definition(semantic)
            .or_else(|| typed.closed_data_definition(semantic))
            .ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Type("record without its exact retained application"),
                )
            })?;
        // A quotient application is a declaration of its own, its carrier,
        // relation and conformance closed at its arguments (`quotients`).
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
        // The stored application may have been shared by occurrences at
        // different lifetimes. Read this occurrence's actual arguments.
        let TypeReferenceNode::Generic {
            base_symbol,
            arguments,
            ..
        } = typed.type_reference_table.type_reference(semantic)
        else {
            return Err(refuse_at(
                id,
                Unserved::Type("record occurrence lost its borrowed type argument"),
            ));
        };
        let supplied = typed
            .type_reference_table
            .type_reference_handles(*arguments);
        if supplied.len() != application.substitutions.len() {
            return Err(refuse_at(
                id,
                Unserved::Type("record occurrence lost its borrowed argument tuple"),
            ));
        }
        let mut tuple = self.region_tuple(declared).to_vec();
        let mut next_ordinal = self.own_regions(data.symbol).len();
        for ((binder, original), supplied) in application.substitutions.iter().zip(supplied) {
            if typed.symbols.get(*binder).parent != *base_symbol
                || application.scope.type_identity(typed, *original)
                    != application.scope.type_identity(typed, *supplied)
            {
                return Err(refuse_at(
                    id,
                    Unserved::Type("record occurrence changed its template binder"),
                ));
            }
            let regions =
                crate::read::source_records::retained_regions(typed, &application.scope, *supplied)
                    .ok_or_else(|| {
                        refuse_at(
                            id,
                            Unserved::Type("record occurrence lost its borrow regions"),
                        )
                    })?;
            let original =
                crate::read::source_records::retained_regions(typed, &application.scope, *original)
                    .ok_or_else(|| {
                        refuse_at(
                            id,
                            Unserved::Type("record template lost its borrow regions"),
                        )
                    })?;
            if regions.len() != original.len() {
                return Err(refuse_at(
                    id,
                    Unserved::Type("record occurrence changed its borrowed argument tuple"),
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

    /// The regions a type occurrence applies `data` at. `Message<'a>` names
    /// `'a`: the parameter the typed trees resolved that argument to, else
    /// the one its tag names in the occurrence's lifetime owner
    /// (lifetimes.md: a named data application must "use binders declared in
    /// the lexical owner"). `Message` with its lifetimes elided is at the
    /// declaration's own regions.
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
            let bound: Option<Vec<_>> = (0..data.lifetime_parameters.len())
                .map(|slot| {
                    self.elided_member_regions.iter().rev().find_map(
                        |(bound_handle, bound_slot, region)| {
                            (*bound_handle == reference && *bound_slot == slot).then_some(*region)
                        },
                    )
                })
                .collect();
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
                    // An authored tag its owner has no binder for is the
                    // program's error, as for a reference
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
                refuse_at(
                    id,
                    Unserved::Typing("lifetime argument its owner does not declare"),
                )
            })?;
            tuple.push(crate::read::regions::Region::Parameter(parameter));
        }
        Ok(self.intern_regions(tuple))
    }

    /// The declaration a record row was read from; invalid for a row with
    /// none of its own (a view, an array, a literal).
    pub(crate) fn source_declaration(
        &self,
        id: MachineId,
        record: StructuralTypeId,
    ) -> Checked<SymbolHandle> {
        Ok(self.source(id, record)?.declaration)
    }

    /// Retain the input context with the shape that uses it. A child was formed
    /// before its parent, so its saved owner avoids walking the whole graph
    /// each time a nominal type is read. This metadata grants no access.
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
                (Some(left), Some(right)) if left != right => Err(refuse_at(
                    machine,
                    Unserved::Type("storage combines constants from different checking machines"),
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
            | StorageShape::AtomicCell(_)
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
        let unserved = |what| refuse_at(id, Unserved::Type(what));
        if data.package_parameters.is_empty() {
            return self.read_record_definition(id, data, application);
        }
        let hidden = typed
            .data_type_parameters
            .span(data.package_parameters)
            .ok_or_else(|| unserved("package declaration lost its hidden type roster"))?;
        if hidden.iter().any(|parameter| {
            parameter.kind != crate::source_state::data::TypeParameterKind::Type
                || !typed.symbols.symbols().nodes().is_valid(parameter.symbol)
                || typed.symbols.get(parameter.symbol).kind != SymbolKind::TypeParameter
                || typed.symbols.get(parameter.symbol).parent != data.symbol
        }) {
            return Err(unserved(
                "package field scope contains a foreign or non-type parameter",
            ));
        }
        // The declaration binds S for both its field types and the custody
        // predicates emitted for those fields, including a nested Owner<S>.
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
                            // An argument-free declaration is its natural
                            // occurrence, never another selected storage form.
                            && typed.normalized_nominal_type_identity(symbol).is_some_and(|identity| {
                                identity == typed.normalized_type_identity(application.reference)
                            })
                        }
                    }
            };
        // A quotient of mathematical data is a type of the mathematical
        // signature, with no members to read (`quotients`).
        if self.mathematical && data.quotient.is_some() && self.is_mathematical_data(data) {
            return self.quotient_record(id, symbol, data);
        }
        // Finite-layout executable storage cannot bind a static machine
        // parameter; only proof-only mathematical data and opaque provider
        // owners may (generics.md, "Nested contracts and proof families").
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
        // Data indexed by values is one type of the signature at every
        // application (`families`).
        if self.mathematical && self.is_family(data) {
            return self.family_record(id, data);
        }
        let members = typed.data_members(data);
        // Admission precedes entry reuse: descriptor-only records cannot
        // become executable body types through a shared storage row.
        record_shape_for(id, data, application.as_ref(), self.type_purpose, members).map_err(
            |mut refusal| {
                // The caller may not yet have a machine body to locate this
                // refusal. Keep the declaration whose shape was actually read.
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
            // A natural declaration can acquire an application after insertion.
            // Both buckets retain declaration order and the same binder checks.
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
            // A field of data that contains itself names the same
            // mathematical type; there is no storage to admit again.
            if self.self_containing.binary_search(&record).is_ok() {
                return Ok(ValueType::record(record));
            }
            // A description cannot authorize a later value use, including
            // use of a plain outer record containing an address or linear child.
            if self.type_purpose == crate::read::storage_metadata::TypePurpose::Value
                && self.value_records.binary_search(&record).is_err()
            {
                if self
                    .resolving
                    .iter()
                    .any(|(owner, retained)| same(*owner, retained))
                {
                    return Err(refuse_at(
                        id,
                        Unserved::Type("data application that contains itself"),
                    ));
                }
                record_shape_for(
                    id,
                    data,
                    application.as_ref(),
                    self.type_purpose,
                    typed.data_members(data),
                )?;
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
                    self.elision = crate::read::regions::Elision::Members;
                    self.declared_members(id, typed.data_members(data))
                })();
                self.elided_member_regions = prev_elided;
                self.elision = elision;
                self.lifetime_owner = enclosing;
                self.resolving.pop();
                read?;
                if let Err(position) = self.value_records.binary_search(&record) {
                    self.value_records.insert(position, record);
                }
            }
            if let Some(application) = application {
                if std::sync::Arc::ptr_eq(&application.scope, &self.source_scope) {
                    // The lookup matched this complete application. Retain it
                    // on a previously bare nominal row without forming it again.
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
        if self
            .resolving
            .iter()
            .any(|(owner, retained)| same(*owner, retained))
        {
            return Err(unserved("data application that contains itself"));
        }
        lifetime_binders(id, &data.lifetime_parameters, self.declared_at(data.symbol))?;
        // Terminal Psi's declaration needs a text identity; the typed trees
        // render it. Without one the declaration cannot be emitted.
        let identity = match &application {
            Some(application) => Some(application.storage_type_identity(typed)),
            None => typed.normalized_nominal_type_identity(symbol),
        }
        .and_then(|identity| typed.type_identity_text(identity))
        .filter(|identity| !identity.is_empty())
        .ok_or_else(|| unserved("data without a complete application identity"))?;
        // Data that contains itself is a mathematical type. Its record is
        // reserved before the members are read, so the field that names the
        // declaration resolves to it.
        let reserved = if self.mathematical && self.contains_itself(data) {
            // An application of generic data (`Seq<u64>`) is the generic
            // declaration at its type arguments: the signature declares the
            // template once and this application in terms of it
            // (`signature::generic_data`). Only type arguments are read so.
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
            if let Err(position) = self.self_containing.binary_search(&record) {
                self.self_containing.insert(position, record);
            }
            Some(record)
        } else {
            None
        };
        self.resolving.push((symbol, application.clone()));
        // Field types are read with this declaration as the owner of the
        // lifetimes they name: lifetimes.md, a named data application must
        // "use binders declared in the lexical owner". A nested declaration
        // is read under its own, so the enclosing owner is put back whether
        // or not the members were served.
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
            // A closed metadata row is not argument admission. Each supplied
            // type must itself be a type this same checked route can serve.
            if let Some(application) = &application {
                let template = typed
                    .unique_data_definition_by_symbol(symbol)
                    .ok_or_else(|| unserved("applied data lost its template"))?;
                // An open descriptor may be forwarded under its original
                // binders. Read the actual placement when the data application
                // has been formed at its closed arguments.
                if typed.core_vocabulary(template.symbol)
                    == Some(language_core::core_vocabulary::CoreVocabulary::Run)
                {
                    let [(_, placement), (_, schema)] = application.substitutions.as_slice() else {
                        return Err(unserved("run needs its placement and value type"));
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
            // The supplied types are admitted above; the members are read as
            // fields of this declaration, which state their lifetimes.
            self.elision = crate::read::regions::Elision::Members;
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
        // Field identities are minted in authored order, erased fields
        // among the rest, since Terminal Psi orders a declaration's field
        // rows by them. `erased` is in that order already: the record's
        // fields, then each case's payload.
        let mut erased = erased.into_iter().peekable();
        let mut erased_fields = Vec::new();
        let mut erased_symbols = Vec::new();
        let mut mint = |fields: Vec<(String, ValueType)>, case: Option<usize>| {
            let mut declared = Vec::with_capacity(fields.len());
            let mut fields = fields.into_iter();
            for position in 0.. {
                self.fields_minted += 1;
                let field = StructuralFieldId::new(self.fields_minted)
                    .ok_or_else(|| unserved("field identity overflow"))?;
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
            return Err(unserved("erased field outside its record's authored order"));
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
                    .ok_or_else(|| unserved("value index without a type identity"))?;
                self.fields_minted += 1;
                let field = StructuralFieldId::new(self.fields_minted)
                    .ok_or_else(|| unserved("field identity overflow"))?;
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
                .ok_or_else(|| unserved("case identity overflow"))?;
            case_types.push(CaseType {
                id: case,
                identity,
                fields,
            });
        }
        if let Some(record) = reserved {
            if !declared.is_empty() || case_types.is_empty() {
                return Err(unserved("data that contains itself outside a case"));
            }
            if !erased_fields.is_empty() {
                return Err(unserved("data that contains itself with an erased field"));
            }
            self.records
                .get_mut(record)
                .ok_or_else(|| unserved("record identity"))?
                .shape = crate::StorageShape::Sum(case_types);
            let source = self
                .record_sources
                .get_mut(record)
                .ok_or_else(|| unserved("record identity"))?;
            source.fields = field_symbols;
            source.cases = case_symbols;
            self.admitted_declarations.include(symbol);
            if let Err(position) = self.value_records.binary_search(&record) {
                self.value_records.insert(position, record);
            }
            return Ok(ValueType::record(record));
        }
        let copyable = data.properties.multiplicity == language_core::Multiplicity::Unrestricted;
        if copyable
            && !declared
                .iter()
                .chain(case_types.iter().flat_map(|case| &case.fields))
                .all(|field| copy_field_is_unrestricted(field.value_type, &self.records))
        {
            return Err(unserved("copy data with an owned field"));
        }
        let shape = if data.supply_mode == language_core::DataSupplyMode::BoundaryOpaque {
            match std::num::NonZeroU32::new(
                u32::try_from(data.lifetime_parameters.len())
                    .map_err(|_| unserved("opaque lifetime binder count exceeds u32"))?,
            ) {
                None => crate::StorageShape::Opaque,
                Some(lifetime_count) => crate::StorageShape::BorrowingOpaque { lifetime_count },
            }
        } else if case_types.is_empty() {
            crate::StorageShape::Record(declared)
        } else {
            crate::StorageShape::Sum(case_types)
        };
        // An argument that is this reading's own `const` or value input
        // (`Index<Limit>` while `Limit` is rigid) makes the requires name that
        // input, so the record belongs to this checking machine like an array
        // sized by one.
        // The application already retains and checks every static operand.
        // Only a declaration predicate needs those operands as proof terms;
        // a record indexed by an enum need not reinterpret it as an integer.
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
                return Err(unserved(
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
        // The declaration's `requires`, read once the fields and cases it
        // names have their identities, by the clause reader the machine
        // contracts use.
        let root = crate::body::self_place().ok_or_else(|| unserved("self place identity"))?;
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &bound,
            owner: SymbolHandle::invalid(),
            result: ResultTerm::Absent("result in a data clause"),
            formal_fields: false,
            logical: None,
            subject: Some(DataSubject {
                value_type: ValueType::record(record),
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
        // The `requires` name the template's binders. Under an application
        // each stands for its argument, so `T == i32` in `Value<T>` read as
        // `Value<i32>` compares `i32` with `i32`. The arguments are written
        // in the application's own source frame.
        let clause_frame = application.as_ref().map(|application| {
            std::sync::Arc::new(crate::source_state::SourceTypeScope {
                parent: Some(application.scope.clone()),
                substitutions: application.substitutions.clone(),
                rigid_parameters: Vec::new(),
            })
        });
        let outer_frame =
            clause_frame.map(|frame| std::mem::replace(&mut self.source_scope, frame));
        let read = self.with_subject_clause_calls(id, vec![ValueType::record(record)], |program| {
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
        let mut requires = read?;
        // dependent_values.md: "A data declaration's field qualifications
        // and `requires` clauses define its default domain". A field in a
        // domain with predicates owes them as clauses of this type, over
        // the field (`predicates`).
        let declared = self
            .records
            .get(record)
            .ok_or_else(|| unserved("record identity"))?;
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
        self.with_subject_clause_calls(id, vec![ValueType::record(record)], |program| {
            for (field, value_type) in fields {
                let path = [semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                    field,
                )];
                requires.extend(program.field_predicates(id, &path, value_type)?);
            }
            Ok(())
        })?;
        let member_field_types: Vec<crate::source_state::types::TypeReferenceHandle> = typed
            .data_members(data)
            .iter()
            .filter_map(|member| match member {
                DataMember::Field(field) if !is_erased(field) => Some(field.type_reference),
                _ => None,
            })
            .collect();
        let declared_field_ids: Vec<(StructuralFieldId, ValueType)> = self
            .records
            .get(record)
            .ok_or_else(|| unserved("record identity"))?
            .fields()
            .iter()
            .map(|field| (field.id, field.value_type))
            .collect();
        for ((field_id, value_type), type_reference) in
            declared_field_ids.into_iter().zip(member_field_types)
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
        // A payload's domain holds only of a value in its case
        // (data_and_literals.md: "case-dependent projections require
        // established case knowledge"). It is owed as the clause an author
        // would write in the declaration's `requires`: the value is in that
        // case and its payload meets the predicates, or it is in another
        // case. Construction proves it and a case test assumes it, like any
        // other data clause.
        self.with_subject_clause_calls(id, vec![ValueType::record(record)], |program| {
            let in_case = |case| semantic_vocabulary::Proposition::StructuralCaseMembership {
                subject: semantic_vocabulary::StructuralCaseSubject::new(root, Vec::new()),
                case,
            };
            for (position, (case, fields)) in cases.iter().enumerate() {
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
                let mut disjuncts = vec![canonical::conjunction(owed, id)?];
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
        self.records
            .get_mut(record)
            .ok_or_else(|| unserved("record identity"))?
            .requires = requires;
        self.admitted_declarations.include(symbol);
        if self.type_purpose == crate::read::storage_metadata::TypePurpose::Value
            && let Err(position) = self.value_records.binary_search(&record)
        {
            self.value_records.insert(position, record);
        }
        if let Some(selection) = data.cleanup_selection {
            let executable = if self.is_generic_check_form()
                && self
                    .typed
                    .expression_table
                    .static_machine_application_is_valid(selection.application)
            {
                let registered = self
                    .typed
                    .expression_table
                    .static_machine_application(selection.application)
                    .registration_operation;
                self.entered_machine(registered)
                    .ok_or_else(|| unserved("selected cleanup application has no machine body"))?
            } else {
                self.ordinary_application_target(id, selection.application)?
            };
            self.pending_cleanup.push((record, executable));
        }
        Ok(ValueType::record(record))
    }
}
