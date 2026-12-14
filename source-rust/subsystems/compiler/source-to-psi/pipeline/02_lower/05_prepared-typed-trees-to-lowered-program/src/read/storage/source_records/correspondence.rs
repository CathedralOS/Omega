//! Source record correspondence, access-plan region validation, and declaration publication.

use semantic_vocabulary::{MachineId, StructuralTypeId};
use symbols::SymbolHandle;
use terminal_check_tables::{Checked, Construct};

use super::applications::{checked_source_application, same_application, same_substitutions};
use super::{malformed, reference_storage_identity, semantic_reference_with_plan};
use crate::body::RecordType;
use crate::read::Program;
use crate::read::places::RecordSource;
use crate::source_state::data::DataDefinition;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use crate::source_state::{
    SourceFieldCorrespondence, SourceRecordCorrespondence, SourceTypeApplication,
};

impl Program<'_> {
    pub(in crate::read) fn layout_plan(
        &self,
        reference: TypeReferenceHandle,
    ) -> Option<(usize, &crate::source_state::PlanLaidLayout)> {
        let plans = &self.shared.layout_plans;
        if plans.is_empty() {
            return None;
        }
        let reference = self
            .typed
            .type_reference_table
            .peeled_type_reference(reference);
        let identity = self.typed.normalized_type_identity(reference);
        let position = plans.partition_point(|(candidate, _)| *candidate < identity);
        let &(candidate, index) = plans.get(position)?;
        (identity == candidate).then(|| (index, &self.typed.plan_laid_layouts[index]))
    }

    pub(in crate::read) fn semantic_reference(
        &self,
        reference: TypeReferenceHandle,
        machine: MachineId,
    ) -> Checked<TypeReferenceHandle> {
        semantic_reference_with_plan(self.typed, reference, machine, || {
            self.layout_plan(reference).map(|(_, plan)| plan)
        })
    }

    pub(in crate::read) fn source_record_application(
        &mut self,
        data: &DataDefinition,
        reference: TypeReferenceHandle,
        semantic: TypeReferenceHandle,
        machine: MachineId,
    ) -> Checked<SourceTypeApplication> {
        let executable_storage = !self.mathematical;
        let data_key = (std::ptr::from_ref(data) as usize, executable_storage);
        let empty_scope = self.source_scope.substitutions.is_empty()
            && self.source_scope.parent.is_none()
            && self.source_scope.rigid_parameters.is_empty();
        if empty_scope
            && let Some(origin) = data.generic_instance
            && let Some((template_symbol, substitutions)) =
                self.validated_record_applications.get(&data_key)
        {
            let typed = self.typed;
            let selected = typed
                .data_application_definition(semantic)
                .or_else(|| typed.closed_data_definition(semantic));
            if typed
                .type_reference_table
                .contains_type_reference(reference)
                && data.symbol.is_valid()
                && data.type_parameters.is_empty()
                && selected.is_some_and(|selected| std::ptr::eq(selected, data))
                && typed.type_reference_table.contains_type_reference(origin)
            {
                let origin_identity = typed.normalized_type_identity(origin);
                let unconstrained = typed
                    .type_reference_table
                    .unconstrained_type_reference(semantic);
                if origin_identity == typed.normalized_type_identity(semantic)
                    && typed.layout_storage_arguments(unconstrained).is_none()
                    && typed.normalized_type_identity(unconstrained) == origin_identity
                    && typed.data_constructor_definition(semantic, *template_symbol) == Some(data)
                {
                    return Ok(SourceTypeApplication {
                        reference,
                        substitutions: substitutions.clone(),
                        scope: self.source_scope.clone(),
                    });
                }
            }
        }
        let application = checked_source_application(
            self.typed,
            data,
            reference,
            semantic,
            machine,
            self.source_scope.clone(),
            true,
            executable_storage,
        )?;
        if empty_scope
            && let Some(origin) = data.generic_instance
            && let TypeReferenceNode::Generic { base_symbol, .. } =
                self.typed.type_reference_table.type_reference(origin)
        {
            let selected = self
                .typed
                .data_application_definition(semantic)
                .or_else(|| self.typed.closed_data_definition(semantic));
            let unconstrained = self
                .typed
                .type_reference_table
                .unconstrained_type_reference(semantic);
            if selected.is_some_and(|selected| std::ptr::eq(selected, data))
                && self.typed.layout_storage_arguments(unconstrained).is_none()
                && self.typed.normalized_type_identity(unconstrained)
                    == self.typed.normalized_type_identity(origin)
            {
                self.validated_record_applications
                    .insert(data_key, (*base_symbol, application.substitutions.clone()));
            }
        }
        Ok(application)
    }

    pub(in crate::read) fn record_application(
        &mut self,
        machine: MachineId,
        record: StructuralTypeId,
        reference: TypeReferenceHandle,
    ) -> Checked<()> {
        let (source_declaration, already_checked) = {
            let source = terminal_check_tables::row(
                &self.record_sources,
                record,
                machine,
                Construct::Machine,
            )?;
            let already_checked = source.application.as_ref().is_some_and(|application| {
                application.reference == reference
                    && std::sync::Arc::ptr_eq(&application.scope, &self.source_scope)
            });
            (source.declaration, already_checked)
        };
        let semantic = self.semantic_reference(reference, machine)?;
        let data = self
            .typed
            .data_application_definition(semantic)
            .or_else(|| self.typed.closed_data_definition(semantic))
            .ok_or_else(|| {
                malformed(
                    machine,
                    "record source application has no retained declaration",
                )
            })?;
        if data.symbol != source_declaration {
            return Err(malformed(
                machine,
                "record source application changed its declaration",
            ));
        }
        // A previous read of this exact occurrence in the same lexical scope
        // already checked its template, members, regions and substitutions.
        if already_checked {
            return Ok(());
        }
        let application = self.source_record_application(data, reference, semantic, machine)?;
        let source = self
            .record_sources
            .get_mut(record)
            .ok_or_else(|| malformed(machine, "record source is outside its table"))?;
        if let Some(retained) = &source.application
            && !same_application(self.typed, retained, &application)
        {
            return Err(malformed(
                machine,
                "one record identity was reused for another complete application",
            ));
        }
        if source.application.is_none() {
            source.application = Some(application);
        }
        Ok(())
    }

    /// Retain the source declaration for each type, case and field. These
    /// declarations produced the storage; a policy's returned descriptions
    /// cannot create those links, including for empty records or cases.
    pub(crate) fn publish_source_declarations(
        &self,
        machine: MachineId,
        records: &[SourceRecordCorrespondence],
        module: &mut terminal_psi::TerminalModule,
    ) -> Checked<()> {
        if records.is_empty() {
            return Ok(());
        }
        let mut identities = std::mem::take(&mut module.identities).into_builder();
        let result = (|| {
            for source in records {
                let dense = usize::try_from(source.record.get() - 1).ok();
                let position = if let Some(index) = dense
                    && module
                        .types
                        .structural_types
                        .get(index)
                        .is_some_and(|row| row.id == source.record)
                {
                    index
                } else {
                    module
                        .types
                        .structural_types
                        .binary_search_by_key(&source.record, |row| row.id)
                        .map_err(|_| {
                            malformed(machine, "source fields lost their canonical record")
                        })?
                };
                let declaration = &mut module.types.structural_types[position];
                let (identity, _) =
                    crate::source_state::reflection::construction::exact_symbol_identity(
                        self.typed,
                        source.declaration,
                    )
                    .map_err(|_| {
                        malformed(machine, "canonical type lost its exact source declaration")
                    })?;
                if !declaration.declaration_identity.is_absent() {
                    return Err(malformed(
                        machine,
                        "canonical type source declaration was already published",
                    ));
                }
                declaration.declaration_identity = identities.intern(&identity);
                let shape = &mut declaration.shape;
                let original = self.data_type(machine, source.record)?;
                let source_record = terminal_check_tables::row(
                    &self.record_sources,
                    source.record,
                    machine,
                    Construct::Machine,
                )?;
                if shape.cases().len() != original.cases().len()
                    || shape.cases().len() != source_record.cases.len()
                {
                    return Err(malformed(
                        machine,
                        "canonical/source case declaration rosters differ",
                    ));
                }
                for ((case, original), (symbol, _)) in shape
                    .cases_mut()
                    .iter_mut()
                    .zip(original.cases())
                    .zip(&source_record.cases)
                {
                    if case.id != original.id || !case.declaration_identity.is_absent() {
                        return Err(malformed(
                            machine,
                            "canonical case changed its source declaration coordinate",
                        ));
                    }
                    let (identity, _) =
                        crate::source_state::reflection::construction::exact_symbol_identity(
                            self.typed, *symbol,
                        )
                        .map_err(|_| {
                            malformed(machine, "canonical case lost its exact source declaration")
                        })?;
                    case.declaration_identity = identities.intern(&identity);
                }
                let mut fields = Vec::with_capacity(source.fields.len());
                for field in &source.fields {
                    let (identity, _) =
                        crate::source_state::reflection::construction::exact_symbol_identity(
                            self.typed,
                            field.declaration,
                        )
                        .map_err(|_| {
                            malformed(machine, "canonical field lost its exact source declaration")
                        })?;
                    fields.push((field.field, identities.intern(&identity)));
                }
                if fields.len() > 1 {
                    fields.sort_unstable_by_key(|(field, ..)| *field);
                }
                if (fields.len() > 1 && fields.windows(2).any(|pair| pair[0].0 == pair[1].0))
                    || shape.fields().count() != fields.len()
                {
                    return Err(malformed(
                        machine,
                        "canonical/source field declaration rosters differ",
                    ));
                }
                for field in shape.fields_mut() {
                    let position = if fields.len() == 1 {
                        if fields[0].0 == field.id {
                            0
                        } else {
                            return Err(malformed(
                                machine,
                                "canonical field has no source declaration",
                            ));
                        }
                    } else {
                        fields
                            .binary_search_by_key(&field.id, |(field, ..)| *field)
                            .map_err(|_| {
                                malformed(machine, "canonical field has no source declaration")
                            })?
                    };
                    if !field.declaration_identity.is_absent() {
                        return Err(malformed(
                            machine,
                            "canonical field source declaration was already published",
                        ));
                    }
                    field.declaration_identity = fields[position].1;
                }
            }
            Ok(())
        })();
        module.identities = identities.build();
        result
    }

    /// A rule's field coordinate comes from the same source row that minted
    /// this record's fields. Matching names or positions alone would allow
    /// another record application to lend it permission.
    pub(crate) fn access_plan_regions(
        &self,
        machine: MachineId,
        record: StructuralTypeId,
        subject: TypeReferenceHandle,
        schema: &schema_reflection::SemanticSchemaGraph,
        identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    ) -> Checked<
        Vec<(
            schema_reflection::SchemaNodeHandle,
            Option<Vec<terminal_psi::StructuralPathSegment>>,
        )>,
    > {
        use schema_reflection::SchemaNode;
        use terminal_psi::StructuralPathSegment;
        let source =
            terminal_check_tables::row(&self.record_sources, record, machine, Construct::Machine)?;
        let declared = self.data_type(machine, record)?;
        let generic_template_subject =
            !schema.declaration().parameter_references.is_empty() && source.application.is_some();
        let effective_subject = if generic_template_subject {
            source
                .application
                .as_ref()
                .expect("checked above")
                .reference
        } else {
            subject
        };
        let semantic = self.semantic_reference(effective_subject, machine)?;
        let data = self
            .typed
            .data_application_definition(semantic)
            .or_else(|| self.typed.closed_data_definition(semantic))
            .ok_or_else(|| {
                malformed(
                    machine,
                    "access plan subject has no retained data declaration",
                )
            })?;
        let template_symbol = |def: &DataDefinition| match def.generic_instance {
            Some(origin) => match self.typed.type_reference_table.type_reference(origin) {
                TypeReferenceNode::Generic { base_symbol, .. } => *base_symbol,
                _ => def.symbol,
            },
            None => def.symbol,
        };
        if generic_template_subject {
            let subject_semantic = self.semantic_reference(subject, machine)?;
            let subject_data = self
                .typed
                .data_application_definition(subject_semantic)
                .or_else(|| self.typed.closed_data_definition(subject_semantic))
                .ok_or_else(|| {
                    malformed(
                        machine,
                        "access plan subject has no retained data declaration",
                    )
                })?;
            if template_symbol(subject_data) != template_symbol(data) {
                return Err(malformed(
                    machine,
                    "access plan subject differs from its record application",
                ));
            }
        }
        let scope = source
            .application
            .as_ref()
            .map(|application| application.scope.clone())
            .unwrap_or_else(|| self.source_scope.clone());
        let actual = checked_source_application(
            self.typed,
            data,
            effective_subject,
            semantic,
            machine,
            scope,
            true,
            !self.mathematical,
        )?;
        let same = match &source.application {
            Some(retained) => {
                // A policy on T describes T's fields in any representation.
                // A policy on a specific storage application still names it
                // exactly. Paths below always use this actual record's field IDs.
                let reference = if semantic == effective_subject {
                    self.semantic_reference(retained.reference, machine)?
                } else {
                    retained.reference
                };
                retained.scope.type_identity(self.typed, reference)
                    == actual.type_identity(self.typed)
                    && same_substitutions(self.typed, retained, &actual)
            }
            None => {
                actual.substitutions.is_empty()
                    && self
                        .typed
                        .type_identity_text(self.typed.normalized_type_identity(semantic))
                        .as_deref()
                        == Some(declared.identity.as_str())
            }
        };
        if data.symbol != source.declaration || !same {
            return Err(malformed(
                machine,
                "access plan subject differs from its record application",
            ));
        }
        let owner_symbol = if generic_template_subject {
            template_symbol(data)
        } else {
            data.symbol
        };
        let (owner, _) = crate::source_state::reflection::construction::exact_symbol_identity(
            self.typed,
            owner_symbol,
        )
        .map_err(|_| malformed(machine, "access schema lost its subject identity"))?;
        let application = crate::source_state::reflection::construction::schema_type_identity(
            self.typed,
            effective_subject,
            data.symbol,
        )
        .map_err(|_| malformed(machine, "access schema lost its complete type application"))?;
        if schema.declaration().owner_identity != owner
            || (schema.declaration().parameter_references.is_empty()
                && schema.declaration().application_identity.as_deref()
                    != Some(application.as_str()))
        {
            return Err(malformed(
                machine,
                "access schema describes another subject application",
            ));
        }
        if !member_rosters_match(declared, source) {
            return Err(malformed(machine, "record/source member rosters differ"));
        }
        let mut fields = Vec::new();
        let mut append = |symbols: &[SymbolHandle],
                          declared: &[crate::body::RecordField],
                          case: Option<(semantic_vocabulary::StructuralCaseId, &str)>|
         -> Checked<()> {
            for (symbol, field) in symbols.iter().zip(declared) {
                let (identity, _) =
                    crate::source_state::reflection::construction::exact_symbol_identity(
                        self.typed, *symbol,
                    )
                    .map_err(|_| {
                        malformed(machine, "access field lost its source declaration identity")
                    })?;
                let mut path = Vec::with_capacity(if case.is_some() { 2 } else { 1 });
                if let Some((case, _)) = case {
                    path.push(StructuralPathSegment::Case(case));
                }
                path.push(StructuralPathSegment::Field(
                    identities.intern(&field.identity),
                ));
                fields.push((
                    identity,
                    path,
                    case.map(|(_, identity)| identity.to_owned()),
                ));
            }
            Ok(())
        };
        append(&source.fields, declared.fields(), None)?;
        for ((symbol, symbols), case) in source.cases.iter().zip(declared.cases()) {
            let (identity, _) =
                crate::source_state::reflection::construction::exact_symbol_identity(
                    self.typed, *symbol,
                )
                .map_err(|_| {
                    malformed(machine, "access case lost its source declaration identity")
                })?;
            append(symbols, &case.fields, Some((case.id, &identity)))?;
        }
        fields.sort_unstable_by(|left, right| left.0.cmp(&right.0));
        if fields.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(malformed(
                machine,
                "access fields repeat a source declaration",
            ));
        }
        let governed = schema.governed_fields().map_err(|_| {
            malformed(
                machine,
                "access schema has no complete subject field roster",
            )
        })?;
        let mut regions = Vec::with_capacity(governed.len() + 1);
        regions.push((schema.root(), Some(Vec::new())));
        for (node, field) in governed {
            let index = fields
                .binary_search_by(|candidate| candidate.0.cmp(&field.member_identity))
                .map_err(|_| malformed(machine, "access schema field belongs to another record"))?;
            let (_, path, case_identity) = &fields[index];
            match (case_identity, schema.node(field.owner_case)) {
                (Some(identity), SchemaNode::Case(case))
                    if field.owner_case.is_valid() && identity == &case.member_identity => {}
                (None, _) if !field.owner_case.is_valid() => {}
                _ => {
                    return Err(malformed(
                        machine,
                        "access schema field belongs to another case declaration",
                    ));
                }
            }
            regions.push((node, (!field.erased).then(|| path.clone())));
        }
        regions.sort_unstable_by_key(|(node, _)| *node);
        Ok(regions)
    }

    // Collection values carry their borrow regions separately. A physical view
    // row may be shared by values from different binders, but its access,
    // element type and qualifications must still match this source occurrence.
    fn sequence_element_matches(
        &self,
        machine: MachineId,
        owner: SymbolHandle,
        mut source: SourceTypeApplication,
        mut element: StructuralTypeId,
        mut qualification: crate::body::Qualification,
        intermediate_element_view: bool,
    ) -> Checked<bool> {
        for _ in 0..self.records.len() {
            let Some(row) = self.records.get(element) else {
                return Ok(false);
            };
            let Some(view) =
                crate::read::source_views::source_view(self.typed, source.clone(), owner, machine)?
            else {
                let plain_intermediate = intermediate_element_view
                    && !matches!(
                        row.shape,
                        crate::StorageShape::PrimitiveScalar { qualification, .. }
                            if !qualification.is_none()
                    );
                if !qualification.is_none() || plain_intermediate {
                    source.reference = self
                        .typed
                        .type_reference_table
                        .unconstrained_type_reference(source.reference);
                }
                let expected = self
                    .typed
                    .type_identity_text(source.type_identity(self.typed));
                return Ok(expected.is_some_and(|identity| {
                    let constant_owner = self
                        .record_sources
                        .get(element)
                        .and_then(|source| source.constant_input_owner);
                    crate::read::places::storage_identity_for_inputs(identity, constant_owner)
                        == row.identity
                }));
            };
            match view.kind {
                crate::read::source_views::SourceViewKind::Bytes(bytes) => {
                    let domains = bytes
                        .domains
                        .iter()
                        .try_fold(crate::body::DomainSet::EMPTY, |set, &domain| {
                            set.with(domain)
                        });
                    return Ok(
                        row.shape == crate::StorageShape::ByteSequence(bytes.carrier)
                            && qualification.policy.is_none()
                            && domains == Some(qualification.domains),
                    );
                }
                crate::read::source_views::SourceViewKind::Elements(elements) => {
                    let crate::StorageShape::ElementView {
                        element: nested,
                        qualification: nested_qualification,
                        access,
                    } = row.shape
                    else {
                        return Ok(false);
                    };
                    if !qualification.is_none() || access != elements.access {
                        return Ok(false);
                    }
                    source = view.slice.element;
                    element = nested;
                    qualification = nested_qualification;
                }
            }
        }
        Ok(false)
    }

    pub(crate) fn source_record_correspondence(
        &self,
        machine: MachineId,
    ) -> Checked<Vec<SourceRecordCorrespondence>> {
        if self.records.len() != self.record_sources.len() {
            return Err(malformed(machine, "record/source catalogs differ"));
        }
        let mut found = Vec::new();
        for (record, declaration) in self.records.iter() {
            let source = terminal_check_tables::row(
                &self.record_sources,
                record,
                machine,
                Construct::Machine,
            )?;
            if self
                .witness_index(source.declaration)
                .is_ok_and(|index| self.package_witnesses[index].1 == record)
            {
                let reference = source
                    .application
                    .as_ref()
                    .ok_or_else(|| {
                        malformed(machine, "abstract package referent lost its source type")
                    })?
                    .reference;
                if !matches!(declaration.shape, crate::StorageShape::Opaque)
                    || self.typed.package_qualified_type_identity_text(reference)
                        != declaration.identity
                    || self
                        .typed
                        .type_reference_table
                        .type_reference(reference)
                        .as_named_symbol()
                        != Some(source.declaration)
                {
                    return Err(malformed(
                        machine,
                        "abstract package referent changed its binder",
                    ));
                }
                continue;
            }
            if let crate::StorageShape::TypeParameter(rigid) = declaration.shape {
                let retained = self
                    .rigid_storage
                    .get(rigid.0 as usize)
                    .and_then(Option::as_ref)
                    .filter(|parameter| parameter.rigid == rigid && parameter.storage == record)
                    .ok_or_else(|| {
                        malformed(machine, "symbolic storage lost its original binder")
                    })?;
                let application = source
                    .application
                    .as_ref()
                    .ok_or_else(|| malformed(machine, "symbolic storage lost its source type"))?;
                if retained.declaration != source.declaration
                    || !source.fields.is_empty()
                    || !source.cases.is_empty()
                    || !application.substitutions.is_empty()
                    || self
                        .typed
                        .package_qualified_type_identity_text(application.reference)
                        != declaration.identity
                    || self
                        .typed
                        .type_reference_table
                        .type_reference(application.reference)
                        .as_named_symbol()
                        != Some(source.declaration)
                {
                    return Err(malformed(
                        machine,
                        "symbolic storage changed its declaring type parameter",
                    ));
                }
                continue;
            }
            if self.is_access_projection_record(record) {
                continue;
            }
            // Activation storage has two compiler-owned byte rows: the sealed
            // core `ActivationClaim` descriptor and each claim bound's owned
            // backing (resources/activation_storage.md).
            if let crate::StorageShape::ByteSequence(carrier) = declaration.shape
                && source.fields.is_empty()
                && source.cases.is_empty()
                && match carrier {
                    terminal_psi::ByteSequenceCarrier::BorrowedView {
                        access: Some(terminal_psi::StructuralAccess::MutableBorrow),
                    } => self.typed.symbols.sealed_intrinsic(source.declaration)
                        == Some(
                            language_core::sealed_intrinsics::SealedIntrinsic::ActivationClaimData,
                        ),
                    terminal_psi::ByteSequenceCarrier::BoundedOwned { capacity } => {
                        !source.declaration.is_valid()
                            && self.activation_backings.contains(&(capacity, record))
                    }
                    _ => false,
                }
            {
                continue;
            }
            if let crate::StorageShape::ByteSequence(_) = declaration.shape {
                if !crate::read::bytes::byte_record_source_matches(
                    self.typed,
                    machine,
                    declaration,
                    source,
                )? {
                    return Err(malformed(
                        machine,
                        "byte storage has nominal or invalid source custody",
                    ));
                }
                // A literal defines its own claim-free structural byte type.
                // Its source and contents stay on the establishment operation;
                // neither that type nor a source view mints a nominal schema.
                continue;
            }
            if let crate::StorageShape::Reference { referent, access } = declaration.shape {
                let application = source.application.as_ref().ok_or_else(|| {
                    malformed(
                        machine,
                        "reference storage has no retained source occurrence",
                    )
                })?;
                let table = &self.typed.type_reference_table;
                if !table.contains_type_reference(application.reference) {
                    return Err(malformed(machine, "reference source type is unavailable"));
                }
                let TypeReferenceNode::Reference {
                    referee,
                    access: source_access,
                    ..
                } = table.type_reference(application.reference)
                else {
                    return Err(malformed(
                        machine,
                        "reference source has another type constructor",
                    ));
                };
                let expected_access = match source_access {
                    language_core::ReferenceAccess::Shared => {
                        terminal_psi::StructuralAccess::SharedBorrow
                    }
                    language_core::ReferenceAccess::Mutable => {
                        terminal_psi::StructuralAccess::MutableBorrow
                    }
                    language_core::ReferenceAccess::WriteOnly => {
                        terminal_psi::StructuralAccess::WriteOnlyBorrow
                    }
                };
                let identity = |scope: &crate::source_state::SourceTypeScope, reference| {
                    reference_storage_identity(self.typed, scope, reference)
                };
                if expected_access != access
                    || source.declaration.is_valid()
                    || !source.fields.is_empty()
                    || !source.cases.is_empty()
                    || !application.substitutions.is_empty()
                {
                    return Err(malformed(
                        machine,
                        "reference storage disagrees with its declared access or source metadata",
                    ));
                }
                let reference_identity =
                    identity(&application.scope, application.reference).map(|identity| {
                        let identity = self.reference_identity_for_referent(identity, referent);
                        crate::read::places::storage_identity_for_inputs(
                            identity,
                            source.constant_input_owner,
                        )
                    });
                if reference_identity.as_deref() != Some(declaration.identity.as_str()) {
                    let mut refusal =
                        malformed(machine, "reference storage has another declared type");
                    refusal.detail.push_str(&format!(
                        " (source {reference_identity:?}, storage {:?})",
                        declaration.identity,
                    ));
                    return Err(refusal);
                }
                let expected = identity(&application.scope, *referee);
                let referent_record = self
                    .access_view_for_carrier(referent)
                    .map_or(referent, |view| view.layout_record);
                let actual = self
                    .record_sources
                    .get(referent_record)
                    .and_then(|source| source.application.as_ref())
                    .and_then(|source| identity(&source.scope, source.reference));
                if actual.is_none() || actual != expected {
                    let mut refusal = malformed(
                        machine,
                        "reference and its referent have different source types",
                    );
                    refusal.detail.push_str(&format!(
                        " (reference {:?}, expected referent {expected:?}, retained referent {actual:?})",
                        declaration.identity,
                    ));
                    return Err(refusal);
                }
                continue;
            }
            if let crate::StorageShape::ElementView {
                element,
                qualification,
                access,
            } = declaration.shape
            {
                let application = source.application.as_ref().ok_or_else(|| {
                    malformed(machine, "sequence storage has no retained source type")
                })?;
                let (source_access, identity, slice_element) = if let Some(view) =
                    crate::read::source_views::source_view(
                        self.typed,
                        application.clone(),
                        source.region_owner,
                        machine,
                    )? {
                    let crate::read::source_views::SourceViewKind::Elements(elements) = view.kind
                    else {
                        return Err(malformed(
                            machine,
                            "sequence storage changes its source view carrier",
                        ));
                    };
                    (
                        elements.access,
                        crate::read::places::storage_identity_for_inputs(
                            elements.identity,
                            source.constant_input_owner,
                        ),
                        view.slice.element,
                    )
                } else if access.is_none()
                    && crate::read::type_parameters::is_reflection_callable_info_carrier(
                        self.typed,
                        application.reference,
                    )
                    && let crate::source_state::types::TypeReferenceNode::FixedArray {
                        element_type,
                        ..
                    } = *self
                        .typed
                        .type_reference_table
                        .type_reference(application.reference)
                {
                    let element_identity = self.data_type(machine, element)?.identity.clone();
                    (
                        None,
                        crate::read::places::storage_identity_for_inputs(
                            format!("[{element_identity}]"),
                            source.constant_input_owner,
                        ),
                        SourceTypeApplication {
                            reference: element_type,
                            substitutions: Vec::new(),
                            scope: application.scope.clone(),
                        },
                    )
                } else {
                    return Err(malformed(
                        machine,
                        "sequence storage has no exact source view declaration",
                    ));
                };
                if source_access != access
                    || identity != declaration.identity
                    || source.declaration.is_valid()
                    || !source.fields.is_empty()
                    || !source.cases.is_empty()
                    || !application.substitutions.is_empty()
                {
                    return Err(malformed(
                        machine,
                        "sequence storage disagrees with its declared type or access",
                    ));
                }
                if !self.sequence_element_matches(
                    machine,
                    source.region_owner,
                    slice_element,
                    element,
                    qualification,
                    self.intermediate_element_views.contains(record),
                )? {
                    return Err(malformed(
                        machine,
                        "sequence element has another source type",
                    ));
                }
                continue;
            }
            if matches!(
                declaration.shape,
                crate::StorageShape::FixedArray { .. }
                    | crate::StorageShape::PrimitiveScalar { .. }
                    | crate::StorageShape::AtomicCell(..)
            ) {
                // These physical shapes have no nominal declaration or
                // field schema; a builtin atomic cell such as `AtomicU32`
                // is one too. Their actual type reference is retained,
                // but cannot mint nominal source authority.
                if source.declaration.is_valid()
                    || !source.fields.is_empty()
                    || !source.cases.is_empty()
                    || match (&declaration.shape, &source.application) {
                        (crate::StorageShape::FixedArray { .. }, None) => false,
                        (_, Some(application)) => {
                            !self
                                .typed
                                .type_reference_table
                                .contains_type_reference(application.reference)
                                || !application.substitutions.is_empty()
                        }
                        (_, None) => true,
                    }
                {
                    return Err(malformed(
                        machine,
                        "physical array storage has nominal or missing source custody",
                    ));
                }
                continue;
            }
            let mut retained = correspondence(record, declaration, source, machine)?;
            if let Some(storage) = source
                .application
                .as_ref()
                .and_then(|application| self.typed.layout_storage_arguments(application.reference))
            {
                retained.policy = self
                    .typed
                    .static_operand_from_type_reference(storage.policy)
                    .map_err(|reason| malformed(machine, reason))?
                    .symbol;
            }
            if let Some((ordinal, plan)) = source
                .application
                .as_ref()
                .and_then(|application| self.layout_plan(application.reference))
            {
                let ordinal = u32::try_from(ordinal)
                    .map_err(|_| malformed(machine, "source layout coordinate overflows"))?;
                let crate::source_state::PlanLaidRealizations::TargetInputs(span) =
                    plan.realizations
                else {
                    return Err(malformed(
                        machine,
                        "source layout without its target input roster",
                    ));
                };
                let members = self
                    .typed
                    .plan_laid_target_layouts
                    .span(span)
                    .ok_or_else(|| malformed(machine, "source layout members are unavailable"))?;
                retained.schema = plan.schema_symbol;
                if retained.policy != plan.policy_symbol {
                    return Err(malformed(
                        machine,
                        "source layout changed its selected policy",
                    ));
                }
                retained.layout = Some(crate::source_state::SourceLayoutPlanCoordinate {
                    ordinal,
                    application: plan.application,
                });
                retained.realizations = span
                    .handles()
                    .zip(members)
                    .map(|(handle, member)| {
                        crate::source_state::SourceLayoutRealizationCoordinate {
                            target: member.target.as_str().to_owned(),
                            member: handle,
                        }
                    })
                    .collect();
                retained
                    .realizations
                    .sort_unstable_by(|left, right| left.target.cmp(&right.target));
            }
            found.push(retained);
        }
        Ok(found)
    }
}

fn member_rosters_match(declaration: &RecordType, source: &RecordSource) -> bool {
    source.fields.len() == declaration.fields().len()
        && source.erased.len() == declaration.erased.len()
        && source.cases.len() == declaration.cases().len()
        && source
            .cases
            .iter()
            .zip(declaration.cases())
            .all(|((_, fields), case)| fields.len() == case.fields.len())
}

pub(super) fn correspondence(
    record: StructuralTypeId,
    declaration: &RecordType,
    source: &RecordSource,
    machine: MachineId,
) -> Checked<SourceRecordCorrespondence> {
    // A declaration nothing names as a type has no occurrence to retain
    // (`data Unused { .. }` in a judged source). `record_definition` reads
    // one only for a declaration with no type parameter that is no generic
    // instance, so the declaration alone identifies the record.
    let application = source.application.clone();
    if !member_rosters_match(declaration, source) {
        return Err(malformed(machine, "record/source member rosters differ"));
    }
    let mut fields = Vec::new();
    let mut append =
        |declared: &[crate::body::RecordField], symbols: &[SymbolHandle]| -> Checked<()> {
            for (field, symbol) in declared.iter().zip(symbols) {
                if !symbol.is_valid() {
                    return Err(malformed(machine, "record field has no declaration"));
                }
                fields.push(SourceFieldCorrespondence {
                    field: field.id,
                    declaration: *symbol,
                    schema: *symbol,
                });
            }
            Ok(())
        };
    append(declaration.fields(), &source.fields)?;
    for (case, (symbol, symbols)) in declaration.cases().iter().zip(&source.cases) {
        if !symbol.is_valid() {
            return Err(malformed(machine, "record case has no declaration"));
        }
        append(&case.fields, symbols)?;
    }
    // An erased field's row is a declaration too, with no storage.
    for (field, symbol) in declaration.erased.iter().zip(&source.erased) {
        if !symbol.is_valid() {
            return Err(malformed(machine, "record field has no declaration"));
        }
        fields.push(SourceFieldCorrespondence {
            field: field.id,
            declaration: *symbol,
            schema: *symbol,
        });
    }
    let cleanup = match (source.cleanup, declaration.cleanup.as_ref()) {
        (None, None) => None,
        (Some(selection), Some(target)) => Some(crate::source_state::SourceRecordCleanup {
            selection,
            target: target.machine,
        }),
        _ => {
            return Err(malformed(
                machine,
                "record cleanup lost its exact source choice",
            ));
        }
    };
    Ok(SourceRecordCorrespondence {
        record,
        declaration: source.declaration,
        application,
        cleanup,
        storage_identity: declaration.identity.clone(),
        schema: source.declaration,
        // These are the declaration's fields. The source owner attaches any
        // evaluated layout and its exact coordinates before returning the row.
        policy: SymbolHandle::invalid(),
        layout: None,
        fields,
        realizations: Vec::new(),
    })
}
