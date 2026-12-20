// Support for `bodies`: materializes existential package witnesses at record
// construction and opens each borrowed package subject once per machine so
// Stage 06 checks projections and calls against the same opening.
use super::*;
use crate::RecordType;
use crate::read::field_openings::FieldOpening;
use crate::side_table_lowering::context::{CaseFieldNames, LoweredRecordMetadata};
use crate::source_state::package_openings::PackageOpeningHandle;
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::StructuralMultiplicity;
use typed_trees::side_table::TypeKind;

impl BodyLowerer<'_, '_> {
    pub(super) fn package_receiver(&self, receiver: ExpressionHandle) -> bool {
        if self.context.package_schemas.is_empty() {
            return false;
        }
        let Some(mut row) = self
            .context
            .effective_expression_type(self.active_spec, receiver)
            .and_then(|ty| self.context.typed.type_pool.row(ty))
        else {
            return false;
        };
        if row.kind == TypeKind::Reference {
            let Some(inner) =
                TypeId::new(row.data_first).and_then(|ty| self.context.typed.type_pool.row(ty))
            else {
                return false;
            };
            row = inner;
        }
        row.kind == TypeKind::Data
            && self
                .context
                .record_for_symbol(row.data_first)
                .is_some_and(|record| {
                    self.context
                        .package_schemas
                        .iter()
                        .any(|schema| schema.record == record)
                })
    }

    fn intern_witness_by_identity(&mut self, identity: &str) -> StructuralTypeId {
        for (id, rec) in self.context.records.iter() {
            if rec.identity == identity {
                return id;
            }
        }
        if let Some(name) = identity
            .strip_prefix("named(name(")
            .and_then(|rest| rest.strip_suffix("))"))
        {
            let existing_id = self
                .context
                .records
                .iter()
                .find_map(|(id, rec)| (rec.identity == name).then_some(id));
            if let Some(existing_id) = existing_id {
                if let Some(rec) = self.context.records.get_mut(existing_id) {
                    rec.identity = identity.to_owned();
                }
                return existing_id;
            }
            let scalar = match name {
                "bool" => Some(ScalarType::Boolean),
                "f32" => Some(ScalarType::IeeeFloat(
                    semantic_vocabulary::IeeeFloatFormat::Binary32,
                )),
                "f64" => Some(ScalarType::IeeeFloat(
                    semantic_vocabulary::IeeeFloatFormat::Binary64,
                )),
                "i" => Some(ScalarType::Integer(IntegerType::unbounded(
                    IntegerSign::Signed,
                ))),
                "u" => Some(ScalarType::Integer(IntegerType::unbounded(
                    IntegerSign::Unsigned,
                ))),
                _ => name
                    .strip_prefix('u')
                    .and_then(|bits| bits.parse::<u16>().ok())
                    .and_then(|bits| IntegerType::new(IntegerSign::Unsigned, bits).ok())
                    .or_else(|| {
                        name.strip_prefix('i')
                            .and_then(|bits| bits.parse::<u16>().ok())
                            .and_then(|bits| IntegerType::new(IntegerSign::Signed, bits).ok())
                    })
                    .map(ScalarType::Integer),
            };
            if let Some(scalar) = scalar {
                return self
                    .context
                    .intern_scalar_element_record(scalar, crate::body::Qualification::NONE);
            }
        }
        let id = self.context.records.push(RecordType {
            multiplicity: StructuralMultiplicity::Unrestricted,
            cleanup: None,
            identity: identity.to_owned(),
            shape: StorageShape::Opaque,
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        });
        self.context.record_metadata.push(LoweredRecordMetadata {
            owner: None,
            field_names: Vec::new(),
            case_names: Vec::new(),
            case_field_names: CaseFieldNames::new(),
        });
        id
    }

    fn substitute_nominal_record_witnesses(
        &mut self,
        record_id: StructuralTypeId,
        binders: &[StructuralTypeId],
        opened: &[StructuralTypeId],
    ) -> Checked<Option<StructuralTypeId>> {
        let Some(original) = self.context.records.get(record_id).cloned() else {
            return Ok(None);
        };
        let mut new_identity = original.identity.clone();
        let mut changed = false;
        for (&formal, &actual) in binders.iter().zip(opened) {
            let (Some(formal_rec), Some(actual_rec)) = (
                self.context.records.get(formal),
                self.context.records.get(actual),
            ) else {
                continue;
            };
            if application_identity::type_identity::package_applications::uses(
                &new_identity,
                &formal_rec.identity,
            ) {
                new_identity = new_identity.replace(&formal_rec.identity, &actual_rec.identity);
                changed = true;
            }
        }
        if !changed {
            return Ok(None);
        }
        for (existing_id, existing) in self.context.records.iter() {
            if existing.identity == new_identity {
                return Ok(Some(existing_id));
            }
        }
        let replacements: Vec<(String, String)> = binders
            .iter()
            .zip(opened)
            .filter_map(|(&formal, &actual)| {
                let formal_id = self.context.records.get(formal)?.identity.clone();
                let actual_id = self.context.records.get(actual)?.identity.clone();
                Some((formal_id, actual_id))
            })
            .collect();
        let mut cloned = original;
        cloned.identity = new_identity;
        let substitute_qualification =
            |context: &mut SideTableContext<'_>, value_type: &mut ValueType| {
                let qual = value_type.qualification();
                if qual.domains.is_empty() {
                    return;
                }
                let mut new_domains = crate::body::DomainSet::EMPTY;
                let mut domain_changed = false;
                for domain in qual.domains.members() {
                    let mut mapped = domain;
                    if let Some(pos) = domain.identity.0.checked_sub(1)
                        && let Some((sym, canonical_args, labels, arg_identities)) =
                            context.generic_access_domains.get(pos as usize).cloned()
                        && sym == domain.declaration.arena_index()
                    {
                        let mut new_ids = arg_identities.clone();
                        let mut id_changed = false;
                        for id_str in &mut new_ids {
                            for (formal_id, actual_id) in &replacements {
                                if id_str.contains(formal_id.as_str()) {
                                    *id_str =
                                        id_str.replace(formal_id.as_str(), actual_id.as_str());
                                    id_changed = true;
                                }
                            }
                        }
                        if id_changed {
                            let new_pos = if let Some(existing) = context
                                .generic_access_domains
                                .iter()
                                .position(|(s, _, _, ids)| *s == sym && ids == &new_ids)
                            {
                                existing
                            } else {
                                let next = context.generic_access_domains.len();
                                context.generic_access_domains.push((
                                    sym,
                                    canonical_args,
                                    labels,
                                    new_ids,
                                ));
                                next
                            };
                            mapped = crate::body::DomainInstance {
                                declaration: domain.declaration,
                                identity: semantic_vocabulary::SemanticDomainId(new_pos as u32 + 1),
                            };
                            let carrier = match *value_type {
                                ValueType::Record(rec, _, _) => Some(ValueType::record(rec)),
                                ValueType::Scalar(s, _) => Some(ValueType::plain(s)),
                                ValueType::Rigid(_) => None,
                            };
                            if !context.issued_domains.iter().any(|(d, _)| *d == mapped) {
                                context.issued_domains.push((mapped, carrier));
                            }
                            domain_changed = true;
                        }
                    }
                    new_domains = new_domains.with(mapped).unwrap_or(new_domains);
                }
                if domain_changed {
                    let new_qual = crate::body::Qualification {
                        policy: qual.policy,
                        domains: new_domains,
                    };
                    *value_type = match *value_type {
                        ValueType::Record(rec, _, regions) => {
                            ValueType::Record(rec, new_qual, regions)
                        }
                        ValueType::Scalar(s, _) => ValueType::Scalar(s, new_qual),
                        other => other,
                    };
                }
            };
        match &mut cloned.shape {
            StorageShape::Record(fields) => {
                for field in fields {
                    substitute_qualification(self.context, &mut field.value_type);
                }
            }
            StorageShape::Sum(cases) => {
                for case in cases {
                    for field in &mut case.fields {
                        substitute_qualification(self.context, &mut field.value_type);
                    }
                }
            }
            _ => {}
        }
        let new_id = self.context.records.push(cloned);
        if let Some(meta) = self.context.record_metadata.get(record_id).cloned() {
            self.context.record_metadata.push(meta);
        }
        Ok(Some(new_id))
    }

    pub(super) fn package_arguments(
        &mut self,
        record: StructuralTypeId,
        fields: &mut [(usize, Expression)],
        source: SourceOrigin,
    ) -> Checked<Vec<StructuralTypeId>> {
        let Some(schema) = self
            .context
            .package_schemas
            .iter()
            .find(|schema| schema.record == record)
        else {
            return Ok(Vec::new());
        };
        let machine_id = self.machine_id;
        let invalid = move || {
            crate::reject(
                machine_id,
                source,
                "conflicting generic arguments: package fields must agree on one concrete type per hidden binder",
            )
        };
        let binders = schema.witnesses.clone();
        let binder_identities: Vec<String> = binders
            .iter()
            .map(|&id| {
                self.context
                    .records
                    .get(id)
                    .map(|rec| rec.identity.clone())
                    .unwrap_or_default()
            })
            .collect();
        let mut arguments = vec![None; binders.len()];
        let mut record_matches: Vec<(usize, String)> = Vec::new();
        let mut scalar_matches: Vec<(usize, ScalarType, crate::body::Qualification)> = Vec::new();
        let mut deferred_record_literals: Vec<(
            usize,
            StructuralTypeId,
            crate::body::Qualification,
            crate::body::Regions,
        )> = Vec::new();
        let mut deferred_callable_fields: Vec<(
            usize,
            semantic_vocabulary::CallableContractId,
            crate::body::Qualification,
        )> = Vec::new();
        for (field_pos, (field, value)) in fields.iter_mut().enumerate() {
            let declared = self
                .context
                .records
                .get(record)
                .and_then(|row| row.fields().get(*field))
                .ok_or_else(invalid)?
                .value_type;
            let mut bind = |formal, actual| {
                if let Some(index) = binders.iter().position(|&binder| binder == formal)
                    && *arguments[index].get_or_insert(actual) != actual
                {
                    return Err(invalid());
                }
                Ok(())
            };
            match (declared, &value.kind) {
                (ValueType::Record(reference, ..), ExpressionKind::Borrow { place, .. }) => {
                    let StorageShape::Reference { referent, access } = self
                        .context
                        .records
                        .get(reference)
                        .ok_or_else(invalid)?
                        .shape
                    else {
                        continue;
                    };
                    if !binders.contains(&referent) {
                        continue;
                    }
                    match place.result {
                        Some(ValueType::Record(actual, ..)) => {
                            bind(referent, actual)?;
                            let concrete = self.context.intern_reference_record(
                                self.machine_id,
                                ValueType::record(actual),
                                access,
                            )?;
                            value.result = Some(ValueType::record(concrete));
                        }
                        Some(ValueType::Scalar(scalar, qual)) => {
                            let actual = self.context.intern_scalar_element_record(scalar, qual);
                            bind(referent, actual)?;
                            let concrete = self.context.intern_reference_record(
                                self.machine_id,
                                ValueType::Scalar(scalar, qual),
                                access,
                            )?;
                            value.result = Some(ValueType::record(concrete));
                        }
                        _ => return Err(invalid()),
                    }
                }
                (ValueType::Record(formal_rec, ..), _) => {
                    if let Some(ValueType::Record(actual_rec, actual_qual, actual_regions)) =
                        value.result
                        && let (Some(formal_row), Some(actual_row)) = (
                            self.context.records.get(formal_rec),
                            self.context.records.get(actual_rec),
                        )
                    {
                        if let (
                            StorageShape::Reference { referent, .. },
                            StorageShape::Reference {
                                referent: actual_referent,
                                ..
                            },
                        ) = (&formal_row.shape, &actual_row.shape)
                            && binders.contains(referent)
                        {
                            bind(*referent, *actual_referent)?;
                            continue;
                        }
                        let witness_refs: Vec<&str> =
                            binder_identities.iter().map(String::as_str).collect();
                        if let Some(found) =
                            application_identity::type_identity::package_applications::supplied(
                                &formal_row.identity,
                                &actual_row.identity,
                                &witness_refs,
                            )
                        {
                            let uninstantiated_record_literal =
                                matches!(value.kind, ExpressionKind::Record { .. })
                                    && !found.is_empty()
                                    && found
                                        .iter()
                                        .all(|(formal_str, actual_str)| formal_str == actual_str);
                            if uninstantiated_record_literal {
                                deferred_record_literals.push((
                                    field_pos,
                                    formal_rec,
                                    actual_qual,
                                    actual_regions,
                                ));
                            } else {
                                for (formal_str, actual_str) in found {
                                    if let Some(idx) =
                                        binder_identities.iter().position(|id| id == formal_str)
                                    {
                                        record_matches.push((idx, actual_str.to_owned()));
                                    }
                                }
                            }
                        }
                    }
                }
                (ValueType::Scalar(ScalarType::Callable(expected), expected_qual), _) => {
                    if matches!(value.kind, ExpressionKind::MachineValue { .. }) {
                        deferred_callable_fields.push((field_pos, expected, expected_qual));
                    }
                    let selected_contract = match &value.kind {
                        ExpressionKind::MachineValue { contract, .. } => Some(*contract),
                        _ => match value.result {
                            Some(ValueType::Scalar(ScalarType::Callable(contract), _)) => {
                                Some(contract)
                            }
                            _ => None,
                        },
                    };
                    let Some(contract) = selected_contract else {
                        continue;
                    };
                    let contracts = &self.context.callables.contracts;
                    let formal = &contracts.get(expected).ok_or_else(invalid)?.signature;
                    let selected = &contracts.get(contract).ok_or_else(invalid)?.signature;
                    let witness_refs: Vec<&str> =
                        binder_identities.iter().map(String::as_str).collect();
                    for (parameter, argument) in formal
                        .parameters
                        .iter()
                        .zip(&selected.parameters)
                        .chain(formal.result.iter().zip(selected.result.iter()))
                    {
                        match (parameter, argument) {
                            (ValueType::Record(binder, ..), ValueType::Record(actual, ..)) => {
                                if binders.contains(binder) {
                                    bind(*binder, *actual)?;
                                } else if let (Some(formal_row), Some(actual_row)) = (
                                    self.context.records.get(*binder),
                                    self.context.records.get(*actual),
                                ) {
                                    if let (
                                        StorageShape::Reference { referent, .. },
                                        StorageShape::Reference {
                                            referent: actual_referent,
                                            ..
                                        },
                                    ) = (&formal_row.shape, &actual_row.shape)
                                        && binders.contains(referent)
                                    {
                                        bind(*referent, *actual_referent)?;
                                    } else if let Some(found) =
                                        application_identity::type_identity::package_applications::supplied(
                                            &formal_row.identity,
                                            &actual_row.identity,
                                            &witness_refs,
                                        )
                                    {
                                        for (formal_str, actual_str) in found {
                                            if let Some(idx) = binder_identities
                                                .iter()
                                                .position(|id| id == formal_str)
                                            {
                                                record_matches.push((idx, actual_str.to_owned()));
                                            }
                                        }
                                    }
                                }
                            }
                            (ValueType::Record(binder, ..), ValueType::Scalar(scalar, qual)) => {
                                if let Some(idx) = binders.iter().position(|id| id == binder) {
                                    scalar_matches.push((idx, *scalar, *qual));
                                }
                            }
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
        }
        for (idx, scalar, qual) in scalar_matches {
            let actual_id = self.context.intern_scalar_element_record(scalar, qual);
            if *arguments[idx].get_or_insert(actual_id) != actual_id {
                return Err(invalid());
            }
        }
        for (idx, actual_identity) in record_matches {
            let actual_id = self.intern_witness_by_identity(&actual_identity);
            if *arguments[idx].get_or_insert(actual_id) != actual_id {
                return Err(invalid());
            }
        }
        let resolved: Vec<StructuralTypeId> = arguments
            .into_iter()
            .map(|argument| argument.ok_or_else(invalid))
            .collect::<Checked<_>>()?;
        for (field_pos, formal_rec, qual, regions) in deferred_record_literals {
            if let Some(concrete_rec) =
                self.substitute_nominal_record_witnesses(formal_rec, &binders, &resolved)?
            {
                fields[field_pos].1.result = Some(ValueType::Record(concrete_rec, qual, regions));
            }
        }
        for (field_pos, expected_contract, qual) in deferred_callable_fields {
            let ExpressionKind::MachineValue {
                contract: current_contract,
                descriptor: current_descriptor,
            } = fields[field_pos].1.kind
            else {
                continue;
            };
            let Some(original) = self
                .context
                .callables
                .contracts
                .get(expected_contract)
                .cloned()
            else {
                continue;
            };
            let Some(selection) = self
                .context
                .callables
                .descriptors
                .get(current_descriptor)
                .cloned()
            else {
                continue;
            };
            let mut signature = original.signature.clone();
            let substitute_witness = |formal: StructuralTypeId| {
                binders
                    .iter()
                    .position(|&binder| binder == formal)
                    .map(|position| resolved[position])
            };
            for parameter in &mut signature.parameters {
                if let ValueType::Record(formal, ..) = parameter {
                    if let Some(actual) = substitute_witness(*formal) {
                        *formal = actual;
                    } else if let Some(StorageShape::Reference { referent, access }) = self
                        .context
                        .records
                        .get(*formal)
                        .map(|row| row.shape.clone())
                        && let Some(actual) = substitute_witness(referent)
                    {
                        *formal = self.context.intern_reference_record(
                            self.machine_id,
                            ValueType::record(actual),
                            access,
                        )?;
                    } else if let Some(substituted) =
                        self.substitute_nominal_record_witnesses(*formal, &binders, &resolved)?
                    {
                        *formal = substituted;
                    }
                }
            }
            if let Some(ValueType::Record(formal, ..)) = &mut signature.result {
                if let Some(actual) = substitute_witness(*formal) {
                    *formal = actual;
                } else if let Some(StorageShape::Reference { referent, access }) = self
                    .context
                    .records
                    .get(*formal)
                    .map(|row| row.shape.clone())
                    && let Some(actual) = substitute_witness(referent)
                {
                    *formal = self.context.intern_reference_record(
                        self.machine_id,
                        ValueType::record(actual),
                        access,
                    )?;
                } else if let Some(substituted) =
                    self.substitute_nominal_record_witnesses(*formal, &binders, &resolved)?
                {
                    *formal = substituted;
                }
            }
            let concrete_contract = self.context.intern_callable_contract(
                format!(
                    "package#{}:{}:{}",
                    self.machine_id.get(),
                    expected_contract.get(),
                    selection.machine.get()
                ),
                signature,
                original.requires_origins,
                original.envelope.invocations,
            );
            if concrete_contract != current_contract {
                let concrete_descriptor = self.context.intern_machine_descriptor(
                    selection.machine,
                    concrete_contract,
                    selection.application,
                    selection.requirement,
                );
                fields[field_pos].1.kind = ExpressionKind::MachineValue {
                    contract: concrete_contract,
                    descriptor: concrete_descriptor,
                };
                fields[field_pos].1.result = Some(ValueType::Scalar(
                    ScalarType::Callable(concrete_contract),
                    qual,
                ));
            }
        }
        Ok(resolved)
    }

    // A name denotes the same opaque record as a projection of this slot.
    // The symbol is allocated by resolution, so identical spellings in different
    // machines cannot share a witness.
    pub(super) fn bind_package_names(
        &mut self,
        slot: usize,
        reference: syntax_trees::types::TypeReferenceHandle,
        value: ValueType,
    ) -> Checked<()> {
        use syntax_trees::types::TypeReferenceNode;
        if !reference.is_valid() {
            return Ok(());
        }
        let types = &self.context.syntax.type_references;
        let mut node = types.type_reference(reference);
        if let TypeReferenceNode::Reference { referee, .. } = node {
            node = types.type_reference(*referee);
        }
        let TypeReferenceNode::Generic { arguments, .. } = node else {
            return Ok(());
        };
        let arguments = types.type_reference_handles(*arguments);
        if !arguments.iter().any(|&argument| {
            matches!(
                types.type_reference(argument),
                TypeReferenceNode::SomeOpening(_)
            )
        }) {
            return Ok(());
        }
        let machine_id = self.machine_id;
        let invalid = || {
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Type("package opening has no matching witness"),
            )
        };
        let ValueType::Record(record, ..) = value else {
            return Err(invalid());
        };
        let binders = self
            .context
            .package_schemas
            .iter()
            .find(|schema| schema.record == record)
            .ok_or_else(invalid)?
            .witnesses
            .clone();
        let opening = self.open_package(slot, &binders)?;
        let mut witnesses = opening.witnesses.iter();
        for &argument in arguments {
            if matches!(
                types.type_reference(argument),
                TypeReferenceNode::SomeOpening(_)
            ) {
                let symbol = self
                    .context
                    .resolved
                    .type_symbol(self.context.dense_index, argument)
                    .ok_or_else(invalid)?;
                self.context
                    .bind_symbol_record(symbol.raw(), *witnesses.next().ok_or_else(invalid)?);
            }
        }
        Ok(())
    }

    pub(super) fn propagate_package_opening(
        &mut self,
        dest_slot: usize,
        src_slot: usize,
        record: StructuralTypeId,
    ) -> Checked<()> {
        let Some(binders) = self
            .context
            .package_schemas
            .iter()
            .find(|schema| schema.record == record)
            .map(|schema| schema.witnesses.clone())
        else {
            return Ok(());
        };
        let opening = self.open_package(src_slot, &binders)?;
        if !self
            .scope
            .openings
            .iter()
            .any(|(slot, _)| *slot == dest_slot)
        {
            let number = u32::try_from(self.scope.openings.len()).map_err(|_| {
                refuse(
                    self.machine_id,
                    Construct::Machine,
                    Unserved::Expression("invalid package opening"),
                )
            })?;
            self.scope.openings.push((
                dest_slot,
                FieldOpening {
                    opening: PackageOpeningHandle::from_parts(number, 1),
                    witnesses: opening.witnesses,
                },
            ));
        }
        Ok(())
    }

    fn open_package(&mut self, slot: usize, binders: &[StructuralTypeId]) -> Checked<FieldOpening> {
        let machine_id = self.machine_id;
        let invalid = move || {
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Expression("invalid package opening"),
            )
        };
        let opening = if let Some((_, opening)) = self
            .scope
            .openings
            .iter()
            .find(|(subject, _)| *subject == slot)
        {
            opening.clone()
        } else {
            use application_identity::type_identity::encoding::{atom, compound};
            use application_identity::type_identity::vocabulary::{Label, TypeForm};
            let mut witnesses = Vec::with_capacity(binders.len());
            for &binder in binders {
                let mut fresh = self
                    .context
                    .records
                    .get(binder)
                    .ok_or_else(invalid)?
                    .clone();
                let raw_inner = fresh
                    .identity
                    .strip_prefix("named(name(")
                    .and_then(|rest| rest.strip_suffix("))"))
                    .unwrap_or(&fresh.identity);
                fresh.identity = compound(
                    TypeForm::Named,
                    [atom(
                        Label::Name,
                        &format!("{raw_inner}@{}:{}", self.machine_id.get(), slot),
                    )],
                );
                witnesses.push(self.context.records.push(fresh));
                self.context.record_metadata.push(
                    self.context
                        .record_metadata
                        .get(binder)
                        .ok_or_else(invalid)?
                        .clone(),
                );
            }
            let number = u32::try_from(self.scope.openings.len()).map_err(|_| invalid())?;
            let opening = FieldOpening {
                opening: PackageOpeningHandle::from_parts(number, 1),
                witnesses,
            };
            self.scope.openings.push((slot, opening.clone()));
            opening
        };
        Ok(opening)
    }

    pub(super) fn opened_field(
        &mut self,
        record: StructuralTypeId,
        base: &Expression,
        stored: ValueType,
        source: SourceOrigin,
    ) -> Checked<ValueType> {
        let Some(schema) = self
            .context
            .package_schemas
            .iter()
            .find(|schema| schema.record == record)
        else {
            return Ok(stored);
        };
        let binders = schema.witnesses.clone();
        let machine_id = self.machine_id;
        let invalid = move || {
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Expression("package projection requires a stable opening"),
            )
        };
        let slot = match &base.kind {
            ExpressionKind::Slot(slot) => *slot,
            ExpressionKind::Referent(inner) => match inner.kind {
                ExpressionKind::Slot(slot) => slot,
                _ => return Err(invalid()),
            },
            _ => return Err(invalid()),
        };
        let opening = self.open_package(slot, &binders)?;
        let substitute = |formal| {
            binders
                .iter()
                .position(|&binder| binder == formal)
                .map(|position| opening.witnesses[position])
        };
        let opened = match stored {
            ValueType::Record(reference, qual, regions) => {
                match self
                    .context
                    .records
                    .get(reference)
                    .ok_or_else(invalid)?
                    .shape
                {
                    StorageShape::Reference { referent, access } => {
                        let Some(actual) = substitute(referent) else {
                            return Ok(stored);
                        };
                        ValueType::record(self.context.intern_reference_record(
                            self.machine_id,
                            ValueType::record(actual),
                            access,
                        )?)
                    }
                    _ => {
                        let Some(substituted) = self.substitute_nominal_record_witnesses(
                            reference,
                            &binders,
                            &opening.witnesses,
                        )?
                        else {
                            return Ok(stored);
                        };
                        ValueType::Record(substituted, qual, regions)
                    }
                }
            }
            ValueType::Scalar(ScalarType::Callable(contract), qualification) => {
                let original = self
                    .context
                    .callables
                    .contracts
                    .get(contract)
                    .ok_or_else(invalid)?
                    .clone();
                let mut signature = original.signature.clone();
                let mut changed = false;
                for parameter in &mut signature.parameters {
                    if let ValueType::Record(formal, ..) = parameter {
                        if let Some(actual) = substitute(*formal) {
                            *formal = actual;
                            changed = true;
                        } else if let Some(substituted) = self.substitute_nominal_record_witnesses(
                            *formal,
                            &binders,
                            &opening.witnesses,
                        )? {
                            *formal = substituted;
                            changed = true;
                        }
                    }
                }
                if let Some(ValueType::Record(formal, ..)) = &mut signature.result {
                    if let Some(actual) = substitute(*formal) {
                        *formal = actual;
                        changed = true;
                    } else if let Some(substituted) = self.substitute_nominal_record_witnesses(
                        *formal,
                        &binders,
                        &opening.witnesses,
                    )? {
                        *formal = substituted;
                        changed = true;
                    }
                }
                if !changed {
                    return Ok(stored);
                }
                let selected = self.context.intern_callable_contract(
                    format!("opening#{}:{slot}:{contract:?}", self.machine_id.get()),
                    signature,
                    original.requires_origins.clone(),
                    original.envelope.invocations.clone(),
                );
                ValueType::Scalar(ScalarType::Callable(selected), qualification)
            }
            _ => return Ok(stored),
        };
        if !self
            .context
            .field_openings
            .record_projection(self.machine_id, source, opening)
        {
            return Err(invalid());
        }
        Ok(opened)
    }
}
