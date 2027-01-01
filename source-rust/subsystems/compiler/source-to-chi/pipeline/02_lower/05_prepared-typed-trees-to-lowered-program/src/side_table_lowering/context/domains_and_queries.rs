// Nominal domain instances, domain/policy lookups, and effective expression, statement, and operator queries for `SideTableContext`.

use super::*;

impl<'a> SideTableContext<'a> {
    #[inline]
    pub(crate) fn machine_for_symbol(&self, symbol_id: u32) -> Option<MachineId> {
        if symbol_id == 0 {
            return None;
        }
        if prepared_source::side_table::decode_conformance_method_symbol(symbol_id).is_some() {
            return self
                .conformance_method_symbol_to_machine
                .get(symbol_id)
                .copied();
        }
        self.symbol_to_machine.get(symbol_id).copied()
    }

    pub(crate) fn bind_spec_machine(&mut self, spec_id: SpecId, machine_id: MachineId) {
        let slot_index = spec_id.zero_based_index();
        if self.spec_to_machine.len() <= slot_index {
            self.spec_to_machine.resize(slot_index + 1, None);
        }
        self.spec_to_machine[slot_index] = Some(machine_id);
    }

    #[inline]
    pub(crate) fn machine_for_spec(&self, spec_id: SpecId) -> Option<MachineId> {
        self.spec_to_machine
            .get(spec_id.zero_based_index())
            .copied()
            .flatten()
    }

    pub(crate) fn state_machine_for(
        &self,
        source: MachineSource,
        spec_id: Option<SpecId>,
        symbol: SymbolId,
    ) -> Option<MachineId> {
        let machine = self.machine_decl(source)?;
        let states = self.syntax.items.state_handles(machine.states);
        let state = self
            .resolved
            .state_symbols
            .iter()
            .find_map(|&(state, candidate)| (candidate == symbol).then_some(state))?;
        let index = states.iter().position(|&candidate| candidate == state)?;
        self.machine_plans
            .iter()
            .find(|plan| {
                plan.source == source && plan.spec_id == spec_id && plan.state_index == index
            })
            .map(|plan| plan.machine_id)
    }

    pub(in super::super) fn selected_machine_id(&self, symbol: SymbolId) -> Option<MachineId> {
        let selected = self.resolved.selected_machine(symbol).unwrap_or(symbol);
        self.machine_for_symbol(selected.raw())
            .or_else(|| self.machine_for_item_handle(self.item_for_symbol(selected.raw())?))
    }

    pub(in super::super) fn nullary_index_case(
        &self,
        raw: u32,
    ) -> Option<(
        &'a syntax_trees::item::DataDefinition,
        &'a syntax_trees::item::DataVariant,
    )> {
        let symbol = SymbolId::new(prepared_source::side_table::decode_spec_symbol(raw)?)?;
        let (owner, ordinal) = self.resolved.variant_owner(symbol)?;
        let data = self
            .syntax
            .items
            .item(self.item_for_symbol(owner.raw())?)
            .as_data()?;
        let syntax_trees::item::DataMember::Variant(case) = self
            .syntax
            .items
            .data_members(data.members)
            .get(ordinal as usize)?
        else {
            return None;
        };
        case.payload.is_empty().then_some((data, case))
    }

    pub(in super::super) fn nominal_index_label(
        &self,
        index: &CanonicalGenericArg,
    ) -> Option<String> {
        let (symbol, nested) = match index {
            CanonicalGenericArg::Raw(raw) => {
                if let Some((owner, case)) = self.nullary_index_case(*raw) {
                    return Some(format!(
                        "{}::{}",
                        owner.name.as_str(self.syntax),
                        case.name.as_str(self.syntax)
                    ));
                }
                let value_type = TypeId::new(*raw)?;
                let row = self.typed.type_pool.row(value_type)?;
                match row.kind {
                    TypeKind::Data => (row.data_first, None),
                    TypeKind::Int => {
                        return self
                            .integer_type(value_type)
                            .map(|integer| format!("{integer:?}"));
                    }
                    TypeKind::Bool => return self.typed.type_pool.scalar_name(value_type),
                    _ => return None,
                }
            }
            CanonicalGenericArg::GenericInstance { owner_symbol, args } => {
                (*owner_symbol, Some(args))
            }
            CanonicalGenericArg::ConstU64(_)
            | CanonicalGenericArg::Witness(_)
            | CanonicalGenericArg::ValueIndex
            | CanonicalGenericArg::ConformanceValue { .. }
            | CanonicalGenericArg::Reference { .. }
            | CanonicalGenericArg::ConstBool(_)
            | CanonicalGenericArg::Slice(_) => return None,
        };
        let Item::Data(data) = self.syntax.items.item(self.item_for_symbol(symbol)?) else {
            return None;
        };
        let mut label = data.name.as_str(self.syntax).to_owned();
        if let Some(args) = nested {
            let labels = args
                .iter()
                .map(|argument| self.nominal_index_label(argument))
                .collect::<Option<Vec<_>>>()?;
            label.push_str(&format!("<{}>", labels.join(",")));
        }
        Some(label)
    }

    // Only the sealed observer of the entire subject can stand for the
    // complete theory of the declaration. A subrange or another conjunct
    // needs the ordinary proof, even when the call itself is a primitive.
    pub(in super::super) fn whole_byte_predicate(
        &self,
        machine: MachineId,
        domain: SymbolId,
    ) -> Checked<Option<semantic_vocabulary::ByteSequencePredicate>> {
        use symbol_resolved_trees::side_table::CoreObservation;
        use syntax_trees::{expression::ExpressionNode, item::ProofFact};

        let Some(handle) = self.item_for_symbol(domain.raw()) else {
            return Ok(None);
        };
        let Item::Domain(definition) = self.syntax.items.item(handle) else {
            return Ok(None);
        };
        let expressions = &self.syntax.expressions;
        if definition.type_parameters.is_empty()
            && definition.index_arguments.is_empty()
            && let [ProofFact::Expression(handle)] = self.syntax.items.proof_facts(definition.facts)
            && let ExpressionNode::Call(call) = expressions.expression(*handle)
            && let [argument] = expressions.expression_handles(call.arguments)
            && let ExpressionNode::Borrow(view) = expressions.expression(*argument)
            && view.access == language_core::ReferenceAccess::Shared
            && let ExpressionNode::Indexed(window) = expressions.expression(view.target)
            && let ExpressionNode::Range(range) = expressions.expression(window.index)
            && !range.start.is_valid()
            && !range.end.is_valid()
            && !range.end_inclusive
            && let ExpressionNode::Name {
                members,
                application: None,
            } = expressions.expression(window.collection)
            && let [name] = expressions.identifier_path_members(*members)
            && name.as_str(self.syntax) == "self"
            && let Some(CoreObservation::Bytes(predicate)) =
                self.core_observation(machine, *handle, call)?
        {
            return Ok(Some(predicate));
        }
        Ok(None)
    }

    /// A marker on a record is a declared qualification, even when there is
    /// no arithmetic predicate to expand. Use the same application for a cast,
    /// a field, and a specialized formal or result.
    #[allow(clippy::too_many_arguments)]
    pub(in super::super) fn lookup_nominal_instance_read_only(
        &self,
        machine: MachineId,
        carrier: StructuralTypeId,
        domain: SymbolId,
        arguments: arena::HandleSpan<TypeReferenceHandle>,
        specialization: &[u32],
        active_type_parameters: Option<arena::HandleSpan<syntax_trees::item::TypeParameter>>,
        active_spec_type_arg_refs: &[TypeReferenceHandle],
    ) -> Checked<Option<Option<crate::body::DomainInstance>>> {
        let predicate = if matches!(
            self.records.get(carrier).map(|record| &record.shape),
            Some(StorageShape::FixedArray { .. })
        ) && let Some(predicate) = self.whole_byte_predicate(machine, domain)?
        {
            crate::qualifications::NominalPredicate::Bytes(predicate)
        } else {
            crate::qualifications::NominalPredicate::Marker
        };
        self.lookup_structural_instance_read_only(
            machine,
            carrier,
            domain,
            arguments,
            specialization,
            predicate,
            active_type_parameters,
            active_spec_type_arg_refs,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn lookup_structural_instance_read_only(
        &self,
        machine: MachineId,
        carrier: StructuralTypeId,
        domain: SymbolId,
        arguments: arena::HandleSpan<TypeReferenceHandle>,
        specialization: &[u32],
        predicate: crate::qualifications::NominalPredicate,
        active_type_parameters: Option<arena::HandleSpan<syntax_trees::item::TypeParameter>>,
        active_spec_type_arg_refs: &[TypeReferenceHandle],
    ) -> Checked<Option<Option<crate::body::DomainInstance>>> {
        let syntax = self.syntax;
        let invalid =
            || Unserved::Type("unresolved nominal domain application").at_machine(machine);
        let symbol = domain.raw();
        let handle = self.item_for_symbol(symbol).ok_or_else(invalid)?;
        let Item::Domain(definition) = syntax.items.item(handle) else {
            return Err(invalid());
        };
        if super::super::access::needs_membership(self, definition) || definition.alias.is_some() {
            let Some(declared) =
                super::super::access::lookup_declared_domains_with_arguments_read_only(
                    self, machine, definition, arguments,
                )?
            else {
                return Ok(None);
            };
            if !declared.is_empty() {
                return Ok(Some(None));
            }
        }
        let has_predicate = !matches!(predicate, crate::qualifications::NominalPredicate::Marker);
        if (!definition.facts.is_empty() && !has_predicate)
            || syntax
                .items
                .type_parameters(definition.type_parameters)
                .iter()
                .any(|param| !matches!(param.kind, syntax_trees::item::TypeParameterKind::Type))
        {
            return Ok(Some(None));
        }
        if let Some(alias) = definition.alias.clone()
            && !matches!(
                predicate,
                crate::qualifications::NominalPredicate::Condition(_)
            )
        {
            let mut marker_target: Option<SymbolId> = None;
            let mut all_predicated = !alias.constituents.is_empty();
            for constituent in &alias.constituents {
                let path = syntax.items.identifier_path_members(*constituent);
                if path.is_empty() {
                    return Err(invalid());
                }
                let name = path
                    .iter()
                    .map(|segment| segment.as_str(syntax))
                    .collect::<Vec<_>>()
                    .join("::");
                let target = self
                    .domain_for_type(&name, self.type_reference_type(definition.target_type))
                    .ok_or_else(invalid)?;
                if target.facts.is_empty() {
                    all_predicated = false;
                    if alias.constituents.len() == 1 {
                        marker_target = super::super::access::domain_symbol(self, target)
                            .and_then(SymbolId::new);
                    }
                }
            }
            if all_predicated {
                return Ok(Some(None));
            }
            if let Some(target_symbol) = marker_target {
                return self.lookup_nominal_instance_read_only(
                    machine,
                    carrier,
                    target_symbol,
                    arguments,
                    specialization,
                    active_type_parameters,
                    active_spec_type_arg_refs,
                );
            }
            return Err(invalid());
        }
        if definition.access_policy.is_some()
            || definition.classification.is_some()
            || (!has_predicate
                && definition.predicate_presence != language_core::DomainPredicatePresence::Absent)
        {
            return Err(invalid());
        }
        let subject = self
            .type_reference_type(definition.target_type)
            .ok_or_else(invalid)?;
        let subject_row = self.typed.type_pool.row(subject).ok_or_else(invalid)?;
        let mut effective_carrier = match self.records.get(carrier).map(|record| &record.shape) {
            Some(StorageShape::Reference { referent, .. }) => *referent,
            _ => carrier,
        };
        if let Some(layout_rec) = self
            .layout_storage_records
            .iter()
            .find(|entry| entry.record_id == effective_carrier)
        {
            effective_carrier = layout_rec.schema_record_id;
        }
        let carrier_matches = match subject_row.kind {
            TypeKind::Data | TypeKind::GenericInstance => {
                self.record_for_symbol(subject_row.data_first) == Some(effective_carrier)
                    || self
                        .record_metadata_for(effective_carrier)
                        .and_then(|meta| meta.owner)
                        .map(SymbolId::raw)
                        == Some(subject_row.data_first)
            }
            TypeKind::GenericParam => {
                let domain_type_parameters =
                    syntax.items.type_parameters(definition.type_parameters);
                domain_type_parameters.iter().any(|param| {
                    matches!(param.kind, syntax_trees::item::TypeParameterKind::Type)
                        && self
                            .resolved
                            .parameter_symbol(param.name.source_span())
                            .map(SymbolId::raw)
                            == Some(subject_row.data_first)
                }) || (subject_row.data_first == symbol
                    && (subject_row.data_second as usize) < domain_type_parameters.len())
            }
            TypeKind::Slice => {
                let Some(lowered) = self.lookup_type_for_reference_read_only(
                    machine,
                    definition.target_type,
                    subject,
                    specialization,
                    active_type_parameters,
                    active_spec_type_arg_refs,
                )?
                else {
                    return Ok(None);
                };
                match lowered {
                    Some(ValueType::Record(lowered_id, _, _)) => {
                        lowered_id == effective_carrier
                            || match (
                                self.records.get(lowered_id).map(|rec| &rec.shape),
                                self.records.get(effective_carrier).map(|rec| &rec.shape),
                            ) {
                                (
                                    Some(StorageShape::ElementView {
                                        element: target_elem,
                                        qualification: target_qual,
                                        ..
                                    }),
                                    Some(StorageShape::ElementView {
                                        element: carrier_elem,
                                        qualification: carrier_qual,
                                        ..
                                    }),
                                ) => target_elem == carrier_elem && target_qual == carrier_qual,
                                _ => false,
                            }
                    }
                    _ => false,
                }
            }
            _ => {
                let Some(lowered) = self.lookup_type_read_only(
                    machine,
                    subject,
                    specialization,
                    active_type_parameters,
                )?
                else {
                    return Ok(None);
                };
                matches!(
                    lowered,
                    Some(ValueType::Record(lowered_id, _, _)) if lowered_id == effective_carrier
                )
            }
        };
        if !carrier_matches {
            return Err(invalid());
        }
        let indices = syntax.type_references.type_reference_handles(arguments);
        if indices.len()
            != syntax
                .type_references
                .type_reference_handles(definition.index_arguments)
                .len()
        {
            return Err(invalid());
        }
        let mut canonical_arguments = Vec::with_capacity(indices.len());
        for &reference in indices {
            let argument = self.type_reference_type(reference).ok_or_else(invalid)?;
            let bindings = if let Some(handle) = self.boundary_method
                && let syntax_trees::types::TypeReferenceNode::Named(name) =
                    syntax.type_references.type_reference(reference)
                && self.typed.type_pool.kind(argument) == Some(TypeKind::GenericParam)
                && let parameters = syntax
                    .items
                    .type_parameters(syntax.items.state_signature(handle).type_parameters)
                && parameters
                    .iter()
                    .any(|param| param.name.as_str(syntax) == name.as_str(syntax))
            {
                specialization
                    .get(
                        specialization
                            .len()
                            .checked_sub(parameters.len())
                            .ok_or_else(invalid)?..,
                    )
                    .ok_or_else(invalid)?
            } else {
                specialization
            };
            let (canonical, _) = self.canonicalize_generic_arg(argument.raw(), bindings, 0);
            canonical_arguments.push(canonical);
        }
        let declaration = symbols::SymbolHandle::from_parts(symbol, 1);
        if let Some(position) = self.nominal.iter().enumerate().position(|(position, row)| {
            row.instance.declaration == declaration
                && row.carrier == carrier
                && self.nominal_indices.get(position) == canonical_arguments.as_slice()
        }) {
            return Ok(Some(Some(self.nominal[position].instance)));
        }
        Ok(None)
    }

    pub(in super::super) fn nominal_instance(
        &mut self,
        machine: MachineId,
        carrier: StructuralTypeId,
        domain: SymbolId,
        arguments: arena::HandleSpan<TypeReferenceHandle>,
        specialization: &[u32],
    ) -> Checked<Option<crate::body::DomainInstance>> {
        // A fixed array carries its whole-byte predicate when copied out
        // of a field. Give a cast and its destination the same instance.
        let predicate = if matches!(
            self.records.get(carrier).map(|record| &record.shape),
            Some(StorageShape::FixedArray { .. })
        ) && let Some(predicate) = self.whole_byte_predicate(machine, domain)?
        {
            crate::qualifications::NominalPredicate::Bytes(predicate)
        } else {
            crate::qualifications::NominalPredicate::Marker
        };
        self.structural_instance(
            machine,
            carrier,
            domain,
            arguments,
            specialization,
            predicate,
        )
    }

    pub(super) fn structural_instance(
        &mut self,
        machine: MachineId,
        carrier: StructuralTypeId,
        domain: SymbolId,
        arguments: arena::HandleSpan<TypeReferenceHandle>,
        specialization: &[u32],
        predicate: crate::qualifications::NominalPredicate,
    ) -> Checked<Option<crate::body::DomainInstance>> {
        let syntax = self.syntax;
        let invalid =
            || Unserved::Type("unresolved nominal domain application").at_machine(machine);
        let symbol = domain.raw();
        let handle = self.item_for_symbol(symbol).ok_or_else(invalid)?;
        let Item::Domain(definition) = syntax.items.item(handle) else {
            return Err(invalid());
        };
        // Issuance and the other constituents of a mixed alias are
        // materialized together by access::application_for_definition.
        if (super::super::access::needs_membership(self, definition) || definition.alias.is_some())
            && !super::super::access::declared_domains_with_arguments(
                self,
                machine,
                definition,
                arguments,
                specialization,
            )?
            .is_empty()
        {
            return Ok(None);
        }
        let has_predicate = !matches!(predicate, crate::qualifications::NominalPredicate::Marker);
        if (!definition.facts.is_empty() && !has_predicate)
            || syntax
                .items
                .type_parameters(definition.type_parameters)
                .iter()
                .any(|param| !matches!(param.kind, syntax_trees::item::TypeParameterKind::Type))
        {
            return Ok(None);
        }
        if let Some(alias) = definition.alias.clone()
            && !matches!(
                predicate,
                crate::qualifications::NominalPredicate::Condition(_)
            )
        {
            let mut marker_target: Option<SymbolId> = None;
            let mut all_predicated = !alias.constituents.is_empty();
            for constituent in &alias.constituents {
                let path = syntax.items.identifier_path_members(*constituent);
                if path.is_empty() {
                    return Err(invalid());
                }
                let name = path
                    .iter()
                    .map(|segment| segment.as_str(syntax))
                    .collect::<Vec<_>>()
                    .join("::");
                let target = self
                    .domain_for_type(&name, self.type_reference_type(definition.target_type))
                    .ok_or_else(invalid)?;
                if target.facts.is_empty() {
                    all_predicated = false;
                    if alias.constituents.len() == 1 {
                        marker_target = super::super::access::domain_symbol(self, target)
                            .and_then(SymbolId::new);
                    }
                }
            }
            if all_predicated {
                return Ok(None);
            }
            if let Some(target_symbol) = marker_target {
                return self.nominal_instance(
                    machine,
                    carrier,
                    target_symbol,
                    arguments,
                    specialization,
                );
            }
            return Err(invalid());
        }
        if definition.access_policy.is_some()
            || definition.classification.is_some()
            || (!has_predicate
                && definition.predicate_presence != language_core::DomainPredicatePresence::Absent)
        {
            return Err(invalid());
        }
        let subject = self
            .type_reference_type(definition.target_type)
            .ok_or_else(invalid)?;
        let subject_row = self.typed.type_pool.row(subject).ok_or_else(invalid)?;
        let mut effective_carrier = match self.records.get(carrier).map(|record| &record.shape) {
            Some(StorageShape::Reference { referent, .. }) => *referent,
            _ => carrier,
        };
        if let Some(layout_rec) = self
            .layout_storage_records
            .iter()
            .find(|entry| entry.record_id == effective_carrier)
        {
            effective_carrier = layout_rec.schema_record_id;
        }
        let carrier_matches = match subject_row.kind {
            TypeKind::Data | TypeKind::GenericInstance => {
                self.record_for_symbol(subject_row.data_first) == Some(effective_carrier)
                    || self
                        .record_metadata_for(effective_carrier)
                        .and_then(|meta| meta.owner)
                        .map(SymbolId::raw)
                        == Some(subject_row.data_first)
            }
            TypeKind::GenericParam => {
                let domain_type_parameters =
                    syntax.items.type_parameters(definition.type_parameters);
                domain_type_parameters.iter().any(|param| {
                    matches!(param.kind, syntax_trees::item::TypeParameterKind::Type)
                        && self
                            .resolved
                            .parameter_symbol(param.name.source_span())
                            .map(SymbolId::raw)
                            == Some(subject_row.data_first)
                }) || (subject_row.data_first == symbol
                    && (subject_row.data_second as usize) < domain_type_parameters.len())
            }
            TypeKind::Slice => {
                let lowered = self.lower_type_for_reference(
                    machine,
                    definition.target_type,
                    subject,
                    specialization,
                )?;
                match lowered {
                    Some(ValueType::Record(lowered_id, _, _)) => {
                        lowered_id == effective_carrier
                            || match (
                                self.records.get(lowered_id).map(|rec| &rec.shape),
                                self.records.get(effective_carrier).map(|rec| &rec.shape),
                            ) {
                                (
                                    Some(StorageShape::ElementView {
                                        element: target_elem,
                                        qualification: target_qual,
                                        ..
                                    }),
                                    Some(StorageShape::ElementView {
                                        element: carrier_elem,
                                        qualification: carrier_qual,
                                        ..
                                    }),
                                ) => target_elem == carrier_elem && target_qual == carrier_qual,
                                _ => false,
                            }
                    }
                    _ => false,
                }
            }
            _ => matches!(
                self.lower_type(machine, subject, specialization)?,
                Some(ValueType::Record(lowered, _, _)) if lowered == effective_carrier
            ),
        };
        if !carrier_matches {
            return Err(invalid());
        }
        let indices = syntax.type_references.type_reference_handles(arguments);
        if indices.len()
            != syntax
                .type_references
                .type_reference_handles(definition.index_arguments)
                .len()
        {
            return Err(invalid());
        }
        let mut arguments = Vec::with_capacity(indices.len());
        for &reference in indices {
            let argument = self.type_reference_type(reference).ok_or_else(invalid)?;
            // The trait receiver and its method each have a zero-based binder.
            let bindings = if let Some(handle) = self.boundary_method
                && let syntax_trees::types::TypeReferenceNode::Named(name) =
                    syntax.type_references.type_reference(reference)
                && self.typed.type_pool.kind(argument) == Some(TypeKind::GenericParam)
                && let parameters = syntax
                    .items
                    .type_parameters(syntax.items.state_signature(handle).type_parameters)
                && parameters
                    .iter()
                    .any(|param| param.name.as_str(syntax) == name.as_str(syntax))
            {
                specialization
                    .get(
                        specialization
                            .len()
                            .checked_sub(parameters.len())
                            .ok_or_else(invalid)?..,
                    )
                    .ok_or_else(invalid)?
            } else {
                specialization
            };
            let (canonical, _) = self.canonicalize_generic_arg(argument.raw(), bindings, 0);
            arguments.push(canonical);
        }
        let declaration = symbols::SymbolHandle::from_parts(symbol, 1);
        if let Some(position) = self.nominal.iter().enumerate().position(|(position, row)| {
            row.instance.declaration == declaration
                && row.carrier == carrier
                && self.nominal_indices.get(position) == arguments.as_slice()
        }) {
            return Ok(Some(self.nominal[position].instance));
        }
        let identity = u32::try_from(self.nominal.len() + 1).map_err(|_| invalid())?;
        let instance = crate::body::DomainInstance {
            declaration,
            identity: semantic_vocabulary::SemanticDomainId(identity),
        };
        let subject = self
            .records
            .get(carrier)
            .ok_or_else(invalid)?
            .identity
            .clone();
        let labels = arguments
            .iter()
            .map(|index| self.nominal_index_label(index))
            .collect::<Option<Vec<_>>>()
            .ok_or_else(invalid)?;
        let label = format!(
            "{subject}::{}<{}>",
            definition.name.as_str(syntax),
            labels.join(",")
        );
        if self
            .nominal
            .iter()
            .any(|row| row.identity.as_ref() == label.as_str())
        {
            return Err(invalid());
        }
        self.nominal
            .push(crate::qualifications::NominalApplication {
                instance,
                carrier,
                identity: std::sync::Arc::from(label),
                predicate,
                subject,
            });
        self.nominal_indices.push(arguments);
        Ok(Some(instance))
    }

    fn scalar_nominal_const_arg_key(&self, argument: TypeReferenceHandle) -> Option<String> {
        match self.syntax.type_references.type_reference(argument) {
            syntax_trees::types::TypeReferenceNode::ConstExpression(expr) => {
                match self.syntax.expressions.expression(*expr) {
                    syntax_trees::expression::ExpressionNode::Name { .. } => {
                        let symbol = self.resolved.expression_symbol(self.dense_index, *expr)?;
                        if let Some(const_val) = self.prepared.symbol_const_value(symbol.raw()) {
                            return Some(format!("const:{:?}", const_val));
                        }
                        Some(format!("sym:{}", symbol.raw()))
                    }
                    syntax_trees::expression::ExpressionNode::Integer(lit) => {
                        Some(format!("int:{}", lit.value_u64()?))
                    }
                    syntax_trees::expression::ExpressionNode::Boolean(flag) => {
                        Some(format!("bool:{flag}"))
                    }
                    syntax_trees::expression::ExpressionNode::Match(_)
                    | syntax_trees::expression::ExpressionNode::Block(_)
                    | syntax_trees::expression::ExpressionNode::SavedSubject(_)
                    | syntax_trees::expression::ExpressionNode::ArrayLiteral(_)
                    | syntax_trees::expression::ExpressionNode::Atomic(_)
                    | syntax_trees::expression::ExpressionNode::Binary(_)
                    | syntax_trees::expression::ExpressionNode::Cast(_)
                    | syntax_trees::expression::ExpressionNode::Call(_)
                    | syntax_trees::expression::ExpressionNode::Float(_)
                    | syntax_trees::expression::ExpressionNode::UndeterminedNaN(_)
                    | syntax_trees::expression::ExpressionNode::Indexed(_)
                    | syntax_trees::expression::ExpressionNode::Membership(_)
                    | syntax_trees::expression::ExpressionNode::Member(_)
                    | syntax_trees::expression::ExpressionNode::Borrow(_)
                    | syntax_trees::expression::ExpressionNode::Range(_)
                    | syntax_trees::expression::ExpressionNode::RequirementBinding(_)
                    | syntax_trees::expression::ExpressionNode::String(_)
                    | syntax_trees::expression::ExpressionNode::StructLiteral(_)
                    | syntax_trees::expression::ExpressionNode::Unary(_)
                    | syntax_trees::expression::ExpressionNode::TypeExpression(_)
                    | syntax_trees::expression::ExpressionNode::ZeroValue(_) => None,
                }
            }
            syntax_trees::types::TypeReferenceNode::Named(_) => {
                let symbol = self.resolved.type_symbol(self.dense_index, argument)?;
                if let Some(const_val) = self.prepared.symbol_const_value(symbol.raw()) {
                    return Some(format!("const:{:?}", const_val));
                }
                Some(format!("sym:{}", symbol.raw()))
            }
            syntax_trees::types::TypeReferenceNode::Reference { .. }
            | syntax_trees::types::TypeReferenceNode::Constrained { .. }
            | syntax_trees::types::TypeReferenceNode::FixedArray { .. }
            | syntax_trees::types::TypeReferenceNode::Slice { .. }
            | syntax_trees::types::TypeReferenceNode::Generic { .. }
            | syntax_trees::types::TypeReferenceNode::StaticSelection(_)
            | syntax_trees::types::TypeReferenceNode::ConstructorCarrier(_)
            | syntax_trees::types::TypeReferenceNode::Callable { .. }
            | syntax_trees::types::TypeReferenceNode::SomeOpening(_)
            | syntax_trees::types::TypeReferenceNode::Unit => None,
        }
    }

    pub(in super::super) fn domain_target_matches_scalar(
        &self,
        definition: &syntax_trees::item::DomainDefinition,
        symbol: u32,
        scalar: ScalarType,
    ) -> bool {
        let domain_type_parameters = self
            .syntax
            .items
            .type_parameters(definition.type_parameters);
        self.type_reference_type(definition.target_type)
            .is_some_and(|ty| {
                if let Some(row) = self.typed.type_pool.row(ty)
                    && row.kind == TypeKind::GenericParam
                {
                    domain_type_parameters.iter().any(|param| {
                        matches!(param.kind, syntax_trees::item::TypeParameterKind::Type)
                            && self
                                .resolved
                                .parameter_symbol(param.name.source_span())
                                .map(SymbolId::raw)
                                == Some(row.data_first)
                    }) || (row.data_first == symbol
                        && (row.data_second as usize) < domain_type_parameters.len())
                } else {
                    self.domain_scalar(ty) == Some(scalar)
                }
            })
    }

    pub(in super::super) fn is_predicate_free_scalar_refinement(
        &self,
        machine: MachineId,
        definition: &syntax_trees::item::DomainDefinition,
    ) -> Checked<bool> {
        let mut current = definition;
        loop {
            if super::super::access::needs_membership(self, current)
                || current.access_policy.is_some()
                || current.classification.is_some()
                || current.alias.is_some()
            {
                return Ok(false);
            }
            let facts = self.syntax.items.proof_facts(current.facts);
            if facts.is_empty() {
                return Ok(
                    current.predicate_presence == language_core::DomainPredicatePresence::Absent
                );
            }
            if facts.len() != 1 {
                return Ok(false);
            }
            let Some(parent) = super::super::access::refinement_parent(self, machine, current)?
            else {
                return Ok(false);
            };
            current = parent;
        }
    }

    pub(in super::super) fn has_scalar_borrowed_carrier(
        &self,
        instance: crate::body::DomainInstance,
        carrier: StructuralTypeId,
    ) -> Option<bool> {
        self.scalar_applications
            .iter()
            .find(|application| application.instance == instance)
            .map(|application| application.borrowed_carriers.contains(&carrier))
    }

    pub(in super::super) fn lookup_scalar_nominal_with_ancestors_read_only(
        &self,
        machine: MachineId,
        scalar: ScalarType,
        domain: SymbolId,
        arguments: arena::HandleSpan<TypeReferenceHandle>,
    ) -> Checked<Option<Vec<crate::body::DomainInstance>>> {
        let Some(leaf_opt) =
            self.lookup_scalar_nominal_instance_read_only(machine, scalar, domain, arguments)?
        else {
            return Ok(None);
        };
        let Some(leaf) = leaf_opt else {
            return Ok(Some(Vec::new()));
        };
        let mut instances = Vec::new();
        if let Some(handle) = self.item_for_symbol(domain.raw())
            && let Item::Domain(definition) = self.syntax.items.item(handle)
        {
            let mut ancestor_symbols = Vec::new();
            let mut current = definition;
            while let Some(parent) =
                super::super::access::refinement_parent(self, machine, current)?
            {
                if let Some(parent_symbol) =
                    super::super::access::domain_symbol(self, parent).and_then(SymbolId::new)
                {
                    ancestor_symbols.push(parent_symbol);
                }
                current = parent;
            }
            for ancestor_symbol in ancestor_symbols.into_iter().rev() {
                let Some(ancestor_opt) = self.lookup_scalar_nominal_instance_read_only(
                    machine,
                    scalar,
                    ancestor_symbol,
                    arena::HandleSpan::empty(),
                )?
                else {
                    return Ok(None);
                };
                if let Some(ancestor_instance) = ancestor_opt {
                    instances.push(ancestor_instance);
                }
            }
        }
        instances.push(leaf);
        Ok(Some(instances))
    }

    fn lookup_scalar_nominal_instance_read_only(
        &self,
        machine: MachineId,
        scalar: ScalarType,
        domain: SymbolId,
        arguments: arena::HandleSpan<TypeReferenceHandle>,
    ) -> Checked<Option<Option<crate::body::DomainInstance>>> {
        let syntax = self.syntax;
        let symbol = domain.raw();
        let Some(handle) = self.item_for_symbol(symbol) else {
            return Ok(Some(None));
        };
        let Item::Domain(definition) = syntax.items.item(handle) else {
            return Ok(Some(None));
        };
        let domain_type_parameters = syntax.items.type_parameters(definition.type_parameters);
        let argument_handles = syntax.type_references.type_reference_handles(arguments);
        let has_const_parameters = domain_type_parameters.iter().any(|param| {
            matches!(
                param.kind,
                syntax_trees::item::TypeParameterKind::Const { .. }
            )
        });
        if !self.is_predicate_free_scalar_refinement(machine, definition)?
            || domain_type_parameters.iter().any(|param| {
                !matches!(
                    param.kind,
                    syntax_trees::item::TypeParameterKind::Type
                        | syntax_trees::item::TypeParameterKind::Const { .. }
                )
            })
            || (!has_const_parameters && !definition.index_arguments.is_empty())
            || (has_const_parameters && argument_handles.is_empty())
            || (!has_const_parameters && !argument_handles.is_empty())
        {
            return Ok(Some(None));
        }
        let target_matches = self.domain_target_matches_scalar(definition, symbol, scalar);
        if !target_matches {
            return Ok(Some(None));
        }
        let mut name = super::super::contracts::format_domain_qualified_name(syntax, definition);
        if !argument_handles.is_empty() {
            let mut keys = Vec::with_capacity(argument_handles.len());
            for &arg_handle in argument_handles {
                let Some(key) = self.scalar_nominal_const_arg_key(arg_handle) else {
                    return Ok(Some(None));
                };
                keys.push(key);
            }
            name.push('<');
            name.push_str(&keys.join(","));
            name.push('>');
        }
        let declaration = symbols::SymbolHandle::from_arena_index(symbol.saturating_sub(1));
        if let Some(application) = self.scalar_applications.iter().find(|application| {
            application.instance.declaration == declaration
                && application.name.as_ref() == name.as_str()
                && application.arguments.is_empty()
                && application.carrier == scalar
        }) {
            return Ok(Some(Some(application.instance)));
        }
        Ok(None)
    }

    pub(in super::super) fn scalar_nominal_with_ancestors(
        &mut self,
        machine: MachineId,
        scalar: ScalarType,
        domain: SymbolId,
        arguments: arena::HandleSpan<TypeReferenceHandle>,
    ) -> Checked<Vec<crate::body::DomainInstance>> {
        let Some(leaf) = self.scalar_nominal_instance(machine, scalar, domain, arguments)? else {
            return Ok(Vec::new());
        };
        let mut instances = Vec::new();
        if let Some(handle) = self.item_for_symbol(domain.raw())
            && let Item::Domain(definition) = self.syntax.items.item(handle)
        {
            let mut ancestor_symbols = Vec::new();
            let mut current = definition;
            while let Some(parent) =
                super::super::access::refinement_parent(self, machine, current)?
            {
                if let Some(parent_symbol) =
                    super::super::access::domain_symbol(self, parent).and_then(SymbolId::new)
                {
                    ancestor_symbols.push(parent_symbol);
                }
                current = parent;
            }
            for ancestor_symbol in ancestor_symbols.into_iter().rev() {
                if let Some(ancestor_instance) = self.scalar_nominal_instance(
                    machine,
                    scalar,
                    ancestor_symbol,
                    arena::HandleSpan::empty(),
                )? {
                    instances.push(ancestor_instance);
                }
            }
        }
        instances.push(leaf);
        Ok(instances)
    }

    pub(in super::super) fn scalar_nominal_instance(
        &mut self,
        machine: MachineId,
        scalar: ScalarType,
        domain: SymbolId,
        arguments: arena::HandleSpan<TypeReferenceHandle>,
    ) -> Checked<Option<crate::body::DomainInstance>> {
        let syntax = self.syntax;
        let symbol = domain.raw();
        let Some(handle) = self.item_for_symbol(symbol) else {
            return Ok(None);
        };
        let Item::Domain(definition) = syntax.items.item(handle) else {
            return Ok(None);
        };
        let domain_type_parameters = syntax.items.type_parameters(definition.type_parameters);
        let argument_handles = syntax.type_references.type_reference_handles(arguments);
        let has_const_parameters = domain_type_parameters.iter().any(|param| {
            matches!(
                param.kind,
                syntax_trees::item::TypeParameterKind::Const { .. }
            )
        });
        if !self.is_predicate_free_scalar_refinement(machine, definition)?
            || domain_type_parameters.iter().any(|param| {
                !matches!(
                    param.kind,
                    syntax_trees::item::TypeParameterKind::Type
                        | syntax_trees::item::TypeParameterKind::Const { .. }
                )
            })
            || (!has_const_parameters && !definition.index_arguments.is_empty())
            || (has_const_parameters && argument_handles.is_empty())
            || (!has_const_parameters && !argument_handles.is_empty())
        {
            return Ok(None);
        }
        let target_matches = self.domain_target_matches_scalar(definition, symbol, scalar);
        if !target_matches {
            return Ok(None);
        }
        let mut name = super::super::contracts::format_domain_qualified_name(syntax, definition);
        if !argument_handles.is_empty() {
            let mut keys = Vec::with_capacity(argument_handles.len());
            for &arg_handle in argument_handles {
                let Some(key) = self.scalar_nominal_const_arg_key(arg_handle) else {
                    return Ok(None);
                };
                keys.push(key);
            }
            name.push('<');
            name.push_str(&keys.join(","));
            name.push('>');
        }
        let declaration = symbols::SymbolHandle::from_arena_index(symbol.saturating_sub(1));
        if let Some(application) = self.scalar_applications.iter().find(|application| {
            application.instance.declaration == declaration
                && application.name.as_ref() == name.as_str()
                && application.arguments.is_empty()
                && application.carrier == scalar
        }) {
            return Ok(Some(application.instance));
        }
        let ordinal = u32::try_from(self.scalar_applications.len() + 1).map_err(|_| {
            Unserved::Type("scalar nominal domain table overflow").at_machine(machine)
        })?;
        let instance = crate::body::DomainInstance {
            declaration,
            identity: semantic_vocabulary::SemanticDomainId(ordinal),
        };
        self.scalar_applications
            .push(crate::qualifications::ScalarApplication {
                borrowed_carriers: Vec::new(),
                instance,
                name: std::sync::Arc::from(name),
                arguments: Vec::new(),
                carrier: scalar,
                clauses: vec![semantic_vocabulary::Proposition::Truth],
            });
        Ok(Some(instance))
    }

    pub(in super::super) fn data_type_for_symbol(&self, symbol: SymbolId) -> Option<TypeId> {
        self.data_type_by_symbol.get(symbol.raw()).copied()
    }

    fn push_domain_name_edge(&mut self, name_hash: u64, domain_slot: usize) {
        let edge_index = self.domain_name_edges.len();
        self.domain_name_edges.push((domain_slot, None));
        if let Some((_, last_edge)) = self.domain_slots_by_name_hash.get_mut(name_hash) {
            self.domain_name_edges[*last_edge].1 = Some(edge_index);
            *last_edge = edge_index;
        } else {
            self.domain_slots_by_name_hash
                .insert(name_hash, (edge_index, edge_index));
        }
    }

    pub(crate) fn bind_domain(&mut self, symbol_id: u32, name: &'a str, item_handle: ItemHandle) {
        let slot = self.domain_items.len();
        self.domain_items.push((symbol_id, name, item_handle));
        let declared_hash = fnv1a_hash_bytes(name.as_bytes());
        self.push_domain_name_edge(declared_hash, slot);
        if symbol_id != 0 {
            if let Ok(index) = self
                .resolved
                .domain_names
                .binary_search_by_key(&symbol_id, |row| row.0.raw())
            {
                let resolved_name: &str = self.resolved.domain_names[index].1.as_ref();
                let resolved_hash = fnv1a_hash_bytes(resolved_name.as_bytes());
                if resolved_hash != declared_hash {
                    self.push_domain_name_edge(resolved_hash, slot);
                }
            }
            if !self.domain_name_by_symbol.contains_key(symbol_id) {
                self.domain_name_by_symbol.insert(symbol_id, name);
            }
        }
    }

    pub(in super::super) fn domain_items_named<'s>(
        &'s self,
        name: &'s str,
    ) -> impl Iterator<Item = (u32, &'a str, ItemHandle)> + Clone + 's {
        let name_hash = fnv1a_hash_bytes(name.as_bytes());
        let mut next = self
            .domain_slots_by_name_hash
            .get(name_hash)
            .map(|&(first_edge, _)| first_edge);
        std::iter::from_fn(move || {
            while let Some(edge_index) = next {
                let (slot, next_edge) = self.domain_name_edges[edge_index];
                next = next_edge;
                let (symbol, declared, handle) = self.domain_items[slot];
                if declared == name || self.resolved.domain_named(symbol, name) {
                    return Some((symbol, declared, handle));
                }
            }
            None
        })
    }

    pub(crate) fn bind_trait_state_signature(
        &mut self,
        signature_handle: StateSignatureHandle,
        trait_item: ItemHandle,
    ) {
        let key = (
            signature_handle.arena_index(),
            signature_handle.generation(),
        );
        if !self.trait_by_state_signature.contains_key(key) {
            self.trait_by_state_signature.insert(key, trait_item);
        }
    }

    pub(in super::super) fn trait_for_state_signature(
        &self,
        signature_handle: StateSignatureHandle,
    ) -> Option<ItemHandle> {
        let key = (
            signature_handle.arena_index(),
            signature_handle.generation(),
        );
        self.trait_by_state_signature.get(key).copied().or_else(|| {
            self.prelude_trait_by_state_signature
                .and_then(|map| map.get(key).copied())
        })
    }

    pub(crate) fn bind_root_machine(&mut self, item_handle: ItemHandle) {
        let Item::Machine(machine) = self.syntax.items.item(item_handle) else {
            return;
        };
        let source_id = machine.name.source_span().source_id.0 as u32;
        let name_hash = fnv1a_hash_bytes(machine.name.as_str(self.syntax).as_bytes());
        let key = (source_id, name_hash);
        if self
            .prelude_root_machine_by_source_name
            .is_some_and(|map| map.contains_key(key))
            || self.root_machine_by_source_name.contains_key(key)
        {
            return;
        }
        self.root_machine_by_source_name.insert(key, item_handle);
    }

    pub(in super::super) fn root_machine_symbol_in_source(
        &self,
        source_id: source_text::SourceId,
        name: &str,
    ) -> Option<SymbolId> {
        let key = (source_id.0 as u32, fnv1a_hash_bytes(name.as_bytes()));
        if let Some(handle) = self
            .prelude_root_machine_by_source_name
            .and_then(|map| map.get(key).copied())
            .or_else(|| self.root_machine_by_source_name.get(key).copied())
            && let Item::Machine(machine) = self.syntax.items.item(handle)
            && machine.name.as_str(self.syntax) == name
            && machine.name.source_span().source_id == source_id
            && let Some(symbol) = self.resolved.item_symbol(self.dense_index, handle)
        {
            return Some(symbol);
        }
        // Fallback only on hash collision or if an earlier same-named root lacked a symbol.
        self.syntax
            .root_item_handles()
            .iter()
            .copied()
            .find_map(|item_handle| {
                let Item::Machine(machine) = self.syntax.items.item(item_handle) else {
                    return None;
                };
                (machine.name.as_str(self.syntax) == name
                    && machine.name.source_span().source_id == source_id)
                    .then(|| self.resolved.item_symbol(self.dense_index, item_handle))
                    .flatten()
            })
    }

    pub(crate) fn domain_name_for_symbol(&self, symbol_id: u32) -> Option<&str> {
        if symbol_id == 0 {
            return None;
        }
        self.domain_name_by_symbol.get(symbol_id).copied()
    }

    pub(in super::super) fn qualified_domain_name(&self, symbol: u32, carrier: &str) -> String {
        let name = self.domain_name_for_symbol(symbol).unwrap_or("<unknown>");
        if name.contains("::") {
            name.to_owned()
        } else {
            format!("{carrier}::{name}")
        }
    }

    pub(crate) fn format_domain_set(
        &self,
        domains: crate::body::DomainSet,
        carrier_fallback: &str,
    ) -> String {
        domains
            .members()
            .map(|domain| {
                if let Some(position) = self.nominal.iter().position(|row| row.instance == domain) {
                    let name = self
                        .domain_name_for_symbol(domain.declaration.arena_index())
                        .unwrap_or("<unknown>");
                    let qualified = if name.contains("::") {
                        name.to_owned()
                    } else {
                        format!("{carrier_fallback}::{name}")
                    };
                    let labels: Vec<String> = self
                        .nominal_indices
                        .get(position)
                        .iter()
                        .filter_map(|index| self.nominal_index_label(index))
                        .collect();
                    if labels.is_empty() {
                        format!("`{qualified}`")
                    } else {
                        format!("`{qualified}` at ({})", labels.join(", "))
                    }
                } else if let Some((sym, _, labels, _)) = (domain.declaration.generation() == 2)
                    .then(|| {
                        domain.identity.0.checked_sub(1).and_then(|domain_index| {
                            self.generic_access_domains.get(domain_index as usize)
                        })
                    })
                    .flatten()
                    .filter(|(sym, _, _, _)| *sym == domain.declaration.arena_index())
                {
                    let name = self.domain_name_for_symbol(*sym).unwrap_or("<unknown>");
                    let qualified = if name.contains("::") {
                        name.to_owned()
                    } else {
                        format!("{carrier_fallback}::{name}")
                    };
                    if labels.is_empty() {
                        format!("`{qualified}`")
                    } else {
                        format!(
                            "`{qualified}` at ({})",
                            labels.trim_start_matches('<').trim_end_matches('>')
                        )
                    }
                } else {
                    let name = self
                        .domain_name_for_symbol(domain.identity.0)
                        .or_else(|| self.domain_name_for_symbol(domain.declaration.arena_index()))
                        .unwrap_or("<unknown>");
                    if name.contains("::") {
                        format!("`{name}`")
                    } else {
                        format!("`{carrier_fallback}::{name}`")
                    }
                }
            })
            .collect::<Vec<_>>()
            .join(" and ")
    }

    pub(in super::super) fn direct_boundary_call_error(
        &self,
        machine_id: MachineId,
    ) -> Option<String> {
        let plan = self
            .machine_plans
            .get(usize::try_from(machine_id.get() - 1).ok()?)
            .filter(|plan| plan.machine_id == machine_id && plan.state_index == 0)?;
        let item = plan.source.conformance()?;
        let Item::Conformance(conformance) = self.syntax.items.item(item) else {
            return None;
        };
        let method = self.machine_decl(plan.source)?.name.as_str(self.syntax);
        let requirement = self.boundary_requirement(item, method)?;
        let Item::Trait(boundary) = self
            .syntax
            .items
            .item(self.item_for_symbol(requirement.owner.raw())?)
        else {
            return None;
        };
        // An ordinary parent contributes a contract to its boundary child.
        // Only signatures declared on a boundary require slot dispatch.
        if !self
            .syntax
            .items
            .state_signatures(boundary.machines)
            .contains(&requirement.signature)
        {
            return None;
        }
        let owner = boundary.name.as_str(self.syntax);
        let provider = conformance
            .alias
            .as_ref()
            .unwrap_or(&conformance.trait_name)
            .as_str(self.syntax);
        Some(format!(
            "a boundary conformer is callable only through its provider slot: call `{owner}::{method}` instead of `{provider}::{method}`"
        ))
    }

    pub(in super::super) fn constraint_definition(
        &self,
        mut reference: TypeReferenceHandle,
        ordinal: usize,
    ) -> Option<&'a DomainDefinition> {
        use syntax_trees::types::TypeReferenceNode;
        while reference.is_valid() {
            match self.syntax.type_references.type_reference(reference) {
                TypeReferenceNode::Reference { referee, .. } => reference = *referee,
                TypeReferenceNode::Constrained {
                    constraints,
                    base_type,
                } => {
                    if let Some(symbol) =
                        self.resolved
                            .constraint_domain(self.dense_index, reference, ordinal)
                    {
                        let Item::Domain(domain) =
                            self.syntax.items.item(self.item_for_symbol(symbol.raw())?)
                        else {
                            return None;
                        };
                        return Some(domain);
                    }
                    let constraint = self
                        .syntax
                        .type_references
                        .constraints(*constraints)
                        .get(ordinal)?;
                    let target = self
                        .type_reference_type(*base_type)
                        .or_else(|| self.type_reference_type(reference));
                    let raw_name = constraint.name.as_str(self.syntax);
                    let lookup_name = raw_name
                        .strip_prefix('|')
                        .and_then(|rest| rest.split_once("|::").map(|(_, tail)| tail))
                        .unwrap_or(raw_name);
                    return self.domain_for_type(lookup_name, target);
                }
                _ => return None,
            }
        }
        None
    }

    /// When the same domain member is declared on different carriers, only the
    /// subject's structural type can select its declaration.
    pub(in super::super) fn domain_for_subject(
        &self,
        name: &str,
        subject: ExpressionHandle,
    ) -> Option<&'a DomainDefinition> {
        self.domain_for_type(name, self.effective_expression_type(None, subject))
    }

    pub(crate) fn domain_definition_by_name(&self, name: &str) -> Option<&'a DomainDefinition> {
        self.domain_for_type(name, None)
    }

    pub(in super::super) fn domain_for_type(
        &self,
        name: &str,
        carrier: Option<TypeId>,
    ) -> Option<&'a DomainDefinition> {
        let mut candidates = self.domain_items_named(name).filter_map(|(_, _, handle)| {
            let Item::Domain(definition) = self.syntax.items.item(handle) else {
                return None;
            };
            Some(definition)
        });
        let first = candidates.next()?;
        if candidates.clone().next().is_none() {
            return Some(first);
        }
        let all_candidates: Vec<&'a DomainDefinition> =
            std::iter::once(first).chain(candidates).collect();
        // When multiple carriers declare the same domain name, peel reference and
        // arithmetic-policy wrappers so we match the domain's declared target carrier.
        let subject = carrier.and_then(|mut subject| {
            while let Some(row) = self.typed.type_pool.row(subject)
                && matches!(row.kind, TypeKind::Reference | TypeKind::PolicyInteger)
            {
                subject = TypeId::new(row.data_first)?;
            }
            Some(subject)
        });
        if let Some(subject) = subject {
            let mut exact = all_candidates.iter().copied().filter(|definition| {
                self.type_reference_type(definition.target_type) == Some(subject)
            });
            if let Some(selected) = exact.next()
                && exact.next().is_none()
            {
                return Some(selected);
            }
            // Fall back to a width-indexed (`u<N>::Tag`) or carrier-generic (`domain<T> T::NonZero`) domain.
            let mut generic_matches = all_candidates.iter().copied().filter(|definition| {
                super::super::contracts::domain_carrier_type_param_name(self, definition).is_some()
                    || (super::super::contracts::domain_width_param_name(self, definition)
                        .is_some()
                        && self
                            .typed
                            .type_pool
                            .row(subject)
                            .is_some_and(|row| row.kind == TypeKind::Int && row.data_second > 0))
            });
            if let Some(selected) = generic_matches.next()
                && generic_matches.next().is_none()
            {
                return Some(selected);
            }
        }
        None
    }

    pub(crate) fn is_declared_domain_name(&self, name: &str) -> bool {
        self.domain_definition_by_name(name).is_some()
    }

    pub(in super::super) fn value_parameter(
        &self,
        record: StructuralTypeId,
        ordinal: usize,
    ) -> Option<&'a syntax_trees::item::TypeParameter> {
        let owner = self.record_metadata_for(record)?.owner?;
        let Item::Data(declaration) = self.syntax.items.item(self.item_for_symbol(owner.raw())?)
        else {
            return None;
        };
        let parameter = self
            .syntax
            .items
            .type_parameters(declaration.type_parameters)
            .get(ordinal)?;
        matches!(
            parameter.kind,
            syntax_trees::item::TypeParameterKind::Value { .. }
        )
        .then_some(parameter)
    }

    pub(in super::super) fn proof_symbol(&self, span: source_text::SourceSpan) -> Option<SymbolId> {
        let mut matches = self
            .resolved
            .proof_memberships
            .iter()
            .filter_map(|&(position, symbol)| (position == span).then_some(symbol));
        let selected = matches.next()?;
        matches.all(|symbol| symbol == selected).then_some(selected)
    }

    pub(in super::super) fn case_index(
        &self,
        record: StructuralTypeId,
        symbol: Option<SymbolId>,
        local_member: &str,
    ) -> Option<usize> {
        let metadata = self.record_metadata_for(record)?;
        if let Some(symbol) = symbol {
            let (owner, ordinal) = self.resolved.variant_owner(symbol)?;
            return (metadata.owner == Some(owner)
                && (ordinal as usize) < metadata.case_names.len())
            .then_some(ordinal as usize);
        }
        // A receiver-relative field has no global symbol. Resolve only its exact
        // spelling in the already selected record, never a qualified path tail.
        metadata
            .case_names
            .iter()
            .position(|name| name.as_ref() == local_member)
    }

    pub(crate) fn bind_callable_signature(
        &mut self,
        type_id: TypeId,
        signature_handle: StateSignatureHandle,
    ) {
        self.type_to_callable_signature
            .push((type_id.raw(), signature_handle));
    }

    // The expression naming a family can be specialized. Resolve the
    // declaration from the selected family record on the error path.
    pub(in super::super) fn family_signature(
        &self,
        record: StructuralTypeId,
    ) -> Option<StateSignatureHandle> {
        self.type_to_callable_signature
            .iter()
            .find_map(|&(raw, signature)| {
                (self.record_for_type(TypeId::new(raw)?) == Some(record)).then_some(signature)
            })
    }

    pub(crate) fn callable_signature_for_type(
        &self,
        type_id: TypeId,
    ) -> Option<StateSignatureHandle> {
        self.type_to_callable_signature
            .iter()
            .find_map(|&(raw_id, sig_handle)| (raw_id == type_id.raw()).then_some(sig_handle))
    }

    #[inline]
    pub(crate) fn record_metadata_for(
        &self,
        record_id: StructuralTypeId,
    ) -> Option<&LoweredRecordMetadata> {
        self.record_metadata.get(record_id)
    }

    pub(super) fn bind_type_record(&mut self, type_id: TypeId, record_id: StructuralTypeId) {
        self.type_to_record.insert(type_id.raw(), record_id);
    }

    pub(in super::super) fn record_for_type(&self, type_id: TypeId) -> Option<StructuralTypeId> {
        self.type_to_record.get(type_id.raw()).copied()
    }

    pub(crate) fn allocate_field_id(&mut self) -> StructuralFieldId {
        let field_id =
            StructuralFieldId::new(u64::from(self.next_field_id)).expect("field id nonzero");
        self.next_field_id = self
            .next_field_id
            .checked_add(1)
            .expect("field id overflow");
        field_id
    }

    pub(crate) fn allocate_case_id(&mut self) -> StructuralCaseId {
        let case_id = StructuralCaseId::new(u64::from(self.next_case_id)).expect("case id nonzero");
        self.next_case_id = self.next_case_id.checked_add(1).expect("case id overflow");
        case_id
    }

    pub(super) fn qualification_identity_suffix(&self, qualification: Qualification) -> String {
        if qualification.is_none() {
            return String::new();
        }
        let mut suffix = String::new();
        if let Some(policy) = qualification.policy {
            suffix.push_str(&format!("#policy({policy:?})"));
        }
        for domain in qualification.domains.members() {
            let (first, second, third) = domain.coordinates();
            suffix.push_str(&format!("#dom({first},{second},{third})"));
        }
        suffix
    }

    pub(super) fn scalar_identity(
        &self,
        scalar: ScalarType,
        qualification: Qualification,
    ) -> String {
        let mut identity = if qualification.secrecy.is_secret() {
            format!("secret {scalar:?}")
        } else {
            format!("{scalar:?}")
        };
        if let Some(policy) = qualification.policy {
            identity.push_str(&format!(" in {policy:?}"));
        }
        for domain in qualification.domains.members() {
            identity.push_str(" in ");
            if let Some(application) = self
                .scalar_applications
                .iter()
                .find(|application| application.instance == domain)
            {
                identity.push_str(&application.label());
            } else {
                let (first, second, third) = domain.coordinates();
                identity.push_str(&format!("#dom({first},{second},{third})"));
            }
        }
        identity
    }

    /// Returns the primitive storage home identity for a scalar value.
    /// Policy-qualified and secret scalars use their qualified `PrimitiveScalar`
    /// storage home, whereas plain and domain-only public scalars share the base
    /// scalar home so domains attach to the parameter or place.
    pub(crate) fn scalar_home_identity(
        &self,
        scalar: ScalarType,
        qualification: Qualification,
    ) -> std::sync::Arc<str> {
        use application_identity::type_identity::encoding::{atom, compound};
        use application_identity::type_identity::vocabulary::{Label, TypeForm};

        if qualification.policy.is_some() || qualification.secrecy.is_secret() {
            return std::sync::Arc::from(self.scalar_identity(scalar, qualification));
        }
        // Match named scalar witnesses in the source record table. Callable
        // signatures and native addresses retain their distinct storage keys.
        match scalar {
            ScalarType::Callable(_) => {
                std::sync::Arc::from(self.scalar_identity(scalar, Qualification::NONE))
            }
            ScalarType::Integer(integer) if integer.is_address() => {
                std::sync::Arc::from(self.scalar_identity(scalar, Qualification::NONE))
            }
            _ => {
                let name = super::super::contracts::format_scalar_carrier_name(scalar);
                std::sync::Arc::from(compound(TypeForm::Named, [atom(Label::Name, &name)]))
            }
        }
    }

    /// Interns a `ScalarApplication::LayoutObservation` for `(subject, measurement)`
    /// and returns its 1-based `ScalarApplicationId`.
    /// Computes exact target-independent size/alignment bytes for records whose
    /// runtime storage consists solely of fixed-width scalars, fixed arrays, and
    /// conventional nested records (never references, slices, `address`, sums,
    /// opaque types, or custom authored layouts). Returns `None` for any
    /// target-dependent or non-conventional type so it stays a deferred
    /// `ScalarApplication::LayoutObservation`.
    pub(in super::super) fn closed_layout_query_bytes(
        &self,
        subject: StructuralTypeId,
        measurement: terminal_psi::LayoutMeasurement,
    ) -> Option<u64> {
        let (size, align) = self.closed_record_geometry(subject, 0)?;
        Some(match measurement {
            terminal_psi::LayoutMeasurement::Size => size,
            terminal_psi::LayoutMeasurement::Alignment => align,
        })
    }

    fn closed_scalar_geometry(&self, scalar: ScalarType) -> Option<(u64, u64)> {
        match scalar {
            ScalarType::BooleanBits(width) => Some((
                u64::from(width.bytes()),
                u64::from(width.bytes().next_power_of_two().min(16)),
            )),
            ScalarType::UnsizedBoolean | ScalarType::Callable(_) => None,
            ScalarType::IeeeFloat(format) => {
                let bytes = match format {
                    semantic_vocabulary::IeeeFloatFormat::Binary32 => 4,
                    semantic_vocabulary::IeeeFloatFormat::Binary64 => 8,
                };
                Some((bytes, bytes))
            }
            ScalarType::Integer(int) => {
                if int.is_address() {
                    return None;
                }
                let Some(semantic_vocabulary::IntegerWidth::Bits(bits)) = int.width() else {
                    return None;
                };
                let bytes = match bits {
                    1..=8 => 1,
                    9..=16 => 2,
                    17..=32 => 4,
                    33..=64 => 8,
                    65..=128 => 16,
                    _ => return None,
                };
                Some((bytes, bytes))
            }
        }
    }

    fn closed_record_geometry(
        &self,
        subject: StructuralTypeId,
        depth: usize,
    ) -> Option<(u64, u64)> {
        if depth > 32 {
            return None;
        }
        let record = self.records.get(subject)?;
        if record.authored_layout.is_some() {
            return None;
        }
        match &record.shape {
            StorageShape::PrimitiveScalar { scalar_type, .. } => {
                self.closed_scalar_geometry(*scalar_type)
            }
            StorageShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(count),
                ..
            } => {
                let (elem_size, elem_align) = self.closed_record_geometry(*element, depth + 1)?;
                let stride = elem_size.checked_add(elem_align - 1)? / elem_align * elem_align;
                let total = stride.checked_mul(*count)?;
                Some((total, elem_align))
            }
            StorageShape::Record(fields) => {
                if fields.is_empty() {
                    return None;
                }
                let mut offset: u64 = 0;
                let mut max_align: u64 = 1;
                for field in fields.iter() {
                    let (f_size, f_align) = match field.value_type {
                        ValueType::Scalar(scalar, _) => self.closed_scalar_geometry(scalar)?,
                        ValueType::Record(nested, _, _) => {
                            self.closed_record_geometry(nested, depth + 1)?
                        }
                    };
                    if f_align == 0 {
                        return None;
                    }
                    offset = offset.checked_add(f_align - 1)? / f_align * f_align;
                    offset = offset.checked_add(f_size)?;
                    if f_align > max_align {
                        max_align = f_align;
                    }
                }
                let size = offset.checked_add(max_align - 1)? / max_align * max_align;
                Some((size, max_align))
            }
            StorageShape::Opaque
            | StorageShape::BorrowingOpaque { .. }
            | StorageShape::Sum(_)
            | StorageShape::ByteSequence(_)
            | StorageShape::Reference { .. }
            | StorageShape::ElementView { .. }
            | StorageShape::FixedArray { .. }
            | StorageShape::AtomicCell(_, _) => None,
        }
    }

    // Only by-value fields contribute their backing storage to a layout.
    // Keep unobserved declarations available for later target selection.
    fn check_extent_providers(
        &self,
        machine_id: MachineId,
        subject: StructuralTypeId,
    ) -> Checked<()> {
        if self.explicit_entry_spec.is_none() || self.prepared.unbound_extent_slots.is_empty() {
            return Ok(());
        }
        let mut pending = vec![subject];
        let mut visited = Vec::new();
        while let Some(current) = pending.pop() {
            if visited.contains(&current) {
                continue;
            }
            visited.push(current);
            let record = self
                .records
                .get(current)
                .ok_or_else(|| Unserved::Type("missing layout subject").at_machine(machine_id))?;
            let mut add_field = |value: ValueType| {
                if let ValueType::Record(nested, ..) = value {
                    pending.push(nested);
                }
            };
            match &record.shape {
                StorageShape::Record(fields) => {
                    for field in fields.iter() {
                        add_field(field.value_type);
                    }
                }
                StorageShape::Sum(cases) => {
                    for case in cases.iter() {
                        for field in case.fields.iter() {
                            add_field(field.value_type);
                        }
                    }
                }
                StorageShape::FixedArray {
                    element, length, ..
                } => {
                    if let terminal_psi::ArrayExtent::Application(application) = length {
                        let index = usize::try_from(application.get() - 1).ok();
                        match index.and_then(|slot| self.layout_observations.get(slot)) {
                            Some(ScalarAppEntry::UnboundExtent(_)) | None => {
                                return Err(Unserved::Type(
                                    "array extent requires a unique checked provider",
                                )
                                .at_machine(machine_id));
                            }
                            Some(ScalarAppEntry::LayoutObservation(nested, _)) => {
                                pending.push(*nested)
                            }
                            Some(ScalarAppEntry::Evaluate(_)) => {}
                        }
                    }
                    pending.push(*element);
                }
                StorageShape::Opaque
                | StorageShape::BorrowingOpaque { .. }
                | StorageShape::ByteSequence(_)
                | StorageShape::Reference { .. }
                | StorageShape::ElementView { .. }
                | StorageShape::AtomicCell(..)
                | StorageShape::PrimitiveScalar { .. } => {}
            }
        }
        Ok(())
    }

    pub(in super::super) fn lookup_layout_observation(
        &self,
        machine_id: MachineId,
        subject: StructuralTypeId,
        measurement: terminal_psi::LayoutMeasurement,
    ) -> Checked<Option<semantic_vocabulary::ScalarApplicationId>> {
        self.check_extent_providers(machine_id, subject)?;
        let target = ScalarAppEntry::LayoutObservation(subject, measurement);
        let Some(existing_index) = self
            .layout_observations
            .iter()
            .position(|&entry| entry == target)
        else {
            return Ok(None);
        };
        u64::try_from(existing_index + 1)
            .ok()
            .and_then(semantic_vocabulary::ScalarApplicationId::new)
            .map(Some)
            .ok_or_else(|| {
                Unserved::Call("scalar application identity overflow").at_machine(machine_id)
            })
    }

    pub(crate) fn lookup_deferred_const_scalar_application(
        &self,
        machine_id: MachineId,
        const_symbol_id: u32,
    ) -> Checked<Option<semantic_vocabulary::ScalarApplicationId>> {
        let Some(&(_, _, obs_index)) = self
            .deferred_const_initializers
            .iter()
            .find(|&&(sym, _, _)| sym == const_symbol_id)
        else {
            return Ok(None);
        };
        u64::try_from(obs_index + 1)
            .ok()
            .and_then(semantic_vocabulary::ScalarApplicationId::new)
            .map(Some)
            .ok_or_else(|| {
                Unserved::Call("scalar application identity overflow").at_machine(machine_id)
            })
    }

    pub(crate) fn lookup_scalar_element_record(
        &self,
        scalar_type: ScalarType,
        qualification: Qualification,
    ) -> Option<StructuralTypeId> {
        if qualification.is_none() {
            self.scalar_element_records
                .iter()
                .find(|(existing_scalar, _)| *existing_scalar == scalar_type)
                .map(|&(_, existing_id)| existing_id)
        } else {
            self.derived_records.get(DerivedRecordKey::PrimitiveScalar {
                scalar_type,
                qualification,
            })
        }
    }

    pub(in super::super) fn intern_layout_observation(
        &mut self,
        machine_id: MachineId,
        subject: StructuralTypeId,
        measurement: terminal_psi::LayoutMeasurement,
    ) -> Checked<semantic_vocabulary::ScalarApplicationId> {
        self.check_extent_providers(machine_id, subject)?;
        let target = ScalarAppEntry::LayoutObservation(subject, measurement);
        if let Some(existing_index) = self
            .layout_observations
            .iter()
            .position(|&entry| entry == target)
        {
            return u64::try_from(existing_index + 1)
                .ok()
                .and_then(semantic_vocabulary::ScalarApplicationId::new)
                .ok_or_else(|| {
                    Unserved::Call("scalar application identity overflow").at_machine(machine_id)
                });
        }
        self.layout_observations.push(target);
        u64::try_from(self.layout_observations.len())
            .ok()
            .and_then(semantic_vocabulary::ScalarApplicationId::new)
            .ok_or_else(|| {
                Unserved::Call("scalar application identity overflow").at_machine(machine_id)
            })
    }

    pub(crate) fn intern_deferred_const_scalar_application(
        &mut self,
        machine_id: MachineId,
        const_symbol_id: u32,
        item_handle: ItemHandle,
    ) -> Checked<semantic_vocabulary::ScalarApplicationId> {
        if let Some(&(_, _, obs_index)) = self
            .deferred_const_initializers
            .iter()
            .find(|&&(sym, _, _)| sym == const_symbol_id)
        {
            return u64::try_from(obs_index + 1)
                .ok()
                .and_then(semantic_vocabulary::ScalarApplicationId::new)
                .ok_or_else(|| {
                    Unserved::Call("scalar application identity overflow").at_machine(machine_id)
                });
        }
        let obs_index = self.layout_observations.len();
        self.layout_observations
            .push(ScalarAppEntry::Evaluate(machine_id));
        self.deferred_const_initializers
            .push((const_symbol_id, item_handle, obs_index));
        u64::try_from(obs_index + 1)
            .ok()
            .and_then(semantic_vocabulary::ScalarApplicationId::new)
            .ok_or_else(|| {
                Unserved::Call("scalar application identity overflow").at_machine(machine_id)
            })
    }

    pub(super) fn intern_extent_application(
        &mut self,
        machine_id: MachineId,
        target: ScalarAppEntry,
    ) -> Checked<semantic_vocabulary::ScalarApplicationId> {
        if let Some(existing_index) = self
            .layout_observations
            .iter()
            .position(|&entry| entry == target)
        {
            return u64::try_from(existing_index + 1)
                .ok()
                .and_then(semantic_vocabulary::ScalarApplicationId::new)
                .ok_or_else(|| {
                    Unserved::Call("scalar application identity overflow").at_machine(machine_id)
                });
        }
        self.layout_observations.push(target);
        u64::try_from(self.layout_observations.len())
            .ok()
            .and_then(semantic_vocabulary::ScalarApplicationId::new)
            .ok_or_else(|| {
                Unserved::Call("scalar application identity overflow").at_machine(machine_id)
            })
    }

    /// Lowers a resolved non-generic data, type-alias, or trait symbol to its `ValueType`.
    pub(in super::super) fn lower_named_type_symbol(
        &mut self,
        machine_id: MachineId,
        symbol_raw: u32,
        type_id: Option<TypeId>,
    ) -> Checked<Option<ValueType>> {
        if let Some(record_id) = self.record_for_symbol(symbol_raw) {
            return Ok(Some(ValueType::Record(
                record_id,
                Qualification::NONE,
                Regions::NONE,
            )));
        }
        let Some(item_handle) = self.item_for_symbol(symbol_raw) else {
            return Err(
                Unserved::Type("data declaration not lowered to RecordType").at_machine(machine_id)
            );
        };
        match self.syntax.items.item(item_handle).clone() {
            Item::Data(definition)
                if definition.type_parameters.is_empty()
                    || self.data_all_type_params_existential(&definition) =>
            {
                let record_id = self.materialize_data_record(
                    machine_id,
                    symbol_raw,
                    &definition,
                    &[],
                    &[],
                    type_id,
                )?;
                self.bind_symbol_record(symbol_raw, record_id);
                Ok(Some(ValueType::Record(
                    record_id,
                    Qualification::NONE,
                    Regions::NONE,
                )))
            }
            Item::TypeAlias(alias) if alias.type_parameters.is_empty() => {
                if self.expanding_aliases.contains(&symbol_raw) {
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
                self.expanding_aliases.push(symbol_raw);
                let result =
                    self.lower_type_for_reference(machine_id, target_ref, target_type, &[]);
                self.expanding_aliases.pop();
                result
            }
            Item::Trait(trait_def) if trait_def.type_parameters.is_empty() => {
                let record_id = self.materialize_trait_record(
                    machine_id,
                    symbol_raw,
                    &trait_def,
                    &[],
                    type_id,
                )?;
                self.bind_symbol_record(symbol_raw, record_id);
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

    /// Interns a `StorageShape::PrimitiveScalar` element record for arrays or slices of scalars.
    pub(crate) fn intern_scalar_element_record(
        &mut self,
        scalar_type: ScalarType,
        qualification: Qualification,
    ) -> StructuralTypeId {
        if qualification.is_none()
            && let Some(&(_, existing_id)) = self
                .scalar_element_records
                .iter()
                .find(|(existing_scalar, _)| *existing_scalar == scalar_type)
        {
            return existing_id;
        }
        if !qualification.is_none()
            && let Some(existing_id) = self.derived_records.get(DerivedRecordKey::PrimitiveScalar {
                scalar_type,
                qualification,
            })
        {
            return existing_id;
        }
        let identity = if qualification.is_none() {
            self.scalar_home_identity(scalar_type, qualification)
        } else {
            std::sync::Arc::from(self.scalar_identity(scalar_type, qualification))
        };
        let record_id = self.records.push(RecordType {
            declaration_identity: if qualification.is_none()
                && !matches!(scalar_type, ScalarType::Callable(_))
                && !matches!(scalar_type, ScalarType::Integer(integer) if integer.is_address())
            {
                crate::body::RecordIdentity::Named(std::sync::Arc::from(
                    super::super::contracts::format_scalar_carrier_name(scalar_type),
                ))
            } else {
                crate::body::RecordIdentity::Structural
            },
            multiplicity: StructuralMultiplicity::Unrestricted,
            cleanup: None,
            identity,
            shape: StorageShape::PrimitiveScalar {
                scalar_type,
                qualification,
            },
            requires: std::sync::Arc::from([]),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: std::sync::Arc::from([]),
        });
        self.record_metadata.push(LoweredRecordMetadata::default());
        self.derived_records.insert_if_absent(
            DerivedRecordKey::PrimitiveScalar {
                scalar_type,
                qualification,
            },
            record_id,
        );
        if qualification.is_none() {
            self.scalar_element_records.push((scalar_type, record_id));
        }
        record_id
    }

    /// Resolves an expression's effective `TypeId`, preferring the active specialization's
    /// per-spec dense slice over the monomorphic `TypedSideTable::expr_types` slot.
    pub(crate) fn effective_expression_type(
        &self,
        active_spec: Option<SpecId>,
        expression: ExpressionHandle,
    ) -> Option<TypeId> {
        let expression_slot = self.dense_index.expression_slot(expression)?;
        if let Some(spec_id) = active_spec
            && let Some(local_index) = self
                .prepared
                .local_expression_index(spec_id, expression_slot)
            && let Some(raw_type_id) = self.prepared.specialized_type(spec_id, local_index)
            && let Some(type_id) = TypeId::new(raw_type_id)
        {
            return Some(type_id);
        }
        self.typed.expression_type(expression_slot)
    }

    /// Resolves an expression's effective `SymbolId`, preferring the active specialization's
    /// per-spec dense slice over `ResolvedSideTable::expr_syms`.
    pub(crate) fn effective_expression_symbol(
        &self,
        active_spec: Option<SpecId>,
        expression: ExpressionHandle,
    ) -> Option<SymbolId> {
        let expression_slot = self.dense_index.expression_slot(expression)?;
        if let Some(domain) = self.typed.carrier_domain(expression_slot) {
            return SymbolId::new(domain);
        }
        if let Some(spec_id) = active_spec
            && let Some(local_index) = self
                .prepared
                .local_expression_index(spec_id, expression_slot)
            && let Some(raw_symbol_id) = self.prepared.specialized_symbol(spec_id, local_index)
            && let Some(symbol_id) = SymbolId::new(raw_symbol_id)
        {
            return Some(symbol_id);
        }
        if matches!(
            self.syntax.expressions.expression(expression),
            syntax_trees::expression::ExpressionNode::Call(_)
        ) && let Some(call_target) = self.typed.call_target_for_expression(expression_slot)
            && let Some(symbol_id) = SymbolId::new(call_target)
        {
            return Some(symbol_id);
        }
        self.resolved
            .expression_symbol(self.dense_index, expression)
    }

    /// Resolves an expression's Stage 04 folded constant value, checking per-specialization
    /// constants first, then monomorphic `expression_consts`.
    pub(crate) fn effective_expression_const(
        &self,
        active_spec: Option<SpecId>,
        expression: ExpressionHandle,
    ) -> Option<PreparedConstValue> {
        let expression_slot = self.dense_index.expression_slot(expression)?;
        if let Some(spec_id) = active_spec
            && let Some(local_index) = self
                .prepared
                .local_expression_index(spec_id, expression_slot)
            && let Some(const_value) = self.prepared.specialized_const_value(spec_id, local_index)
        {
            return Some(const_value);
        }
        let entry_index = self
            .expression_const_slots
            .get(expression_slot as usize)
            .copied()
            .unwrap_or(0);
        if entry_index == 0 {
            return None;
        }
        let entry = self
            .prepared
            .expression_consts
            .get((entry_index - 1) as usize)?;
        self.prepared.const_value(entry.value_id)
    }

    /// Resolves a call site's target `MachineId`, consulting:
    /// 1. `PreparedSideTable::closed_call_target` for `(active_spec, local_expression_index)`
    ///    (both `Machine` and `Provider` targets),
    /// 2. `TypedSideTable::call_target_for_expression`,
    /// 3. `ResolvedSideTable::expression_symbol` on the call or callee expression,
    /// 4. Sibling state in the current machine (for multi-state transitions),
    /// 5. Conformance/trait method fallback by target identifier name.
    pub(crate) fn resolve_call_machine(
        &self,
        current_source: MachineSource,
        active_spec: Option<SpecId>,
        call_expression: ExpressionHandle,
        callee_expression: ExpressionHandle,
    ) -> Option<MachineId> {
        if let Some(call_slot) = self.dense_index.expression_slot(call_expression) {
            if let Some(spec_id) = active_spec
                && let Some(local_index) = self.prepared.local_expression_index(spec_id, call_slot)
                && let Some(closed_target) = self.prepared.closed_call_target(spec_id, local_index)
            {
                match closed_target {
                    PreparedCallTarget::Machine { spec_id: target } => {
                        if let Some(machine_id) = self.machine_for_spec(target) {
                            return Some(machine_id);
                        }
                    }
                    PreparedCallTarget::Provider { binding_index } => {
                        if let Some(binding) =
                            self.prepared.provider_bindings.get(binding_index as usize)
                        {
                            if let Some(provider_spec) = binding.specialization
                                && let Some(machine_id) = self.machine_for_spec(provider_spec)
                            {
                                return Some(machine_id);
                            }
                            if let Some(machine_id) =
                                self.machine_for_symbol(binding.provider_symbol_id)
                            {
                                return Some(machine_id);
                            }
                        }
                    }
                    PreparedCallTarget::Missing
                    | PreparedCallTarget::Boundary { .. }
                    | PreparedCallTarget::Selection { .. } => {}
                }
            }
            if let Some(target_symbol) = self.typed.call_target_for_expression(call_slot) {
                if let Some(target_spec) =
                    self.prepared.find_monomorphic_specialization(target_symbol)
                    && let Some(machine_id) = self.machine_for_spec(target_spec)
                {
                    return Some(machine_id);
                }
                if let Some(machine_id) = self.machine_for_symbol(target_symbol) {
                    return Some(machine_id);
                }
            }
        }
        if let Some(symbol) = self
            .effective_expression_symbol(active_spec, call_expression)
            .or_else(|| {
                callee_expression
                    .is_valid()
                    .then(|| self.effective_expression_symbol(active_spec, callee_expression))
                    .flatten()
            })
        {
            if let Some(target_spec) = self.prepared.find_monomorphic_specialization(symbol.raw())
                && let Some(machine_id) = self.machine_for_spec(target_spec)
            {
                return Some(machine_id);
            }
            if let Some(machine_id) = self
                .selected_machine_id(symbol)
                .or_else(|| self.state_machine_for(current_source, active_spec, symbol))
            {
                return Some(machine_id);
            }
        }
        // Inside an instantiated trait default or conformance member, a bare sibling
        // requirement call (e.g. `base()` inside `Metric::doubled`) resolves against the
        // enclosing conformance's member selection or sibling member.
        let owner = self.enclosing_conformance(current_source, active_spec)?;
        let target = self.sibling_call_source(owner, call_expression)?;
        self.machine_plans
            .iter()
            .find(|plan| plan.state_index == 0 && plan.source == target)
            .map(|plan| plan.machine_id)
    }

    pub(in super::super) fn enclosing_conformance(
        &self,
        source: MachineSource,
        active_spec: Option<SpecId>,
    ) -> Option<ItemHandle> {
        source.conformance().or_else(|| {
            let method = self
                .prepared
                .specialization(active_spec?)?
                .enclosing_method?;
            let owner = self.prepared.specialization(method)?.declaration_symbol_id;
            self.machine_source_for_symbol(owner)?.conformance()
        })
    }

    // Reachability runs before machine IDs exist. Resolve the same lexical
    // target there and when lowering the call, including inherited defaults.
    pub(in super::super) fn sibling_call_source(
        &self,
        owner: ItemHandle,
        expression: ExpressionHandle,
    ) -> Option<MachineSource> {
        use syntax_trees::expression::ExpressionNode;
        let ExpressionNode::Call(call) = self.syntax.expressions.expression(expression) else {
            return None;
        };
        if call.is_runtime_invoke || call.receiver.is_valid() {
            return None;
        }
        let Item::Conformance(definition) = self.syntax.items.item(owner) else {
            return None;
        };
        let name = if call.callee.is_valid()
            && let ExpressionNode::Name { members, .. } =
                self.syntax.expressions.expression(call.callee)
        {
            match self.syntax.expressions.identifier_path_members(*members) {
                [single] => single.as_str(self.syntax),
                _ => return None,
            }
        } else if !call.target.as_str(self.syntax).is_empty() {
            call.target.as_str(self.syntax)
        } else {
            return None;
        };
        let symbol = self.resolved.item_symbol(self.dense_index, owner)?.raw();
        for (index, member) in self
            .syntax
            .items
            .conformance_members(definition.members)
            .iter()
            .enumerate()
        {
            match member {
                ConformanceMember::Selection { requirement, .. }
                    if requirement.as_str(self.syntax) == name =>
                {
                    let selected = self
                        .resolved
                        .conformance_member_symbol(symbol, index)
                        .and_then(|member| self.resolved.selected_machine(member))?;
                    return self.machine_source_for_symbol(selected.raw());
                }
                ConformanceMember::Machine(machine)
                | ConformanceMember::TraitDefault { machine, .. }
                | ConformanceMember::Synthesized(machine)
                    if machine.name.as_str(self.syntax) == name =>
                {
                    return Some(MachineSource::ConformanceMember {
                        conformance_item: owner,
                        member_index: index,
                    });
                }
                ConformanceMember::Machine(_)
                | ConformanceMember::TraitDefault { .. }
                | ConformanceMember::Synthesized(_)
                | ConformanceMember::Selection { .. } => {}
            }
        }
        let index = self.defaults.iter().position(|entry| {
            prepared_source::side_table::decode_conformance_method_symbol(entry.symbol)
                .is_some_and(|(item, _)| item == symbol)
                && entry.machine.name.as_str(self.syntax) == name
        })?;
        Some(MachineSource::TraitDefault {
            conformance_item: owner,
            index,
        })
    }

    /// Looks up a local declaration statement's type from `TypedSideTable::local_types`
    /// or its explicit type annotation (`type_ref_types`).
    pub(crate) fn local_statement_type(
        &self,
        statement: StatementHandle,
        type_reference: TypeReferenceHandle,
    ) -> Option<TypeId> {
        if let Some(statement_slot) = self.dense_index.statement_slot(statement)
            && let Some(type_id) = self.typed.local_type(statement_slot)
        {
            return Some(type_id);
        }
        self.type_reference_type(type_reference)
    }

    /// Looks up a `TypeReferenceHandle`'s interned `TypeId`.
    pub(crate) fn type_reference_type(
        &self,
        type_reference: TypeReferenceHandle,
    ) -> Option<TypeId> {
        if !type_reference.is_valid() {
            return None;
        }
        let slot = self.dense_index.type_reference_slot(type_reference)?;
        self.typed.type_reference_type(slot)
    }

    /// Extracts an authored arithmetic policy (`Wrapping`, `Saturating`, `Truncating`)
    /// from a `syntax_trees::types::TypeReferenceNode::Constrained` annotation (e.g. `u64 in |numeric_policy|::Wrapping`).
    pub(crate) fn policy_for_type_reference(
        &self,
        type_reference: TypeReferenceHandle,
    ) -> Option<crate::body::Policy> {
        if !type_reference.is_valid() {
            return None;
        }
        if let Some(slot) = self.dense_index.type_reference_slot(type_reference)
            && let Some(qualification) = self.typed.qualifications.domain(slot)
        {
            return self.policy_for_symbol(qualification.policy?);
        }
        let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } =
            self.syntax.type_references.type_reference(type_reference)
        else {
            return None;
        };
        self.syntax
            .type_references
            .constraints(*constraints)
            .iter()
            .enumerate()
            .find_map(|(ordinal, _)| self.policy_for_constraint(type_reference, ordinal))
    }

    /// Returns the first non-policy semantic domain leaf name on a `syntax_trees::types::TypeReferenceNode::Constrained`
    /// (unwrapping `Reference`), e.g. `"Marked"` for `f64 in Marked`.
    pub(in super::super) fn policy_for_symbol(&self, symbol: u32) -> Option<Policy> {
        use symbol_resolved_trees::side_table::IntrinsicDeclaration as Intrinsic;
        match self.resolved.intrinsic(symbol)? {
            Intrinsic::Wrapping => Some(Policy::Wrapping),
            Intrinsic::Saturating => Some(Policy::Saturating),
            Intrinsic::Trapping => Some(Policy::Trapping),
            _ => None,
        }
    }

    pub(in super::super) fn policy_for_constraint(
        &self,
        reference: TypeReferenceHandle,
        ordinal: usize,
    ) -> Option<Policy> {
        let domain = self.constraint_definition(reference, ordinal)?;
        self.policy_for_symbol(super::super::access::domain_symbol(self, domain)?)
    }

    pub(in super::super) fn semantic_domain_for_expression(
        &self,
        handle: ExpressionHandle,
    ) -> Option<SymbolId> {
        let symbol = self.resolved.expression_symbol(self.dense_index, handle)?;
        matches!(
            self.syntax.items.item(self.item_for_symbol(symbol.raw())?),
            Item::Domain(_)
        )
        .then_some(symbol)
        .filter(|domain| self.policy_for_symbol(domain.raw()).is_none())
    }

    /// Predicate domains can expand into proof clauses. Recover the declared
    /// qualification from the exact record and its live field ordinal.
    pub(in super::super) fn scalar_field_domain(
        &self,
        base: Option<ValueType>,
        field: usize,
    ) -> Option<Option<SymbolId>> {
        let ValueType::Record(record, ..) = base? else {
            return None;
        };
        let owner = self.record_metadata_for(record)?.owner?;
        let Item::Data(data) = self.syntax.items.item(self.item_for_symbol(owner.raw())?) else {
            return None;
        };
        let reference = self
            .syntax
            .items
            .data_members(data.members)
            .iter()
            .filter_map(|member| {
                let syntax_trees::item::DataMember::Field(member) = member else {
                    return None;
                };
                (member.relevance != language_core::BindingRelevance::Erased)
                    .then_some(member.type_reference)
            })
            .nth(field)?;
        Some(self.semantic_domain_for_type_reference(reference))
    }

    pub(crate) fn semantic_domain_for_type_reference(
        &self,
        mut type_reference: TypeReferenceHandle,
    ) -> Option<SymbolId> {
        while type_reference.is_valid() {
            match self.syntax.type_references.type_reference(type_reference) {
                syntax_trees::types::TypeReferenceNode::Reference { referee, .. } => {
                    type_reference = *referee;
                }
                syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } => {
                    if let Some(slot) = self.dense_index.type_reference_slot(type_reference)
                        && let Some(qualification) = self.typed.qualifications.domain(slot)
                    {
                        return qualification.semantic.and_then(SymbolId::new);
                    }
                    return self
                        .syntax
                        .type_references
                        .constraints(*constraints)
                        .iter()
                        .enumerate()
                        .find_map(|(ordinal, _)| {
                            let domain = self.constraint_definition(type_reference, ordinal)?;
                            let symbol = super::super::access::domain_symbol(self, domain)?;
                            self.policy_for_symbol(symbol)
                                .is_none()
                                .then(|| SymbolId::new(symbol))
                                .flatten()
                        });
                }
                _ => return None,
            }
        }
        None
    }

    pub(in super::super) fn parameter_domain_mismatch(
        &self,
        reference: TypeReferenceHandle,
        expected: SymbolId,
        actual: Option<SymbolId>,
    ) -> Option<String> {
        if actual == Some(expected) {
            return None;
        }
        let carrier = super::super::contracts::carrier_name_for_type_reference(self, reference)
            .unwrap_or_else(|| "value".to_owned());
        let display = |domain: SymbolId| self.qualified_domain_name(domain.raw(), &carrier);
        let expected = display(expected);
        Some(match actual.map(display) {
            None => format!(
                "this value's type carries no domain and the parameter it is passed for declares `{expected}`"
            ),
            Some(found) => format!(
                "this value's type carries `{found}` and the parameter it is passed for declares `{expected}`"
            ),
        })
    }

    pub(crate) fn resolve_operator_machine(
        &self,
        current_machine_id: MachineId,
        operator: syntax_trees::expression::BinaryOperator,
        left_type: ValueType,
        right_type: ValueType,
        left_domain: Option<SymbolId>,
        right_domain: Option<SymbolId>,
        signatures: &IdTable<MachineId, Signature>,
    ) -> Option<MachineId> {
        use language_core::OperatorSpelling;
        use syntax_trees::expression::BinaryOperator;
        let expected_spelling = match operator {
            BinaryOperator::Add => OperatorSpelling::Add,
            BinaryOperator::Subtract => OperatorSpelling::Subtract,
            BinaryOperator::Multiply => OperatorSpelling::Multiply,
            BinaryOperator::Divide => OperatorSpelling::Divide,
            BinaryOperator::Modulo => OperatorSpelling::Modulo,
            BinaryOperator::Equal => OperatorSpelling::Equal,
            BinaryOperator::NotEqual => OperatorSpelling::NotEqual,
            BinaryOperator::Less => OperatorSpelling::Less,
            BinaryOperator::LessOrEqual => OperatorSpelling::LessEqual,
            BinaryOperator::Greater => OperatorSpelling::Greater,
            BinaryOperator::GreaterOrEqual => OperatorSpelling::GreaterEqual,
            BinaryOperator::BitwiseAnd => OperatorSpelling::BitAnd,
            BinaryOperator::BitwiseOr => OperatorSpelling::BitOr,
            BinaryOperator::BitwiseXor => OperatorSpelling::BitXor,
            BinaryOperator::ShiftLeft => OperatorSpelling::ShiftLeft,
            BinaryOperator::ShiftRight => OperatorSpelling::ShiftRight,
            _ => return None,
        };
        for &(spelling, slot) in &self.operator_plans {
            if spelling != expected_spelling {
                continue;
            }
            let plan = &self.machine_plans[slot];
            // Skip our own machine so an operator implementation body lowers to the
            // underlying carrier operation instead of recursively calling itself.
            if plan.machine_id == current_machine_id {
                continue;
            }
            let Some(decl) = self.machine_decl(plan.source) else {
                continue;
            };
            let caller_source_id = self
                .machine_plan(current_machine_id)
                .and_then(|caller| self.machine_decl(caller.source))
                .map(|caller| caller.name.source_span().source_id);
            if !decl.is_public
                && caller_source_id
                    .is_some_and(|caller_sid| caller_sid != decl.name.source_span().source_id)
            {
                continue;
            }
            let Some(sig) = signatures.get(plan.machine_id) else {
                continue;
            };
            if sig.parameters.len() != 2
                || sig.parameters[0].erased() != left_type.erased()
                || sig.parameters[1].erased() != right_type.erased()
            {
                continue;
            }
            let states = self.syntax.items.state_handles(decl.states);
            let Some(&first_state) = states.first() else {
                continue;
            };
            let parameters = self
                .syntax
                .items
                .state_parameters(self.syntax.items.state(first_state).parameters);
            if parameters.len() != 2 {
                continue;
            }
            let param0_dom = self.semantic_domain_for_type_reference(
                self.syntax
                    .items
                    .state_parameter(parameters[0])
                    .type_reference,
            );
            let param1_dom = self.semantic_domain_for_type_reference(
                self.syntax
                    .items
                    .state_parameter(parameters[1])
                    .type_reference,
            );
            if param0_dom.is_some() || param1_dom.is_some() {
                if param0_dom == left_domain && param1_dom == right_domain {
                    return Some(plan.machine_id);
                }
            } else if matches!(left_type, ValueType::Record(..)) {
                return Some(plan.machine_id);
            }
        }
        None
    }

    // Array and slice TypeIds identify carriers. Lower constrained elements from
    // their authored references so domain memberships survive alongside policies.
    pub(super) fn type_reference_has_nested_constraint(
        &self,
        type_reference: TypeReferenceHandle,
    ) -> bool {
        if !type_reference.is_valid() {
            return false;
        }
        match self.syntax.type_references.type_reference(type_reference) {
            syntax_trees::types::TypeReferenceNode::Constrained { .. } => true,
            syntax_trees::types::TypeReferenceNode::FixedArray { element_type, .. }
            | syntax_trees::types::TypeReferenceNode::Slice { element_type } => {
                self.type_reference_has_nested_constraint(*element_type)
            }
            syntax_trees::types::TypeReferenceNode::Reference { referee, .. } => {
                self.type_reference_has_nested_constraint(*referee)
            }
            _ => false,
        }
    }

    pub(in super::super) fn enclosing_machine_parameters(
        &self,
        source: MachineSource,
    ) -> Option<arena::HandleSpan<syntax_trees::item::TypeParameter>> {
        match source {
            MachineSource::Item(handle) => {
                let index = self.dense_index.item_index(handle)?;
                self.enclosing_parameters.get(index).copied().or_else(|| {
                    self.prelude_enclosing_parameters
                        .and_then(|map| map.get(index).copied())
                })
            }
            MachineSource::ConformanceMember {
                conformance_item, ..
            }
            | MachineSource::TraitDefault {
                conformance_item, ..
            } => {
                let Item::Conformance(conformance) = self.syntax.items.item(conformance_item)
                else {
                    return None;
                };
                (!conformance.type_parameters.is_empty()).then_some(conformance.type_parameters)
            }
        }
    }

    pub(crate) fn effective_machine_type_parameters(
        &self,
        source: Option<MachineSource>,
        declaration: &Machine,
    ) -> arena::HandleSpan<syntax_trees::item::TypeParameter> {
        if !declaration.type_parameters.is_empty() {
            return declaration.type_parameters;
        }
        source
            .and_then(|source| self.enclosing_machine_parameters(source))
            .unwrap_or(declaration.type_parameters)
    }

    pub(crate) fn generic_param_spec_index(
        &self,
        machine_id: Option<MachineId>,
        row: typed_trees::side_table::TypeRow,
        spec_type_args_len: usize,
    ) -> usize {
        self.matched_generic_param_spec_index(machine_id, row, spec_type_args_len)
            .unwrap_or(row.data_second as usize)
    }

    pub(crate) fn matched_generic_param_spec_index(
        &self,
        machine_id: Option<MachineId>,
        row: typed_trees::side_table::TypeRow,
        spec_type_args_len: usize,
    ) -> Option<usize> {
        self.match_generic_param_in_scope(
            machine_id,
            row,
            spec_type_args_len,
            self.active_type_parameters,
        )
    }

    pub(crate) fn match_generic_param_in_scope(
        &self,
        machine_id: Option<MachineId>,
        row: typed_trees::side_table::TypeRow,
        spec_type_args_len: usize,
        parameters: Option<arena::HandleSpan<syntax_trees::item::TypeParameter>>,
    ) -> Option<usize> {
        // Boundary arguments concatenate the trait parameters and the
        // method parameters. A method-local ordinal alone aliases the trait.
        if let Some(signature) = self.boundary_method
            && let Some(symbol) = SymbolId::new(row.data_first)
            && let Some(index) = self.boundary_extent_index(signature, symbol, spec_type_args_len)
        {
            return Some(index);
        }
        let find_trailing =
            |span: arena::HandleSpan<syntax_trees::item::TypeParameter>| -> Option<usize> {
                self.spec_index_in_params(span, row.data_first, spec_type_args_len)
            };
        if let Some(span) = parameters
            && let Some(index) = find_trailing(span)
        {
            return Some(index);
        }
        if let Some(machine_id) = machine_id
            && let Some(plan) = self.machine_plan(machine_id)
        {
            if let Some(decl) = self.machine_decl(plan.source)
                && let Some(index) = find_trailing(decl.type_parameters)
            {
                return Some(index);
            }
            let enclosing_span = match plan.source {
                MachineSource::TraitDefault { index, .. } => self
                    .defaults
                    .get(index)
                    .and_then(|default| match self.syntax.items.item(default.trait_item) {
                        Item::Trait(def) if !def.type_parameters.is_empty() => {
                            Some(def.type_parameters)
                        }
                        _ => None,
                    })
                    .or_else(|| self.enclosing_machine_parameters(plan.source)),
                _ => self.enclosing_machine_parameters(plan.source),
            };
            if let Some(span) = enclosing_span {
                let parameters = self.syntax.items.type_parameters(span);
                if let Some(param_index) = parameters.iter().position(|param| {
                    self.resolved
                        .parameter_symbol(param.name.source_span())
                        .is_some_and(|sym| sym.raw() == row.data_first)
                }) && param_index < spec_type_args_len
                {
                    return Some(param_index);
                }
            }
        }
        None
    }
}
