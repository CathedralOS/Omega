// Qualified scalar/generic record synthesis and core `TypeId`, callable, array, and slice lowering for `SideTableContext`.

use super::*;

impl<'a> SideTableContext<'a> {
    // Synthesizes a record variant whose plain `scalar` fields carry `qualification`
    // and whose `requires` enforce any substituted scalar domain clauses (for sums,
    // guarded by `StructuralCaseMembership` disjunctions so each case's clauses hold
    // only when that case is active).
    pub(crate) fn qualified_scalar_carrier_record(
        &mut self,
        machine_id: MachineId,
        base_id: StructuralTypeId,
        scalar: ScalarType,
        qualification: Qualification,
    ) -> Checked<StructuralTypeId> {
        if qualification.is_none() {
            return Ok(base_id);
        }
        let Some(base) = self.records.get(base_id).cloned() else {
            return Ok(base_id);
        };
        let qualified_identity = format!(
            "{}[{}]",
            base.identity,
            self.scalar_identity(scalar, qualification)
        );
        if let Some((existing_id, _)) = self
            .records
            .iter()
            .find(|(_, row)| row.identity == qualified_identity)
        {
            return Ok(existing_id);
        }
        let plain = ValueType::plain(scalar);
        let qualified = ValueType::Scalar(scalar, qualification);
        let root_place = crate::body::self_place().expect("self place nonzero");
        let domain_clauses: Vec<semantic_vocabulary::Proposition> = qualification
            .domains
            .members()
            .filter_map(|domain| {
                self.scalar_applications
                    .iter()
                    .find(|app| app.instance == domain)
            })
            .flat_map(|app| app.clauses.iter().cloned())
            .collect();
        let field_predicates = |case_id: Option<StructuralCaseId>,
                                field_id: StructuralFieldId|
         -> Vec<semantic_vocabulary::Proposition> {
            let path = match case_id {
                None => vec![semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                    field_id,
                )],
                Some(case) => vec![
                    semantic_vocabulary::CanonicalStructuralPathSegment::Case(case),
                    semantic_vocabulary::CanonicalStructuralPathSegment::Field(field_id),
                ],
            };
            let field_term = match scalar {
                ScalarType::Integer(scalar_type) => semantic_vocabulary::ScalarTerm::IntegerField {
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    root: root_place,
                    path,
                    scalar_type,
                },
                ScalarType::BooleanBits(_) => semantic_vocabulary::ScalarTerm::BooleanField {
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    root: root_place,
                    path,
                },
                _ => return Vec::new(),
            };
            struct FieldSubject {
                subject: semantic_vocabulary::ValueId,
                term: semantic_vocabulary::ScalarTerm,
            }
            impl terminal_semantics::substitution::clauses::ClauseBindings for FieldSubject {
                type Error = &'static str;
                fn value(
                    &mut self,
                    id: semantic_vocabulary::ValueId,
                    scalar_type: ScalarType,
                ) -> Result<semantic_vocabulary::ScalarTerm, Self::Error> {
                    if id != self.subject || scalar_type != self.term.scalar_type() {
                        return Err("unexpected scalar subject in domain clause");
                    }
                    Ok(self.term.clone())
                }
                fn field(
                    &mut self,
                    _: semantic_vocabulary::ContentPlaceVersion,
                    _: semantic_vocabulary::PlaceId,
                    _: &[semantic_vocabulary::CanonicalStructuralPathSegment],
                    _: ScalarType,
                ) -> Result<semantic_vocabulary::ScalarTerm, Self::Error> {
                    Err("unexpected field in scalar domain clause")
                }
            }
            let subject = semantic_vocabulary::ValueId::new(1).expect("subject value id");
            let mut result = Vec::with_capacity(domain_clauses.len());
            for clause in &domain_clauses {
                if let Ok(substituted) =
                    terminal_semantics::substitution::clauses::substitute_clause(
                        clause,
                        &mut FieldSubject {
                            subject,
                            term: field_term.clone(),
                        },
                    )
                    && substituted != semantic_vocabulary::Proposition::Truth
                {
                    result.push(substituted);
                }
            }
            result
        };
        let mut extra_requires = Vec::new();
        let mut id_map = crate::components::frame_types::FrameTypeMap::default();
        let shape = match base.shape {
            StorageShape::Sum(cases) => {
                let mut new_cases: Vec<crate::body::CaseType> = cases
                    .into_iter()
                    .map(|mut case| {
                        let old_case_id = case.id;
                        let new_case_id = self.allocate_case_id();
                        case.id = new_case_id;
                        id_map.insert_case(old_case_id, new_case_id);
                        for field in &mut case.fields {
                            let old_field_id = field.id;
                            let new_field_id = self.allocate_field_id();
                            field.id = new_field_id;
                            id_map.insert_field(old_field_id, new_field_id);
                            if field.value_type == plain {
                                field.value_type = qualified;
                            }
                        }
                        case
                    })
                    .collect();
                if !domain_clauses.is_empty() {
                    let in_case =
                        |case_id| semantic_vocabulary::Proposition::StructuralCaseMembership {
                            subject: semantic_vocabulary::StructuralCaseSubject::new(
                                root_place,
                                Vec::new(),
                            ),
                            case: case_id,
                        };
                    for (current_ordinal, case) in new_cases.iter().enumerate() {
                        let mut owed = Vec::new();
                        for field in &case.fields {
                            if field.value_type == qualified {
                                owed.extend(field_predicates(Some(case.id), field.id));
                            }
                        }
                        if owed.is_empty() {
                            continue;
                        }
                        owed.push(in_case(case.id));
                        let mut disjuncts = Vec::with_capacity(new_cases.len());
                        disjuncts.push(crate::canonical::conjunction(owed, machine_id)?);
                        for (other_ordinal, other_case) in new_cases.iter().enumerate() {
                            if other_ordinal != current_ordinal {
                                disjuncts.push(in_case(other_case.id));
                            }
                        }
                        extra_requires.push(if disjuncts.len() == 1 {
                            disjuncts.remove(0)
                        } else {
                            crate::canonical::disjunction(disjuncts, machine_id)?
                        });
                    }
                }
                new_cases.shrink_to_fit();
                StorageShape::Sum(new_cases)
            }
            StorageShape::Record(fields) => {
                let new_fields: Vec<crate::body::RecordField> = fields
                    .into_iter()
                    .map(|mut field| {
                        let old_field_id = field.id;
                        let new_field_id = self.allocate_field_id();
                        field.id = new_field_id;
                        id_map.insert_field(old_field_id, new_field_id);
                        if field.value_type == plain {
                            field.value_type = qualified;
                            if !domain_clauses.is_empty() {
                                extra_requires.extend(field_predicates(None, field.id));
                            }
                        }
                        field
                    })
                    .collect();
                StorageShape::Record(new_fields)
            }
            other => other,
        };
        let mut requires = base.requires;
        for clause in &mut requires {
            id_map.rebind_proposition(clause);
        }
        requires.extend(extra_requires);
        let id = self.records.push(RecordType {
            identity: qualified_identity,
            shape,
            requires,
            ..base
        });
        let meta = self
            .record_metadata
            .get(base_id)
            .cloned()
            .unwrap_or_else(|| LoweredRecordMetadata {
                owner: None,
                field_names: Vec::new(),
                case_names: Vec::new(),
                case_field_names: CaseFieldNames::new(),
            });
        self.record_metadata.push(meta);
        self.qualified_record_bases.push((base_id, id));
        Ok(id)
    }

    pub(in crate::side_table_lowering) fn spec_type_arg_refs_for(
        &self,
        spec_id: Option<SpecId>,
    ) -> Vec<TypeReferenceHandle> {
        let Some(spec_id) = spec_id else {
            return Vec::new();
        };
        let packed = self.prepared.specialization_type_arg_refs(spec_id);
        if packed.is_empty() {
            return Vec::new();
        }
        packed
            .iter()
            .map(|&raw| {
                if raw == 0 {
                    TypeReferenceHandle::invalid()
                } else {
                    TypeReferenceHandle::from_parts(raw as u32, (raw >> 32) as u32)
                }
            })
            .collect()
    }

    pub(in crate::side_table_lowering) fn active_spec_arg_ref_for_type_reference(
        &self,
        handle: TypeReferenceHandle,
    ) -> Option<(usize, TypeReferenceHandle)> {
        if !handle.is_valid() || self.active_spec_type_arg_refs.is_empty() {
            return None;
        }
        let syntax_trees::types::TypeReferenceNode::Named(ident) =
            self.syntax.type_references.type_reference(handle)
        else {
            return None;
        };
        let symbol = self.resolved.type_symbol(self.dense_index, handle);
        let lookup_in = |params: &[syntax_trees::item::TypeParameter]| -> Option<usize> {
            if let Some(symbol) = symbol {
                params.iter().position(|parameter| {
                    matches!(parameter.kind, syntax_trees::item::TypeParameterKind::Type)
                        && self.resolved.parameter_symbol(parameter.name.source_span())
                            == Some(symbol)
                })
            } else {
                let name = ident.as_str(self.syntax);
                params.iter().position(|parameter| {
                    matches!(parameter.kind, syntax_trees::item::TypeParameterKind::Type)
                        && parameter.name.as_str(self.syntax) == name
                })
            }
        };
        let tp_index = if let Some(span) = self.active_type_parameters
            && let Some(idx) = lookup_in(self.syntax.items.type_parameters(span))
        {
            idx
        } else {
            let sig_handle = self.boundary_method?;
            let mut found = None;
            let mut offset = 0usize;
            if let Some(trait_def) = self.syntax.root_item_handles().iter().find_map(|&item| {
                let Item::Trait(trait_def) = self.syntax.items.item(item) else {
                    return None;
                };
                self.syntax
                    .items
                    .state_signatures(trait_def.machines)
                    .contains(&sig_handle)
                    .then_some(trait_def)
            }) {
                let trait_params = self.syntax.items.type_parameters(trait_def.type_parameters);
                if let Some(idx) = lookup_in(trait_params) {
                    found = Some(idx);
                }
                offset = trait_params.len();
            }
            if found.is_none() {
                let state_sig = self.syntax.items.state_signature(sig_handle);
                let method_params = self.syntax.items.type_parameters(state_sig.type_parameters);
                if let Some(idx) = lookup_in(method_params) {
                    found = Some(offset + idx);
                }
            }
            found?
        };
        let arg_ref = *self.active_spec_type_arg_refs.get(tp_index)?;
        (arg_ref.is_valid() && arg_ref != handle).then_some((tp_index, arg_ref))
    }

    pub(in crate::side_table_lowering) fn type_contains_generic_param(
        &self,
        type_id: TypeId,
    ) -> bool {
        let Some(row) = self.typed.type_pool.row(type_id) else {
            return false;
        };
        match row.kind {
            TypeKind::GenericParam => true,
            TypeKind::Reference | TypeKind::Slice | TypeKind::Array => TypeId::new(row.data_first)
                .is_some_and(|inner| self.type_contains_generic_param(inner)),
            TypeKind::GenericInstance => self
                .typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third)
                .iter()
                .any(|&arg| {
                    TypeId::new(arg).is_some_and(|inner| self.type_contains_generic_param(inner))
                }),
            _ => false,
        }
    }

    pub(in crate::side_table_lowering) fn generic_argument_type_references(
        &self,
        handle: TypeReferenceHandle,
    ) -> Option<Vec<TypeReferenceHandle>> {
        if !handle.is_valid() {
            return None;
        }
        match self.syntax.type_references.type_reference(handle) {
            syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } => Some(
                self.syntax
                    .type_references
                    .type_reference_handles(*arguments)
                    .to_vec(),
            ),
            syntax_trees::types::TypeReferenceNode::StaticSelection(selection)
            | syntax_trees::types::TypeReferenceNode::ConstructorCarrier(selection) => {
                let mut arg_refs = Vec::new();
                if let Some(app) = &selection.application {
                    arg_refs.extend(app.arguments.iter().map(|arg| arg.type_reference));
                    if app.member.is_valid()
                        && let Some(member) = self.syntax.expressions.static_member(app.member)
                        && let Some(member_app) = &member.application
                    {
                        arg_refs.extend(member_app.arguments.iter().map(|arg| arg.type_reference));
                    }
                }
                (!arg_refs.is_empty()).then_some(arg_refs)
            }
            _ => None,
        }
    }

    pub(in crate::side_table_lowering) fn type_reference_has_constrained_descendant(
        &self,
        handle: TypeReferenceHandle,
    ) -> bool {
        self.type_reference_has_constrained_descendant_depth(handle, 0)
    }

    fn type_reference_has_constrained_descendant_depth(
        &self,
        handle: TypeReferenceHandle,
        depth: usize,
    ) -> bool {
        if !handle.is_valid() || depth >= 16 {
            return false;
        }
        match self.syntax.type_references.type_reference(handle) {
            syntax_trees::types::TypeReferenceNode::Constrained { .. } => true,
            syntax_trees::types::TypeReferenceNode::Named(ident) => {
                if self
                    .active_spec_arg_ref_for_type_reference(handle)
                    .is_some_and(|(_, arg_ref)| {
                        self.type_reference_has_constrained_descendant_depth(arg_ref, depth + 1)
                    })
                {
                    return true;
                }
                let expanded = self.alias_target(handle, ident);
                expanded.is_some_and(|target| {
                    target != handle
                        && self.type_reference_has_constrained_descendant_depth(target, depth + 1)
                })
            }
            syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } => self
                .syntax
                .type_references
                .type_reference_handles(*arguments)
                .iter()
                .any(|&arg| self.type_reference_has_constrained_descendant_depth(arg, depth + 1)),
            syntax_trees::types::TypeReferenceNode::StaticSelection(_)
            | syntax_trees::types::TypeReferenceNode::ConstructorCarrier(_) => self
                .generic_argument_type_references(handle)
                .is_some_and(|args| {
                    args.into_iter().any(|arg| {
                        self.type_reference_has_constrained_descendant_depth(arg, depth + 1)
                    })
                }),
            syntax_trees::types::TypeReferenceNode::Reference { referee, .. } => {
                self.type_reference_has_constrained_descendant_depth(*referee, depth + 1)
            }
            syntax_trees::types::TypeReferenceNode::Slice { element_type }
            | syntax_trees::types::TypeReferenceNode::FixedArray { element_type, .. } => {
                self.type_reference_has_constrained_descendant_depth(*element_type, depth + 1)
            }
            _ => false,
        }
    }

    pub(in crate::side_table_lowering) fn type_reference_has_spec_param_descendant(
        &self,
        handle: TypeReferenceHandle,
        machine_tparams: &[syntax_trees::item::TypeParameter],
    ) -> bool {
        if !handle.is_valid() || machine_tparams.is_empty() {
            return false;
        }
        let matches_param = |symbol: SymbolId| {
            machine_tparams.iter().any(|parameter| {
                self.resolved.parameter_symbol(parameter.name.source_span()) == Some(symbol)
            })
        };
        match self.syntax.type_references.type_reference(handle) {
            syntax_trees::types::TypeReferenceNode::Named(_) => self
                .resolved
                .type_symbol(self.dense_index, handle)
                .is_some_and(matches_param),
            syntax_trees::types::TypeReferenceNode::ConstExpression(expr) => self
                .resolved
                .expression_symbol(self.dense_index, *expr)
                .is_some_and(matches_param),
            syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } => self
                .syntax
                .type_references
                .type_reference_handles(*arguments)
                .iter()
                .any(|&arg| self.type_reference_has_spec_param_descendant(arg, machine_tparams)),
            syntax_trees::types::TypeReferenceNode::StaticSelection(_)
            | syntax_trees::types::TypeReferenceNode::ConstructorCarrier(_) => self
                .generic_argument_type_references(handle)
                .is_some_and(|args| {
                    args.into_iter().any(|arg| {
                        self.type_reference_has_spec_param_descendant(arg, machine_tparams)
                    })
                }),
            syntax_trees::types::TypeReferenceNode::Reference { referee, .. } => {
                self.type_reference_has_spec_param_descendant(*referee, machine_tparams)
            }
            syntax_trees::types::TypeReferenceNode::Constrained { base_type, .. } => {
                self.type_reference_has_spec_param_descendant(*base_type, machine_tparams)
            }
            syntax_trees::types::TypeReferenceNode::Slice { element_type }
            | syntax_trees::types::TypeReferenceNode::FixedArray { element_type, .. } => {
                self.type_reference_has_spec_param_descendant(*element_type, machine_tparams)
            }
            _ => false,
        }
    }

    pub(super) fn value_type_qualification_key(&self, ty: ValueType) -> String {
        match ty {
            ValueType::Record(record_id, qualification, _) => {
                let mut key = format!("r{record_id:?}");
                if !qualification.domains.is_empty() {
                    key.push('[');
                    for (idx, domain) in qualification.domains.members().enumerate() {
                        if idx > 0 {
                            key.push('&');
                        }
                        key.push_str(&format!("d{:?}:{}", domain.declaration, domain.identity.0));
                    }
                    key.push(']');
                }
                key
            }
            ValueType::Scalar(scalar, qualification) => {
                format!("s{}", self.scalar_identity(scalar, qualification))
            }
            ValueType::Rigid(rigid) => format!("g{}", rigid.0),
        }
    }

    pub(super) fn qualify_generic_data_record(
        &mut self,
        machine_id: MachineId,
        base_id: StructuralTypeId,
        definition: &DataDefinition,
        arg_refs: &[TypeReferenceHandle],
        instance_args: &[u32],
        spec_type_args: &[u32],
    ) -> Checked<StructuralTypeId> {
        let tparams_span = (!spec_type_args.is_empty())
            .then(|| {
                self.active_type_parameters
                    .filter(|span| !span.is_empty())
                    .or_else(|| {
                        let plan = self.machine_plan(machine_id)?;
                        self.machine_decl(plan.source)
                            .map(|decl| {
                                self.effective_machine_type_parameters(Some(plan.source), decl)
                            })
                            .filter(|span| !span.is_empty())
                    })
            })
            .flatten();
        let machine_tparams = tparams_span
            .map(|span| self.syntax.items.type_parameters(span))
            .unwrap_or(&[]);
        if arg_refs.is_empty()
            || arg_refs.len() > instance_args.len()
            || !arg_refs.iter().any(|&arg| {
                self.type_reference_has_constrained_descendant(arg)
                    || self.type_reference_has_spec_param_descendant(arg, machine_tparams)
            })
        {
            return Ok(base_id);
        }
        let def_tparams: Vec<_> = self
            .syntax
            .items
            .type_parameters(definition.type_parameters)
            .to_vec();
        let mut lowered_args = Vec::with_capacity(arg_refs.len());
        for (idx, (&arg_ref, &raw_arg)) in arg_refs.iter().zip(instance_args.iter()).enumerate() {
            let is_type_param = def_tparams.get(idx).is_none_or(|param| {
                matches!(
                    param.kind,
                    syntax_trees::item::TypeParameterKind::Type
                        | syntax_trees::item::TypeParameterKind::SomeType
                )
            });
            let lowered = if is_type_param
                && let Some(arg_type_id) = TypeId::new(raw_arg)
                && self.typed.type_pool.row(arg_type_id).is_some()
            {
                match self.lower_type_for_reference(
                    machine_id,
                    arg_ref,
                    arg_type_id,
                    spec_type_args,
                )? {
                    Some(lowered_value) => {
                        let effective_arg_type =
                            self.substitute_generic_field_type(arg_type_id, spec_type_args);
                        let stored_ref = self
                            .active_spec_arg_ref_for_type_reference(arg_ref)
                            .map_or(arg_ref, |(_, resolved)| resolved);
                        Some(self.stored_field_type(
                            machine_id,
                            stored_ref,
                            effective_arg_type,
                            lowered_value,
                        )?)
                    }
                    None => None,
                }
            } else {
                None
            };
            lowered_args.push(lowered);
        }
        let Some(base) = self.records.get(base_id).cloned() else {
            return Ok(base_id);
        };
        let tparam_names: Vec<String> = self
            .syntax
            .items
            .type_parameters(definition.type_parameters)
            .iter()
            .map(|parameter| parameter.name.as_str(self.syntax).to_owned())
            .collect();
        let members: Vec<DataMember> = self.syntax.items.data_members(definition.members).to_vec();
        let param_index_for_type_ref = |type_ref: TypeReferenceHandle| -> Option<usize> {
            if !type_ref.is_valid() {
                return None;
            }
            let syntax_trees::types::TypeReferenceNode::Named(name) =
                self.syntax.type_references.type_reference(type_ref)
            else {
                return None;
            };
            let name_str = name.as_str(self.syntax);
            tparam_names.iter().position(|param| param == name_str)
        };
        let resolved_arg_refs: Vec<TypeReferenceHandle> = arg_refs
            .iter()
            .map(|&arg_ref| {
                self.active_spec_arg_ref_for_type_reference(arg_ref)
                    .map_or(arg_ref, |(_, resolved)| resolved)
            })
            .collect();
        let has_constrained_arg = resolved_arg_refs
            .iter()
            .any(|&arg| self.type_reference_has_constrained_descendant(arg));
        let mut changed_keys = Vec::new();
        let mut changed = false;
        let shape = match base.shape.clone() {
            StorageShape::Sum(cases) => {
                let variant_members: Vec<_> = members
                    .iter()
                    .filter_map(|member| match member {
                        DataMember::Variant(variant) => Some(variant),
                        _ => None,
                    })
                    .collect();
                let mut new_cases = Vec::with_capacity(cases.len());
                for (case_idx, mut case) in cases.into_iter().enumerate() {
                    let payload_refs: Vec<(&str, TypeReferenceHandle)> = variant_members
                        .get(case_idx)
                        .map(|variant| {
                            self.syntax
                                .items
                                .data_payload_fields(variant.payload)
                                .iter()
                                .map(|f| (f.name.as_str(self.syntax), f.type_reference))
                                .collect()
                        })
                        .unwrap_or_default();
                    for (field_idx, field) in case.fields.iter_mut().enumerate() {
                        if let Some(&(_, type_ref)) = payload_refs
                            .iter()
                            .find(|&&(name, _)| name == field.identity.as_str())
                        {
                            if let Some(tp_idx) = param_index_for_type_ref(type_ref)
                                && let Some(Some(qual_ty)) = lowered_args.get(tp_idx)
                                && *qual_ty != field.value_type
                            {
                                field.value_type = *qual_ty;
                                changed = true;
                                changed_keys.push((tp_idx, *qual_ty));
                            } else if has_constrained_arg
                                && (self.type_reference_has_constrained_descendant(type_ref)
                                    || self.type_reference_has_spec_param_descendant(
                                        type_ref,
                                        &def_tparams,
                                    ))
                                && let Some(field_ty_id) = self.type_reference_type(type_ref)
                            {
                                let prev_tparams = self.active_type_parameters;
                                let frame_params = if self.outer_spec_type_args.spans.is_empty() {
                                    self.active_machine_type_parameters
                                } else {
                                    prev_tparams
                                };
                                self.outer_spec_type_args.push(spec_type_args, frame_params);
                                let prev_arg_refs = std::mem::replace(
                                    &mut self.active_spec_type_arg_refs,
                                    resolved_arg_refs.clone(),
                                );
                                self.active_type_parameters = Some(definition.type_parameters);
                                let relowered = self.lower_type_for_reference(
                                    machine_id,
                                    type_ref,
                                    field_ty_id,
                                    instance_args,
                                );
                                self.active_type_parameters = prev_tparams;
                                self.active_spec_type_arg_refs = prev_arg_refs;
                                self.outer_spec_type_args.pop();
                                if let Some(qual_ty) = relowered?
                                    && qual_ty != field.value_type
                                {
                                    field.value_type = qual_ty;
                                    changed = true;
                                    changed_keys.push((
                                        def_tparams.len() + case_idx * 1024 + field_idx,
                                        qual_ty,
                                    ));
                                }
                            }
                        }
                    }
                    new_cases.push(case);
                }
                StorageShape::Sum(new_cases)
            }
            StorageShape::Record(fields) => {
                let field_refs: Vec<(&str, TypeReferenceHandle)> = members
                    .iter()
                    .filter_map(|member| match member {
                        DataMember::Field(field) => {
                            Some((field.name.as_str(self.syntax), field.type_reference))
                        }
                        _ => None,
                    })
                    .collect();
                let mut new_fields = Vec::with_capacity(fields.len());
                for (field_idx, mut field) in fields.into_iter().enumerate() {
                    if let Some(&(_, type_ref)) = field_refs
                        .iter()
                        .find(|&&(name, _)| name == field.identity.as_str())
                    {
                        if let Some(tp_idx) = param_index_for_type_ref(type_ref)
                            && let Some(Some(qual_ty)) = lowered_args.get(tp_idx)
                            && *qual_ty != field.value_type
                        {
                            field.value_type = *qual_ty;
                            changed = true;
                            changed_keys.push((tp_idx, *qual_ty));
                        } else if has_constrained_arg
                            && (self.type_reference_has_constrained_descendant(type_ref)
                                || self.type_reference_has_spec_param_descendant(
                                    type_ref,
                                    &def_tparams,
                                ))
                            && let Some(field_ty_id) = self.type_reference_type(type_ref)
                        {
                            let prev_tparams = self.active_type_parameters;
                            let frame_params = if self.outer_spec_type_args.spans.is_empty() {
                                self.active_machine_type_parameters
                            } else {
                                prev_tparams
                            };
                            self.outer_spec_type_args.push(spec_type_args, frame_params);
                            let prev_arg_refs = std::mem::replace(
                                &mut self.active_spec_type_arg_refs,
                                resolved_arg_refs.clone(),
                            );
                            self.active_type_parameters = Some(definition.type_parameters);
                            let relowered = self.lower_type_for_reference(
                                machine_id,
                                type_ref,
                                field_ty_id,
                                instance_args,
                            );
                            self.active_type_parameters = prev_tparams;
                            self.active_spec_type_arg_refs = prev_arg_refs;
                            self.outer_spec_type_args.pop();
                            if let Some(qual_ty) = relowered?
                                && qual_ty != field.value_type
                            {
                                field.value_type = qual_ty;
                                changed = true;
                                changed_keys.push((def_tparams.len() + field_idx, qual_ty));
                            }
                        }
                    }
                    new_fields.push(field);
                }
                StorageShape::Record(new_fields)
            }
            other => other,
        };
        let mut has_phantom_qualification = false;
        if has_constrained_arg {
            for (tp_idx, (&resolved_ref, lowered_opt)) in resolved_arg_refs
                .iter()
                .zip(lowered_args.iter())
                .enumerate()
            {
                if !self.type_reference_has_constrained_descendant(resolved_ref) {
                    continue;
                }
                let Some(qual_ty) = *lowered_opt else {
                    continue;
                };
                let carries_qualification = !qual_ty.qualification().is_none()
                    || matches!(
                        qual_ty,
                        ValueType::Record(record_id, ..)
                            if self
                                .qualified_record_bases
                                .iter()
                                .any(|&(_, qualified)| qualified == record_id)
                    );
                if carries_qualification
                    && !changed_keys.iter().any(|&(key_idx, _)| key_idx == tp_idx)
                {
                    changed = true;
                    has_phantom_qualification = true;
                    changed_keys.push((tp_idx, qual_ty));
                }
            }
        }
        if !changed {
            return Ok(base_id);
        }
        let has_only_type_params = def_tparams.iter().all(|param| {
            matches!(
                param.kind,
                syntax_trees::item::TypeParameterKind::Type
                    | syntax_trees::item::TypeParameterKind::SomeType
            )
        });
        let declaration = self.record_metadata_for(base_id).and_then(|row| row.owner);
        let same_shape_types = |left: &StorageShape, right: &StorageShape| match (left, right) {
            (StorageShape::Record(a), StorageShape::Record(b)) => {
                a.len() == b.len()
                    && a.iter()
                        .zip(b.iter())
                        .all(|(x, y)| x.identity == y.identity && x.value_type == y.value_type)
            }
            (StorageShape::Sum(a), StorageShape::Sum(b)) => {
                a.len() == b.len()
                    && a.iter().zip(b.iter()).all(|(ca, cb)| {
                        ca.identity == cb.identity
                            && ca.fields.len() == cb.fields.len()
                            && ca.fields.iter().zip(cb.fields.iter()).all(|(x, y)| {
                                x.identity == y.identity && x.value_type == y.value_type
                            })
                    })
            }
            _ => false,
        };
        if has_only_type_params
            && !has_phantom_qualification
            && let Some(owner) = declaration
            && let Some((existing_id, _)) = self.records.iter().find(|(record_id, row)| {
                row.multiplicity == base.multiplicity
                    && self
                        .record_metadata_for(*record_id)
                        .and_then(|metadata| metadata.owner)
                        == Some(owner)
                    && same_shape_types(&row.shape, &shape)
            })
        {
            return Ok(existing_id);
        }
        changed_keys.sort_by_key(|(idx, _)| *idx);
        changed_keys.dedup();
        let suffix: Vec<String> = changed_keys
            .iter()
            .map(|(idx, ty)| format!("{idx}={}", self.value_type_qualification_key(*ty)))
            .collect();
        let qualified_identity = format!("{}[qual:{}]", base.identity, suffix.join(","));
        if let Some((existing_id, _)) = self
            .records
            .iter()
            .find(|(_, row)| row.identity == qualified_identity)
        {
            return Ok(existing_id);
        }
        let root_place = crate::body::self_place().expect("self place nonzero");
        let mut extra_requires = Vec::new();
        let field_domain_predicates =
            |scalar_applications: &[crate::qualifications::ScalarApplication],
             case_id: Option<StructuralCaseId>,
             field_id: StructuralFieldId,
             value_type: ValueType|
             -> Vec<semantic_vocabulary::Proposition> {
                let ValueType::Scalar(scalar, qualification) = value_type else {
                    return Vec::new();
                };
                if qualification.domains.is_empty() {
                    return Vec::new();
                }
                let domain_clauses: Vec<semantic_vocabulary::Proposition> = qualification
                    .domains
                    .members()
                    .filter_map(|domain| {
                        scalar_applications
                            .iter()
                            .find(|app| app.instance == domain)
                    })
                    .flat_map(|app| app.clauses.iter().cloned())
                    .collect();
                if domain_clauses.is_empty() {
                    return Vec::new();
                }
                let path = match case_id {
                    None => vec![semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                        field_id,
                    )],
                    Some(case) => vec![
                        semantic_vocabulary::CanonicalStructuralPathSegment::Case(case),
                        semantic_vocabulary::CanonicalStructuralPathSegment::Field(field_id),
                    ],
                };
                let field_term = match scalar {
                    ScalarType::Integer(scalar_type) => {
                        semantic_vocabulary::ScalarTerm::IntegerField {
                            version: semantic_vocabulary::ContentPlaceVersion::Current,
                            root: root_place,
                            path,
                            scalar_type,
                        }
                    }
                    ScalarType::BooleanBits(_) => semantic_vocabulary::ScalarTerm::BooleanField {
                        version: semantic_vocabulary::ContentPlaceVersion::Current,
                        root: root_place,
                        path,
                    },
                    _ => return Vec::new(),
                };
                struct FieldSubject {
                    subject: semantic_vocabulary::ValueId,
                    term: semantic_vocabulary::ScalarTerm,
                }
                impl terminal_semantics::substitution::clauses::ClauseBindings for FieldSubject {
                    type Error = &'static str;
                    fn value(
                        &mut self,
                        id: semantic_vocabulary::ValueId,
                        scalar_type: ScalarType,
                    ) -> Result<semantic_vocabulary::ScalarTerm, Self::Error> {
                        if id != self.subject || scalar_type != self.term.scalar_type() {
                            return Err("unexpected scalar subject in domain clause");
                        }
                        Ok(self.term.clone())
                    }
                    fn field(
                        &mut self,
                        _: semantic_vocabulary::ContentPlaceVersion,
                        _: semantic_vocabulary::PlaceId,
                        _: &[semantic_vocabulary::CanonicalStructuralPathSegment],
                        _: ScalarType,
                    ) -> Result<semantic_vocabulary::ScalarTerm, Self::Error> {
                        Err("unexpected field in scalar domain clause")
                    }
                }
                let subject = semantic_vocabulary::ValueId::new(1).expect("subject value id");
                let mut result = Vec::with_capacity(domain_clauses.len());
                for clause in &domain_clauses {
                    if let Ok(substituted) =
                        terminal_semantics::substitution::clauses::substitute_clause(
                            clause,
                            &mut FieldSubject {
                                subject,
                                term: field_term.clone(),
                            },
                        )
                        && substituted != semantic_vocabulary::Proposition::Truth
                    {
                        result.push(substituted);
                    }
                }
                result
            };
        let mut id_map = crate::components::frame_types::FrameTypeMap::default();
        let shape = match shape {
            StorageShape::Sum(cases) => {
                let new_cases: Vec<crate::body::CaseType> = cases
                    .into_iter()
                    .map(|mut case| {
                        let old_case_id = case.id;
                        let new_case_id = self.allocate_case_id();
                        case.id = new_case_id;
                        id_map.insert_case(old_case_id, new_case_id);
                        for field in &mut case.fields {
                            let old_field_id = field.id;
                            let new_field_id = self.allocate_field_id();
                            field.id = new_field_id;
                            id_map.insert_field(old_field_id, new_field_id);
                        }
                        case
                    })
                    .collect();
                let in_case =
                    |case_id| semantic_vocabulary::Proposition::StructuralCaseMembership {
                        subject: semantic_vocabulary::StructuralCaseSubject::new(
                            root_place,
                            Vec::new(),
                        ),
                        case: case_id,
                    };
                for (current_ordinal, case) in new_cases.iter().enumerate() {
                    let mut owed = Vec::new();
                    for field in &case.fields {
                        owed.extend(field_domain_predicates(
                            &self.scalar_applications,
                            Some(case.id),
                            field.id,
                            field.value_type,
                        ));
                    }
                    if owed.is_empty() {
                        continue;
                    }
                    owed.push(in_case(case.id));
                    let mut disjuncts = Vec::with_capacity(new_cases.len());
                    disjuncts.push(crate::canonical::conjunction(owed, machine_id)?);
                    for (other_ordinal, other_case) in new_cases.iter().enumerate() {
                        if other_ordinal != current_ordinal {
                            disjuncts.push(in_case(other_case.id));
                        }
                    }
                    extra_requires.push(if disjuncts.len() == 1 {
                        disjuncts.remove(0)
                    } else {
                        crate::canonical::disjunction(disjuncts, machine_id)?
                    });
                }
                StorageShape::Sum(new_cases)
            }
            StorageShape::Record(fields) => {
                let new_fields: Vec<crate::body::RecordField> = fields
                    .into_iter()
                    .map(|mut field| {
                        let old_field_id = field.id;
                        let new_field_id = self.allocate_field_id();
                        field.id = new_field_id;
                        id_map.insert_field(old_field_id, new_field_id);
                        extra_requires.extend(field_domain_predicates(
                            &self.scalar_applications,
                            None,
                            field.id,
                            field.value_type,
                        ));
                        field
                    })
                    .collect();
                StorageShape::Record(new_fields)
            }
            other => other,
        };
        let mut erased = base.erased;
        for erased_field in &mut erased {
            let old_field_id = erased_field.id;
            let new_field_id = self.allocate_field_id();
            erased_field.id = new_field_id;
            id_map.insert_field(old_field_id, new_field_id);
        }
        let mut pending_inner_records: Vec<(StructuralTypeId, StructuralTypeId)> = Vec::new();
        let enqueue_value_pair =
            |old_type: ValueType,
             new_type: ValueType,
             queue: &mut Vec<(StructuralTypeId, StructuralTypeId)>| {
                if let (ValueType::Record(old_record, ..), ValueType::Record(new_record, ..)) =
                    (old_type, new_type)
                    && old_record != new_record
                {
                    queue.push((old_record, new_record));
                }
            };
        match (&base.shape, &shape) {
            (StorageShape::Record(old_fields), StorageShape::Record(new_fields)) => {
                for (old_field, new_field) in old_fields.iter().zip(new_fields.iter()) {
                    enqueue_value_pair(
                        old_field.value_type,
                        new_field.value_type,
                        &mut pending_inner_records,
                    );
                }
            }
            (StorageShape::Sum(old_cases), StorageShape::Sum(new_cases)) => {
                for (old_case, new_case) in old_cases.iter().zip(new_cases.iter()) {
                    for (old_field, new_field) in old_case.fields.iter().zip(new_case.fields.iter())
                    {
                        enqueue_value_pair(
                            old_field.value_type,
                            new_field.value_type,
                            &mut pending_inner_records,
                        );
                    }
                }
            }
            _ => {}
        }
        let mut visited_inner_records: Vec<(StructuralTypeId, StructuralTypeId)> = Vec::new();
        while let Some(pair @ (old_record_id, new_record_id)) = pending_inner_records.pop() {
            if visited_inner_records.contains(&pair) {
                continue;
            }
            visited_inner_records.push(pair);
            let (Some(old_record), Some(new_record)) = (
                self.records.get(old_record_id),
                self.records.get(new_record_id),
            ) else {
                continue;
            };
            for (old_erased, new_erased) in old_record.erased.iter().zip(new_record.erased.iter()) {
                if old_erased.identity == new_erased.identity && old_erased.id != new_erased.id {
                    id_map.insert_field(old_erased.id, new_erased.id);
                }
            }
            match (&old_record.shape, &new_record.shape) {
                (StorageShape::Record(old_fields), StorageShape::Record(new_fields)) => {
                    for (old_field, new_field) in old_fields.iter().zip(new_fields.iter()) {
                        if old_field.identity == new_field.identity {
                            if old_field.id != new_field.id {
                                id_map.insert_field(old_field.id, new_field.id);
                            }
                            enqueue_value_pair(
                                old_field.value_type,
                                new_field.value_type,
                                &mut pending_inner_records,
                            );
                        }
                    }
                }
                (StorageShape::Sum(old_cases), StorageShape::Sum(new_cases)) => {
                    for (old_case, new_case) in old_cases.iter().zip(new_cases.iter()) {
                        if old_case.identity == new_case.identity {
                            if old_case.id != new_case.id {
                                id_map.insert_case(old_case.id, new_case.id);
                            }
                            for (old_field, new_field) in
                                old_case.fields.iter().zip(new_case.fields.iter())
                            {
                                if old_field.identity == new_field.identity {
                                    if old_field.id != new_field.id {
                                        id_map.insert_field(old_field.id, new_field.id);
                                    }
                                    enqueue_value_pair(
                                        old_field.value_type,
                                        new_field.value_type,
                                        &mut pending_inner_records,
                                    );
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        let mut requires = base.requires;
        for clause in &mut requires {
            id_map.rebind_proposition(clause);
        }
        requires.extend(extra_requires);
        let id = self.records.push(RecordType {
            identity: qualified_identity,
            shape,
            requires,
            erased,
            ..base
        });
        if let Some(old_erased_structural) =
            self.erased_structural_fields.get(base_id.get()).cloned()
        {
            let remapped = old_erased_structural
                .into_iter()
                .map(|field_id| id_map.field(field_id))
                .collect();
            self.erased_structural_fields.insert(id.get(), remapped);
        }
        let meta = self
            .record_metadata
            .get(base_id)
            .cloned()
            .unwrap_or_else(|| LoweredRecordMetadata {
                owner: None,
                field_names: Vec::new(),
                case_names: Vec::new(),
                case_field_names: CaseFieldNames::default(),
            });
        self.record_metadata.push(meta);
        self.qualified_record_bases.push((base_id, id));
        Ok(id)
    }

    pub(super) fn atomic_record(
        &mut self,
        machine_id: MachineId,
        scalar: ScalarType,
        qualification: Qualification,
    ) -> Checked<StructuralTypeId> {
        let Some(cell) = semantic_vocabulary::AtomicCellType::from_scalar(scalar) else {
            return Err(refuse(
                machine_id,
                Construct::Machine,
                Unserved::Type("Atomic<T> scalar carrier is not atomic-supported"),
            ));
        };
        if cell.is_compare_exchange_only() && !qualification.is_none() {
            return Err(refuse(
                machine_id,
                Construct::Machine,
                Unserved::Type("Atomic<u128> cannot carry domain qualifications"),
            ));
        }
        let shape = StorageShape::AtomicCell(cell, qualification);
        let record_id = if let Some(existing_id) =
            self.derived_records.get(DerivedRecordKey::AtomicCell {
                cell,
                qualification,
            }) {
            existing_id
        } else {
            let identity = format!("Atomic<{}>", self.scalar_identity(scalar, qualification));
            self.push_derived_record(
                RecordType {
                    declaration_identity: crate::body::RecordIdentity::Structural,
                    multiplicity: StructuralMultiplicity::Affine,
                    cleanup: None,
                    identity,
                    shape,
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
            )
        };
        Ok(record_id)
    }

    pub(in super::super) fn literal_arguments(
        &self,
        arguments: arena::HandleSpan<TypeReferenceHandle>,
    ) -> Option<Vec<u64>> {
        self.syntax
            .type_references
            .type_reference_handles(arguments)
            .iter()
            .map(|&argument| {
                if let syntax_trees::types::TypeReferenceNode::ConstExpression(expression) =
                    self.syntax.type_references.type_reference(argument)
                {
                    return self.evaluate_const_u64_expression(*expression, true, 0);
                }
                self.resolve_const_type_arg_u64(self.type_reference_type(argument)?)
            })
            .collect()
    }

    /// Pre-registers concrete constrained scalar arguments that appear inside
    /// `TypeReferenceNode::Generic` (such as `TinyBytes<u64 in u64::AtMost<4>>`)
    /// before machine bodies lower so earlier bindings (`let len: u64 in ...`)
    /// and later generic record bindings share the same `ScalarApplication`.
    pub(in super::super) fn preregister_resident_generic_scalar_applications(
        &mut self,
        machine_id: MachineId,
    ) {
        let (generic_candidates, data_field_candidates, mutable_candidates) =
            self.collect_resident_generic_scalar_candidates(0, 0, 0);
        for (scalar, arg_ref) in generic_candidates
            .into_iter()
            .chain(data_field_candidates)
            .chain(mutable_candidates)
        {
            let _ = self.resident_qualification(machine_id, scalar, arg_ref, &[]);
        }
    }

    pub(in super::super) fn collect_resident_generic_scalar_candidates(
        &self,
        start_type_ref: usize,
        start_root_item: usize,
        start_expression: usize,
    ) -> (
        Vec<(ScalarType, TypeReferenceHandle)>,
        Vec<(ScalarType, TypeReferenceHandle)>,
        Vec<(ScalarType, TypeReferenceHandle)>,
    ) {
        let mut generic_candidates = Vec::new();
        let type_ref_dense = &self.dense_index.type_references;
        for index in start_type_ref..type_ref_dense.len() {
            let Some(handle) = type_ref_dense.handle_at(index) else {
                continue;
            };
            let node = self.syntax.type_references.type_reference(handle);
            let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } = node else {
                continue;
            };
            for &arg_ref in self
                .syntax
                .type_references
                .type_reference_handles(*arguments)
            {
                let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } =
                    *self.syntax.type_references.type_reference(arg_ref)
                else {
                    continue;
                };
                if constraints.is_empty() {
                    continue;
                }
                let Some(inner_ty) = self.type_reference_type(arg_ref) else {
                    continue;
                };
                let Some(scalar) = self.integer_or_boolean_scalar(inner_ty) else {
                    continue;
                };
                let concrete_scalar_domain = (0..constraints.len()).all(|ordinal| {
                    self.constraint_definition(arg_ref, ordinal)
                        .is_some_and(|definition| {
                            !definition.facts.is_empty()
                                && definition.access_policy.is_none()
                                && definition.alias.is_none()
                                && self
                                    .syntax
                                    .type_references
                                    .constraints(constraints)
                                    .get(ordinal)
                                    .is_some_and(|constraint| {
                                        self.literal_arguments(constraint.arguments).is_some()
                                    })
                        })
                });
                if concrete_scalar_domain {
                    generic_candidates.push((scalar, arg_ref));
                }
            }
        }
        let mut data_field_candidates = Vec::new();
        let mut field_refs = Vec::new();
        for &item_handle in &self.syntax.root_item_handles()[start_root_item..] {
            if let Item::Data(data) = self.syntax.items.item(item_handle) {
                for member in self.syntax.items.data_members(data.members) {
                    match member {
                        syntax_trees::item::DataMember::Field(field) => {
                            field_refs.push(field.type_reference);
                        }
                        syntax_trees::item::DataMember::Variant(variant) => {
                            for field in self.syntax.items.data_payload_fields(variant.payload) {
                                field_refs.push(field.type_reference);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        for arg_ref in field_refs {
            if !arg_ref.is_valid() {
                continue;
            }
            let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } =
                *self.syntax.type_references.type_reference(arg_ref)
            else {
                continue;
            };
            if constraints.is_empty() {
                continue;
            }
            let Some(inner_ty) = self.type_reference_type(arg_ref) else {
                continue;
            };
            let Some(scalar) = self.integer_or_boolean_scalar(inner_ty) else {
                continue;
            };
            let concrete_scalar_domain = (0..constraints.len()).all(|ordinal| {
                self.constraint_definition(arg_ref, ordinal)
                    .is_some_and(|definition| {
                        !definition.facts.is_empty()
                            && definition.access_policy.is_none()
                            && definition.alias.is_none()
                            && self
                                .syntax
                                .type_references
                                .constraints(constraints)
                                .get(ordinal)
                                .is_some_and(|constraint| {
                                    self.literal_arguments(constraint.arguments).is_some()
                                })
                    })
            });
            if concrete_scalar_domain {
                data_field_candidates.push((scalar, arg_ref));
            }
        }
        let mut mutable_refs = Vec::new();
        for index in start_type_ref..type_ref_dense.len() {
            let Some(handle) = type_ref_dense.handle_at(index) else {
                continue;
            };
            match self.syntax.type_references.type_reference(handle) {
                syntax_trees::types::TypeReferenceNode::Reference {
                    access:
                        language_core::ReferenceAccess::Mutable
                        | language_core::ReferenceAccess::WriteOnly,
                    referee,
                    ..
                } => mutable_refs.push(*referee),
                syntax_trees::types::TypeReferenceNode::FixedArray { element_type, .. }
                | syntax_trees::types::TypeReferenceNode::Slice { element_type } => {
                    mutable_refs.push(*element_type);
                }
                _ => {}
            }
        }
        let mut stmt_worklist: Vec<syntax_trees::statement::StatementHandle> = Vec::new();
        for &item_handle in &self.syntax.root_item_handles()[start_root_item..] {
            if let Item::Machine(machine) = self.syntax.items.item(item_handle) {
                for &state_handle in self.syntax.items.state_handles(machine.states) {
                    let state = self.syntax.items.state(state_handle);
                    stmt_worklist.extend_from_slice(self.syntax.items.statements(state.statements));
                }
            }
        }
        let expr_dense = &self.dense_index.expressions;
        for index in start_expression..expr_dense.len() {
            let Some(handle) = expr_dense.handle_at(index) else {
                continue;
            };
            if let syntax_trees::expression::ExpressionNode::Block(block) =
                self.syntax.expressions.expression(handle)
            {
                stmt_worklist
                    .extend_from_slice(self.syntax.statements.block_statements(block.statements));
            }
        }
        for stmt_handle in stmt_worklist {
            if let syntax_trees::statement::StatementNode::LocalData(local_handle) =
                self.syntax.statements.statement(stmt_handle)
            {
                let local = self.syntax.statements.local_data(*local_handle);
                if local.is_mutable && local.type_reference.is_valid() {
                    mutable_refs.push(local.type_reference);
                }
            }
        }
        let mut mutable_candidates = Vec::new();
        for arg_ref in mutable_refs {
            if !arg_ref.is_valid() {
                continue;
            }
            let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } =
                *self.syntax.type_references.type_reference(arg_ref)
            else {
                continue;
            };
            if constraints.is_empty() {
                continue;
            }
            let Some(inner_ty) = self.type_reference_type(arg_ref) else {
                continue;
            };
            let Some(scalar) = self.integer_or_boolean_scalar(inner_ty) else {
                continue;
            };
            let mut has_predicate = false;
            let all_plain_scalar = (0..constraints.len()).all(|ordinal| {
                self.constraint_definition(arg_ref, ordinal)
                    .is_some_and(|definition| {
                        let Some(symbol) = super::super::access::domain_symbol(self, definition)
                        else {
                            return false;
                        };
                        if !definition.facts.is_empty() {
                            has_predicate = true;
                        }
                        definition.access_policy.is_none()
                            && definition.alias.is_none()
                            && self.domain_target_matches_scalar(definition, symbol, scalar)
                            && self
                                .syntax
                                .type_references
                                .constraints(constraints)
                                .get(ordinal)
                                .is_some_and(|constraint| {
                                    self.literal_arguments(constraint.arguments).is_some()
                                })
                    })
            });
            if has_predicate && all_plain_scalar {
                mutable_candidates.push((scalar, arg_ref));
            }
        }
        (
            generic_candidates,
            data_field_candidates,
            mutable_candidates,
        )
    }

    pub(in super::super) fn resident_qualification(
        &mut self,
        machine: MachineId,
        scalar: ScalarType,
        resident: TypeReferenceHandle,
        spec_type_args: &[u32],
    ) -> Checked<Qualification> {
        let mut qualification = Qualification::NONE;
        if !resident.is_valid() {
            return Ok(qualification);
        }
        let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } =
            *self.syntax.type_references.type_reference(resident)
        else {
            return Ok(qualification);
        };
        let unsupported = || {
            refuse(
                machine,
                Construct::Machine,
                Unserved::Type("unresolved atomic resident domain application"),
            )
        };
        for (ordinal, constraint) in self
            .syntax
            .type_references
            .constraints(constraints)
            .iter()
            .enumerate()
        {
            let name = constraint.name.as_str(self.syntax);
            if let Some(policy) = self.policy_for_constraint(resident, ordinal) {
                if qualification.policy.replace(policy).is_some() {
                    return Err(unsupported());
                }
                continue;
            }
            let definition = self
                .constraint_definition(resident, ordinal)
                .ok_or_else(unsupported)?;
            let symbol =
                super::super::access::domain_symbol(self, definition).ok_or_else(unsupported)?;
            if definition.access_policy.is_some()
                || definition.alias.is_some()
                || !self.domain_target_matches_scalar(definition, symbol, scalar)
            {
                return Err(unsupported());
            }
            let arguments = self
                .literal_arguments(constraint.arguments)
                .ok_or_else(unsupported)?;
            // A predicate-free marker (or refinement chain) has identity but no entry
            // clauses. Use the same checked declarations and carrier as an explicit cast.
            if arguments.is_empty()
                && self.is_predicate_free_scalar_refinement(machine, definition)?
            {
                let instances = self.scalar_nominal_with_ancestors(
                    machine,
                    scalar,
                    SymbolId::new(symbol).ok_or_else(unsupported)?,
                    constraint.arguments,
                )?;
                if !instances.is_empty() {
                    for instance in instances {
                        if !qualification.domains.contains(instance) {
                            qualification.domains = qualification
                                .domains
                                .with(instance)
                                .ok_or_else(unsupported)?;
                        }
                    }
                    continue;
                }
            }
            let declaration = symbols::SymbolHandle::from_arena_index(symbol - 1);
            let instance = if let Some(application) =
                self.scalar_applications.iter().find(|application| {
                    application.instance.declaration == declaration
                        && application.arguments == arguments
                        && application.carrier == scalar
                }) {
                application.instance
            } else {
                let width_param_name =
                    super::super::contracts::domain_width_param_name(self, definition);
                let parameters: Vec<_> = self
                    .syntax
                    .items
                    .type_parameters(definition.type_parameters)
                    .iter()
                    .filter(|param| {
                        width_param_name.as_deref() != Some(param.name.as_str(self.syntax))
                    })
                    .cloned()
                    .collect();
                if parameters.len() != arguments.len() {
                    return Err(unsupported());
                }
                let mut bindings = Vec::new();
                if let Some(binding) =
                    super::super::contracts::domain_width_const_binding(self, definition, scalar)
                {
                    bindings.push(binding);
                }
                for (parameter, &value) in parameters.iter().zip(&arguments) {
                    let syntax_trees::item::TypeParameterKind::Const { type_reference } =
                        parameter.kind
                    else {
                        return Err(unsupported());
                    };
                    let integer = self
                        .type_reference_type(type_reference)
                        .and_then(|ty| self.integer_type(ty))
                        .ok_or_else(unsupported)?;
                    let term = semantic_vocabulary::ScalarTerm::integer_literal(
                        integer,
                        bignum::BigInt::from(value),
                    )
                    .map_err(|_| unsupported())?;
                    bindings.push((
                        parameter.name.as_str(self.syntax).to_owned(),
                        term,
                        ScalarType::Integer(integer),
                    ));
                }
                let clauses = super::super::contracts::lower_domain_entry_clauses(
                    self,
                    machine,
                    spec_type_args,
                    definition,
                    scalar,
                    bindings,
                )?;
                if clauses.is_empty() {
                    return Err(unsupported());
                }
                let ordinal =
                    u32::try_from(self.scalar_applications.len() + 1).map_err(|_| unsupported())?;
                let instance = crate::body::DomainInstance {
                    declaration,
                    identity: semantic_vocabulary::SemanticDomainId(ordinal),
                };
                self.scalar_applications
                    .push(crate::qualifications::ScalarApplication {
                        borrowed_carriers: Vec::new(),
                        instance,
                        name: name.to_owned(),
                        arguments,
                        carrier: scalar,
                        clauses,
                    });
                instance
            };
            qualification.domains = qualification
                .domains
                .with(instance)
                .ok_or_else(unsupported)?;
        }
        Ok(qualification)
    }

    // A direct mutable slice carries permission on the parameter, not in
    // the descriptor. The descriptor borrows the elements, so it has no
    // linear cleanup of its own even when the owned slice is linear.
    pub(crate) fn lower_parameter_carrier(
        &mut self,
        machine_id: MachineId,
        type_reference: TypeReferenceHandle,
        type_id: TypeId,
        spec_type_args: &[u32],
    ) -> Checked<Option<ValueType>> {
        if self.slice_reference_access(type_id) != Some(language_core::ReferenceAccess::Mutable) {
            return self.lower_type_for_reference(
                machine_id,
                type_reference,
                type_id,
                spec_type_args,
            );
        }
        let inner = self
            .typed
            .type_pool
            .row(type_id)
            .and_then(|row| TypeId::new(row.data_first))
            .ok_or_else(|| {
                refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Type("missing slice referent"),
                )
            })?;
        let mut carrier =
            self.lower_type_for_reference(machine_id, type_reference, inner, spec_type_args)?;
        if let Some(ValueType::Record(record_id, _, _)) = &mut carrier
            && let Some(record) = self.records.get(*record_id)
            && matches!(record.shape, StorageShape::ElementView { access: None, .. })
            && record.multiplicity == StructuralMultiplicity::Linear
        {
            let identity = format!("borrowed#{}", record.identity);
            let existing = self
                .records
                .iter()
                .find_map(|(id, row)| (row.identity == identity).then_some(id));
            *record_id = if let Some(id) = existing {
                id
            } else {
                let descriptor = RecordType {
                    identity,
                    multiplicity: StructuralMultiplicity::Affine,
                    ..record.clone()
                };
                self.record_metadata.push(LoweredRecordMetadata {
                    owner: None,
                    field_names: Vec::new(),
                    case_names: Vec::new(),
                    case_field_names: CaseFieldNames::new(),
                });
                self.records.push(descriptor)
            };
        }
        Ok(carrier)
    }

    fn reference_storage(
        &mut self,
        machine: MachineId,
        inner: TypeId,
        syntax: Option<TypeReferenceHandle>,
        lowered: Option<ValueType>,
    ) -> Checked<Option<ValueType>> {
        let (Some(access), Some(value)) = (self.reference_access(inner), lowered) else {
            return Ok(lowered);
        };
        let access = match syntax
            .filter(|reference| reference.is_valid())
            .map(|reference| self.syntax.type_references.type_reference(reference))
        {
            Some(syntax_trees::types::TypeReferenceNode::Reference { access, .. }) => *access,
            _ => access,
        };
        let descriptor = self.intern_reference_record(
            machine,
            value,
            crate::lower::places::borrowed_access(access),
        )?;
        Ok(Some(ValueType::record(descriptor)))
    }

    fn integer_family_sign(&self, owner_symbol: u32) -> Option<IntegerSign> {
        use symbol_resolved_trees::side_table::IntrinsicDeclaration;
        let intrinsic = self.resolved.intrinsic(owner_symbol);
        let unsigned = self.builtin_unsigned_width_symbols.contains(&owner_symbol)
            || matches!(intrinsic, Some(IntrinsicDeclaration::Unsigned));
        let signed = self.builtin_signed_width_symbols.contains(&owner_symbol)
            || matches!(intrinsic, Some(IntrinsicDeclaration::Signed));
        match (unsigned, signed) {
            (true, false) => Some(IntegerSign::Unsigned),
            (false, true) => Some(IntegerSign::Signed),
            (false, false) | (true, true) => None,
        }
    }

    pub(crate) fn lower_type_for_reference(
        &mut self,
        machine_id: MachineId,
        type_reference: TypeReferenceHandle,
        type_id: TypeId,
        spec_type_args: &[u32],
    ) -> Checked<Option<ValueType>> {
        if type_reference.is_valid()
            && self.typed.type_pool.kind(type_id) == Some(TypeKind::Machine)
        {
            let sig_handle = match self.syntax.type_references.type_reference(type_reference) {
                syntax_trees::types::TypeReferenceNode::Callable { signature } => Some(*signature),
                _ => self
                    .resolved
                    .type_symbol(self.dense_index, type_reference)
                    .and_then(|sym| self.item_for_symbol(sym.raw()))
                    .and_then(|item| match self.syntax.items.item(item) {
                        Item::TypeAlias(alias) if alias.expansion.is_valid() => {
                            match self.syntax.type_references.type_reference(alias.expansion) {
                                syntax_trees::types::TypeReferenceNode::Callable { signature } => {
                                    Some(*signature)
                                }
                                _ => None,
                            }
                        }
                        _ => None,
                    }),
            };
            if let Some(signature) = sig_handle {
                if self.callable_signature_for_type(type_id).is_none() {
                    self.bind_callable_signature(type_id, signature);
                }
                // Distinct callable aliases (for example `CloseSync<S>` vs `SettleAsync<S>`)
                // share one `TypeId` in `TypePool::intern_machine`, which keys only on
                // parameter and return types. Lower the referenced alias's exact signature
                // directly so its effects and contracts are never replaced by a colliding alias.
                let is_finite_family = self
                    .prepared
                    .finite_callable_rows
                    .iter()
                    .any(|&(raw, _, _)| raw == type_id.raw());
                if !is_finite_family {
                    let contract_id = self.lower_callable_row_with_signature(
                        machine_id,
                        type_id,
                        Some(signature),
                        spec_type_args,
                    )?;
                    if self.callable_contract_for_type(type_id).is_none() {
                        self.bind_type_callable_contract(type_id, contract_id);
                    }
                    return Ok(Some(ValueType::plain(ScalarType::Callable(contract_id))));
                }
            }
        }
        if type_reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::Reference { referee, .. } =
                *self.syntax.type_references.type_reference(type_reference)
        {
            if let Some(row) = self.typed.type_pool.row(type_id)
                && row.kind == TypeKind::Reference
                && let Some(inner_type_id) = TypeId::new(row.data_first)
                && !self
                    .typed
                    .type_pool
                    .row(inner_type_id)
                    .is_some_and(|inner| inner.kind == TypeKind::Slice)
            {
                let lowered = self.lower_type_for_reference(
                    machine_id,
                    referee,
                    inner_type_id,
                    spec_type_args,
                )?;
                // The outer loan is carried by the binding. Each inner loan
                // occupies a descriptor in the borrowed storage.
                return self.reference_storage(machine_id, inner_type_id, Some(referee), lowered);
            }
            if self
                .active_spec_arg_ref_for_type_reference(referee)
                .is_some()
            {
                return self.lower_type_for_reference(machine_id, referee, type_id, spec_type_args);
            }
        }
        if let Some((tp_index, arg_ref)) =
            self.active_spec_arg_ref_for_type_reference(type_reference)
        {
            let concrete_type_id = spec_type_args
                .get(tp_index)
                .copied()
                .and_then(TypeId::new)
                .unwrap_or(type_id);
            let prev_refs = std::mem::take(&mut self.active_spec_type_arg_refs);
            let result = self.lower_type_for_reference(machine_id, arg_ref, concrete_type_id, &[]);
            self.active_spec_type_arg_refs = prev_refs;
            return result;
        }
        if let Some(view) = super::super::views::placed(self, machine_id, type_reference)? {
            return Ok(Some(ValueType::record(view)));
        }
        if type_reference.is_valid()
            && !self.scalar_applications.is_empty()
            && let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } =
                *self.syntax.type_references.type_reference(type_reference)
            && self
                .syntax
                .type_references
                .constraints(constraints)
                .iter()
                .enumerate()
                .any(|(ordinal, _)| {
                    self.resolved
                        .constraint_domain(self.dense_index, type_reference, ordinal)
                        .is_some_and(|domain| {
                            self.scalar_applications
                                .iter()
                                .any(|application| application.declaration_symbol() == domain)
                        })
                })
            && let Some(ValueType::Scalar(scalar, _)) =
                self.lower_type(machine_id, type_id, spec_type_args)?
        {
            let qualification =
                self.resident_qualification(machine_id, scalar, type_reference, spec_type_args)?;
            return Ok(Some(ValueType::Scalar(scalar, qualification)));
        }
        if type_reference.is_valid()
            && let Some(row) = self.typed.type_pool.row(type_id)
            && row.kind == TypeKind::GenericInstance
            && let Some(sign) = self.integer_family_sign(row.data_first)
            && let &[argument] = self.typed.type_pool.arguments_slice(row.data_second, row.data_third)
            && let Some(argument_kind) = TypeId::new(argument).and_then(|argument| self.typed.type_pool.kind(argument))
            // Closed arguments belong to ordinary type lowering, including invalid widths.
            && argument_kind != TypeKind::ConstInteger
            && let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } = self.syntax.type_references.type_reference(type_reference)
            && let &[width_ref] = self
                .syntax
                .type_references
                .type_reference_handles(*arguments)
            && let syntax_trees::types::TypeReferenceNode::ConstExpression(width_expr) =
                self.syntax.type_references.type_reference(width_ref)
            && let Some(bits) = self.evaluate_extent_expression(
                *width_expr,
                true,
                0,
                Some((machine_id, spec_type_args)),
            )
            && bits > 0
            && let Ok(width_bits) = u16::try_from(bits)
            && let Ok(integer_type) = IntegerType::new(sign, width_bits)
        {
            return Ok(Some(ValueType::plain(ScalarType::Integer(integer_type))));
        }
        // The type pool interns constrained arguments by carrier. Recover the exact
        // resident from this reference before consulting the carrier-only cache.
        if type_reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } =
                *self.syntax.type_references.type_reference(type_reference)
            && let Some(row) = self.typed.type_pool.row(type_id)
            && row.kind == TypeKind::GenericInstance
            && self
                .builtin_atomic_generic_symbols
                .contains(&row.data_first)
            && let &[resident] = self
                .syntax
                .type_references
                .type_reference_handles(arguments)
            && matches!(
                self.syntax.type_references.type_reference(resident),
                syntax_trees::types::TypeReferenceNode::Constrained { .. }
            )
        {
            let Some(inner) = self.type_reference_type(resident) else {
                return Err(refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Type("atomic resident has no type"),
                ));
            };
            let Some(ValueType::Scalar(scalar, _)) =
                self.lower_type(machine_id, inner, spec_type_args)?
            else {
                return Err(refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Type("atomic resident is not scalar"),
                ));
            };
            let qualification =
                self.resident_qualification(machine_id, scalar, resident, spec_type_args)?;
            return Ok(Some(ValueType::record(self.atomic_record(
                machine_id,
                scalar,
                qualification,
            )?)));
        }
        // Recover constrained scalar generic arguments on generic data records
        // (e.g. `AtomicCompareExchangeOutcome<u32 in AtMost<100>>`) before
        // falling through to the carrier-only `TypeId` cache.
        if type_reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } =
                *self.syntax.type_references.type_reference(type_reference)
            && let Some(row) = self.typed.type_pool.row(type_id)
            && row.kind == TypeKind::GenericInstance
            && !self
                .builtin_atomic_generic_symbols
                .contains(&row.data_first)
            && let &[resident] = self
                .syntax
                .type_references
                .type_reference_handles(arguments)
            && matches!(
                self.syntax.type_references.type_reference(resident),
                syntax_trees::types::TypeReferenceNode::Constrained { .. }
            )
            && let Some(inner) = self.type_reference_type(resident)
            && let Some(ValueType::Scalar(scalar, _)) =
                self.lower_type(machine_id, inner, spec_type_args)?
            && let Some(ValueType::Record(base_id, qual, mult)) =
                self.lower_type(machine_id, type_id, spec_type_args)?
        {
            let qualification =
                self.resident_qualification(machine_id, scalar, resident, spec_type_args)?;
            // Nominal markers belong only to fields which use the type parameter.
            // Re-lower those field references, including nested array elements,
            // instead of tagging every field of the same scalar width.
            if let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } =
                *self.syntax.type_references.type_reference(resident)
                && self
                    .syntax
                    .type_references
                    .constraints(constraints)
                    .iter()
                    .enumerate()
                    .all(|(ordinal, _)| {
                        self.constraint_definition(resident, ordinal)
                            .is_some_and(|domain| {
                                domain.predicate_presence
                                    == language_core::DomainPredicatePresence::Absent
                                    && domain.access_policy.is_none()
                            })
                    })
                && let Some(item) = self.item_for_symbol(row.data_first)
                && let Item::Data(definition) = self.syntax.items.item(item).clone()
            {
                let qualified_id = self.qualify_generic_data_record(
                    machine_id,
                    base_id,
                    &definition,
                    &[resident],
                    &[inner.raw()],
                    spec_type_args,
                )?;
                return Ok(Some(ValueType::Record(qualified_id, qual, mult)));
            }
            let qualified_id =
                self.qualified_scalar_carrier_record(machine_id, base_id, scalar, qualification)?;
            return Ok(Some(ValueType::Record(qualified_id, qual, mult)));
        }
        // A non-generic type alias (such as `VacantStorage = Extent in Granted & Vacant`)
        // may already have been expanded to its bare carrier `TypeId` in Stage 03.
        // Expand its syntax target before falling through so its declared domains are kept.
        if type_reference.is_valid()
            && !matches!(
                self.syntax.type_references.type_reference(type_reference),
                syntax_trees::types::TypeReferenceNode::Generic { .. }
            )
            && let Some(alias_symbol) = self
                .resolved
                .type_symbol(self.dense_index, type_reference)
                .map(SymbolId::raw)
            && !self.expanding_aliases.contains(&alias_symbol)
            && self.typed.type_pool.row(type_id).is_none_or(|row| {
                !matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                    || row.data_first != alias_symbol
            })
            && let Some(alias_item) = self.item_for_symbol(alias_symbol)
            && let Item::TypeAlias(alias) = self.syntax.items.item(alias_item).clone()
            && alias.type_parameters.is_empty()
        {
            let target_ref = if alias.expansion.is_valid() {
                alias.expansion
            } else {
                alias.authored_expansion
            };
            let target_ty = self.type_reference_type(target_ref).unwrap_or(type_id);
            self.expanding_aliases.push(alias_symbol);
            let result = self.lower_type_for_reference(machine_id, target_ref, target_ty, &[]);
            self.expanding_aliases.pop();
            return result;
        }
        if type_reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } =
                *self.syntax.type_references.type_reference(type_reference)
            && let Some(alias_symbol) = self
                .resolved
                .type_symbol(self.dense_index, type_reference)
                .map(SymbolId::raw)
            && !self.expanding_aliases.contains(&alias_symbol)
            && self.typed.type_pool.row(type_id).is_none_or(|row| {
                !matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                    || row.data_first != alias_symbol
            })
            && let Some(alias_item) = self.item_for_symbol(alias_symbol)
            && let Item::TypeAlias(alias) = self.syntax.items.item(alias_item).clone()
        {
            let arg_refs: Vec<TypeReferenceHandle> = self
                .syntax
                .type_references
                .type_reference_handles(arguments)
                .to_vec();
            let tparams_span = self
                .active_type_parameters
                .filter(|span| !span.is_empty())
                .or_else(|| {
                    let plan = self.machine_plan(machine_id)?;
                    let machine_span = self
                        .machine_decl(plan.source)
                        .map(|decl| self.effective_machine_type_parameters(Some(plan.source), decl))
                        .filter(|span| !span.is_empty());
                    machine_span.or_else(|| match plan.source {
                        MachineSource::ConformanceMember {
                            conformance_item, ..
                        } => match self.syntax.items.item(conformance_item) {
                            Item::Conformance(conf) if !conf.type_parameters.is_empty() => {
                                Some(conf.type_parameters)
                            }
                            _ => None,
                        },
                        _ => None,
                    })
                });
            let machine_tparams = tparams_span
                .map(|span| self.syntax.items.type_parameters(span))
                .unwrap_or(&[]);
            let alias_tparams = self
                .syntax
                .items
                .type_parameters(alias.type_parameters)
                .to_vec();
            let mut alias_instance_args = Vec::with_capacity(arg_refs.len());
            let mut alias_const_params = Vec::new();
            for (param_index, &arg_ref) in arg_refs.iter().enumerate() {
                let argument_symbol = match self.syntax.type_references.type_reference(arg_ref) {
                    syntax_trees::types::TypeReferenceNode::Named(_) => {
                        self.resolved.type_symbol(self.dense_index, arg_ref)
                    }
                    syntax_trees::types::TypeReferenceNode::ConstExpression(expression)
                        if matches!(
                            self.syntax.expressions.expression(*expression),
                            syntax_trees::expression::ExpressionNode::Name { .. }
                        ) =>
                    {
                        self.resolved
                            .expression_symbol(self.dense_index, *expression)
                    }
                    _ => None,
                };
                let resolved_raw = if let Some(symbol) = argument_symbol
                    && let Some(tp_index) = machine_tparams.iter().position(|parameter| {
                        self.resolved.parameter_symbol(parameter.name.source_span()) == Some(symbol)
                    })
                    && let Some(&concrete_raw) = spec_type_args.get(tp_index)
                {
                    concrete_raw
                } else if let syntax_trees::types::TypeReferenceNode::ConstExpression(expression) =
                    self.syntax.type_references.type_reference(arg_ref)
                    && let Some(evaluated) = self.evaluate_const_arg_expression(
                        *expression,
                        true,
                        0,
                        Some((machine_id, spec_type_args)),
                    )
                {
                    match evaluated {
                        super::services_and_symbols::EvaluatedConstArg::U64(v) => {
                            self.intern_evaluated_const_u64_arg(v)
                        }
                        super::services_and_symbols::EvaluatedConstArg::Bool(b) => {
                            self.intern_evaluated_const_bool_arg(b)
                        }
                        super::services_and_symbols::EvaluatedConstArg::Machine(sym) => {
                            prepared_source::side_table::encode_spec_symbol(sym).unwrap_or(0)
                        }
                    }
                } else {
                    self.type_reference_type(arg_ref).map_or(0, TypeId::raw)
                };
                if let Some(param) = alias_tparams.get(param_index)
                    && matches!(
                        param.kind,
                        syntax_trees::item::TypeParameterKind::Const { .. }
                            | syntax_trees::item::TypeParameterKind::Value { .. }
                    )
                    && let Some(value) = self.resolve_raw_const_arg_u64(resolved_raw)
                    && let Some(parameter) =
                        self.resolved.parameter_symbol(param.name.source_span())
                {
                    alias_const_params.push((parameter, value));
                }
                alias_instance_args.push(resolved_raw);
            }
            let prev_tparams = self.active_type_parameters;
            if !alias.type_parameters.is_empty() {
                self.active_type_parameters = Some(alias.type_parameters);
            }
            let saved_alias_const_params =
                std::mem::replace(&mut self.active_alias_const_params, alias_const_params);
            let target_ref = if alias.expansion.is_valid() {
                alias.expansion
            } else {
                alias.authored_expansion
            };
            self.expanding_aliases.push(alias_symbol);
            let expanded = self.lower_type_for_reference(
                machine_id,
                target_ref,
                type_id,
                &alias_instance_args,
            );
            self.expanding_aliases.pop();
            self.active_alias_const_params = saved_alias_const_params;
            self.active_type_parameters = prev_tparams;
            return expanded;
        }
        if let Some(arg_refs) = self.generic_argument_type_references(type_reference)
            && (!spec_type_args.is_empty()
                || arg_refs.iter().any(|&arg| {
                    arg.is_valid()
                        && (self.type_reference_has_constrained_descendant(arg)
                            || matches!(
                                self.syntax.type_references.type_reference(arg),
                                syntax_trees::types::TypeReferenceNode::ConstExpression(_)
                                    | syntax_trees::types::TypeReferenceNode::StaticSelection(_)
                            )
                            || (matches!(
                                self.syntax.type_references.type_reference(arg),
                                syntax_trees::types::TypeReferenceNode::Named(_)
                            ) && self
                                .resolved
                                .type_symbol(self.dense_index, arg)
                                .is_some_and(|sym| {
                                    self.resolved.variant_owner(sym).is_some()
                                        || self.machine_source_for_symbol(sym.raw()).is_some()
                                })))
                }))
            && let Some(row) = self.typed.type_pool.row(type_id)
            && row.kind == TypeKind::GenericInstance
        {
            let owner_symbol = row.data_first;
            let ref_symbol = self
                .resolved
                .type_symbol(self.dense_index, type_reference)
                .map(SymbolId::raw);
            let raw_instance_args: Vec<u32> = self
                .typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third)
                .to_vec();
            let tparams_span = self
                .active_type_parameters
                .filter(|span| !span.is_empty())
                .or_else(|| {
                    let plan = self.machine_plan(machine_id)?;
                    let machine_span = self
                        .machine_decl(plan.source)
                        .map(|decl| self.effective_machine_type_parameters(Some(plan.source), decl))
                        .filter(|span| !span.is_empty());
                    machine_span.or_else(|| match plan.source {
                        MachineSource::ConformanceMember {
                            conformance_item, ..
                        } => match self.syntax.items.item(conformance_item) {
                            Item::Conformance(conf) if !conf.type_parameters.is_empty() => {
                                Some(conf.type_parameters)
                            }
                            _ => None,
                        },
                        _ => None,
                    })
                });
            if ref_symbol.is_none_or(|sym| sym == owner_symbol)
                && !arg_refs.is_empty()
                && arg_refs.len() <= raw_instance_args.len()
            {
                let machine_tparams = tparams_span
                    .map(|span| self.syntax.items.type_parameters(span))
                    .unwrap_or(&[]);
                let mut instance_args = Vec::with_capacity(raw_instance_args.len());
                let mut substituted_any = false;
                for (&arg_ref, &raw_arg) in arg_refs.iter().zip(raw_instance_args.iter()) {
                    let mut symbol_ref = arg_ref;
                    while symbol_ref.is_valid()
                        && let syntax_trees::types::TypeReferenceNode::Constrained {
                            base_type, ..
                        } = *self.syntax.type_references.type_reference(symbol_ref)
                    {
                        symbol_ref = base_type;
                    }
                    let argument_symbol = if symbol_ref.is_valid() {
                        match self.syntax.type_references.type_reference(symbol_ref) {
                            syntax_trees::types::TypeReferenceNode::Named(_) => {
                                self.resolved.type_symbol(self.dense_index, symbol_ref)
                            }
                            syntax_trees::types::TypeReferenceNode::StaticSelection(selection) => {
                                self.resolved
                                    .static_argument_symbol(self.dense_index, selection)
                                    .or_else(|| {
                                        self.resolved.type_symbol(self.dense_index, symbol_ref)
                                    })
                            }
                            syntax_trees::types::TypeReferenceNode::ConstExpression(expression)
                                if matches!(
                                    self.syntax.expressions.expression(*expression),
                                    syntax_trees::expression::ExpressionNode::Name { .. }
                                ) =>
                            {
                                self.resolved
                                    .expression_symbol(self.dense_index, *expression)
                            }
                            _ => None,
                        }
                    } else {
                        None
                    };
                    if let Some(symbol) = argument_symbol
                        && let Some(tp_index) = machine_tparams.iter().position(|parameter| {
                            self.resolved.parameter_symbol(parameter.name.source_span())
                                == Some(symbol)
                        })
                        && let Some(&concrete_raw) = spec_type_args.get(tp_index)
                    {
                        instance_args.push(concrete_raw);
                        substituted_any = true;
                    } else if let Some(arg_type) = TypeId::new(raw_arg)
                        && let Some(arg_row) = self.typed.type_pool.row(arg_type)
                        && arg_row.kind == TypeKind::GenericParam
                        && let Some(&concrete_raw) =
                            spec_type_args.get(arg_row.data_second as usize)
                    {
                        instance_args.push(concrete_raw);
                        substituted_any = true;
                    } else if arg_ref.is_valid()
                        && let syntax_trees::types::TypeReferenceNode::ConstExpression(expression) =
                            self.syntax.type_references.type_reference(arg_ref)
                        && let Some(evaluated) = self.evaluate_const_arg_expression(
                            *expression,
                            true,
                            0,
                            Some((machine_id, spec_type_args)),
                        )
                    {
                        let encoded = match evaluated {
                            super::services_and_symbols::EvaluatedConstArg::U64(v) => {
                                self.intern_evaluated_const_u64_arg(v)
                            }
                            super::services_and_symbols::EvaluatedConstArg::Bool(b) => {
                                self.intern_evaluated_const_bool_arg(b)
                            }
                            super::services_and_symbols::EvaluatedConstArg::Machine(sym) => {
                                prepared_source::side_table::encode_spec_symbol(sym)
                                    .unwrap_or(raw_arg)
                            }
                        };
                        instance_args.push(encoded);
                        substituted_any = true;
                    } else if let Some(sym) = argument_symbol
                        && (self.resolved.variant_owner(sym).is_some()
                            || self.machine_source_for_symbol(sym.raw()).is_some())
                        && let Some(encoded) =
                            prepared_source::side_table::encode_spec_symbol(sym.raw())
                    {
                        instance_args.push(encoded);
                        substituted_any = true;
                    } else {
                        instance_args.push(raw_arg);
                    }
                }
                if arg_refs.len() < raw_instance_args.len() {
                    instance_args.extend_from_slice(&raw_instance_args[arg_refs.len()..]);
                }
                if (substituted_any
                    || arg_refs.iter().any(|&arg| {
                        self.type_reference_has_constrained_descendant(arg)
                            || (!spec_type_args.is_empty()
                                && self
                                    .type_reference_has_spec_param_descendant(arg, machine_tparams))
                    }))
                    && let Some(item_handle) = self.item_for_symbol(owner_symbol)
                    && let Item::Data(definition) = self.syntax.items.item(item_handle).clone()
                {
                    let record_id = if substituted_any {
                        self.materialize_data_record(
                            machine_id,
                            owner_symbol,
                            &definition,
                            &instance_args,
                            spec_type_args,
                            None,
                        )?
                    } else if let Some(ValueType::Record(base_id, _, _)) =
                        self.lower_type(machine_id, type_id, spec_type_args)?
                    {
                        base_id
                    } else {
                        self.materialize_data_record(
                            machine_id,
                            owner_symbol,
                            &definition,
                            &instance_args,
                            spec_type_args,
                            None,
                        )?
                    };
                    let qualified_id = self.qualify_generic_data_record(
                        machine_id,
                        record_id,
                        &definition,
                        &arg_refs,
                        &instance_args,
                        spec_type_args,
                    )?;
                    return Ok(Some(ValueType::record(qualified_id)));
                }
            }
        }
        if spec_type_args.is_empty()
            && let Some(arg_refs) = self.generic_argument_type_references(type_reference)
            && let Some(row) = self.typed.type_pool.row(type_id)
            && row.kind == TypeKind::GenericInstance
            && !self
                .builtin_atomic_generic_symbols
                .contains(&row.data_first)
        {
            let owner_symbol = row.data_first;
            let raw_instance_args: Vec<u32> = self
                .typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third)
                .to_vec();
            if !arg_refs.is_empty()
                && arg_refs.len() <= raw_instance_args.len()
                && let Some(item_handle) = self.item_for_symbol(owner_symbol)
                && let Item::Data(definition) = self.syntax.items.item(item_handle).clone()
            {
                let mut instance_args = Vec::with_capacity(raw_instance_args.len());
                let mut encoded_static_machine = false;
                for (&arg_ref, &raw_arg) in arg_refs.iter().zip(raw_instance_args.iter()) {
                    if arg_ref.is_valid()
                        && matches!(
                            self.syntax.type_references.type_reference(arg_ref),
                            syntax_trees::types::TypeReferenceNode::Named(_)
                        )
                        && let Some(symbol) = self.resolved.type_symbol(self.dense_index, arg_ref)
                        && self.machine_source_for_symbol(symbol.raw()).is_some()
                        && let Some(encoded) =
                            prepared_source::side_table::encode_spec_symbol(symbol.raw())
                    {
                        instance_args.push(encoded);
                        encoded_static_machine = true;
                    } else {
                        instance_args.push(raw_arg);
                    }
                }
                if arg_refs.len() < raw_instance_args.len() {
                    instance_args.extend_from_slice(&raw_instance_args[arg_refs.len()..]);
                }
                if encoded_static_machine {
                    let record_id = self.materialize_data_record(
                        machine_id,
                        owner_symbol,
                        &definition,
                        &instance_args,
                        spec_type_args,
                        None,
                    )?;
                    let qualified_id = self.qualify_generic_data_record(
                        machine_id,
                        record_id,
                        &definition,
                        &arg_refs,
                        &instance_args,
                        spec_type_args,
                    )?;
                    return Ok(Some(ValueType::record(qualified_id)));
                }
                if arg_refs
                    .iter()
                    .any(|&arg| self.type_reference_has_constrained_descendant(arg))
                    && let Some(ValueType::Record(base_id, qual, mult)) =
                        self.lower_type(machine_id, type_id, spec_type_args)?
                {
                    let qualified_id = self.qualify_generic_data_record(
                        machine_id,
                        base_id,
                        &definition,
                        &arg_refs,
                        &raw_instance_args,
                        spec_type_args,
                    )?;
                    return Ok(Some(ValueType::Record(qualified_id, qual, mult)));
                }
            }
        }
        if type_reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::FixedArray {
                element_type,
                ref length,
            } = *self.syntax.type_references.type_reference(type_reference)
            && (self.type_reference_has_nested_constraint(element_type)
                || self
                    .active_spec_arg_ref_for_type_reference(element_type)
                    .is_some()
                || matches!(
                    length,
                    syntax_trees::types::FixedArrayLength::ConstParameter(_)
                        | syntax_trees::types::FixedArrayLength::Expression(_)
                ))
            && let Some(row) = self.typed.type_pool.row(type_id)
            && row.kind == TypeKind::Array
        {
            let extent_override = match length {
                syntax_trees::types::FixedArrayLength::Expression(len_ref) => {
                    match self.syntax.type_references.type_reference(*len_ref) {
                        syntax_trees::types::TypeReferenceNode::ConstExpression(expr_handle) => {
                            self.evaluate_extent_expression(
                                *expr_handle,
                                true,
                                0,
                                Some((machine_id, spec_type_args)),
                            )
                            .map(terminal_psi::ArrayExtent::Literal)
                        }
                        _ => None,
                    }
                }
                _ => None,
            };
            return self.lower_fixed_array_with_extent(
                machine_id,
                type_id,
                row.data_first,
                Some(element_type),
                spec_type_args,
                extent_override,
            );
        }
        let mut prelowered_slice_base: Option<ValueType> = None;
        let constraint_ref = if type_reference.is_valid() {
            match *self.syntax.type_references.type_reference(type_reference) {
                syntax_trees::types::TypeReferenceNode::Reference { referee, .. }
                    if matches!(
                        self.syntax.type_references.type_reference(referee),
                        syntax_trees::types::TypeReferenceNode::Constrained { .. }
                    ) =>
                {
                    referee
                }
                _ => type_reference,
            }
        } else {
            type_reference
        };
        let has_outer_constraints = constraint_ref.is_valid()
            && matches!(
                self.syntax.type_references.type_reference(constraint_ref),
                syntax_trees::types::TypeReferenceNode::Constrained { .. }
            );
        if type_reference.is_valid() {
            let inner_ref = match *self.syntax.type_references.type_reference(type_reference) {
                syntax_trees::types::TypeReferenceNode::Constrained { base_type, .. } => base_type,
                _ => type_reference,
            };
            let slice_with_constraint = match *self.syntax.type_references.type_reference(inner_ref)
            {
                syntax_trees::types::TypeReferenceNode::Reference {
                    access, referee, ..
                } => {
                    let slice_ref = match *self.syntax.type_references.type_reference(referee) {
                        syntax_trees::types::TypeReferenceNode::Constrained {
                            base_type, ..
                        } => base_type,
                        _ => referee,
                    };
                    if let syntax_trees::types::TypeReferenceNode::Slice { element_type } =
                        *self.syntax.type_references.type_reference(slice_ref)
                        && self.type_reference_has_nested_constraint(element_type)
                        && let Some(row) = self.typed.type_pool.row(type_id)
                    {
                        if row.kind == TypeKind::Reference
                            && let Some(inner_type_id) = TypeId::new(row.data_first)
                            && let Some(inner_row) = self.typed.type_pool.row(inner_type_id)
                            && inner_row.kind == TypeKind::Slice
                            && let Some(element_type_id) = TypeId::new(inner_row.data_first)
                        {
                            let structural_access = match access {
                                language_core::ReferenceAccess::Shared => {
                                    StructuralAccess::SharedBorrow
                                }
                                language_core::ReferenceAccess::Mutable => {
                                    StructuralAccess::MutableBorrow
                                }
                                language_core::ReferenceAccess::WriteOnly => {
                                    StructuralAccess::WriteOnlyBorrow
                                }
                            };
                            Some((element_type, element_type_id, Some(structural_access)))
                        } else if row.kind == TypeKind::Slice
                            && let Some(element_type_id) = TypeId::new(row.data_first)
                        {
                            Some((element_type, element_type_id, None))
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                }
                syntax_trees::types::TypeReferenceNode::Slice { element_type } => {
                    if self.type_reference_has_nested_constraint(element_type)
                        && let Some(row) = self.typed.type_pool.row(type_id)
                        && row.kind == TypeKind::Slice
                        && let Some(element_type_id) = TypeId::new(row.data_first)
                    {
                        Some((element_type, element_type_id, None))
                    } else {
                        None
                    }
                }
                _ => None,
            };
            if let Some((element_type, element_type_id, access)) = slice_with_constraint {
                let element_value = self
                    .lower_type_for_reference(
                        machine_id,
                        element_type,
                        element_type_id,
                        spec_type_args,
                    )?
                    .ok_or_else(|| {
                        refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Type("unit element type in slice"),
                        )
                    })?;
                let (element_record_id, qualification) = match element_value {
                    ValueType::Scalar(scalar_type, qual) => (
                        self.intern_scalar_element_record(
                            scalar_type,
                            Qualification {
                                policy: qual.policy,
                                domains: crate::body::DomainSet::EMPTY,
                            },
                        ),
                        Qualification {
                            policy: None,
                            domains: qual.domains,
                        },
                    ),
                    ValueType::Record(record_id, qual, _) => (record_id, qual),
                    ValueType::Rigid(_) => {
                        return Err(refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Type("rigid element type in slice"),
                        ));
                    }
                };
                let slice_record_id = if let Some(structural_access) = access {
                    self.intern_collection_view_record(
                        element_record_id,
                        qualification,
                        structural_access,
                    )
                } else {
                    self.intern_unborrowed_slice_record(element_record_id, qualification)
                };
                if !has_outer_constraints {
                    return Ok(Some(ValueType::record(slice_record_id)));
                }
                prelowered_slice_base = Some(ValueType::record(slice_record_id));
            }
        }
        let base = match prelowered_slice_base {
            Some(base) => Some(base),
            None => {
                if constraint_ref == type_reference
                    && let syntax_trees::types::TypeReferenceNode::Constrained { base_type, .. } =
                        *self.syntax.type_references.type_reference(constraint_ref)
                    && base_type.is_valid()
                    && base_type != type_reference
                {
                    self.lower_type_for_reference(machine_id, base_type, type_id, spec_type_args)?
                } else {
                    self.lower_type(machine_id, type_id, spec_type_args)?
                }
            }
        };
        let mut base = base
            .map(|ty| {
                super::super::access::qualify(self, machine_id, constraint_ref, ty, spec_type_args)
            })
            .transpose()?;
        if let Some(ValueType::Record(carrier, mut qualification, regions)) = base
            && constraint_ref.is_valid()
            && let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } =
                self.syntax.type_references.type_reference(constraint_ref)
        {
            for (ordinal, constraint) in self
                .syntax
                .type_references
                .constraints(*constraints)
                .iter()
                .enumerate()
            {
                if let Some(definition) = self.constraint_definition(constraint_ref, ordinal)
                    && let Some(domain) = super::super::access::domain_symbol(self, definition)
                        .and_then(SymbolId::new)
                    && let Some(instance) = self.nominal_instance(
                        machine_id,
                        carrier,
                        domain,
                        constraint.arguments,
                        spec_type_args,
                    )?
                {
                    qualification.domains =
                        qualification.domains.with(instance).ok_or_else(|| {
                            refuse(
                                machine_id,
                                Construct::Machine,
                                Unserved::Type("invalid nominal domain set"),
                            )
                        })?;
                }
            }
            return Ok(Some(ValueType::Record(carrier, qualification, regions)));
        }
        if let Some(ValueType::Scalar(scalar, mut qualification)) = base
            && type_reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } =
                self.syntax.type_references.type_reference(type_reference)
        {
            let mut changed = false;
            for (ordinal, constraint) in self
                .syntax
                .type_references
                .constraints(*constraints)
                .iter()
                .enumerate()
            {
                if let Some(definition) = self.constraint_definition(type_reference, ordinal)
                    && let Some(domain) = super::super::access::domain_symbol(self, definition)
                        .and_then(SymbolId::new)
                {
                    for instance in self.scalar_nominal_with_ancestors(
                        machine_id,
                        scalar,
                        domain,
                        constraint.arguments,
                    )? {
                        if !qualification.domains.contains(instance) {
                            qualification.domains =
                                qualification.domains.with(instance).ok_or_else(|| {
                                    refuse(
                                        machine_id,
                                        Construct::Machine,
                                        Unserved::Type("invalid nominal domain set"),
                                    )
                                })?;
                            changed = true;
                        }
                    }
                }
            }
            if changed {
                base = Some(ValueType::Scalar(scalar, qualification));
            }
        }
        if let (Some(ty), Some(policy)) = (base, self.policy_for_type_reference(type_reference)) {
            let mut qualification = ty.qualification();
            qualification.policy = Some(policy);
            Ok(ty.qualified(qualification).or(Some(ty)))
        } else {
            Ok(base)
        }
    }

    pub(in super::super) fn boolean_scalar(&self, type_id: TypeId) -> Option<ScalarType> {
        let row = self.typed.type_pool.row(type_id)?;
        if row.is_truth_only_boolean() {
            return Some(ScalarType::Boolean);
        }
        ScalarType::boolean_storage_type(row.boolean_width()?)
    }

    fn integer_or_boolean_scalar(&self, ty: TypeId) -> Option<ScalarType> {
        self.boolean_scalar(ty)
            .or_else(|| self.integer_type(ty).map(ScalarType::Integer))
    }

    pub(in super::super) fn domain_scalar(&self, ty: TypeId) -> Option<ScalarType> {
        match ty {
            TypeId::F32 => Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary32)),
            TypeId::F64 => Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary64)),
            _ => self.integer_or_boolean_scalar(ty),
        }
    }

    pub(in super::super) fn integer_type(&self, type_id: TypeId) -> Option<IntegerType> {
        let row = self.typed.type_pool.row(type_id)?;
        if row.kind != TypeKind::Int {
            return None;
        }
        match type_id {
            TypeId::ADDRESS => Some(self.target.address_type),
            _ if row.data_second == 0 && row.data_third == 1 => {
                let sign = if row.data_first != 0 {
                    IntegerSign::Signed
                } else {
                    IntegerSign::Unsigned
                };
                Some(IntegerType::unbounded(sign))
            }
            _ => {
                let sign = if row.data_first != 0 {
                    IntegerSign::Signed
                } else {
                    IntegerSign::Unsigned
                };
                let bits = u16::try_from(row.data_second).ok()?;
                IntegerType::new(sign, bits).ok()
            }
        }
    }

    /// Lowers a canonical `TypeId` from `TypedSideTable::type_pool` to a Stage 05 `Option<ValueType>`
    /// (`None` for `Unit`/`Never`, `Some(ValueType)` for scalars, records, sums, arrays, slices,
    /// strings, tuples, and instantiated generic data types).
    pub(super) fn lower_callable_row(
        &mut self,
        machine_id: MachineId,
        type_id: TypeId,
        spec_type_args: &[u32],
    ) -> Checked<CallableContractId> {
        self.lower_callable_row_with_signature(machine_id, type_id, None, spec_type_args)
    }

    pub(super) fn lower_callable_row_with_signature(
        &mut self,
        machine_id: MachineId,
        type_id: TypeId,
        explicit_signature: Option<StateSignatureHandle>,
        spec_type_args: &[u32],
    ) -> Checked<CallableContractId> {
        let resolved_signature =
            explicit_signature.or_else(|| self.callable_signature_for_type(type_id));
        let row = self.typed.type_pool.row(type_id).expect("machine type");
        let raw_params: Vec<u32> = self
            .typed
            .type_pool
            .arguments_slice(row.data_first, row.data_second)
            .to_vec();
        let sig_param_refs: Vec<TypeReferenceHandle> = if let Some(sig_handle) = resolved_signature
        {
            let state_sig = self.syntax.items.state_signature(sig_handle);
            self.syntax
                .items
                .state_parameters(state_sig.parameters)
                .iter()
                .map(|&handle| self.syntax.items.state_parameter(handle))
                .filter(|param| param.relevance != language_core::BindingRelevance::Erased)
                .map(|param| param.type_reference)
                .collect()
        } else {
            Vec::new()
        };
        let sig_return_ref = resolved_signature
            .map(|sig_handle| self.syntax.items.state_signature(sig_handle).return_type)
            .filter(|reference| reference.is_valid());
        let mut parameters = Vec::with_capacity(raw_params.len());
        let mut borrowed = Vec::new();
        for (raw_index, raw_param_id) in raw_params.into_iter().enumerate() {
            if let Some(param_type_id) = TypeId::new(raw_param_id) {
                let carrier_type_id = self.parameter_carrier_type(param_type_id);
                let lowered = if let Some(&param_type_ref) = sig_param_refs.get(raw_index)
                    && param_type_ref.is_valid()
                {
                    self.lower_type_for_reference(
                        machine_id,
                        param_type_ref,
                        carrier_type_id,
                        spec_type_args,
                    )?
                } else {
                    self.lower_type(machine_id, carrier_type_id, spec_type_args)?
                };
                if let Some(value_type) = lowered {
                    let position = parameters.len();
                    if let Some((access, referent)) = self.borrowed_parameter_info(param_type_id) {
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
                                ValueType::Record(..) | ValueType::Rigid(_) => None,
                            }
                        };
                        borrowed.push(Borrowed {
                            position,
                            proof_fields: Vec::new(),
                            access,
                            referent,
                            regions: Regions::NONE,
                            home,
                        });
                    }
                    parameters.push(value_type);
                }
            }
        }
        let result = if let Some(ret_type_id) = TypeId::new(row.data_third) {
            if let Some(return_type_ref) = sig_return_ref {
                self.lower_type_for_reference(
                    machine_id,
                    return_type_ref,
                    ret_type_id,
                    spec_type_args,
                )?
            } else {
                self.lower_type(machine_id, ret_type_id, spec_type_args)?
            }
        } else {
            None
        };
        if let Some(sig_handle) = resolved_signature {
            let tparam_span = self
                .syntax
                .items
                .state_signature(sig_handle)
                .type_parameters;
            let value_type_refs: Vec<TypeReferenceHandle> = self
                .syntax
                .items
                .type_parameters(tparam_span)
                .iter()
                .filter_map(|tparam| match tparam.kind {
                    syntax_trees::item::TypeParameterKind::Value { type_reference } => {
                        Some(type_reference)
                    }
                    _ => None,
                })
                .collect();
            for value_type_ref in value_type_refs {
                let Some(val_ty_id) = self.type_reference_type(value_type_ref) else {
                    return Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type(
                            "callable value type parameter missing TypeId in TypedSideTable",
                        ),
                    ));
                };
                if let Some(lowered_val_ty) =
                    self.lower_type(machine_id, val_ty_id, spec_type_args)?
                {
                    parameters.push(lowered_val_ty);
                }
            }
        }
        let mut contract_sig = Signature {
            operational: OperationalCeilings {
                suspension: Some(false),
                blocking: Some(false),
                must_suspend: false,
                must_block: false,
                must_crash: false,
            },
            parameters,
            erased: Vec::new(),
            borrowed,
            result,
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            termination_premises: Vec::new(),
            content_ensures: Vec::new(),
            requires: Vec::new(),
            ensures: Vec::new(),
            crashes: CrashCeiling::Authored(Vec::new()),
            reaches: Ceiling::Authored(Vec::new()),
            invokes: Ceiling::Authored(Vec::new()),
            termination: Termination::Promised,
            ranking: None,
        };
        let mut requires_origins = Vec::new();
        let mut invocations = Vec::new();
        if let Some(sig_handle) = resolved_signature {
            let state_sig = self.syntax.items.state_signature(sig_handle);
            contract_sig.termination = if state_sig.terminates_guarantee {
                Termination::Promised
            } else {
                Termination::Silent
            };
            contract_sig.operational.suspension = Some(state_sig.suspends);
            contract_sig.operational.blocking = Some(state_sig.blocks);
            contract_sig.operational.must_suspend = state_sig.suspend_modality.is_guaranteed();
            contract_sig.operational.must_block = state_sig.block_modality.is_guaranteed();
            let reaches_span = state_sig.service_reaches;
            let invokes_span = state_sig.invokes;
            contract_sig.operational.suspension = Some(state_sig.suspends);
            contract_sig.operational.blocking = Some(state_sig.blocks);
            if !reaches_span.is_empty() {
                contract_sig.reaches = Ceiling::Authored(self.lower_service_reaches(reaches_span));
            }
            if !invokes_span.is_empty() {
                let entries = self
                    .authored_invocations(invokes_span, state_sig.parameters)
                    .ok_or_else(|| {
                        refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Type("unresolved callable invocation"),
                        )
                    })?;
                invocations =
                    self.parameter_invocations(&contract_sig.parameters, entries.parameters);
                contract_sig.invokes = Ceiling::Authored(entries.services);
            }
            requires_origins = super::super::contracts::lower_state_signature_contracts(
                self,
                machine_id,
                spec_type_args,
                sig_handle,
                &mut contract_sig,
                None,
            )?;
        }
        let mut lifetime_inputs = Vec::new();
        if let Some(handle) = resolved_signature {
            let signature = self.syntax.items.state_signature(handle);
            let mut result_lifetimes = Vec::new();
            super::super::declarations::written_lifetimes(
                self.syntax,
                signature.return_type,
                &mut result_lifetimes,
            );
            if !result_lifetimes.is_empty() {
                let mut lane = 0u32;
                let mut runtime_position = 0usize;
                let mut param_lifetimes = Vec::new();
                for &parameter_handle in self.syntax.items.state_parameters(signature.parameters) {
                    let parameter = self.syntax.items.state_parameter(parameter_handle);
                    if parameter.relevance == language_core::BindingRelevance::Erased {
                        continue;
                    }
                    if contract_sig.is_place(runtime_position) {
                        let mut param_ref = parameter.type_reference;
                        while param_ref.is_valid() {
                            if let syntax_trees::types::TypeReferenceNode::Constrained {
                                base_type,
                                ..
                            } = self.syntax.type_references.type_reference(param_ref)
                            {
                                param_ref = *base_type;
                            } else {
                                break;
                            }
                        }
                        match self.syntax.type_references.type_reference(param_ref) {
                            syntax_trees::types::TypeReferenceNode::Reference {
                                referee,
                                lifetime,
                                ..
                            } => {
                                let referent = lifetime.as_ref().is_some_and(|name| {
                                    let text = name.as_str(self.syntax);
                                    result_lifetimes.iter().any(|res| res == text)
                                });
                                param_lifetimes.clear();
                                super::super::declarations::written_lifetimes(
                                    self.syntax,
                                    *referee,
                                    &mut param_lifetimes,
                                );
                                let stored = param_lifetimes
                                    .iter()
                                    .any(|name| result_lifetimes.contains(name));
                                if referent || stored {
                                    lifetime_inputs.push(crate::callables::CallableLifetimeInput {
                                        lane,
                                        referent,
                                        stored,
                                    });
                                }
                            }
                            _ => {
                                param_lifetimes.clear();
                                super::super::declarations::written_lifetimes(
                                    self.syntax,
                                    param_ref,
                                    &mut param_lifetimes,
                                );
                                if param_lifetimes
                                    .iter()
                                    .any(|name| result_lifetimes.contains(name))
                                {
                                    lifetime_inputs.push(crate::callables::CallableLifetimeInput {
                                        lane,
                                        referent: false,
                                        stored: true,
                                    });
                                }
                            }
                        }
                        lane += 1;
                    }
                    runtime_position += 1;
                }
            }
        }
        let contract_id = self.intern_callable_contract(
            format!("callable#{}", type_id.raw()),
            contract_sig,
            requires_origins,
            invocations,
        );
        if let Some(sig_handle) = self.callable_signature_for_type(type_id)
            && !self.contract_signatures.contains_key(contract_id.get())
        {
            self.contract_signatures
                .insert(contract_id.get(), sig_handle);
        }
        if !lifetime_inputs.is_empty() {
            self.callables
                .stored_result_sources
                .push((contract_id, lifetime_inputs));
        }
        Ok(contract_id)
    }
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
                                .filter_map(|(idx, _)| instance_args.get(idx).copied())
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
                            identity: "str".to_owned(),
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
                    let field_name = index.to_string();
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
                    identity,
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
                        field_names.push(value.to_string());
                        fields.push(RecordField {
                            id: self.allocate_field_id(),
                            identity: format!("row_{value}"),
                            value_type: ValueType::plain(ScalarType::Callable(contract)),
                            byte_predicates: ByteSequencePredicateSet::EMPTY,
                        });
                    }
                    let record_id = self.records.push(RecordType {
                        declaration_identity: crate::body::RecordIdentity::Structural,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        cleanup: None,
                        identity: format!("family#{}", type_id.raw()),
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

    // Boundary specializations store receiver arguments before method arguments.
    pub(in super::super) fn boundary_extent_index(
        &self,
        signature: syntax_trees::item::StateSignatureHandle,
        symbol: SymbolId,
        argument_count: usize,
    ) -> Option<usize> {
        let parameters = self
            .syntax
            .items
            .type_parameters(self.syntax.items.state_signature(signature).type_parameters);
        let receiver_count = argument_count.checked_sub(parameters.len())?;
        if let Some(index) = parameters.iter().position(|parameter| {
            self.resolved.parameter_symbol(parameter.name.source_span()) == Some(symbol)
        }) {
            return Some(receiver_count + index);
        }
        if receiver_count == 0 {
            return None;
        }
        let member = self.resolved.boundary_member(signature)?;
        let (owner, _) = self.resolved.trait_method(member)?;
        let Item::Trait(definition) = self.syntax.root_item(self.item_for_symbol(owner.raw())?)
        else {
            return None;
        };
        let receiver = self
            .syntax
            .items
            .type_parameters(definition.type_parameters);
        if receiver.len() != receiver_count {
            return None;
        }
        receiver.iter().position(|parameter| {
            self.resolved.parameter_symbol(parameter.name.source_span()) == Some(symbol)
        })
    }

    pub(in super::super) fn extent_for_symbol(
        &self,
        machine_id: MachineId,
        symbol: SymbolId,
        spec_type_args: &[u32],
    ) -> Option<u64> {
        if let Some(value) = self.prepared.symbol_const_value(symbol.raw()) {
            return match value {
                PreparedConstValue::Uint(length) => Some(length),
                PreparedConstValue::Int(length) => u64::try_from(length).ok(),
                _ => None,
            };
        }
        let index = if let Some(signature) = self.boundary_method {
            self.boundary_extent_index(signature, symbol, spec_type_args.len())?
        } else {
            let parameters = self.active_type_parameters.or_else(|| {
                let plan = self.machine_plan(machine_id)?;
                Some(self.effective_machine_type_parameters(
                    Some(plan.source),
                    self.machine_decl(plan.source)?,
                ))
            })?;
            self.syntax
                .items
                .type_parameters(parameters)
                .iter()
                .position(|parameter| {
                    self.resolved.parameter_symbol(parameter.name.source_span()) == Some(symbol)
                })?
        };
        spec_type_args
            .get(index)
            .and_then(|&argument| {
                self.resolve_raw_const_arg_u64(argument)
                    .or_else(|| self.resolve_const_arg_in_outer_frames(machine_id, argument))
            })
            .or_else(|| {
                self.active_const_overrides
                    .iter()
                    .find_map(|&(slot, value)| (slot == index).then_some(value))
            })
    }

    pub(in super::super) fn outer_frame_index_for_param(
        &self,
        machine_id: MachineId,
        param_symbol: u32,
    ) -> Option<usize> {
        let machine_params = self.active_machine_type_parameters.or_else(|| {
            self.machine_plan(machine_id).and_then(|plan| {
                self.machine_decl(plan.source)
                    .map(|decl| self.effective_machine_type_parameters(Some(plan.source), decl))
            })
        });
        for frame_index in (0..self.outer_spec_type_args.spans.len()).rev() {
            let Some(params_span) = self
                .outer_spec_type_args
                .frame_params
                .get(frame_index)
                .copied()
                .flatten()
                .or(machine_params)
            else {
                continue;
            };
            let params = self.syntax.items.type_parameters(params_span);
            if params.iter().any(|param| {
                self.resolved
                    .parameter_symbol(param.name.source_span())
                    .is_some_and(|sym| sym.raw() == param_symbol)
            }) {
                return Some(frame_index);
            }
        }
        None
    }

    pub(in super::super) fn resolve_const_arg_in_outer_frames(
        &self,
        machine_id: MachineId,
        mut raw_arg: u32,
    ) -> Option<u64> {
        for _ in 0..32 {
            let arg_ty = TypeId::new(raw_arg)?;
            let arg_row = self.typed.type_pool.row(arg_ty)?;
            if arg_row.kind != TypeKind::GenericParam {
                return self.resolve_raw_const_arg_u64(raw_arg);
            }
            let frame_index = self.outer_frame_index_for_param(machine_id, arg_row.data_first)?;
            let span = *self.outer_spec_type_args.spans.get(frame_index)?;
            let frame_args = self.outer_spec_type_args.slice(span);
            let params_span = self
                .outer_spec_type_args
                .frame_params
                .get(frame_index)
                .copied()
                .flatten()
                .or(self.active_machine_type_parameters)
                .or_else(|| {
                    let plan = self.machine_plan(machine_id)?;
                    Some(self.effective_machine_type_parameters(
                        Some(plan.source),
                        self.machine_decl(plan.source)?,
                    ))
                })?;
            let params = self.syntax.items.type_parameters(params_span);
            let own_pos = params.iter().position(|param| {
                self.resolved
                    .parameter_symbol(param.name.source_span())
                    .is_some_and(|sym| sym.raw() == arg_row.data_first)
            })?;
            if frame_args.len() < params.len() {
                return None;
            }
            raw_arg = *frame_args.get(frame_args.len() - params.len() + own_pos)?;
            if let Some(value) = self.resolve_raw_const_arg_u64(raw_arg) {
                return Some(value);
            }
        }
        None
    }

    pub(super) fn const_arg_for_symbol(
        &self,
        machine_id: MachineId,
        symbol: SymbolId,
        spec_type_args: &[u32],
    ) -> Option<super::services_and_symbols::EvaluatedConstArg> {
        use super::services_and_symbols::EvaluatedConstArg;
        if let Some(value) = self.prepared.symbol_const_value(symbol.raw()) {
            return match value {
                PreparedConstValue::Uint(length) => Some(EvaluatedConstArg::U64(length)),
                PreparedConstValue::Int(length) => {
                    u64::try_from(length).ok().map(EvaluatedConstArg::U64)
                }
                PreparedConstValue::Bool(flag) => Some(EvaluatedConstArg::Bool(flag)),
                _ => None,
            };
        }
        let index = if let Some(signature) = self.boundary_method {
            self.boundary_extent_index(signature, symbol, spec_type_args.len())?
        } else {
            let parameters = self.active_type_parameters.or_else(|| {
                let plan = self.machine_plan(machine_id)?;
                Some(self.effective_machine_type_parameters(
                    Some(plan.source),
                    self.machine_decl(plan.source)?,
                ))
            })?;
            self.syntax
                .items
                .type_parameters(parameters)
                .iter()
                .position(|parameter| {
                    self.resolved.parameter_symbol(parameter.name.source_span()) == Some(symbol)
                })?
        };
        if let Some(&argument) = spec_type_args.get(index) {
            if let Some(value) = self.resolve_raw_const_arg_u64(argument) {
                return Some(EvaluatedConstArg::U64(value));
            }
            if let Some(flag) = self.resolve_raw_const_arg_bool(argument) {
                return Some(EvaluatedConstArg::Bool(flag));
            }
        }
        self.active_const_overrides
            .iter()
            .find_map(|&(slot, value)| (slot == index).then_some(EvaluatedConstArg::U64(value)))
    }

    fn layout_extent_application_for_const(
        &mut self,
        machine_id: MachineId,
        symbol_slot: u32,
    ) -> Checked<Option<semantic_vocabulary::ScalarApplicationId>> {
        use language_core::data_layout_queries::DataLayoutQueryKind;
        use symbol_resolved_trees::side_table::CallRouteKind;
        use syntax_trees::expression::ExpressionNode;
        use terminal_psi::LayoutMeasurement;

        let Some(item_handle) = self.item_for_symbol(symbol_slot) else {
            return Ok(None);
        };
        let Item::Const(const_def) = self.syntax.items.item(item_handle) else {
            return Ok(None);
        };
        let init_handle = const_def.value();
        let Some(CallRouteKind::DataLayout(query)) = self
            .resolved
            .call_route_for_expression(self.dense_index, init_handle)
            .map(|route| route.kind)
        else {
            return Ok(None);
        };
        let ExpressionNode::Call(call) = self.syntax.expressions.expression(init_handle).clone()
        else {
            return Ok(None);
        };
        if !self
            .syntax
            .expressions
            .expression_handles(call.arguments)
            .is_empty()
            || call.receiver.is_valid()
            || !call.lifetime_arguments.is_empty()
            || !call.evidence_arguments.is_empty()
        {
            return Ok(None);
        }
        let static_args = if call.callee.is_valid()
            && let ExpressionNode::Name {
                application: Some(application),
                ..
            } = self.syntax.expressions.expression(call.callee)
        {
            application.arguments.clone()
        } else {
            call.machine_arguments.clone()
        };
        let [operand] = &static_args[..] else {
            return Ok(None);
        };
        let measurement = match query {
            DataLayoutQueryKind::Size => LayoutMeasurement::Size,
            DataLayoutQueryKind::Alignment => LayoutMeasurement::Alignment,
        };
        let lowered_value_type = if operand.type_reference.is_valid() {
            let Some(ty_id) = self.type_reference_type(operand.type_reference) else {
                return Ok(None);
            };
            self.lower_type_for_reference(machine_id, operand.type_reference, ty_id, &[])?
        } else if !operand.path.is_empty() && operand.application.is_none() {
            if operand.path.len() == 1
                && let Some(ty) = self.typed.builtin_operand(operand.path[0].source_span())
            {
                self.lower_type(machine_id, ty, &[])?
            } else if let Some(symbol) = self
                .resolved
                .static_argument_symbol(self.dense_index, operand)
            {
                self.record_for_symbol(symbol.raw()).map(ValueType::record)
            } else {
                return Ok(None);
            }
        } else {
            return Ok(None);
        };
        let Some(lowered_value_type) = lowered_value_type else {
            return Ok(None);
        };
        let subject = match lowered_value_type {
            ValueType::Record(record_id, _, _) => record_id,
            ValueType::Scalar(scalar_type, _) => {
                self.intern_scalar_element_record(scalar_type, Qualification::NONE)
            }
            ValueType::Rigid(_) => return Ok(None),
        };
        let app_id = self.intern_layout_observation(machine_id, subject, measurement)?;
        Ok(Some(app_id))
    }

    // A canonical array TypeId omits the element's authored arithmetic policy.
    // Keep that reference through extent specialization and out of the TypeId-only cache.
    pub(super) fn lower_fixed_array(
        &mut self,
        machine_id: MachineId,
        type_id: TypeId,
        element_type: u32,
        element_reference: Option<TypeReferenceHandle>,
        spec_type_args: &[u32],
    ) -> Checked<Option<ValueType>> {
        self.lower_fixed_array_with_extent(
            machine_id,
            type_id,
            element_type,
            element_reference,
            spec_type_args,
            None,
        )
    }

    pub(super) fn lower_fixed_array_with_extent(
        &mut self,
        machine_id: MachineId,
        type_id: TypeId,
        element_type: u32,
        element_reference: Option<TypeReferenceHandle>,
        spec_type_args: &[u32],
        extent_override: Option<terminal_psi::ArrayExtent>,
    ) -> Checked<Option<ValueType>> {
        if element_reference.is_none()
            && extent_override.is_none()
            && spec_type_args.is_empty()
            && let Some(existing_id) = self.record_for_type(type_id)
        {
            return Ok(Some(ValueType::record(existing_id)));
        }
        let element_type_id = TypeId::new(element_type).ok_or_else(|| {
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Type("array type missing element TypeId"),
            )
        })?;
        let array_extent = if let Some(override_extent) = extent_override {
            override_extent
        } else {
            match self.typed.type_pool.array_extent(type_id) {
                FixedArrayExtent::Literal(length) => terminal_psi::ArrayExtent::Literal(length),
                FixedArrayExtent::ConstParameter { symbol_slot } => {
                    if let Some(app_id) =
                        self.layout_extent_application_for_const(machine_id, symbol_slot)?
                    {
                        terminal_psi::ArrayExtent::Application(app_id)
                    } else {
                        let resolved_const = SymbolId::new(symbol_slot).and_then(|symbol| {
                            self.extent_for_symbol(machine_id, symbol, spec_type_args)
                        });
                        if let Some(length) = resolved_const {
                            terminal_psi::ArrayExtent::Literal(length)
                        } else if let Some(callee_machine) = SymbolId::new(symbol_slot)
                            .and_then(|symbol| self.selected_machine_id(symbol))
                            .or_else(|| self.machine_for_symbol(symbol_slot))
                        {
                            let app_id = self.intern_extent_application(
                                machine_id,
                                ScalarAppEntry::Evaluate(callee_machine),
                            )?;
                            terminal_psi::ArrayExtent::Application(app_id)
                        } else {
                            return Err(refuse(
                                machine_id,
                                Construct::Machine,
                                Unserved::Type("unresolved const-parameter array extent"),
                            ));
                        }
                    }
                }
                FixedArrayExtent::Expression {
                    expression_slot, ..
                } => {
                    let resolved_expr = self
                        .prepared
                        .expression_const_value(expression_slot)
                        .and_then(|value| match value {
                            PreparedConstValue::Uint(length) => Some(length),
                            PreparedConstValue::Int(length) => u64::try_from(length).ok(),
                            _ => None,
                        })
                        .or_else(|| {
                            let handle = self
                                .dense_index
                                .expressions
                                .handle_at(expression_slot as usize)?;
                            self.evaluate_extent_expression(
                                handle,
                                true,
                                0,
                                Some((machine_id, spec_type_args)),
                            )
                        });
                    if let Some(length) = resolved_expr {
                        terminal_psi::ArrayExtent::Literal(length)
                    } else if let Some(handle) = self
                        .dense_index
                        .expressions
                        .handle_at(expression_slot as usize)
                        && let syntax_trees::expression::ExpressionNode::Call(call) =
                            self.syntax.expressions.expression(handle)
                        && call.arguments.is_empty()
                        && let Some(callee_sym) = self
                            .resolved
                            .expression_symbol(self.dense_index, handle)
                            .or_else(|| {
                                call.callee
                                    .is_valid()
                                    .then(|| {
                                        self.resolved
                                            .expression_symbol(self.dense_index, call.callee)
                                    })
                                    .flatten()
                            })
                            .or_else(|| {
                                let target_name = call.target.as_str(self.syntax);
                                let target_src = call.target.source_span().source_id;
                                self.syntax.root_item_handles().iter().copied().find_map(
                                    |item_handle| {
                                        let syntax_trees::item::Item::Machine(machine) =
                                            self.syntax.items.item(item_handle)
                                        else {
                                            return None;
                                        };
                                        (machine.name.as_str(self.syntax) == target_name
                                            && machine.name.source_span().source_id == target_src)
                                            .then(|| {
                                                self.resolved
                                                    .item_symbol(self.dense_index, item_handle)
                                            })
                                            .flatten()
                                    },
                                )
                            })
                        && let Some(callee_machine) = self
                            .selected_machine_id(callee_sym)
                            .or_else(|| self.machine_for_symbol(callee_sym.raw()))
                    {
                        let target = if self
                            .prepared
                            .unbound_extent_slots
                            .contains(&expression_slot)
                        {
                            ScalarAppEntry::UnboundExtent(callee_machine)
                        } else {
                            ScalarAppEntry::Evaluate(callee_machine)
                        };
                        let app_id = self.intern_extent_application(machine_id, target)?;
                        terminal_psi::ArrayExtent::Application(app_id)
                    } else {
                        return Err(refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Type("array extent missing or symbolic on side-table path"),
                        ));
                    }
                }
                _ => {
                    return Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("array extent missing or symbolic on side-table path"),
                    ));
                }
            }
        };
        let element_value = match element_reference {
            Some(reference) => self.lower_type_for_reference(
                machine_id,
                reference,
                element_type_id,
                spec_type_args,
            )?,
            None => self.lower_type(machine_id, element_type_id, spec_type_args)?,
        }
        .ok_or_else(|| {
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Type("unit element type in fixed array"),
            )
        })?;
        // Lowering a reference yields its referent. A stored array element
        // also needs the descriptor, including when T specializes to @Item.
        let stored_type = crate::side_table_lowering::declarations::substitute_generic_param_type(
            self,
            element_type_id,
            spec_type_args,
        );
        let element_value = if let Some(reference) = element_reference {
            self.stored_field_type(machine_id, reference, stored_type, element_value)?
        } else if let Some(access) = self.reference_access(stored_type) {
            let descriptor = self.intern_reference_record(
                machine_id,
                element_value,
                crate::lower::places::borrowed_access(access),
            )?;
            ValueType::record(descriptor)
        } else {
            element_value
        };
        let (element_record_id, qualification, array_multiplicity) = match element_value {
            ValueType::Scalar(scalar_type, qual) => (
                self.intern_scalar_element_record(
                    scalar_type,
                    Qualification {
                        policy: qual.policy,
                        domains: crate::body::DomainSet::EMPTY,
                    },
                ),
                Qualification {
                    policy: None,
                    domains: qual.domains,
                },
                StructuralMultiplicity::Unrestricted,
            ),
            ValueType::Record(record_id, qual, _) => {
                let elem_mult = self.element_multiplicity(record_id);
                (record_id, qual, elem_mult)
            }
            ValueType::Rigid(_) => {
                return Err(refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Type("rigid element type in fixed array"),
                ));
            }
        };
        // A runtime selector reads the declared contract of every element.
        // Preserve the predicate on the array's AllElements projection.
        let mut qualification = qualification;
        if let Some(reference) = element_reference
            && let ValueType::Record(carrier, ..) = element_value
            && let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } =
                *self.syntax.type_references.type_reference(reference)
        {
            for (ordinal, constraint) in self
                .syntax
                .type_references
                .constraints(constraints)
                .iter()
                .enumerate()
            {
                if let Some(definition) = self.constraint_definition(reference, ordinal)
                    && definition.access_policy.is_none()
                    && constraint.arguments.is_empty()
                    && (!definition.facts.is_empty() || definition.alias.is_some())
                    && let Some(domain) = super::super::access::domain_symbol(self, definition)
                        .and_then(SymbolId::new)
                {
                    let predicate = super::super::contracts::domain_predicate(
                        self,
                        machine_id,
                        definition,
                        element_value,
                    )?;
                    if predicate != semantic_vocabulary::Proposition::Truth
                        && let Some(instance) = self.structural_instance(
                            machine_id,
                            carrier,
                            domain,
                            constraint.arguments,
                            spec_type_args,
                            crate::qualifications::NominalPredicate::Condition(Box::new(predicate)),
                        )?
                        && !qualification.domains.contains(instance)
                    {
                        qualification.domains =
                            qualification.domains.with(instance).ok_or_else(|| {
                                refuse(
                                    machine_id,
                                    Construct::Machine,
                                    Unserved::Type("invalid element domain set"),
                                )
                            })?;
                    }
                }
            }
        }
        let record_id = self.intern_fixed_array_record_extent(
            element_record_id,
            qualification,
            array_extent,
            array_multiplicity,
        );
        if element_reference.is_none() && spec_type_args.is_empty() {
            self.bind_type_record(type_id, record_id);
        }
        Ok(Some(ValueType::record(record_id)))
    }

    // Owned sequences move their elements just like fixed arrays. A shared
    // view copies only its descriptor, regardless of the element type.
    pub(in super::super) fn element_multiplicity(
        &self,
        element: StructuralTypeId,
    ) -> StructuralMultiplicity {
        self.records
            .get(element)
            .map_or(StructuralMultiplicity::Affine, |record| record.multiplicity)
    }

    pub(super) fn lower_slice_type(
        &mut self,
        machine_id: MachineId,
        cache_type_id: TypeId,
        element_raw_id: u32,
        access: Option<StructuralAccess>,
        spec_type_args: &[u32],
    ) -> Checked<Option<ValueType>> {
        if spec_type_args.is_empty()
            && let Some(existing_id) = self.record_for_type(cache_type_id)
        {
            return Ok(Some(ValueType::record(existing_id)));
        }
        let element_type_id = TypeId::new(element_raw_id).ok_or_else(|| {
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Type("slice type missing element TypeId"),
            )
        })?;
        let element_value = self
            .lower_type(machine_id, element_type_id, spec_type_args)?
            .ok_or_else(|| {
                refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Type("unit element type in slice"),
                )
            })?;
        let is_plain_u8 = matches!(
            element_value,
            ValueType::Scalar(ScalarType::Integer(int_type), qual)
                if qual.is_none()
                    && int_type.sign() == IntegerSign::Unsigned
                    && int_type.bits() == Some(8)
        );
        if is_plain_u8 && access == Some(StructuralAccess::SharedBorrow) {
            let record_id = if let Some(shared_id) = self.shared_byte_view_record {
                shared_id
            } else {
                let id = self.push_derived_record(
                    RecordType {
                        declaration_identity: crate::body::RecordIdentity::Structural,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        cleanup: None,
                        identity: "str".to_owned(),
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
            if spec_type_args.is_empty() {
                self.bind_type_record(cache_type_id, record_id);
            }
            return Ok(Some(ValueType::record(record_id)));
        }
        let shape = if is_plain_u8 {
            StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access })
        } else {
            let (element_record_id, qualification) = match element_value {
                ValueType::Scalar(scalar_type, qual) => (
                    self.intern_scalar_element_record(scalar_type, qual),
                    Qualification::NONE,
                ),
                ValueType::Record(record_id, qual, _) => (record_id, qual),
                ValueType::Rigid(_) => {
                    return Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("rigid element type in slice"),
                    ));
                }
            };
            StorageShape::ElementView {
                element: element_record_id,
                qualification,
                access,
            }
        };
        let multiplicity = match (access, &shape) {
            (Some(StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow), _) => {
                StructuralMultiplicity::Affine
            }
            (None, StorageShape::ElementView { element, .. }) => {
                self.element_multiplicity(*element)
            }
            _ => StructuralMultiplicity::Unrestricted,
        };
        let existing_id = DerivedRecordKey::from_shape_and_multiplicity(&shape, multiplicity)
            .and_then(|key| self.derived_records.get(key));
        if let Some(existing_id) = existing_id {
            if spec_type_args.is_empty() {
                self.bind_type_record(cache_type_id, existing_id);
            }
            return Ok(Some(ValueType::record(existing_id)));
        }
        let identity = match &shape {
            StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access }) => {
                format!("slice#bytes#{access:?}#{multiplicity:?}")
            }
            StorageShape::ElementView {
                element,
                qualification,
                access,
            } => format!(
                "slice#elem#{}{}#{access:?}#{multiplicity:?}",
                element.get(),
                self.qualification_identity_suffix(*qualification),
            ),
            _ => format!("slice#{}#{}", cache_type_id.raw(), self.records.len() + 1),
        };
        let record_id = self.push_derived_record(
            RecordType {
                declaration_identity: crate::body::RecordIdentity::Structural,
                multiplicity,
                cleanup: None,
                identity,
                shape,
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
        if spec_type_args.is_empty() {
            self.bind_type_record(cache_type_id, record_id);
        }
        Ok(Some(ValueType::record(record_id)))
    }

    // LayoutStorage<Value, Policy> preserves the ownership of Value. Keep
    // the application's own identity and obtain permissions from its value.
    pub(super) fn layout_storage_multiplicity(
        &mut self,
        machine: MachineId,
        arguments: &[u32],
        spec_type_args: &[u32],
    ) -> Checked<StructuralMultiplicity> {
        let unknown = || {
            refuse(
                machine,
                Construct::Machine,
                Unserved::Type("layout storage without a concrete value type"),
            )
        };
        let &[value, _policy] = arguments else {
            return Err(unknown());
        };
        let value = TypeId::new(value).ok_or_else(unknown)?;
        // Ordinary reference lowering returns the referent for a borrowed
        // parameter. Here the stored value is the permission itself.
        if let Some(access) = self.reference_access(value) {
            return Ok(match access {
                language_core::ReferenceAccess::Shared => StructuralMultiplicity::Unrestricted,
                language_core::ReferenceAccess::Mutable
                | language_core::ReferenceAccess::WriteOnly => StructuralMultiplicity::Affine,
            });
        }
        match self.lower_type(machine, value, spec_type_args)? {
            Some(ValueType::Scalar(..)) => Ok(StructuralMultiplicity::Unrestricted),
            Some(ValueType::Record(record, ..)) => self
                .records
                .get(record)
                .map(|declaration| declaration.multiplicity)
                .ok_or_else(unknown),
            Some(ValueType::Rigid(_)) | None => Err(unknown()),
        }
    }
}
