// Qualified scalar/generic record synthesis and resident generic scalar application registration.

use super::super::*;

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
            .find(|(_, row)| row.identity.as_ref() == qualified_identity.as_str())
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
                ScalarType::BooleanBits(width) => semantic_vocabulary::ScalarTerm::BooleanField {
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    root: root_place,
                    path,
                    width,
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
                    .iter()
                    .cloned()
                    .map(|mut case| {
                        let old_case_id = case.id;
                        let new_case_id = self.allocate_case_id();
                        case.id = new_case_id;
                        id_map.insert_case(old_case_id, new_case_id);
                        crate::body::expressions::mutate_arc_slice(&mut case.fields, |fields| {
                            for field in fields {
                                let old_field_id = field.id;
                                let new_field_id = self.allocate_field_id();
                                field.id = new_field_id;
                                id_map.insert_field(old_field_id, new_field_id);
                                if field.value_type == plain {
                                    field.value_type = qualified;
                                }
                            }
                        });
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
                        for field in case.fields.iter() {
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
                StorageShape::Sum(std::sync::Arc::from(new_cases))
            }
            StorageShape::Record(fields) => {
                let new_fields: Vec<crate::body::RecordField> = fields
                    .iter()
                    .cloned()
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
                StorageShape::Record(std::sync::Arc::from(new_fields))
            }
            other => other,
        };
        let mut requires = base.requires.to_vec();
        for clause in &mut requires {
            id_map.rebind_proposition(clause);
        }
        requires.extend(extra_requires);
        let id = self.records.push(RecordType {
            identity: std::sync::Arc::from(qualified_identity),
            shape,
            requires: std::sync::Arc::from(requires),
            ..base
        });
        let meta = self
            .record_metadata
            .get(base_id)
            .cloned()
            .unwrap_or_default();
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
            && let Some(param_index) = lookup_in(self.syntax.items.type_parameters(span))
        {
            param_index
        } else {
            let sig_handle = self.boundary_method?;
            let mut found = None;
            let mut offset = 0usize;
            if let Some(trait_def) = self.trait_for_state_signature(sig_handle).and_then(|item| {
                match self.syntax.items.item(item) {
                    Item::Trait(trait_def) => Some(trait_def),
                    _ => None,
                }
            }) {
                let trait_parameters = self.syntax.items.type_parameters(trait_def.type_parameters);
                if let Some(param_index) = lookup_in(trait_parameters) {
                    found = Some(param_index);
                }
                offset = trait_parameters.len();
            }
            if found.is_none() {
                let state_signature = self.syntax.items.state_signature(sig_handle);
                let method_parameters = self
                    .syntax
                    .items
                    .type_parameters(state_signature.type_parameters);
                if let Some(param_index) = lookup_in(method_parameters) {
                    found = Some(offset + param_index);
                }
            }
            found?
        };
        let argument_ref = *self.active_spec_type_arg_refs.get(tp_index)?;
        (argument_ref.is_valid() && argument_ref != handle).then_some((tp_index, argument_ref))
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
                let mut argument_refs = Vec::new();
                if let Some(app) = &selection.application {
                    argument_refs.extend(app.arguments.iter().map(|arg| arg.type_reference));
                    if app.member.is_valid()
                        && let Some(member) = self.syntax.expressions.static_member(app.member)
                        && let Some(member_app) = &member.application
                    {
                        argument_refs
                            .extend(member_app.arguments.iter().map(|arg| arg.type_reference));
                    }
                }
                (!argument_refs.is_empty()).then_some(argument_refs)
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

    pub(super) fn type_reference_has_constrained_descendant_depth(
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
        let matches_parameter = |symbol: SymbolId| {
            machine_tparams.iter().any(|parameter| {
                self.resolved.parameter_symbol(parameter.name.source_span()) == Some(symbol)
            })
        };
        match self.syntax.type_references.type_reference(handle) {
            syntax_trees::types::TypeReferenceNode::Named(_) => self
                .resolved
                .type_symbol(self.dense_index, handle)
                .is_some_and(matches_parameter),
            syntax_trees::types::TypeReferenceNode::ConstExpression(expr) => self
                .resolved
                .expression_symbol(self.dense_index, *expr)
                .is_some_and(matches_parameter),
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

    pub(in crate::side_table_lowering::context) fn value_type_qualification_key(
        &self,
        value_type: ValueType,
    ) -> String {
        match value_type {
            ValueType::Record(record_id, qualification, _) => {
                let mut key = format!("r{record_id:?}");
                if !qualification.domains.is_empty() {
                    key.push('[');
                    for (domain_index, domain) in qualification.domains.members().enumerate() {
                        if domain_index > 0 {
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

    pub(in crate::side_table_lowering::context) fn qualify_generic_data_record(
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
        for (arg_index, (&arg_ref, &raw_arg)) in
            arg_refs.iter().zip(instance_args.iter()).enumerate()
        {
            let is_type_param = def_tparams.get(arg_index).is_none_or(|param| {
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
                for (case_idx, mut case) in cases.iter().cloned().enumerate() {
                    let payload_refs: Vec<(&str, TypeReferenceHandle)> = variant_members
                        .get(case_idx)
                        .map(|variant| {
                            self.syntax
                                .items
                                .data_payload_fields(variant.payload)
                                .iter()
                                .map(|field| (field.name.as_str(self.syntax), field.type_reference))
                                .collect()
                        })
                        .unwrap_or_default();
                    let mut case_fields = case.fields.to_vec();
                    let mut case_fields_changed = false;
                    for (field_idx, field) in case_fields.iter_mut().enumerate() {
                        if let Some(&(_, type_ref)) = payload_refs
                            .iter()
                            .find(|&&(name, _)| name == field.identity.as_ref())
                        {
                            if let Some(tp_idx) = param_index_for_type_ref(type_ref)
                                && let Some(Some(qual_ty)) = lowered_args.get(tp_idx)
                                && *qual_ty != field.value_type
                            {
                                field.value_type = *qual_ty;
                                changed = true;
                                case_fields_changed = true;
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
                                    case_fields_changed = true;
                                    changed_keys.push((
                                        def_tparams.len() + case_idx * 1024 + field_idx,
                                        qual_ty,
                                    ));
                                }
                            }
                        }
                    }
                    if case_fields_changed {
                        case.fields = std::sync::Arc::from(case_fields);
                    }
                    new_cases.push(case);
                }
                StorageShape::Sum(std::sync::Arc::from(new_cases))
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
                for (field_idx, mut field) in fields.iter().cloned().enumerate() {
                    if let Some(&(_, type_ref)) = field_refs
                        .iter()
                        .find(|&&(name, _)| name == field.identity.as_ref())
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
                StorageShape::Record(std::sync::Arc::from(new_fields))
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
            (StorageShape::Record(left_fields), StorageShape::Record(right_fields)) => {
                left_fields.len() == right_fields.len()
                    && left_fields.iter().zip(right_fields.iter()).all(
                        |(left_field, right_field)| {
                            left_field.identity == right_field.identity
                                && left_field.value_type == right_field.value_type
                        },
                    )
            }
            (StorageShape::Sum(left_variants), StorageShape::Sum(right_variants)) => {
                left_variants.len() == right_variants.len()
                    && left_variants
                        .iter()
                        .zip(right_variants.iter())
                        .all(|(ca, cb)| {
                            ca.identity == cb.identity
                                && ca.fields.len() == cb.fields.len()
                                && ca.fields.iter().zip(cb.fields.iter()).all(
                                    |(left_field, right_field)| {
                                        left_field.identity == right_field.identity
                                            && left_field.value_type == right_field.value_type
                                    },
                                )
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
        changed_keys.sort_by_key(|(arg_index, _)| *arg_index);
        changed_keys.dedup();
        let suffix: Vec<String> = changed_keys
            .iter()
            .map(|(arg_index, ty)| {
                format!("{arg_index}={}", self.value_type_qualification_key(*ty))
            })
            .collect();
        let qualified_identity = format!("{}[qual:{}]", base.identity, suffix.join(","));
        if let Some((existing_id, _)) = self
            .records
            .iter()
            .find(|(_, row)| row.identity.as_ref() == qualified_identity.as_str())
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
                    ScalarType::BooleanBits(width) => {
                        semantic_vocabulary::ScalarTerm::BooleanField {
                            version: semantic_vocabulary::ContentPlaceVersion::Current,
                            root: root_place,
                            path,
                            width,
                        }
                    }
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
                    .iter()
                    .cloned()
                    .map(|mut case| {
                        let old_case_id = case.id;
                        let new_case_id = self.allocate_case_id();
                        case.id = new_case_id;
                        id_map.insert_case(old_case_id, new_case_id);
                        crate::body::expressions::mutate_arc_slice(&mut case.fields, |fields| {
                            for field in fields {
                                let old_field_id = field.id;
                                let new_field_id = self.allocate_field_id();
                                field.id = new_field_id;
                                id_map.insert_field(old_field_id, new_field_id);
                            }
                        });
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
                    for field in case.fields.iter() {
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
                StorageShape::Sum(std::sync::Arc::from(new_cases))
            }
            StorageShape::Record(fields) => {
                let new_fields: Vec<crate::body::RecordField> = fields
                    .iter()
                    .cloned()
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
                StorageShape::Record(std::sync::Arc::from(new_fields))
            }
            other => other,
        };
        let mut erased = base.erased;
        crate::body::expressions::mutate_arc_slice(&mut erased, |fields| {
            for erased_field in fields {
                let old_field_id = erased_field.id;
                let new_field_id = self.allocate_field_id();
                erased_field.id = new_field_id;
                id_map.insert_field(old_field_id, new_field_id);
            }
        });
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
            (
                StorageShape::Opaque
                | StorageShape::BorrowingOpaque { .. }
                | StorageShape::TypeParameter(..)
                | StorageShape::Record(..)
                | StorageShape::Sum(..)
                | StorageShape::ByteSequence(..)
                | StorageShape::Reference { .. }
                | StorageShape::ElementView { .. }
                | StorageShape::FixedArray { .. }
                | StorageShape::AtomicCell(..)
                | StorageShape::PrimitiveScalar { .. },
                StorageShape::Opaque
                | StorageShape::BorrowingOpaque { .. }
                | StorageShape::TypeParameter(..)
                | StorageShape::Record(..)
                | StorageShape::Sum(..)
                | StorageShape::ByteSequence(..)
                | StorageShape::Reference { .. }
                | StorageShape::ElementView { .. }
                | StorageShape::FixedArray { .. }
                | StorageShape::AtomicCell(..)
                | StorageShape::PrimitiveScalar { .. },
            ) => {}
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
                (
                    StorageShape::Opaque
                    | StorageShape::BorrowingOpaque { .. }
                    | StorageShape::TypeParameter(..)
                    | StorageShape::Record(..)
                    | StorageShape::Sum(..)
                    | StorageShape::ByteSequence(..)
                    | StorageShape::Reference { .. }
                    | StorageShape::ElementView { .. }
                    | StorageShape::FixedArray { .. }
                    | StorageShape::AtomicCell(..)
                    | StorageShape::PrimitiveScalar { .. },
                    StorageShape::Opaque
                    | StorageShape::BorrowingOpaque { .. }
                    | StorageShape::TypeParameter(..)
                    | StorageShape::Record(..)
                    | StorageShape::Sum(..)
                    | StorageShape::ByteSequence(..)
                    | StorageShape::Reference { .. }
                    | StorageShape::ElementView { .. }
                    | StorageShape::FixedArray { .. }
                    | StorageShape::AtomicCell(..)
                    | StorageShape::PrimitiveScalar { .. },
                ) => {}
            }
        }
        let mut requires = base.requires.to_vec();
        for clause in &mut requires {
            id_map.rebind_proposition(clause);
        }
        requires.extend(extra_requires);
        let id = self.records.push(RecordType {
            identity: std::sync::Arc::from(qualified_identity),
            shape,
            requires: std::sync::Arc::from(requires),
            erased,
            ..base
        });
        if let Some(old_erased_structural) =
            self.erased_structural_fields.get(base_id.get()).cloned()
        {
            let remapped = old_erased_structural
                .iter()
                .map(|&field_id| id_map.field(field_id))
                .collect();
            self.erased_structural_fields.insert(id.get(), remapped);
        }
        let meta = self
            .record_metadata
            .get(base_id)
            .cloned()
            .unwrap_or_default();
        self.record_metadata.push(meta);
        self.qualified_record_bases.push((base_id, id));
        Ok(id)
    }

    pub(in crate::side_table_lowering::context) fn atomic_record(
        &mut self,
        machine_id: MachineId,
        scalar: ScalarType,
        qualification: Qualification,
    ) -> Checked<StructuralTypeId> {
        let Some(cell) = semantic_vocabulary::AtomicCellType::from_scalar(scalar) else {
            return Err(
                Unserved::Type("Atomic<T> scalar carrier is not atomic-supported")
                    .at_machine(machine_id),
            );
        };
        if cell.is_compare_exchange_only() && !qualification.is_none() {
            return Err(
                Unserved::Type("Atomic<u128> cannot carry domain qualifications")
                    .at_machine(machine_id),
            );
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
            self.push_derived_record(RecordType::structural(
                std::sync::Arc::from(identity),
                StructuralMultiplicity::Affine,
                shape,
            ))
        };
        Ok(record_id)
    }

    pub(in crate::side_table_lowering) fn literal_arguments(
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
    pub(in crate::side_table_lowering) fn preregister_resident_generic_scalar_applications(
        &mut self,
        machine_id: MachineId,
    ) {
        let (generic_candidates, data_field_candidates, mutable_candidates) =
            self.collect_resident_generic_scalar_candidates(0, 0, 0);
        for (scalar, argument_ref) in generic_candidates
            .into_iter()
            .chain(data_field_candidates)
            .chain(mutable_candidates)
        {
            let _ = self.resident_qualification(machine_id, scalar, argument_ref, &[]);
        }
    }

    pub(in crate::side_table_lowering) fn collect_resident_generic_scalar_candidates(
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
        let mut mutable_refs = Vec::new();
        let type_ref_dense = &self.dense_index.type_references;
        for index in start_type_ref..type_ref_dense.len() {
            let Some(handle) = type_ref_dense.handle_at(index) else {
                continue;
            };
            match self.syntax.type_references.type_reference(handle) {
                syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } => {
                    for &arg_ref in self
                        .syntax
                        .type_references
                        .type_reference_handles(*arguments)
                    {
                        let syntax_trees::types::TypeReferenceNode::Constrained {
                            constraints, ..
                        } = *self.syntax.type_references.type_reference(arg_ref)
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
                                                self.literal_arguments(constraint.arguments)
                                                    .is_some()
                                            })
                                })
                        });
                        if concrete_scalar_domain {
                            generic_candidates.push((scalar, arg_ref));
                        }
                    }
                }
                syntax_trees::types::TypeReferenceNode::Reference {
                    access, referee, ..
                } => {
                    if matches!(
                        access,
                        language_core::ReferenceAccess::Mutable
                            | language_core::ReferenceAccess::WriteOnly
                    ) {
                        mutable_refs.push(*referee);
                    }
                }
                syntax_trees::types::TypeReferenceNode::FixedArray { element_type, .. }
                | syntax_trees::types::TypeReferenceNode::Slice { element_type } => {
                    mutable_refs.push(*element_type);
                }
                syntax_trees::types::TypeReferenceNode::Constrained { .. }
                | syntax_trees::types::TypeReferenceNode::StaticSelection(_)
                | syntax_trees::types::TypeReferenceNode::ConstructorCarrier(_)
                | syntax_trees::types::TypeReferenceNode::Callable { .. }
                | syntax_trees::types::TypeReferenceNode::ConstExpression(_)
                | syntax_trees::types::TypeReferenceNode::Named(_)
                | syntax_trees::types::TypeReferenceNode::SomeOpening(_)
                | syntax_trees::types::TypeReferenceNode::Unit => {}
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
                        syntax_trees::item::DataMember::Retired { .. } => {}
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
        let mut stmt_worklist: Vec<syntax_trees::statement::StatementHandle> = Vec::new();
        for &item_handle in &self.syntax.root_item_handles()[start_root_item..] {
            if let Item::Machine(machine) = self.syntax.items.item(item_handle) {
                for &state_handle in self.syntax.items.state_handles(machine.states) {
                    let state = self.syntax.items.state(state_handle);
                    stmt_worklist.extend_from_slice(self.syntax.items.statements(state.statements));
                }
            }
        }
        let expression_dense = &self.dense_index.expressions;
        for index in start_expression..expression_dense.len() {
            let Some(handle) = expression_dense.handle_at(index) else {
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
                        let Some(symbol) =
                            crate::side_table_lowering::access::domain_symbol(self, definition)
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

    pub(in crate::side_table_lowering) fn resident_qualification(
        &mut self,
        machine: MachineId,
        scalar: ScalarType,
        resident: TypeReferenceHandle,
        spec_type_arguments: &[u32],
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
        let unsupported =
            || Unserved::Type("unresolved atomic resident domain application").at_machine(machine);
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
            let symbol = crate::side_table_lowering::access::domain_symbol(self, definition)
                .ok_or_else(unsupported)?;
            if definition.access_policy.is_some()
                || definition.alias.is_some()
                || !self.domain_target_matches_scalar(definition, symbol, scalar)
            {
                return Err(unsupported());
            }
            // A predicate-free marker (or refinement chain), including const-indexed
            // domains such as `Quantity<Units::KILOMETER>`, has identity but no entry
            // clauses. Use the same checked declarations and carrier as an explicit cast.
            if self.is_predicate_free_scalar_refinement(machine, definition)? {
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
            let arguments = self
                .literal_arguments(constraint.arguments)
                .ok_or_else(unsupported)?;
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
                    crate::side_table_lowering::contracts::domain_width_param_name(
                        self, definition,
                    );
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
                    crate::side_table_lowering::contracts::domain_width_const_binding(
                        self, definition, scalar,
                    )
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
                        std::sync::Arc::from(parameter.name.as_str(self.syntax)),
                        term,
                        ScalarType::Integer(integer),
                    ));
                }
                let clauses = crate::side_table_lowering::contracts::lower_domain_entry_clauses(
                    self,
                    machine,
                    spec_type_arguments,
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
                        name: std::sync::Arc::from(name),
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
}
