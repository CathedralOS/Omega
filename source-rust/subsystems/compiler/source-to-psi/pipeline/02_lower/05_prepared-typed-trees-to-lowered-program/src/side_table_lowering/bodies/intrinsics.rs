// Support for `bodies`: lowers reflection field visits, activation claims,
// native borrows, storage-location queries, atomic operations, and integer
// bounds/carrier queries.

use super::*;

impl<'a, 'ctx> BodyLowerer<'a, 'ctx> {
    pub(super) fn reflection_info_type(
        &mut self,
        intrinsic: symbol_resolved_trees::side_table::IntrinsicDeclaration,
        call_expression: ExpressionHandle,
    ) -> Checked<ValueType> {
        let missing = || {
            refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Call("reflection description definition not found"),
            )
        };
        let caller_is_build = call_expression.is_valid()
            && self.context.resolved.build_sources.contains(
                &self
                    .context
                    .syntax
                    .expressions
                    .source_span(call_expression)
                    .source_id,
            );
        let primitive_source = self
            .context
            .effective_expression_symbol(self.active_spec, call_expression)
            .and_then(|symbol| self.context.item_for_symbol(symbol.raw()))
            .and_then(|item| match self.context.syntax.items.item(item) {
                syntax_trees::item::Item::Machine(machine) => {
                    Some(machine.name.source_span().source_id)
                }
                _ => None,
            });
        let mut candidates: Vec<(
            u32,
            syntax_trees::declarations::ItemHandle,
            source_text::SourceId,
        )> = self
            .context
            .resolved
            .intrinsics
            .iter()
            .filter_map(|&(symbol, kind)| {
                if kind != intrinsic {
                    return None;
                }
                let item = self.context.item_for_symbol(symbol.raw())?;
                let syntax_trees::item::Item::Data(definition) =
                    self.context.syntax.items.item(item)
                else {
                    return None;
                };
                let def_source = definition.name.source_span().source_id;
                if self.context.resolved.build_sources.contains(&def_source) != caller_is_build {
                    return None;
                }
                Some((symbol.raw(), item, def_source))
            })
            .collect();
        if candidates.len() > 1
            && let Some(target_source) = primitive_source
        {
            candidates.retain(|&(_, _, def_source)| def_source == target_source);
        }
        if candidates.len() != 1 {
            return Err(missing());
        }
        let (field_info_symbol, field_info_item, _) = candidates[0];
        let syntax_trees::item::Item::Data(field_info_def) =
            self.context.syntax.items.item(field_info_item)
        else {
            return Err(missing());
        };
        let field_info_record_id = match self.context.record_for_symbol(field_info_symbol) {
            Some(existing) => existing,
            None => self.context.materialize_data_record(
                self.machine_id,
                field_info_symbol,
                field_info_def,
                &[],
                &[],
                None,
            )?,
        };
        Ok(ValueType::record(field_info_record_id))
    }

    pub(super) fn try_lower_reflect_field_query(
        &mut self,
        callee_machine_id: MachineId,
        expr_handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let reflect_primitive: Option<(String, source_text::SourceId)> = self
            .context
            .machine_plans
            .iter()
            .find(|plan| plan.machine_id == callee_machine_id)
            .and_then(|plan| match plan.source {
                MachineSource::Item(item) => Some(item),
                _ => None,
            })
            .and_then(|item| {
                let syntax_trees::item::Item::Machine(decl) = self.context.syntax.items.item(item)
                else {
                    return None;
                };
                let primitive_name = decl.name.as_str(self.context.syntax);
                if !matches!(primitive_name, "field" | "callable" | "parameter") {
                    return None;
                }
                let callee_source = decl.name.source_span().source_id;
                let is_reflect_module = self.context.syntax.root_items().any(|root| {
                    matches!(
                        root,
                        syntax_trees::item::Item::Data(def)
                            if def.name.source_span().source_id == callee_source
                                && def.name.as_str(self.context.syntax) == "TypeSchema"
                    )
                });
                is_reflect_module.then(|| (primitive_name.to_owned(), callee_source))
            });
        let Some((primitive_name, reflect_source_id)) = reflect_primitive else {
            return Ok(None);
        };
        if primitive_name == "callable" {
            return self
                .lower_reflect_callable_query(
                    reflect_source_id,
                    expr_handle,
                    call,
                    result_type,
                    source,
                )
                .map(Some);
        }
        if primitive_name == "parameter" {
            return self
                .lower_reflect_parameter_query(
                    reflect_source_id,
                    expr_handle,
                    call,
                    result_type,
                    source,
                )
                .map(Some);
        }

        let arg_handles = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        let &[operand] = arg_handles else {
            return Err(crate::reject(
                self.machine_id,
                source,
                "reflection field query requires one selector argument",
            ));
        };
        let syntax = self.context.syntax;
        let ExpressionNode::Name {
            members,
            application,
        } = syntax.expressions.expression(operand)
        else {
            return Err(crate::reject(
                self.machine_id,
                source,
                "reflection field selector must name a declaration member",
            ));
        };
        let base_segments: Vec<&str> = syntax
            .expressions
            .identifier_path_members(*members)
            .iter()
            .map(|ident| ident.as_str(syntax))
            .collect();
        let mut trailing_segments: Vec<&str> = Vec::new();
        if let Some(app) = application {
            let mut next_member = app.member;
            while let Some(arg) = syntax.expressions.static_member(next_member) {
                for ident in arg.path.iter() {
                    trailing_segments.push(ident.as_str(syntax));
                }
                next_member = arg
                    .application
                    .as_ref()
                    .map_or(Handle::default(), |nested| nested.member);
            }
        }

        let caller_source_id = syntax.expressions.source_span(expr_handle).source_id;
        let find_data_by_name = |name: &str| -> Option<syntax_trees::item::DataDefinition> {
            let mut local_match = None;
            let mut any_match = None;
            for item in syntax.root_items() {
                if let syntax_trees::item::Item::Data(def) = item
                    && def.name.as_str(syntax) == name
                {
                    if def.name.source_span().source_id == caller_source_id {
                        local_match = Some(def.clone());
                        break;
                    }
                    if any_match.is_none() {
                        any_match = Some(def.clone());
                    }
                }
            }
            local_match.or(any_match)
        };

        let (owner_def, member_tail): (syntax_trees::item::DataDefinition, Vec<String>) =
            if !trailing_segments.is_empty() {
                let owner_name = base_segments.last().copied().ok_or_else(|| {
                    crate::reject(
                        self.machine_id,
                        source,
                        "reflection field selector is missing an owner type",
                    )
                })?;
                let def = self
                    .context
                    .effective_expression_symbol(self.active_spec, operand)
                    .and_then(|sym| self.context.item_for_symbol(sym.raw()))
                    .and_then(|item| match syntax.items.item(item) {
                        syntax_trees::item::Item::Data(def) => Some(def.clone()),
                        _ => None,
                    })
                    .or_else(|| find_data_by_name(owner_name))
                    .ok_or_else(|| {
                        crate::reject(
                            self.machine_id,
                            source,
                            format!("reflection field selector owner `{owner_name}` not found"),
                        )
                    })?;
                (
                    def,
                    trailing_segments.into_iter().map(str::to_owned).collect(),
                )
            } else if base_segments.len() >= 2 {
                // Unapplied path: e.g. `Owner::field`, `|alias|::Owner::field`, or `Owner::Case::field`.
                let mut found = None;
                for split in (1..base_segments.len()).rev() {
                    let candidate_name = base_segments[split - 1];
                    if let Some(def) = find_data_by_name(candidate_name) {
                        let tail = base_segments[split..]
                            .iter()
                            .map(|segment| (*segment).to_owned())
                            .collect();
                        found = Some((def, tail));
                        break;
                    }
                }
                found.ok_or_else(|| {
                    crate::reject(
                        self.machine_id,
                        source,
                        format!(
                            "reflection field selector `{}` owner not found",
                            base_segments.join("::")
                        ),
                    )
                })?
            } else {
                return Err(crate::reject(
                    self.machine_id,
                    source,
                    "reflection field selector must name a field or case payload",
                ));
            };

        let owner_name = owner_def.name.as_str(syntax).to_owned();
        let (
            member_name,
            case_identity,
            member_identity,
            decl_pos,
            stable_number,
            is_erased,
            qualified_type,
        ) = match member_tail.as_slice() {
            [field_name] => {
                let mut matched = None;
                let mut decl_pos = 0usize;
                for member in syntax.items.data_members(owner_def.members) {
                    let syntax_trees::item::DataMember::Field(field) = member else {
                        continue;
                    };
                    if field.name.as_str(syntax) == field_name {
                        matched = Some((
                            decl_pos,
                            field.identity,
                            field.relevance == language_core::BindingRelevance::Erased,
                            self.context
                                .format_schema_type_reference(field.type_reference),
                        ));
                        break;
                    }
                    decl_pos += 1;
                }
                let Some((decl_pos, stable_number, is_erased, qualified_type)) = matched else {
                    return Err(crate::reject(
                        self.machine_id,
                        source,
                        format!("`{owner_name}` has no member `{field_name}`"),
                    ));
                };
                (
                    field_name.clone(),
                    String::new(),
                    format!("{owner_name}.{field_name}"),
                    decl_pos,
                    stable_number,
                    is_erased,
                    qualified_type,
                )
            }
            [case_name, field_name] => {
                let mut matched_case = None;
                for member in syntax.items.data_members(owner_def.members) {
                    let syntax_trees::item::DataMember::Variant(variant) = member else {
                        continue;
                    };
                    if variant.name.as_str(syntax) == case_name {
                        matched_case = Some(variant.payload);
                        break;
                    }
                }
                let Some(payload_span) = matched_case else {
                    return Err(crate::reject(
                        self.machine_id,
                        source,
                        format!("`{owner_name}` has no case `{case_name}`"),
                    ));
                };
                let mut matched_field = None;
                for (decl_pos, field) in syntax
                    .items
                    .data_payload_fields(payload_span)
                    .iter()
                    .enumerate()
                {
                    if field.name.as_str(syntax) == field_name {
                        matched_field = Some((
                            decl_pos,
                            field.identity,
                            field.relevance == language_core::BindingRelevance::Erased,
                            self.context
                                .format_schema_type_reference(field.type_reference),
                        ));
                        break;
                    }
                }
                let Some((decl_pos, stable_number, is_erased, qualified_type)) = matched_field
                else {
                    return Err(crate::reject(
                        self.machine_id,
                        source,
                        format!("`{owner_name}` case `{case_name}` has no member `{field_name}`"),
                    ));
                };
                let case_id = format!("{owner_name}::{case_name}");
                (
                    field_name.clone(),
                    case_id.clone(),
                    format!("{case_id}.{field_name}"),
                    decl_pos,
                    stable_number,
                    is_erased,
                    qualified_type,
                )
            }
            _ => {
                return Err(crate::reject(
                    self.machine_id,
                    source,
                    "reflection field selector must name a record field or sum case payload",
                ));
            }
        };

        let field_info_ty = match result_type {
            Some(ty @ ValueType::Record(..)) => ty,
            _ => self.reflection_info_type(
                symbol_resolved_trees::side_table::IntrinsicDeclaration::FieldInfo,
                expr_handle,
            )?,
        };
        let str_ty = self
            .context
            .lower_type(self.machine_id, TypeId::STR, &[])?
            .ok_or_else(|| {
                refuse(
                    self.machine_id,
                    Construct::Machine,
                    Unserved::Type("reflection byte slice type unavailable"),
                )
            })?;
        let field_info_expr = active_visitation::Description {
            owner: &owner_name,
            name: &member_name,
            identity: &member_identity,
            position: decl_pos,
            number: stable_number,
            bytes: str_ty,
            source,
        }
        .record(
            field_info_ty,
            Some((&case_identity, &qualified_type, is_erased)),
        );
        Ok(Some(field_info_expr))
    }

    fn reflection_data_type_in_source(
        &mut self,
        reflect_source_id: source_text::SourceId,
        data_name: &str,
        result_type: Option<ValueType>,
    ) -> Checked<ValueType> {
        if let Some(ty @ ValueType::Record(..)) = result_type {
            return Ok(ty);
        }
        let target = self
            .context
            .syntax
            .roots
            .items
            .iter()
            .copied()
            .find_map(|item_handle| {
                let syntax_trees::item::Item::Data(def) =
                    self.context.syntax.items.item(item_handle)
                else {
                    return None;
                };
                if def.name.source_span().source_id == reflect_source_id
                    && def.name.as_str(self.context.syntax) == data_name
                {
                    let sym = self
                        .context
                        .resolved
                        .item_symbol(self.context.dense_index, item_handle)?;
                    Some((sym.raw(), def.clone()))
                } else {
                    None
                }
            })
            .ok_or_else(|| {
                refuse(
                    self.machine_id,
                    Construct::Machine,
                    Unserved::Call("reflection description definition not found"),
                )
            })?;
        let record_id = match self.context.record_for_symbol(target.0) {
            Some(existing) => existing,
            None => self.context.materialize_data_record(
                self.machine_id,
                target.0,
                &target.1,
                &[],
                &[],
                None,
            )?,
        };
        Ok(ValueType::record(record_id))
    }

    fn collect_trait_requirements(
        &self,
        caller_source_id: source_text::SourceId,
        trait_name: &str,
        req_name: &str,
        boundary_only: bool,
    ) -> Option<Vec<(String, syntax_trees::item::StateSignatureHandle)>> {
        let syntax = self.context.syntax;
        let find_trait = |name: &str| -> Option<syntax_trees::declarations::ItemHandle> {
            let mut local = None;
            let mut any = None;
            for &item_handle in &syntax.roots.items {
                if let syntax_trees::item::Item::Trait(def) = syntax.items.item(item_handle)
                    && def.name.as_str(syntax) == name
                {
                    if def.name.source_span().source_id == caller_source_id {
                        local = Some(item_handle);
                        break;
                    }
                    if any.is_none() {
                        any = Some(item_handle);
                    }
                }
            }
            local.or(any)
        };
        let root_handle = find_trait(trait_name)?;
        if boundary_only {
            let syntax_trees::item::Item::Trait(root_def) = syntax.items.item(root_handle) else {
                return None;
            };
            if !root_def.is_boundary {
                return None;
            }
        }
        let mut visited: Vec<syntax_trees::declarations::ItemHandle> = Vec::new();
        let mut worklist = vec![root_handle];
        let mut found: Vec<(String, syntax_trees::item::StateSignatureHandle)> = Vec::new();
        while let Some(current) = worklist.pop() {
            if visited.contains(&current) {
                continue;
            }
            visited.push(current);
            let syntax_trees::item::Item::Trait(def) = syntax.items.item(current) else {
                continue;
            };
            let owner_name = def.name.as_str(syntax).to_owned();
            for &sig_handle in syntax.items.state_signatures(def.machines) {
                let sig = syntax.items.state_signature(sig_handle);
                if sig.name.as_str(syntax) == req_name {
                    found.push((owner_name.clone(), sig_handle));
                }
            }
            let parents = syntax.type_references.type_reference_handles(def.parents);
            for parent_ref in parents.iter().copied().chain(def.refines) {
                let parent_name = match syntax.type_references.type_reference(parent_ref) {
                    syntax_trees::types::TypeReferenceNode::Named(ident) => {
                        Some(ident.as_str(syntax))
                    }
                    syntax_trees::types::TypeReferenceNode::Generic { base_name, .. } => {
                        Some(base_name.as_str(syntax))
                    }
                    _ => None,
                };
                if let Some(parent_name) = parent_name
                    && let Some(parent_handle) = find_trait(parent_name)
                {
                    worklist.push(parent_handle);
                }
            }
        }
        Some(found)
    }

    fn lower_reflect_callable_query(
        &mut self,
        reflect_source_id: source_text::SourceId,
        expr_handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let arg_handles = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        let &[operand] = arg_handles else {
            return Err(crate::reject(
                self.machine_id,
                source,
                "reflection callable query requires one selector argument",
            ));
        };
        let syntax = self.context.syntax;
        let ExpressionNode::Name {
            members,
            application,
        } = syntax.expressions.expression(operand)
        else {
            return Err(crate::reject(
                self.machine_id,
                source,
                "reflection callable selector must name a machine or requirement",
            ));
        };
        let mut segments: Vec<String> = syntax
            .expressions
            .identifier_path_members(*members)
            .iter()
            .map(|ident| ident.as_str(syntax).to_owned())
            .collect();
        if let Some(app) = application {
            let mut next_member = app.member;
            while let Some(arg) = syntax.expressions.static_member(next_member) {
                for ident in arg.path.iter() {
                    segments.push(ident.as_str(syntax).to_owned());
                }
                next_member = arg
                    .application
                    .as_ref()
                    .map_or(Handle::default(), |nested| nested.member);
            }
        }
        let caller_source_id = syntax.expressions.source_span(expr_handle).source_id;
        let str_ty = self
            .context
            .lower_type(self.machine_id, TypeId::STR, &[])?
            .ok_or_else(|| {
                refuse(
                    self.machine_id,
                    Construct::Machine,
                    Unserved::Type("reflection byte slice type unavailable"),
                )
            })?;
        let callable_info_ty =
            self.reflection_data_type_in_source(reflect_source_id, "CallableInfo", result_type)?;
        let byte_lit = |text: String| Expression {
            call_context: None,
            kind: ExpressionKind::ByteLiteral(text.into_bytes()),
            result: Some(str_ty),
            source,
        };
        if segments.len() >= 2 {
            let trait_name = &segments[segments.len() - 2];
            let req_name = &segments[segments.len() - 1];
            if let Some(matches) =
                self.collect_trait_requirements(caller_source_id, trait_name, req_name, false)
            {
                if matches.len() != 1 {
                    return Err(crate::reject(
                        self.machine_id,
                        source,
                        "reflected callable must name one exact requirement",
                    ));
                }
                let (owner_name, _) = &matches[0];
                let decl_id = format!("{owner_name}::{req_name}");
                let callable_id = format!("{trait_name}::{req_name}");
                return Ok(Expression {
                    call_context: None,
                    kind: ExpressionKind::Case {
                        mutable_omission: None,
                        case: 1,
                        fields: vec![
                            (0, byte_lit(decl_id)),
                            (1, byte_lit(callable_id)),
                            (2, byte_lit(String::new())),
                        ],
                        erased: Vec::new(),
                    },
                    result: Some(callable_info_ty),
                    source,
                });
            }
        }
        if let Some(machine_name) = segments.last() {
            let mut machine_matches = 0usize;
            for item in syntax.root_items() {
                if let syntax_trees::item::Item::Machine(decl) = item
                    && decl.name.as_str(syntax) == machine_name
                {
                    machine_matches += 1;
                }
            }
            if machine_matches == 1 {
                let joined = segments.join("::");
                return Ok(Expression {
                    call_context: None,
                    kind: ExpressionKind::Case {
                        mutable_omission: None,
                        case: 0,
                        fields: vec![
                            (0, byte_lit(joined.clone())),
                            (1, byte_lit(joined)),
                            (2, byte_lit(String::new())),
                        ],
                        erased: Vec::new(),
                    },
                    result: Some(callable_info_ty),
                    source,
                });
            }
        }
        Err(crate::reject(
            self.machine_id,
            source,
            "reflected callable must name one exact requirement",
        ))
    }

    fn lower_reflect_parameter_query(
        &mut self,
        reflect_source_id: source_text::SourceId,
        expr_handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let reject_kind = || {
            crate::reject(
                self.machine_id,
                source,
                "a parameter query selects a boundary requirement's declared formal",
            )
        };
        let arg_handles = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        let &[operand] = arg_handles else {
            return Err(reject_kind());
        };
        let syntax = self.context.syntax;
        let ExpressionNode::Name {
            members,
            application,
        } = syntax.expressions.expression(operand)
        else {
            return Err(reject_kind());
        };
        let mut segments: Vec<String> = syntax
            .expressions
            .identifier_path_members(*members)
            .iter()
            .map(|ident| ident.as_str(syntax).to_owned())
            .collect();
        if let Some(app) = application {
            let mut next_member = app.member;
            while let Some(arg) = syntax.expressions.static_member(next_member) {
                for ident in arg.path.iter() {
                    segments.push(ident.as_str(syntax).to_owned());
                }
                next_member = arg
                    .application
                    .as_ref()
                    .map_or(Handle::default(), |nested| nested.member);
            }
        }
        if segments.len() < 3 {
            return Err(reject_kind());
        }
        let trait_name = &segments[segments.len() - 3];
        let req_name = &segments[segments.len() - 2];
        let param_name = &segments[segments.len() - 1];
        let caller_source_id = syntax.expressions.source_span(expr_handle).source_id;
        let Some(matches) =
            self.collect_trait_requirements(caller_source_id, trait_name, req_name, true)
        else {
            return Err(reject_kind());
        };
        if matches.len() != 1 {
            return Err(reject_kind());
        }
        let (owner_name, sig_handle) = &matches[0];
        let sig = syntax.items.state_signature(*sig_handle);
        let params = syntax.items.state_parameters(sig.parameters);
        let Some((decl_pos, &param_handle)) = params
            .iter()
            .enumerate()
            .find(|(_, p)| syntax.items.state_parameter(**p).name.as_str(syntax) == param_name)
        else {
            return Err(reject_kind());
        };
        let param = syntax.items.state_parameter(param_handle);
        let qualified_type = self
            .context
            .format_schema_type_reference(param.type_reference);
        let param_info_ty =
            self.reflection_data_type_in_source(reflect_source_id, "ParameterInfo", result_type)?;
        let str_ty = self
            .context
            .lower_type(self.machine_id, TypeId::STR, &[])?
            .ok_or_else(|| {
                refuse(
                    self.machine_id,
                    Construct::Machine,
                    Unserved::Type("reflection byte slice type unavailable"),
                )
            })?;
        let u64_ty = ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
        ));
        let byte_lit = |text: String| Expression {
            call_context: None,
            kind: ExpressionKind::ByteLiteral(text.into_bytes()),
            result: Some(str_ty),
            source,
        };
        let req_id = format!("{owner_name}::{req_name}");
        let req_app = format!("{trait_name}::{req_name}");
        let param_id = format!("{req_id}::{param_name}");
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::Record {
                mutable_omission: None,
                package_witnesses: Vec::new(),
                fields: vec![
                    (0, byte_lit(req_id)),
                    (1, byte_lit(req_app)),
                    (2, byte_lit(param_id)),
                    (3, byte_lit(qualified_type)),
                    (
                        4,
                        Expression {
                            call_context: None,
                            kind: ExpressionKind::Integer(IntegerValue::Unsigned(decl_pos as u128)),
                            result: Some(u64_ty),
                            source,
                        },
                    ),
                    (5, byte_lit(String::new())),
                ],
                erased: Vec::new(),
            },
            result: Some(param_info_ty),
            source,
        })
    }

    pub(super) fn try_lower_reflection_field_visit(
        &mut self,
        expr_handle: ExpressionHandle,
        out: &mut Vec<Statement>,
    ) -> Checked<bool> {
        let ExpressionNode::Call(ref call) =
            *self.context.syntax.expressions.expression(expr_handle)
        else {
            return Ok(false);
        };
        let ExpressionNode::Name {
            ref application, ..
        } = *self.context.syntax.expressions.expression(call.callee)
        else {
            return Ok(false);
        };
        use symbol_resolved_trees::side_table::IntrinsicDeclaration as Intrinsic;
        let Some(primitive) = self
            .context
            .effective_expression_symbol(self.active_spec, expr_handle)
            .and_then(|symbol| self.context.resolved.intrinsic(symbol.raw()))
        else {
            return Ok(false);
        };
        let static_args: &[syntax_trees::expression::StaticMachineArgument] =
            if !call.machine_arguments.is_empty() {
                &call.machine_arguments
            } else if let Some(app) = application.as_deref() {
                &app.arguments
            } else {
                &[]
            };
        let (include_erased, runtime_value_access) = match primitive {
            Intrinsic::InspectRecordFields => (true, None),
            Intrinsic::VisitRuntimeFields => (false, Some(language_core::ReferenceAccess::Shared)),
            Intrinsic::VisitRuntimeFieldsMut => {
                (false, Some(language_core::ReferenceAccess::Mutable))
            }
            Intrinsic::VisitActiveFields | Intrinsic::VisitActiveFieldsMut => {
                let access = if primitive == Intrinsic::VisitActiveFieldsMut {
                    language_core::ReferenceAccess::Mutable
                } else {
                    language_core::ReferenceAccess::Shared
                };
                self.lower_active_visit(expr_handle, call, static_args, access, out)?;
                return Ok(true);
            }
            _ => return Ok(false),
        };
        if static_args.len() < 2 {
            return Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Call(
                    "reflection field visitation requires <Subject, Visitor> static arguments",
                ),
            ));
        }
        let subject_arg = &static_args[0];
        let subject = self
            .context
            .resolved
            .static_argument_symbol(self.context.dense_index, subject_arg)
            .and_then(|symbol| self.context.item_for_symbol(symbol.raw()))
            .map(|item| self.context.syntax.items.item(item));
        let Some(syntax_trees::item::Item::Data(subject_def)) = subject else {
            return Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Call("reflection field visitation subject must name a record type"),
            ));
        };
        let subject_name = subject_def.name.as_str(self.context.syntax).to_owned();
        let subject_members = self.context.syntax.items.data_members(subject_def.members);
        if subject_members
            .iter()
            .any(|m| matches!(m, syntax_trees::item::DataMember::Variant(_)))
        {
            return Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Call("reflection field visitation does not accept sum types"),
            ));
        }

        let field_info_ty = self.reflection_info_type(Intrinsic::FieldInfo, expr_handle)?;
        let str_ty = self
            .context
            .lower_type(self.machine_id, TypeId::STR, &[])?
            .ok_or_else(|| {
                refuse(
                    self.machine_id,
                    Construct::Machine,
                    Unserved::Type("reflection byte slice type unavailable"),
                )
            })?;
        let visitor_symbol_id = self
            .context
            .dense_index
            .expression_slot(expr_handle)
            .and_then(|slot| self.context.typed.visitors(slot))
            .ok_or_else(|| {
                refuse(
                    self.machine_id,
                    Construct::Machine,
                    Unserved::Call("unresolved reflection visitor"),
                )
            })?
            .field_symbol;
        // Lower runtime arguments once.
        let arg_handles: Vec<ExpressionHandle> = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments)
            .to_vec();
        let source = self.origin_for_expression(expr_handle);
        let (value_place_opt, context_expr) = match runtime_value_access {
            None => {
                if arg_handles.len() != 1 {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call("inspect_record_fields requires exactly 1 runtime argument"),
                    ));
                }
                (None, self.lower_expression(arg_handles[0])?)
            }
            Some(_) => {
                if arg_handles.len() != 2 {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call("visit_runtime_fields requires exactly 2 runtime arguments"),
                    ));
                }
                let raw_val = self.lower_expression(arg_handles[0])?;
                let val_place = match raw_val.kind {
                    ExpressionKind::Borrow { place, .. } => *place,
                    _ => raw_val,
                };
                let ctx_expr = self.lower_expression(arg_handles[1])?;
                (Some(val_place), ctx_expr)
            }
        };

        // Snapshot field metadata to avoid holding immutable borrows on self.context during lowering.
        let mut field_entries = Vec::new();
        let mut runtime_index = 0usize;
        for (decl_pos, member) in subject_members.iter().enumerate() {
            let syntax_trees::item::DataMember::Field(field) = member else {
                continue;
            };
            let is_erased = field.relevance == language_core::BindingRelevance::Erased;
            let field_ty = self
                .context
                .type_reference_type(field.type_reference)
                .ok_or_else(|| {
                    refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Type("reflection subject field missing TypeId"),
                    )
                })?;
            let cur_runtime_index = runtime_index;
            if !is_erased {
                runtime_index += 1;
            }
            if !include_erased && is_erased {
                continue;
            }
            field_entries.push((
                decl_pos,
                cur_runtime_index,
                field.name.as_str(self.context.syntax).to_owned(),
                field.identity,
                is_erased,
                field_ty,
                self.context
                    .format_schema_type_reference(field.type_reference),
            ));
        }

        let reusable_context = if matches!(
            context_expr.kind,
            ExpressionKind::Borrow { .. } | ExpressionKind::Slot(_)
        ) {
            context_expr
        } else if let Some(ctx_ty) = context_expr.result {
            let ctx_slot = self
                .scope
                .push_local(ctx_ty, None, "__reflect_context".to_owned());
            out.push(Statement::Bind {
                slot: ctx_slot,
                value: context_expr,
            });
            Expression {
                call_context: None,
                kind: ExpressionKind::Slot(ctx_slot),
                result: Some(ctx_ty),
                source,
            }
        } else {
            context_expr
        };

        for (decl_pos, rt_index, field_name, stable_number, is_erased, field_ty, qualified_type) in
            field_entries
        {
            let visitor_machine_id = self
                .context
                .prepared
                .find_specialization(visitor_symbol_id, &[field_ty.raw()])
                .and_then(|spec_id| self.context.machine_for_spec(spec_id))
                .or_else(|| {
                    self.context
                        .prepared
                        .find_specialization(visitor_symbol_id, &[])
                        .and_then(|spec_id| self.context.machine_for_spec(spec_id))
                })
                .or_else(|| self.context.machine_for_symbol(visitor_symbol_id))
                .ok_or_else(|| {
                    refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call(
                            "reflection visitor specialization not found for field type",
                        ),
                    )
                })?;

            let member_identity = format!("{subject_name}.{field_name}");
            let field_info_expr = active_visitation::Description {
                owner: &subject_name,
                name: &field_name,
                identity: &member_identity,
                position: decl_pos,
                number: stable_number,
                bytes: str_ty,
                source,
            }
            .record(field_info_ty, Some(("", &qualified_type, is_erased)));
            let info_slot = self.scope.push_local(
                field_info_ty,
                None,
                format!("__reflect_field_info_{decl_pos}"),
            );
            out.push(Statement::Bind {
                slot: info_slot,
                value: field_info_expr,
            });
            let info_borrow = Expression {
                call_context: None,
                kind: ExpressionKind::Borrow {
                    access: language_core::ReferenceAccess::Shared,
                    place: Box::new(Expression {
                        call_context: None,
                        kind: ExpressionKind::Slot(info_slot),
                        result: Some(field_info_ty),
                        source,
                    }),
                    home: None,
                    window: None,
                },
                result: Some(field_info_ty),
                source,
            };

            let mut call_args = Vec::with_capacity(3);
            let ctx_arg = if matches!(reusable_context.kind, ExpressionKind::Borrow { .. }) {
                reusable_context.clone()
            } else if let Some(ValueType::Record(record, qualification, regions)) =
                reusable_context.result
                && let Some(StorageShape::Reference { referent, .. }) =
                    self.context.records.get(record).map(|row| &row.shape)
            {
                let referent_ty =
                    element_value_type_for_record(self.context, *referent, qualification)
                        .unwrap_or(ValueType::Record(*referent, qualification, regions));
                let referent_expr = Expression {
                    call_context: None,
                    kind: ExpressionKind::Referent(Box::new(reusable_context.clone())),
                    result: Some(referent_ty),
                    source,
                };
                Expression {
                    call_context: None,
                    kind: ExpressionKind::Borrow {
                        access: language_core::ReferenceAccess::Mutable,
                        place: Box::new(referent_expr),
                        home: None,
                        window: None,
                    },
                    result: Some(referent_ty),
                    source,
                }
            } else {
                Expression {
                    call_context: None,
                    kind: ExpressionKind::Borrow {
                        access: language_core::ReferenceAccess::Mutable,
                        place: Box::new(reusable_context.clone()),
                        home: None,
                        window: None,
                    },
                    result: reusable_context.result,
                    source,
                }
            };
            call_args.push(ctx_arg);
            call_args.push(info_borrow);

            if let (Some(val_place), Some(field_access)) =
                (value_place_opt.as_ref(), runtime_value_access)
            {
                let lowered_field_ty = self
                    .context
                    .lower_type(self.machine_id, field_ty, self.spec_type_args)?
                    .ok_or_else(|| {
                        refuse(
                            self.machine_id,
                            Construct::Machine,
                            Unserved::Type("reflection visited field has unit type"),
                        )
                    })?;
                let field_proj = Expression {
                    call_context: None,
                    kind: ExpressionKind::Field {
                        base: Box::new(val_place.clone()),
                        field: rt_index,
                    },
                    result: Some(lowered_field_ty),
                    source,
                };
                let home = match lowered_field_ty {
                    ValueType::Scalar(scalar, qualification) => {
                        Some(self.context.scalar_home_identity(scalar, qualification))
                    }
                    _ => None,
                };
                call_args.push(Expression {
                    call_context: None,
                    kind: ExpressionKind::Borrow {
                        access: field_access,
                        place: Box::new(field_proj),
                        home,
                        window: None,
                    },
                    result: Some(lowered_field_ty),
                    source,
                });
            }

            out.push(Statement::Evaluate {
                expression: Expression {
                    call_context: None,
                    kind: ExpressionKind::Call {
                        callee: CallTarget::Machine(visitor_machine_id),
                        required_contract: None,
                        static_reach_binding: None,
                        static_reach_arguments: Vec::new(),
                        forwarded_binders: Vec::new(),
                        proof_arguments: Vec::new(),
                        arguments: call_args,
                        designated: None,
                    },
                    result: None,
                    source,
                },
                discards_result: true,
            });
        }
        Ok(true)
    }

    pub(super) fn try_lower_activation_claim_call(
        &mut self,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
        result_type: Option<ValueType>,
        expected: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let target_symbol = self
            .context
            .effective_expression_symbol(self.active_spec, handle)
            .or_else(|| {
                call.callee
                    .is_valid()
                    .then(|| {
                        self.context
                            .effective_expression_symbol(self.active_spec, call.callee)
                    })
                    .flatten()
            });
        let Some(sym) = target_symbol else {
            return Ok(None);
        };
        let Some(item_handle) = self.context.item_for_symbol(sym.raw()) else {
            return Ok(None);
        };
        let syntax_trees::item::Item::Machine(machine_decl) =
            self.context.syntax.items.item(item_handle)
        else {
            return Ok(None);
        };
        if !machine_decl.boundary {
            return Ok(None);
        }
        let is_activation_module = self
            .context
            .sources
            .and_then(|sources| sources.get(machine_decl.name.source_span().source_id))
            .is_some_and(|file| {
                file.origin == source_admission::SourceOrigin::Toolchain
                    && file
                        .path
                        .to_string_lossy()
                        .replace('\\', "/")
                        .ends_with("concurrency/activation.omg")
            });
        if !is_activation_module {
            return Ok(None);
        }
        let decl_name = machine_decl.name.as_str(self.context.syntax);
        let arg_handles: Vec<ExpressionHandle> = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments)
            .to_vec();
        match decl_name {
            "Activation::try_claim" => {
                let [committed_arg] = arg_handles.as_slice() else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call(
                            "Activation::try_claim requires one committed-length argument",
                        ),
                    ));
                };
                let static_args = if !call.machine_arguments.is_empty() {
                    &call.machine_arguments[..]
                } else if call.callee.is_valid()
                    && let ExpressionNode::Name {
                        application: Some(app),
                        ..
                    } = self.context.syntax.expressions.expression(call.callee)
                {
                    &app.arguments[..]
                } else {
                    &[]
                };
                let [bound_arg] = static_args else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call(
                            "Activation::try_claim requires one closed const Bound argument",
                        ),
                    ));
                };
                let Some(bound) = bound_arg
                    .const_literal
                    .as_ref()
                    .and_then(|lit| lit.value_u64())
                else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call("Activation::try_claim requires a closed integer Bound"),
                    ));
                };
                let u64_ty = ValueType::plain(ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
                ));
                let committed = self.lower_expression_into(
                    *committed_arg,
                    syntax_trees::types::TypeReferenceHandle::invalid(),
                    Some(u64_ty),
                    false,
                )?;
                let backing = self.context.intern_bounded_owned_bytes_record(bound);
                let attempt_ty = result_type.or(expected).ok_or_else(|| {
                    refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call(
                            "Activation::try_claim missing ActivationClaimAttempt result type",
                        ),
                    )
                })?;
                Ok(Some(Expression {
                    call_context: None,
                    source,
                    result: Some(attempt_ty),
                    kind: ExpressionKind::EstablishActivationClaim {
                        bound,
                        committed: Box::new(committed),
                        backing,
                    },
                }))
            }
            "ActivationClaim::release" => {
                let [claim_arg] = arg_handles.as_slice() else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call("ActivationClaim::release requires one claim argument"),
                    ));
                };
                let claim = self.lower_expression(*claim_arg)?;
                Ok(Some(Expression {
                    call_context: None,
                    source,
                    result: None,
                    kind: ExpressionKind::ReleaseActivationClaim {
                        claim: Box::new(claim),
                    },
                }))
            }
            "ActivationClaim::bytes" => {
                let [claim_arg] = arg_handles.as_slice() else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call(
                            "ActivationClaim::bytes requires one borrowed claim argument",
                        ),
                    ));
                };
                let place_expr = match self
                    .context
                    .syntax
                    .expressions
                    .expression(*claim_arg)
                    .clone()
                {
                    ExpressionNode::Borrow(borrow)
                        if borrow.access == language_core::ReferenceAccess::Mutable =>
                    {
                        self.lower_expression(borrow.target)?
                    }
                    _ => self.lower_expression(*claim_arg)?,
                };
                let u8_ty = self.context.intern_scalar_element_record(
                    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).expect("u8")),
                    crate::body::Qualification::NONE,
                );
                let view_record = self.context.intern_collection_view_record(
                    u8_ty,
                    crate::body::Qualification::NONE,
                    terminal_psi::StructuralAccess::MutableBorrow,
                );
                let view_ty = result_type
                    .or(expected)
                    .unwrap_or_else(|| ValueType::record(view_record));
                Ok(Some(Expression {
                    call_context: None,
                    source,
                    result: Some(view_ty),
                    kind: ExpressionKind::CollectionView {
                        base: Box::new(place_expr),
                        access: language_core::ReferenceAccess::Mutable,
                        element: u8_ty,
                        contract: None,
                    },
                }))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn is_native_borrow_call_expr(&self, expr_handle: ExpressionHandle) -> bool {
        let ExpressionNode::Call(call) = self.context.syntax.expressions.expression(expr_handle)
        else {
            return false;
        };
        let target_symbol = self
            .context
            .effective_expression_symbol(self.active_spec, expr_handle)
            .or_else(|| {
                call.callee
                    .is_valid()
                    .then(|| {
                        self.context
                            .effective_expression_symbol(self.active_spec, call.callee)
                    })
                    .flatten()
            });
        let Some(sym) = target_symbol else {
            return false;
        };
        let Some(item_handle) = self.context.item_for_symbol(sym.raw()) else {
            return false;
        };
        let syntax_trees::item::Item::Machine(machine_decl) =
            self.context.syntax.items.item(item_handle)
        else {
            return false;
        };
        let is_unsafe_module = self
            .context
            .sources
            .and_then(|sources| sources.get(machine_decl.name.source_span().source_id))
            .is_some_and(|file| {
                file.origin == source_admission::SourceOrigin::Toolchain
                    && file
                        .path
                        .to_string_lossy()
                        .replace('\\', "/")
                        .ends_with("memory/unsafe.omg")
            });
        is_unsafe_module
            && matches!(
                machine_decl.name.as_str(self.context.syntax),
                "borrow_at"
                    | "borrow_mutable_at"
                    | "borrow_slice_at"
                    | "borrow_slice_mut_at"
                    | "upgrade_mutability"
            )
    }

    pub(super) fn try_lower_native_borrow_call(
        &mut self,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
        result_type: Option<ValueType>,
        expected: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        use language_core::sealed_intrinsics::NativeBorrow;

        let target_symbol = self
            .context
            .effective_expression_symbol(self.active_spec, handle)
            .or_else(|| {
                call.callee
                    .is_valid()
                    .then(|| {
                        self.context
                            .effective_expression_symbol(self.active_spec, call.callee)
                    })
                    .flatten()
            });
        let Some(sym) = target_symbol else {
            return Ok(None);
        };
        let Some(item_handle) = self.context.item_for_symbol(sym.raw()) else {
            return Ok(None);
        };
        let syntax_trees::item::Item::Machine(machine_decl) =
            self.context.syntax.items.item(item_handle)
        else {
            return Ok(None);
        };
        let is_unsafe_module = self
            .context
            .sources
            .and_then(|sources| sources.get(machine_decl.name.source_span().source_id))
            .is_some_and(|file| {
                file.origin == source_admission::SourceOrigin::Toolchain
                    && file
                        .path
                        .to_string_lossy()
                        .replace('\\', "/")
                        .ends_with("memory/unsafe.omg")
            });
        if !is_unsafe_module {
            return Ok(None);
        }
        let operation = match machine_decl.name.as_str(self.context.syntax) {
            "borrow_at" => NativeBorrow::SharedAt,
            "borrow_mutable_at" => NativeBorrow::MutableAt,
            "borrow_slice_at" => NativeBorrow::SharedSliceAt,
            "borrow_slice_mut_at" => NativeBorrow::MutableSliceAt,
            "upgrade_mutability" => NativeBorrow::Upgrade,
            _ => return Ok(None),
        };
        let services: Vec<semantic_vocabulary::ServiceReachId> = self
            .context
            .lower_service_reaches(machine_decl.service_reaches)
            .into_iter()
            .map(|id| semantic_vocabulary::ServiceReachId(id.get() as u32))
            .collect();
        let arg_handles: Vec<ExpressionHandle> = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments)
            .to_vec();
        let (operand, element_count) = match operation {
            NativeBorrow::SharedSliceAt | NativeBorrow::MutableSliceAt => {
                let [addr_arg, count_arg] = arg_handles.as_slice() else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call("native slice borrow requires address and element count"),
                    ));
                };
                let u64_ty = ValueType::plain(ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
                ));
                let operand = self.lower_expression_into(
                    *addr_arg,
                    syntax_trees::types::TypeReferenceHandle::invalid(),
                    Some(u64_ty),
                    false,
                )?;
                let count = self.lower_expression_into(
                    *count_arg,
                    syntax_trees::types::TypeReferenceHandle::invalid(),
                    Some(u64_ty),
                    false,
                )?;
                (operand, Some(Box::new(count)))
            }
            NativeBorrow::SharedAt | NativeBorrow::MutableAt => {
                let [addr_arg] = arg_handles.as_slice() else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call("native borrow requires one address argument"),
                    ));
                };
                let operand = self.lower_expression(*addr_arg)?;
                (operand, None)
            }
            NativeBorrow::Upgrade => {
                let [ref_arg] = arg_handles.as_slice() else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Call("upgrade_mutability requires one shared reference argument"),
                    ));
                };
                let mut operand = self.lower_expression(*ref_arg)?;
                let needs_ref_wrap = !matches!(
                    operand.result,
                    Some(ValueType::Record(rec_id, _, _))
                        if matches!(
                            self.context.records.get(rec_id).map(|r| &r.shape),
                            Some(
                                StorageShape::Reference { .. }
                                    | StorageShape::ByteSequence(_)
                                    | StorageShape::ElementView { .. }
                            )
                        )
                );
                if needs_ref_wrap && let Some(op_ty) = operand.result {
                    let op_qual = op_ty.qualification();
                    let ref_access = match operand.kind {
                        ExpressionKind::Borrow { access, .. } => {
                            crate::lower::places::borrowed_access(access)
                        }
                        _ => terminal_psi::StructuralAccess::SharedBorrow,
                    };
                    let ref_rec =
                        self.context
                            .intern_reference_record(self.machine_id, op_ty, ref_access)?;
                    let ref_ty = ValueType::Record(ref_rec, op_qual, crate::body::Regions::NONE);
                    if matches!(operand.kind, ExpressionKind::Borrow { .. }) {
                        operand.result = Some(ref_ty);
                    } else {
                        operand = Expression {
                            call_context: None,
                            source: operand.source,
                            result: Some(ref_ty),
                            kind: ExpressionKind::Borrow {
                                access: language_core::ReferenceAccess::Shared,
                                place: Box::new(operand),
                                home: None,
                                window: None,
                            },
                        };
                    }
                }
                (operand, None)
            }
        };
        let raw_result = expected.or(result_type).ok_or_else(|| {
            refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Call("native borrow missing result type"),
            )
        })?;
        let resolved_result = match raw_result {
            ValueType::Record(rec_id, _, _)
                if matches!(
                    self.context.records.get(rec_id).map(|r| &r.shape),
                    Some(
                        StorageShape::Reference { .. }
                            | StorageShape::ByteSequence(_)
                            | StorageShape::ElementView { .. }
                    )
                ) =>
            {
                raw_result
            }
            other => {
                let access = if operation.is_shared() {
                    terminal_psi::StructuralAccess::SharedBorrow
                } else {
                    terminal_psi::StructuralAccess::MutableBorrow
                };
                let ref_rec =
                    self.context
                        .intern_reference_record(self.machine_id, other, access)?;
                ValueType::Record(ref_rec, other.qualification(), crate::body::Regions::NONE)
            }
        };
        Ok(Some(Expression {
            call_context: None,
            source,
            result: Some(resolved_result),
            kind: ExpressionKind::NativeBorrow {
                operation,
                operand: Box::new(operand),
                element_count,
                services,
            },
        }))
    }

    pub(super) fn try_lower_storage_location_call(
        &mut self,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        if !call.receiver.is_valid()
            && self
                .context
                .syntax
                .expressions
                .expression_handles(call.arguments)
                .is_empty()
            && !call.machine_arguments.is_empty()
        {
            let is_address_of = self
                .context
                .effective_expression_symbol(self.active_spec, handle)
                .is_some_and(|symbol| {
                    self.context.resolved.intrinsic(symbol.raw())
                        == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Address)
                })
                || (call.callee.is_valid()
                    && matches!(
                        self.context.syntax.expressions.expression(call.callee),
                        ExpressionNode::Name { members, .. }
                            if matches!(
                                self.context.syntax.expressions.identifier_path_members(*members),
                                [ident] if ident.as_str(self.context.syntax) == "address_of"
                            )
                    ));
            if is_address_of {
                if matches!(
                    self.source,
                    MachineSource::Item(item)
                        if matches!(
                            self.context.syntax.items.item(item),
                            syntax_trees::item::Item::Const(_)
                        )
                ) {
                    return Err(crate::reject(
                        self.machine_id,
                        source,
                        "address exposure cannot determine a portable compile-time constant",
                    ));
                }
                let bad_target = || {
                    crate::reject(
                        self.machine_id,
                        source,
                        "address_of requires one exact executable machine application",
                    )
                };
                let [selected] = call.machine_arguments.as_ref() else {
                    return Err(bad_target());
                };
                let target_machine = self
                    .active_spec
                    .and_then(|spec_id| {
                        let slot = self.context.dense_index.expression_slot(handle)?;
                        let local_index = self
                            .context
                            .prepared
                            .local_expression_index(spec_id, slot)?;
                        match self
                            .context
                            .prepared
                            .closed_call_target(spec_id, local_index)?
                        {
                            prepared_source::side_table::PreparedCallTarget::Machine {
                                spec_id: target,
                            } => self.context.machine_for_spec(target),
                            _ => None,
                        }
                    })
                    .or_else(|| {
                        let ident = selected.path.last()?;
                        let sym = self
                            .context
                            .resolved
                            .static_machine_argument(ident.source_span())
                            .or_else(|| {
                                selected
                                    .type_reference
                                    .is_valid()
                                    .then(|| {
                                        self.context.resolved.type_symbol(
                                            self.context.dense_index,
                                            selected.type_reference,
                                        )
                                    })
                                    .flatten()
                            });
                        let source_item = sym
                            .and_then(|sym| self.context.machine_source_for_symbol(sym.raw()))
                            .or_else(|| {
                                if sym.is_some() {
                                    return None;
                                }
                                let name = ident.as_str(self.context.syntax);
                                let mut found = None;
                                for &item_handle in &self.context.syntax.roots.items {
                                    if let syntax_trees::item::Item::Machine(decl) =
                                        self.context.syntax.items.item(item_handle)
                                        && decl.name.as_str(self.context.syntax) == name
                                    {
                                        if found.is_some() {
                                            return None;
                                        }
                                        found = Some(MachineSource::Item(item_handle));
                                    }
                                }
                                found
                            })?;
                        let matching: Vec<MachineId> = self
                            .context
                            .machine_plans
                            .iter()
                            .filter(|plan| plan.state_index == 0 && plan.source == source_item)
                            .map(|plan| plan.machine_id)
                            .collect();
                        (matching.len() == 1).then(|| matching[0])
                    });
                let Some(machine) = target_machine else {
                    return Err(bad_target());
                };
                let result = result_type.unwrap_or_else(|| {
                    ValueType::plain(ScalarType::Integer(
                        IntegerType::address(64).expect("64-bit address type"),
                    ))
                });
                return Ok(Some(Expression {
                    call_context: None,
                    source,
                    result: Some(result),
                    kind: ExpressionKind::MachineAddress { machine },
                }));
            }
        }
        let Some((query, operand)) =
            super::super::storage_location_operand(self.context, handle, call)
        else {
            return Ok(None);
        };
        use terminal_psi::StorageLocationQuery;

        let argument = self.lower_expression(operand)?;
        let invalid = || {
            crate::reject(
                self.machine_id,
                source,
                "address_of needs an ordinary reference to addressable storage",
            )
        };
        let place = match argument.kind {
            ExpressionKind::Borrow { place, .. } => *place,
            ExpressionKind::Slot(slot) if self.scope.is_borrowed(slot) => argument,
            _ => {
                if let Some(ValueType::Record(record, qualification, _)) = argument.result
                    && let Some(StorageShape::Reference { referent, .. }) =
                        self.context.records.get(record).map(|row| &row.shape)
                {
                    Expression {
                        call_context: None,
                        source: argument.source,
                        result: Some(
                            element_value_type_for_record(self.context, *referent, qualification)
                                .ok_or_else(invalid)?,
                        ),
                        kind: ExpressionKind::Referent(Box::new(argument)),
                    }
                } else if query == StorageLocationQuery::Alignment {
                    argument
                } else {
                    return Err(invalid());
                }
            }
        };
        let first_element = match (query, place.result) {
            (StorageLocationQuery::Alignment, Some(ValueType::Record(id, _, _))) => {
                match self.context.records.get(id).map(|row| &row.shape) {
                    Some(StorageShape::ElementView { element, .. }) => Some(*element),
                    Some(StorageShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView { .. },
                    )) => Some(self.byte_element_record()),
                    _ => None,
                }
            }
            _ => None,
        };
        if first_element.is_none() && !is_addressable_place_expression(&place) {
            return Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Expression("location query requires addressable storage"),
            ));
        }
        let home = match place.result {
            Some(ValueType::Scalar(scalar, qualification)) => {
                Some(self.context.scalar_home_identity(scalar, qualification))
            }
            Some(ValueType::Record(id, _, _)) => {
                self.context.records.get(id).map(|row| row.identity.clone())
            }
            _ => None,
        };
        let result = result_type.unwrap_or_else(|| {
            let integer = match query {
                terminal_psi::StorageLocationQuery::Address => {
                    IntegerType::address(64).expect("64-bit address type")
                }
                terminal_psi::StorageLocationQuery::Alignment => {
                    IntegerType::new(IntegerSign::Unsigned, 64).expect("u64")
                }
            };
            ValueType::plain(ScalarType::Integer(integer))
        });
        Ok(Some(Expression {
            call_context: None,
            source,
            result: Some(result),
            kind: ExpressionKind::StorageLocation {
                query,
                place: Box::new(place),
                home,
                first_element,
                first_element_contract: first_element
                    .map(|_| Box::new(default_index_contract(CollectionPrimitive::Read))),
            },
        }))
    }

    pub(super) fn try_lower_atomic_call(
        &mut self,
        expression: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let arg_handles: Vec<ExpressionHandle> = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments)
            .to_vec();

        // 1. `|atomic|::fence(FenceOrdering::...)`
        let target_name = call.target.as_str(self.context.syntax);
        let intrinsic = self
            .context
            .effective_expression_symbol(self.active_spec, expression)
            .and_then(|symbol| self.context.resolved.intrinsic(symbol.raw()));
        if intrinsic == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::AtomicFence)
            && let [argument] = arg_handles.as_slice()
        {
            let value = self.lower_expression(*argument)?;
            let ordering = self.parse_fence_ordering(&value).ok_or_else(|| {
                crate::reject(
                    self.machine_id,
                    source,
                    "an atomic fence requires a statically known FenceOrdering case",
                )
            })?;
            return Ok(Some(Expression {
                call_context: None,
                kind: ExpressionKind::Atomic(AtomicOperation::Fence(ordering)),
                result: None,
                source,
            }));
        }

        // 2. Method calls on an `AtomicCell` receiver (`cell.value.load(...)`, `store(...)`, etc.)
        let (recv_handle, method_name): (ExpressionHandle, String) =
            if call.receiver.is_valid() && !call.target_is_static {
                (call.receiver, target_name.to_owned())
            } else if call.callee.is_valid()
                && let ExpressionNode::Member(member) =
                    self.context.syntax.expressions.expression(call.callee)
            {
                (
                    member.receiver,
                    member.member.as_str(self.context.syntax).to_owned(),
                )
            } else {
                return Ok(None);
            };

        use language_core::atomic::{
            AtomicCellMember, AtomicCompareExchangeAttemptAxis,
            AtomicCompareExchangeOnceResultCustody, AtomicExpressionResultCustody,
        };
        let Some(member) = AtomicCellMember::from_name(&method_name) else {
            return Ok(None);
        };

        let place = self.lower_expression(recv_handle)?;
        let Some(ValueType::Record(record_id, _, _)) = place.result else {
            return Ok(None);
        };
        let Some((cell, resident_qual)) =
            self.context
                .records
                .get(record_id)
                .and_then(|rec| match rec.shape {
                    StorageShape::AtomicCell(cell, qual) => Some((cell, qual)),
                    _ => None,
                })
        else {
            return Ok(None);
        };
        let resident_ty = ValueType::Scalar(cell.scalar_type(), resident_qual);

        let lower_resident = |lowerer: &mut Self, handle| -> Checked<Expression> {
            let mut value = lowerer.lower_expression(handle)?;
            if value.result != Some(resident_ty) && resident_qual.domains.is_empty() {
                lowerer.coerce_literal_expression(handle, &mut value, resident_ty);
            } else if value.result != Some(resident_ty)
                && let ExpressionNode::Cast(cast) =
                    lowerer.context.syntax.expressions.expression(handle)
                && let ExpressionKind::Establish {
                    operand, clauses, ..
                } = &mut value.kind
                && let Some(application) = lowerer.cast_application(cast, cell.scalar_type())
                && resident_qual.domains.members().eq([application.instance])
            {
                let predicate = application.clauses.clone();
                let plain = ValueType::plain(cell.scalar_type());
                lowerer.coerce_literal_expression(cast.value, operand, plain);
                if operand.result == Some(plain) {
                    *clauses = predicate;
                    value.result = Some(resident_ty);
                }
            }
            if let Some(ValueType::Scalar(actual, _)) = value.result
                && actual != cell.scalar_type()
            {
                let supplied = super::super::contracts::format_scalar_carrier_name(actual);
                let required =
                    super::super::contracts::format_scalar_carrier_name(cell.scalar_type());
                return Err(crate::reject(
                    lowerer.machine_id,
                    value.source,
                    format!(
                        "atomic operand has scalar carrier `{supplied}` but the cell requires `{required}`: no implicit scalar conversion"
                    ),
                ));
            }
            if value.result != Some(resident_ty) {
                return Err(crate::reject(
                    lowerer.machine_id,
                    value.source,
                    "atomic operand must have the cell's exact resident type, including its domains",
                ));
            }
            Ok(value)
        };
        let (event, operands, custody, expr_result) = match member {
            AtomicCellMember::Load => {
                if arg_handles.len() != 1 {
                    return Ok(None);
                }
                let Some(ordering) = self.parse_memory_ordering(arg_handles[0]) else {
                    return Ok(None);
                };
                (
                    terminal_psi::AtomicAccessEvent::Load { ordering },
                    Vec::new(),
                    language_core::atomic::AtomicExpressionResultCustody::Scalar,
                    Some(resident_ty),
                )
            }
            AtomicCellMember::Store => {
                if arg_handles.len() != 2 {
                    return Ok(None);
                }
                let Some(ordering) = self.parse_memory_ordering(arg_handles[1]) else {
                    return Ok(None);
                };
                let val = lower_resident(self, arg_handles[0])?;
                (
                    terminal_psi::AtomicAccessEvent::Store { value: 0, ordering },
                    vec![val],
                    language_core::atomic::AtomicExpressionResultCustody::Scalar,
                    None,
                )
            }
            AtomicCellMember::Swap => {
                if arg_handles.len() != 2 {
                    return Ok(None);
                }
                let Some(ordering) = self.parse_memory_ordering(arg_handles[1]) else {
                    return Ok(None);
                };
                let val = lower_resident(self, arg_handles[0])?;
                (
                    terminal_psi::AtomicAccessEvent::Swap { value: 0, ordering },
                    vec![val],
                    language_core::atomic::AtomicExpressionResultCustody::Scalar,
                    Some(resident_ty),
                )
            }
            AtomicCellMember::FetchAdd
            | AtomicCellMember::FetchSub
            | AtomicCellMember::FetchAnd
            | AtomicCellMember::FetchOr
            | AtomicCellMember::FetchXor => {
                if arg_handles.len() != 2 {
                    return Ok(None);
                }
                let Some(ordering) = self.parse_memory_ordering(arg_handles[1]) else {
                    return Ok(None);
                };
                let mut val = self.lower_expression(arg_handles[0])?;
                let operand_type = ValueType::plain(cell.scalar_type());
                if val.result != Some(operand_type) {
                    self.coerce_literal_expression(arg_handles[0], &mut val, operand_type);
                }
                if val.result != Some(operand_type) {
                    return Err(crate::reject(
                        self.machine_id,
                        val.source,
                        "atomic update needs a bare carrier operand",
                    ));
                }
                let operation = match method_name.as_str() {
                    "fetch_add" => terminal_psi::AtomicReadModifyWrite::FetchAdd,
                    "fetch_sub" => terminal_psi::AtomicReadModifyWrite::FetchSub,
                    "fetch_and" => terminal_psi::AtomicReadModifyWrite::FetchAnd,
                    "fetch_or" => terminal_psi::AtomicReadModifyWrite::FetchOr,
                    _ => terminal_psi::AtomicReadModifyWrite::FetchXor,
                };
                (
                    terminal_psi::AtomicAccessEvent::ReadModifyWrite {
                        operation,
                        operand: 0,
                        ordering,
                    },
                    vec![val],
                    language_core::atomic::AtomicExpressionResultCustody::Scalar,
                    Some(resident_ty),
                )
            }
            AtomicCellMember::Exchange(outcome) => {
                if arg_handles.len() != 4 {
                    return Ok(None);
                }
                let Some(success) = self.parse_memory_ordering(arg_handles[2]) else {
                    return Ok(None);
                };
                let Some(failure) = self.parse_memory_ordering(arg_handles[3]) else {
                    return Ok(None);
                };
                let expected = lower_resident(self, arg_handles[0])?;
                let replacement = lower_resident(self, arg_handles[1])?;
                let custody = AtomicExpressionResultCustody::Exchange(outcome);
                let event = match outcome.attempt() {
                    AtomicCompareExchangeAttemptAxis::Decisive => {
                        terminal_psi::AtomicAccessEvent::CompareExchange {
                            expected: 0,
                            replacement: 1,
                            success,
                            failure,
                        }
                    }
                    AtomicCompareExchangeAttemptAxis::SingleAttempt => {
                        terminal_psi::AtomicAccessEvent::CompareExchangeOnce {
                            custody: AtomicCompareExchangeOnceResultCustody::for_observation(
                                outcome.observation(),
                            ),
                            expected: 0,
                            replacement: 1,
                            success,
                            failure,
                        }
                    }
                };
                let exchange_result = match result_type {
                    Some(ValueType::Record(base_id, qual, mult)) if !resident_qual.is_none() => {
                        let qualified_id = self.context.qualified_scalar_carrier_record(
                            self.machine_id,
                            base_id,
                            cell.scalar_type(),
                            resident_qual,
                        )?;
                        Some(ValueType::Record(qualified_id, qual, mult))
                    }
                    other => other,
                };
                (event, vec![expected, replacement], custody, exchange_result)
            }
        };

        let installs = if matches!(
            event,
            terminal_psi::AtomicAccessEvent::ReadModifyWrite { .. }
        ) && !resident_qual.domains.is_empty()
        {
            let mut clauses = Vec::new();
            let mut names = Vec::new();
            for domain in resident_qual.domains.members() {
                let application = self
                    .context
                    .scalar_applications
                    .iter()
                    .find(|row| row.instance == domain)
                    .ok_or_else(|| {
                        crate::reject(self.machine_id, source, "missing atomic resident predicate")
                    })?;
                clauses.extend_from_slice(&application.clauses);
                names.push(application.name.as_str());
            }
            Some(crate::body::ResidentEstablishment {
                clauses,
                const_values: Vec::new(),
                stated: Some(
                    terminal_check_tables::program::EstablishedCondition::AtomicResident(
                        names.join(", "),
                    ),
                ),
            })
        } else {
            None
        };
        Ok(Some(Expression {
            call_context: None,
            kind: ExpressionKind::Atomic(AtomicOperation::Access(AtomicAccess {
                place: Box::new(place),
                event,
                operands,
                result: custody,
                installs,
            })),
            result: expr_result,
            source,
        }))
    }

    pub(super) fn parse_memory_ordering(
        &self,
        expr_handle: ExpressionHandle,
    ) -> Option<language_core::atomic::MemoryOrdering> {
        let leaf = match self.context.syntax.expressions.expression(expr_handle) {
            ExpressionNode::Name { members, .. } => self
                .context
                .syntax
                .expressions
                .identifier_path_members(*members)
                .last()
                .map(|ident| ident.as_str(self.context.syntax)),
            _ => None,
        }?;
        match leaf {
            "NoOrdering" => Some(language_core::atomic::MemoryOrdering::NoOrdering),
            "Receive" => Some(language_core::atomic::MemoryOrdering::Receive),
            "Publish" => Some(language_core::atomic::MemoryOrdering::Publish),
            "ReceivePublish" => Some(language_core::atomic::MemoryOrdering::ReceivePublish),
            "GlobalOrder" => Some(language_core::atomic::MemoryOrdering::GlobalOrder),
            _ => None,
        }
    }

    pub(super) fn static_case(&self, value: &Expression) -> Option<usize> {
        match &value.kind {
            ExpressionKind::Case {
                case,
                fields,
                erased,
                ..
            } if fields.is_empty() && erased.is_empty() => Some(*case),
            ExpressionKind::Slot(slot) => self.scope.static_cases.get(*slot).copied().flatten(),
            _ => None,
        }
    }

    fn parse_fence_ordering(&self, value: &Expression) -> Option<terminal_psi::FenceOrdering> {
        let ValueType::Record(record, ..) = value.result? else {
            return None;
        };
        let leaf = self
            .context
            .record_metadata_for(record)?
            .case_names
            .get(self.static_case(value)?)?
            .as_str();
        match leaf {
            "Receive" => Some(terminal_psi::FenceOrdering::Receive),
            "Publish" => Some(terminal_psi::FenceOrdering::Publish),
            "ReceivePublish" => Some(terminal_psi::FenceOrdering::ReceivePublish),
            _ => None,
        }
    }

    pub(super) fn try_fold_integer_query_member(
        &mut self,
        member: &syntax_trees::expression::TableMemberExpression,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let ExpressionNode::Call(call) =
            self.context.syntax.expressions.expression(member.receiver)
        else {
            return Ok(None);
        };
        use symbol_resolved_trees::side_table::IntrinsicDeclaration;
        let Some(
            query_kind @ (IntrinsicDeclaration::IntegerBounds
            | IntrinsicDeclaration::IntegerCarrier),
        ) = self
            .context
            .effective_expression_symbol(self.active_spec, member.receiver)
            .and_then(|symbol| self.context.resolved.intrinsic(symbol.raw()))
        else {
            return Ok(None);
        };
        let first_static_arg = call.machine_arguments.first().or_else(|| {
            if call.callee.is_valid()
                && let ExpressionNode::Name {
                    application: Some(app),
                    ..
                } = self.context.syntax.expressions.expression(call.callee)
            {
                app.arguments.first()
            } else {
                None
            }
        });
        let (type_arg_ref, concrete_type_id) = if let Some(first_arg) = first_static_arg
            && first_arg.type_reference.is_valid()
            && let Some(raw_type_id) = self.context.type_reference_type(first_arg.type_reference)
        {
            (
                first_arg.type_reference,
                substitute_generic_param_type(self.context, raw_type_id, self.spec_type_args),
            )
        } else if let Some(spec_ty) = self.spec_type_args.first().copied().and_then(TypeId::new) {
            (syntax_trees::types::TypeReferenceHandle::default(), spec_ty)
        } else {
            return Ok(None);
        };
        let Some(lowered_ty) = self.context.lower_type_for_reference(
            self.machine_id,
            type_arg_ref,
            concrete_type_id,
            self.spec_type_args,
        )?
        else {
            return Ok(None);
        };
        let field_name = member.member.as_str(self.context.syntax);
        if query_kind == IntrinsicDeclaration::IntegerBounds {
            let ValueType::Scalar(ScalarType::Integer(int_ty), qual) = lowered_ty else {
                return Ok(None);
            };
            if !qual.is_none() {
                return Ok(None);
            }
            let Some(bits) = int_ty.bits() else {
                return Ok(None);
            };
            let val = match (field_name, int_ty.sign(), bits) {
                ("minimum", IntegerSign::Unsigned, _) => IntegerValue::Unsigned(0),
                ("maximum", IntegerSign::Unsigned, 128) => IntegerValue::Unsigned(u128::MAX),
                ("maximum", IntegerSign::Unsigned, b) if b < 128 => {
                    IntegerValue::Unsigned((1u128 << b) - 1)
                }
                ("minimum", IntegerSign::Signed, 128) => IntegerValue::Signed(i128::MIN),
                ("minimum", IntegerSign::Signed, b) if b < 128 => {
                    IntegerValue::Signed(-(1i128 << (b - 1)))
                }
                ("maximum", IntegerSign::Signed, 128) => IntegerValue::Signed(i128::MAX),
                ("maximum", IntegerSign::Signed, b) if b < 128 => {
                    IntegerValue::Signed((1i128 << (b - 1)) - 1)
                }
                _ => return Ok(None),
            };
            return Ok(Some(Expression {
                call_context: None,
                kind: ExpressionKind::Integer(val),
                result: Some(result_type.unwrap_or(lowered_ty)),
                source,
            }));
        }
        // `carrier::<T>()`
        let u64_ty = ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
        ));
        let bool_ty = ValueType::plain(ScalarType::Boolean);
        let (is_int, is_signed, is_fixed, is_qual, width_bits) = match lowered_ty {
            ValueType::Scalar(ScalarType::Integer(int_ty), qual) if !int_ty.is_address() => (
                true,
                int_ty.sign() == IntegerSign::Signed,
                int_ty.bits().is_some(),
                !qual.is_none(),
                u64::from(int_ty.bits().unwrap_or(0)),
            ),
            _ => (false, false, false, false, 0u64),
        };
        let expr = match field_name {
            "integer" => Expression {
                call_context: None,
                kind: ExpressionKind::Boolean(is_int),
                result: Some(bool_ty),
                source,
            },
            "signed" => Expression {
                call_context: None,
                kind: ExpressionKind::Boolean(is_signed),
                result: Some(bool_ty),
                source,
            },
            "fixed_width" => Expression {
                call_context: None,
                kind: ExpressionKind::Boolean(is_fixed),
                result: Some(bool_ty),
                source,
            },
            "qualified" => Expression {
                call_context: None,
                kind: ExpressionKind::Boolean(is_qual),
                result: Some(bool_ty),
                source,
            },
            "width_bits" => Expression {
                call_context: None,
                kind: ExpressionKind::Integer(IntegerValue::Unsigned(u128::from(width_bits))),
                result: Some(u64_ty),
                source,
            },
            _ => return Ok(None),
        };
        Ok(Some(expr))
    }

    pub(super) fn expression_semantic_domain(
        &self,
        handle: ExpressionHandle,
        expr: &Expression,
    ) -> Option<symbol_resolved_trees::side_table::SymbolId> {
        if let ExpressionNode::Cast(cast) = self.context.syntax.expressions.expression(handle) {
            if !cast.semantic_domain.is_empty()
                && matches!(
                    cast.form,
                    language_core::cast_form::CastForm::Entry(entry)
                        if entry.kind == language_core::cast_form::CastEntryKind::Add
                )
            {
                return self.context.semantic_domain_for_expression(handle);
            }
            // A domain-removal (`as -Domain`) or carrier (`as f64`) cast strips any
            // semantic domain carried by the inner slot operand.
            return None;
        }
        if let ExpressionKind::Slot(slot) = expr.kind
            && let Some(dom) = self.scope.domain_of(slot)
        {
            return Some(dom);
        }
        None
    }

    pub(super) fn access_policy_is_unrestricted(
        &self,
        policy: &syntax_trees::expression::StaticMachineArgument,
    ) -> bool {
        matches!(
            super::super::views::issuer_plan(self.context, policy),
            Some(super::super::access::Issuance::Unrestricted)
        )
    }
}
