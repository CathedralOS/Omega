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
            Unserved::Call("reflection description definition not found")
                .at_machine(self.machine_id)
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
        let syntax = self.context.syntax;
        let Some(plan) = self.context.machine_plan(callee_machine_id) else {
            return Ok(None);
        };
        let Some(declaration) = self.context.machine_decl(plan.source) else {
            return Ok(None);
        };
        let primitive_name = declaration.name.as_str(syntax);
        let reflect_source_id = declaration.name.source_span().source_id;
        if !matches!(
            primitive_name,
            "schema" | "fields" | "field" | "case_of" | "parameter" | "callable"
        ) || self
            .context
            .sources
            .and_then(|sources| sources.bundled_core_file(reflect_source_id))
            != Some(language_core::bundled_files::BundledFile::CoreReflect)
        {
            return Ok(None);
        }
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

        let machine = self.machine_id;
        let missing = || {
            crate::reject(
                machine,
                source,
                match primitive_name {
                    "case_of" => "reflection requires its exact resolved case declaration",
                    "fields" => "field enumeration requires its selected type",
                    "schema" => "schema does not have its selected scalar carrier",
                    _ => "reflection field query lost its selected declaration",
                },
            )
        };
        let caller_source_id = syntax.expressions.source_span(expr_handle).source_id;
        let data = |symbol| match syntax.items.item(self.context.item_for_symbol(symbol)?) {
            syntax_trees::item::Item::Data(definition) => Some(definition),
            _ => None,
        };
        let visible_graph = |definition: &syntax_trees::item::DataDefinition,
                             arguments: &[String]| {
            if !definition.is_public && definition.name.source_span().source_id != caller_source_id
            {
                return Err(crate::reject(
                    machine,
                    source,
                    "cannot reflect a private type outside its lexical author's scope. The declaration is not public to a foreign package",
                ));
            }
            self.context
                .reflect_graph(self.source, definition, arguments)
                .ok_or_else(missing)
        };
        fn format_schema_type_id(
            context: &SideTableContext<'_>,
            ty: TypeId,
            spec_type_args: &[u32],
            depth: usize,
        ) -> Option<String> {
            use typed_trees::side_table::TypeKind;
            if depth > 16 {
                return None;
            }
            let concrete = substitute_generic_param_type(context, ty, spec_type_args);
            if let Some(name) = context.typed.type_pool.scalar_name(concrete) {
                return Some(name);
            }
            let row = context.typed.type_pool.row(concrete)?;
            match row.kind {
                TypeKind::Data => {
                    let item = context.item_for_symbol(row.data_first)?;
                    match context.syntax.items.item(item) {
                        syntax_trees::item::Item::Data(def) => {
                            Some(def.name.as_str(context.syntax).to_owned())
                        }
                        _ => None,
                    }
                }
                TypeKind::GenericInstance => {
                    let item = context.item_for_symbol(row.data_first)?;
                    let name = match context.syntax.items.item(item) {
                        syntax_trees::item::Item::Data(def) => {
                            def.name.as_str(context.syntax).to_owned()
                        }
                        _ => return None,
                    };
                    let args: Vec<String> = context
                        .typed
                        .type_pool
                        .arguments_slice(row.data_second, row.data_third)
                        .iter()
                        .map(|&raw| {
                            format_schema_type_id(
                                context,
                                TypeId::new(raw)?,
                                spec_type_args,
                                depth + 1,
                            )
                        })
                        .collect::<Option<Vec<_>>>()?;
                    Some(format!("{name}<{}>", args.join(", ")))
                }
                TypeKind::Array => {
                    let elem = format_schema_type_id(
                        context,
                        TypeId::new(row.data_first)?,
                        spec_type_args,
                        depth + 1,
                    )?;
                    Some(format!("[{elem}; {}]", row.data_second))
                }
                TypeKind::Slice => {
                    let elem = format_schema_type_id(
                        context,
                        TypeId::new(row.data_first)?,
                        spec_type_args,
                        depth + 1,
                    )?;
                    Some(format!("[{elem}]"))
                }
                _ => None,
            }
        }
        fn format_static_schema_arg(
            context: &SideTableContext<'_>,
            argument: &syntax_trees::expression::StaticMachineArgument,
            parameters: &[&str],
            spec_type_args: &[u32],
            depth: usize,
        ) -> Option<String> {
            if depth > 16 {
                return None;
            }
            let syntax = context.syntax;
            if argument.type_reference.is_valid() {
                let name = context.format_schema_type_reference(argument.type_reference);
                if let Some(index) = parameters.iter().position(|&parameter| parameter == name) {
                    return spec_type_args
                        .get(index)
                        .copied()
                        .and_then(TypeId::new)
                        .and_then(|ty| {
                            format_schema_type_id(context, ty, spec_type_args, depth + 1)
                        });
                }
                if let Some(arg_ty) = context.type_reference_type(argument.type_reference)
                    && let Some(formatted) =
                        format_schema_type_id(context, arg_ty, spec_type_args, depth + 1)
                {
                    return Some(formatted);
                }
                if symbols::BuiltinTypeAtom::is_builtin_type_spelling(&name)
                    || context
                        .resolved
                        .type_symbol(context.dense_index, argument.type_reference)
                        .is_some()
                {
                    return Some(name);
                }
                return None;
            }
            let [base_ident] = &argument.path[..] else {
                return None;
            };
            let base_name = base_ident.as_str(syntax);
            if let Some(nested) = &argument.application {
                let nested_args: Vec<String> = nested
                    .arguments
                    .iter()
                    .map(|sub| {
                        format_static_schema_arg(
                            context,
                            sub,
                            parameters,
                            spec_type_args,
                            depth + 1,
                        )
                    })
                    .collect::<Option<Vec<_>>>()?;
                return Some(format!("{base_name}<{}>", nested_args.join(", ")));
            }
            if let Some(index) = parameters
                .iter()
                .position(|&parameter| parameter == base_name)
            {
                return spec_type_args
                    .get(index)
                    .copied()
                    .and_then(TypeId::new)
                    .and_then(|ty| format_schema_type_id(context, ty, spec_type_args, depth + 1));
            }
            if symbols::BuiltinTypeAtom::is_builtin_type_spelling(base_name)
                || context
                    .resolved
                    .static_argument_symbol(context.dense_index, argument)
                    .is_some()
            {
                return Some(base_name.to_owned());
            }
            None
        }
        let schema_arg = |raw| {
            let ty = TypeId::new(raw)?;
            format_schema_type_id(&self.context, ty, self.spec_type_args, 0)
        };
        let primitive = |name: &str| {
            symbols::BuiltinTypeAtom::ALL
                .into_iter()
                .find(|atom| atom.symbol_name() == name)
                .or_else(|| {
                    numerics::integer_carrier::FixedInteger::from_decimal_spelling(name)
                        .map(symbols::BuiltinTypeAtom::Integer)
                })
                .and_then(|atom| self.context.primitive_graph(atom))
        };
        let mut tail = Vec::new();
        let graph = if primitive_name == "schema" {
            use typed_trees::side_table::TypeKind;
            let spec = plan.spec_id.ok_or_else(missing)?;
            let &[raw] = self.context.prepared.specialization_type_args(spec) else {
                return Err(missing());
            };
            let selected = TypeId::new(raw).ok_or_else(missing)?;
            let row = self
                .context
                .typed
                .type_pool
                .row(selected)
                .ok_or_else(missing)?;
            match row.kind {
                TypeKind::Data => visible_graph(data(row.data_first).ok_or_else(missing)?, &[])?,
                TypeKind::GenericInstance => {
                    let arguments = self
                        .context
                        .typed
                        .type_pool
                        .arguments_slice(row.data_second, row.data_third)
                        .iter()
                        .map(|&argument| schema_arg(argument))
                        .collect::<Option<Vec<_>>>()
                        .ok_or_else(missing)?;
                    visible_graph(data(row.data_first).ok_or_else(missing)?, &arguments)?
                }
                _ => schema_arg(raw)
                    .as_deref()
                    .and_then(primitive)
                    .ok_or_else(missing)?,
            }
        } else {
            let &[operand] = syntax.expressions.expression_handles(call.arguments) else {
                return Err(missing());
            };
            let ExpressionNode::Name {
                members,
                application,
            } = syntax.expressions.expression(operand)
            else {
                if primitive_name == "case_of" {
                    return Err(crate::reject(
                        machine,
                        source,
                        "case reflection requires an uninvoked path",
                    ));
                }
                return Err(missing());
            };
            let base: Vec<_> = syntax
                .expressions
                .identifier_path_members(*members)
                .iter()
                .flat_map(|member| member.as_str(syntax).split("::"))
                .collect();
            let mut arguments = Vec::new();
            if let Some(application) = application {
                let parameters = self.effective_type_parameter_names();
                for argument in application.arguments.iter() {
                    let concrete = format_static_schema_arg(
                        &self.context,
                        argument,
                        &parameters,
                        self.spec_type_args,
                        0,
                    )
                    .ok_or_else(missing)?;
                    arguments.push(concrete);
                }
                let mut next = application.member;
                while let Some(member) = syntax.expressions.static_member(next) {
                    tail.extend(member.path.iter().map(|segment| segment.as_str(syntax)));
                    next = member
                        .application
                        .as_ref()
                        .map_or(Handle::default(), |nested| nested.member);
                }
            }
            if primitive_name == "fields"
                && base.len() == 1
                && application.is_none()
                && let Some(graph) = primitive(base[0])
            {
                graph
            } else {
                let resolved = self
                    .context
                    .effective_expression_symbol(self.active_spec, operand)
                    .and_then(|symbol| data(symbol.raw()));
                let (owner_source, path) = if let [qualifier, rest @ ..] = base.as_slice()
                    && let Some(alias) =
                        semantic_vocabulary::SourceLocator::alias_component(qualifier)
                {
                    let mut targets = self
                        .context
                        .resolved
                        .file_alias_spellings
                        .iter()
                        .filter(|(importer, name, _)| {
                            *importer == caller_source_id && name.as_ref() == alias
                        })
                        .map(|(_, _, target)| *target);
                    let target = targets.next().ok_or_else(missing)?;
                    if targets.any(|other| other != target) {
                        return Err(missing());
                    }
                    (target, rest)
                } else {
                    (caller_source_id, base.as_slice())
                };
                let [name, members @ ..] = path else {
                    return Err(missing());
                };
                let matches_owner = |definition: &syntax_trees::item::DataDefinition| {
                    definition.name.as_str(syntax) == *name
                        && definition.name.source_span().source_id == owner_source
                };
                let owner = if let Some(owner) = resolved {
                    if !matches_owner(owner) {
                        return Err(missing());
                    }
                    owner
                } else {
                    let mut candidates = syntax.root_items().filter_map(|item| match item {
                        syntax_trees::item::Item::Data(definition) if matches_owner(definition) => {
                            Some(definition)
                        }
                        _ => None,
                    });
                    let owner = candidates.next().ok_or_else(missing)?;
                    if candidates.next().is_some() {
                        return Err(missing());
                    }
                    owner
                };
                tail.extend_from_slice(members);
                visible_graph(owner, &arguments)?
            }
        };
        let result = result_type
            .or_else(|| {
                self.signatures
                    .get(callee_machine_id)
                    .and_then(|signature| signature.result)
            })
            .ok_or_else(missing)?;
        if matches!(primitive_name, "schema" | "fields") {
            if !tail.is_empty() {
                return Err(missing());
            }
            let ValueType::Record(id, ..) = result else {
                return Err(missing());
            };
            let StorageShape::Record(fields) =
                &self.context.records.get(id).ok_or_else(missing)?.shape
            else {
                return Err(missing());
            };
            let [storage] = fields.as_ref() else {
                return Err(missing());
            };
            let bytes = Expression::new(
                ExpressionKind::ByteLiteral(std::sync::Arc::from(graph.runtime_image())),
                Some(storage.value_type),
                source,
            );
            return Ok(Some(Expression::new(
                ExpressionKind::Record {
                    mutable_omission: None,
                    package_witnesses: std::sync::Arc::from([]),
                    fields: std::sync::Arc::from([(0, bytes)]),
                    erased: std::sync::Arc::from([]),
                },
                Some(result),
                source,
            )));
        }
        let bytes = self
            .context
            .lower_type(machine, TypeId::STR, &[])?
            .ok_or_else(missing)?;
        let owner = graph.declaration();
        let application = owner.application_identity.as_deref().ok_or_else(missing)?;
        let (name, identity, position, number, field) = if primitive_name == "case_of" {
            let &[name] = tail.as_slice() else {
                return Err(missing());
            };
            let (_, case) = graph
                .cases()
                .find(|(_, case)| case.name.as_ref() == name)
                .ok_or_else(missing)?;
            (
                &case.name,
                &case.member_identity,
                case.declaration_position,
                case.stable_number,
                None,
            )
        } else {
            let (case_id, field) = match *tail.as_slice() {
                [name] => (
                    "",
                    graph
                        .fields()
                        .find(|(_, field)| field.name.as_ref() == name)
                        .map(|(_, field)| field)
                        .ok_or_else(|| {
                            crate::reject(
                                machine,
                                source,
                                format!("`{}` has no member `{name}`", owner.name),
                            )
                        })?,
                ),
                [case_name, name] => {
                    let (_, case) = graph
                        .cases()
                        .find(|(_, case)| case.name.as_ref() == case_name)
                        .ok_or_else(|| {
                            crate::reject(
                                machine,
                                source,
                                format!("`{}` has no case `{case_name}`", owner.name),
                            )
                        })?;
                    let field = case
                        .payload_fields
                        .iter()
                        .find_map(|&handle| match graph.node(handle) {
                            schema_reflection::SchemaNode::Field(field)
                                if field.name.as_ref() == name =>
                            {
                                Some(field)
                            }
                            _ => None,
                        })
                        .ok_or_else(|| {
                            crate::reject(
                                machine,
                                source,
                                format!(
                                    "`{}::{case_name}` has no payload field `{name}`",
                                    owner.name
                                ),
                            )
                        })?;
                    (case.member_identity.as_ref(), field)
                }
                _ => return Err(missing()),
            };
            (
                &field.name,
                &field.member_identity,
                field.declaration_position,
                field.stable_number,
                Some((case_id, field.qualified_type.as_ref(), field.erased)),
            )
        };
        Ok(Some(
            active_visitation::Description {
                owner: &owner.owner_identity,
                name,
                identity,
                position: position as usize,
                number,
                bytes,
                source,
            }
            .applied_record(result, field, application, graph.source_revision()),
        ))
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
                    let symbol = self
                        .context
                        .resolved
                        .item_symbol(self.context.dense_index, item_handle)?;
                    Some((symbol.raw(), def.clone()))
                } else {
                    None
                }
            })
            .ok_or_else(|| {
                Unserved::Call("reflection description definition not found")
                    .at_machine(self.machine_id)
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
                let signature = syntax.items.state_signature(sig_handle);
                if signature.name.as_str(syntax) == req_name {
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
        expression_handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let argument_handles = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        let &[operand] = argument_handles else {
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
        let caller_source_id = syntax.expressions.source_span(expression_handle).source_id;
        let string_type = self
            .context
            .lower_type(self.machine_id, TypeId::STR, &[])?
            .ok_or_else(|| {
                Unserved::Type("reflection byte slice type unavailable").at_machine(self.machine_id)
            })?;
        let callable_info_type =
            self.reflection_data_type_in_source(reflect_source_id, "CallableInfo", result_type)?;
        let byte_literal = |text: String| {
            Expression::new(
                ExpressionKind::ByteLiteral(std::sync::Arc::from(text.into_bytes())),
                Some(string_type),
                source,
            )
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
                return Ok(Expression::new(
                    ExpressionKind::Case {
                        mutable_omission: None,
                        case: 1,
                        fields: std::sync::Arc::from([
                            (0, byte_literal(decl_id)),
                            (1, byte_literal(callable_id)),
                            (2, byte_literal(String::new())),
                        ]),
                        erased: std::sync::Arc::from([]),
                    },
                    Some(callable_info_type),
                    source,
                ));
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
                return Ok(Expression::new(
                    ExpressionKind::Case {
                        mutable_omission: None,
                        case: 0,
                        fields: std::sync::Arc::from([
                            (0, byte_literal(joined.clone())),
                            (1, byte_literal(joined)),
                            (2, byte_literal(String::new())),
                        ]),
                        erased: std::sync::Arc::from([]),
                    },
                    Some(callable_info_type),
                    source,
                ));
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
        expression_handle: ExpressionHandle,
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
        let argument_handles = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        let &[operand] = argument_handles else {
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
        let caller_source_id = syntax.expressions.source_span(expression_handle).source_id;
        let Some(matches) =
            self.collect_trait_requirements(caller_source_id, trait_name, req_name, true)
        else {
            return Err(reject_kind());
        };
        if matches.len() != 1 {
            return Err(reject_kind());
        }
        let (owner_name, signature_handle) = &matches[0];
        let signature = syntax.items.state_signature(*signature_handle);
        let parameters = syntax.items.state_parameters(signature.parameters);
        let Some((decl_pos, &param_handle)) =
            parameters.iter().enumerate().find(|(_, param_handle)| {
                syntax
                    .items
                    .state_parameter(**param_handle)
                    .name
                    .as_str(syntax)
                    == param_name
            })
        else {
            return Err(reject_kind());
        };
        let parameter = syntax.items.state_parameter(param_handle);
        let qualified_type = self
            .context
            .format_schema_type_reference(parameter.type_reference);
        let parameter_info_type =
            self.reflection_data_type_in_source(reflect_source_id, "ParameterInfo", result_type)?;
        let string_type = self
            .context
            .lower_type(self.machine_id, TypeId::STR, &[])?
            .ok_or_else(|| {
                Unserved::Type("reflection byte slice type unavailable").at_machine(self.machine_id)
            })?;
        let u64_ty = ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
        ));
        let byte_literal = |text: String| {
            Expression::new(
                ExpressionKind::ByteLiteral(std::sync::Arc::from(text.into_bytes())),
                Some(string_type),
                source,
            )
        };
        let req_id = format!("{owner_name}::{req_name}");
        let req_app = format!("{trait_name}::{req_name}");
        let param_id = format!("{req_id}::{param_name}");
        Ok(Expression::new(
            ExpressionKind::Record {
                mutable_omission: None,
                package_witnesses: std::sync::Arc::from([]),
                fields: std::sync::Arc::from([
                    (0, byte_literal(req_id)),
                    (1, byte_literal(req_app)),
                    (2, byte_literal(param_id)),
                    (3, byte_literal(qualified_type)),
                    (
                        4,
                        Expression::new(
                            ExpressionKind::Integer(IntegerValue::Unsigned(decl_pos as u128)),
                            Some(u64_ty),
                            source,
                        ),
                    ),
                    (5, byte_literal(String::new())),
                ]),
                erased: std::sync::Arc::from([]),
            },
            Some(parameter_info_type),
            source,
        ))
    }

    pub(super) fn try_lower_reflection_field_visit(
        &mut self,
        expression_handle: ExpressionHandle,
        out: &mut Vec<Statement>,
    ) -> Checked<bool> {
        let ExpressionNode::Call(ref call) = *self
            .context
            .syntax
            .expressions
            .expression(expression_handle)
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
            .effective_expression_symbol(self.active_spec, expression_handle)
            .and_then(|symbol| self.context.resolved.intrinsic(symbol.raw()))
        else {
            return Ok(false);
        };
        let static_arguments: &[syntax_trees::expression::StaticMachineArgument] =
            if !call.machine_arguments.is_empty() {
                &call.machine_arguments
            } else if let Some(app) = application.as_deref() {
                &app.arguments
            } else {
                &[]
            };
        let Some((include_erased, runtime_value_access)) = (match primitive {
            Intrinsic::InspectRecordFields => Some((true, None)),
            Intrinsic::VisitRuntimeFields => {
                Some((false, Some(language_core::ReferenceAccess::Shared)))
            }
            Intrinsic::VisitRuntimeFieldsMut => {
                Some((false, Some(language_core::ReferenceAccess::Mutable)))
            }
            Intrinsic::VisitActiveFields | Intrinsic::VisitActiveFieldsMut => {
                let access = if primitive == Intrinsic::VisitActiveFieldsMut {
                    language_core::ReferenceAccess::Mutable
                } else {
                    language_core::ReferenceAccess::Shared
                };
                self.lower_active_visit(expression_handle, call, static_arguments, access, out)?;
                return Ok(true);
            }
            _ => None,
        }) else {
            return Ok(false);
        };
        if static_arguments.len() < 2 {
            return Err(Unserved::Call(
                "reflection field visitation requires <Subject, Visitor> static arguments",
            )
            .at_machine(self.machine_id));
        }
        let subject_argument = &static_arguments[0];
        let subject = self
            .context
            .resolved
            .static_argument_symbol(self.context.dense_index, subject_argument)
            .and_then(|symbol| {
                // Walk the same record that preparation used for the visitor
                // specializations, even if the authored name is an alias.
                let subject_symbol = self
                    .context
                    .typed
                    .symbol_type(symbol.zero_based_index() as u32)
                    .and_then(|subject| self.context.typed.type_pool.row(subject))
                    .filter(|row| row.kind == typed_trees::side_table::TypeKind::Data)
                    .map_or(symbol.raw(), |row| row.data_first);
                self.context.item_for_symbol(subject_symbol)
            })
            .map(|item| self.context.syntax.items.item(item));
        let Some(syntax_trees::item::Item::Data(subject_def)) = subject else {
            return Err(Unserved::Call(
                "reflection field visitation subject must name a record type",
            )
            .at_machine(self.machine_id));
        };
        let subject_name = subject_def.name.as_str(self.context.syntax).to_owned();
        let subject_members = self.context.syntax.items.data_members(subject_def.members);
        if subject_members
            .iter()
            .any(|member| matches!(member, syntax_trees::item::DataMember::Variant(_)))
        {
            return Err(
                Unserved::Call("reflection field visitation does not accept sum types")
                    .at_machine(self.machine_id),
            );
        }

        let field_info_type = self.reflection_info_type(Intrinsic::FieldInfo, expression_handle)?;
        let string_type = self
            .context
            .lower_type(self.machine_id, TypeId::STR, &[])?
            .ok_or_else(|| {
                Unserved::Type("reflection byte slice type unavailable").at_machine(self.machine_id)
            })?;
        let visitor_symbol_id = self
            .context
            .dense_index
            .expression_slot(expression_handle)
            .and_then(|slot| self.context.typed.visitors(slot))
            .ok_or_else(|| {
                Unserved::Call("unresolved reflection visitor").at_machine(self.machine_id)
            })?
            .field_symbol;
        // Lower runtime arguments once.
        let argument_handles: Vec<ExpressionHandle> = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments)
            .to_vec();
        let source = self.origin_for_expression(expression_handle);
        let (value_place_opt, context_expression) = match runtime_value_access {
            None => {
                if argument_handles.len() != 1 {
                    return Err(Unserved::Call(
                        "inspect_record_fields requires exactly 1 runtime argument",
                    )
                    .at_machine(self.machine_id));
                }
                (None, self.lower_expression(argument_handles[0])?)
            }
            Some(_) => {
                if argument_handles.len() != 2 {
                    return Err(Unserved::Call(
                        "visit_runtime_fields requires exactly 2 runtime arguments",
                    )
                    .at_machine(self.machine_id));
                }
                let raw_val = self.lower_expression(argument_handles[0])?;
                let val_place = match raw_val.kind {
                    ExpressionKind::Borrow { place, .. } => std::sync::Arc::unwrap_or_clone(place),
                    _ => raw_val,
                };
                let context_expression = self.lower_expression(argument_handles[1])?;
                (Some(val_place), context_expression)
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
            let field_type = self
                .context
                .type_reference_type(field.type_reference)
                .ok_or_else(|| {
                    Unserved::Type("reflection subject field missing TypeId")
                        .at_machine(self.machine_id)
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
                field_type,
                self.context
                    .format_schema_type_reference(field.type_reference),
            ));
        }

        let reusable_context = if matches!(
            context_expression.kind,
            ExpressionKind::Borrow { .. } | ExpressionKind::Slot(_)
        ) {
            context_expression
        } else if let Some(ctx_ty) = context_expression.result {
            let ctx_slot = self
                .scope
                .push_local(ctx_ty, None, "__reflect_context".to_owned());
            out.push(Statement::Bind {
                slot: ctx_slot,
                value: context_expression,
            });
            Expression::new(ExpressionKind::Slot(ctx_slot), Some(ctx_ty), source)
        } else {
            context_expression
        };

        for (
            decl_pos,
            rt_index,
            field_name,
            stable_number,
            is_erased,
            field_type,
            qualified_type,
        ) in field_entries
        {
            let visitor_machine_id = self
                .context
                .prepared
                .find_specialization(visitor_symbol_id, &[field_type.raw()])
                .and_then(|spec_id| self.context.machine_for_spec(spec_id))
                .or_else(|| {
                    self.context
                        .prepared
                        .find_specialization(visitor_symbol_id, &[])
                        .and_then(|spec_id| self.context.machine_for_spec(spec_id))
                })
                .or_else(|| self.context.machine_for_symbol(visitor_symbol_id))
                .ok_or_else(|| {
                    Unserved::Call("reflection visitor specialization not found for field type")
                        .at_machine(self.machine_id)
                })?;

            let member_identity = format!("{subject_name}.{field_name}");
            let field_info_expression = active_visitation::Description {
                owner: &subject_name,
                name: &field_name,
                identity: &member_identity,
                position: decl_pos,
                number: stable_number,
                bytes: string_type,
                source,
            }
            .record(field_info_type, Some(("", &qualified_type, is_erased)));
            let info_slot = self.scope.push_local(
                field_info_type,
                None,
                format!("__reflect_field_info_{decl_pos}"),
            );
            out.push(Statement::Bind {
                slot: info_slot,
                value: field_info_expression,
            });
            let info_borrow = Expression::new(
                ExpressionKind::Borrow {
                    access: language_core::ReferenceAccess::Shared,
                    place: std::sync::Arc::new(Expression::new(
                        ExpressionKind::Slot(info_slot),
                        Some(field_info_type),
                        source,
                    )),
                    home: None,
                    window: None,
                },
                Some(field_info_type),
                source,
            );

            let mut call_arguments = Vec::with_capacity(3);
            let context_argument = if matches!(reusable_context.kind, ExpressionKind::Borrow { .. })
            {
                reusable_context.clone()
            } else if let Some(ValueType::Record(record, qualification, regions)) =
                reusable_context.result
                && let Some(StorageShape::Reference { referent, .. }) =
                    self.context.records.get(record).map(|row| &row.shape)
            {
                let referent_type =
                    element_value_type_for_record(&self.context, *referent, qualification)
                        .unwrap_or(ValueType::Record(*referent, qualification, regions));
                let referent_expression = Expression::new(
                    ExpressionKind::Referent(std::sync::Arc::new(reusable_context.clone())),
                    Some(referent_type),
                    source,
                );
                Expression::new(
                    ExpressionKind::Borrow {
                        access: language_core::ReferenceAccess::Mutable,
                        place: std::sync::Arc::new(referent_expression),
                        home: None,
                        window: None,
                    },
                    Some(referent_type),
                    source,
                )
            } else {
                Expression::new(
                    ExpressionKind::Borrow {
                        access: language_core::ReferenceAccess::Mutable,
                        place: std::sync::Arc::new(reusable_context.clone()),
                        home: None,
                        window: None,
                    },
                    reusable_context.result,
                    source,
                )
            };
            call_arguments.push(context_argument);
            call_arguments.push(info_borrow);

            if let (Some(val_place), Some(field_access)) =
                (value_place_opt.as_ref(), runtime_value_access)
            {
                let lowered_field_type = self
                    .context
                    .lower_type(self.machine_id, field_type, self.spec_type_args)?
                    .ok_or_else(|| {
                        Unserved::Type("reflection visited field has unit type")
                            .at_machine(self.machine_id)
                    })?;
                let field_projection = Expression::new(
                    ExpressionKind::Field {
                        base: std::sync::Arc::new(val_place.clone()),
                        field: rt_index,
                    },
                    Some(lowered_field_type),
                    source,
                );
                let home = match lowered_field_type {
                    ValueType::Scalar(scalar, qualification) => {
                        Some(self.context.scalar_home_identity(scalar, qualification))
                    }
                    _ => None,
                };
                call_arguments.push(Expression::new(
                    ExpressionKind::Borrow {
                        access: field_access,
                        place: std::sync::Arc::new(field_projection),
                        home,
                        window: None,
                    },
                    Some(lowered_field_type),
                    source,
                ));
            }

            out.push(Statement::Evaluate {
                expression: Expression::new(
                    ExpressionKind::Call {
                        callee: CallTarget::Machine(visitor_machine_id),
                        required_contract: None,
                        static_reach_binding: None,
                        static_reach_arguments: std::sync::Arc::from([]),
                        forwarded_binders: std::sync::Arc::from([]),
                        proof_arguments: std::sync::Arc::from([]),
                        arguments: std::sync::Arc::from(call_arguments),
                        designated: None,
                    },
                    None,
                    source,
                ),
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
        let Some(intrinsic) = self.context.resolved.sealed_boundary_intrinsic(sym) else {
            return Ok(None);
        };
        if !matches!(
            intrinsic,
            symbol_resolved_trees::side_table::SealedBoundaryIntrinsic::ActivationTryClaim
                | symbol_resolved_trees::side_table::SealedBoundaryIntrinsic::ActivationClaimRelease
                | symbol_resolved_trees::side_table::SealedBoundaryIntrinsic::ActivationClaimBytes
        ) {
            return Ok(None);
        }
        let argument_handles: Vec<ExpressionHandle> = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments)
            .to_vec();
        match intrinsic {
            symbol_resolved_trees::side_table::SealedBoundaryIntrinsic::ActivationTryClaim => {
                let [committed_arg] = argument_handles.as_slice() else {
                    return Err(Unserved::Call(
                        "Activation::try_claim requires one committed-length argument",
                    )
                    .at_machine(self.machine_id));
                };
                let static_arguments = if !call.machine_arguments.is_empty() {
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
                let [bound_arg] = static_arguments else {
                    return Err(Unserved::Call(
                        "Activation::try_claim requires one closed const Bound argument",
                    )
                    .at_machine(self.machine_id));
                };
                let Some(bound) = bound_arg
                    .const_literal
                    .as_ref()
                    .and_then(|lit| lit.value_u64())
                else {
                    return Err(Unserved::Call(
                        "Activation::try_claim requires a closed integer Bound",
                    )
                    .at_machine(self.machine_id));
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
                let attempt_type = result_type.or(expected).ok_or_else(|| {
                    Unserved::Call(
                        "Activation::try_claim missing ActivationClaimAttempt result type",
                    )
                    .at_machine(self.machine_id)
                })?;
                Ok(Some(Expression::new(
                    ExpressionKind::EstablishActivationClaim {
                        bound,
                        committed: std::sync::Arc::new(committed),
                        backing,
                    },
                    Some(attempt_type),
                    source,
                )))
            }
            symbol_resolved_trees::side_table::SealedBoundaryIntrinsic::ActivationClaimRelease => {
                let [claim_arg] = argument_handles.as_slice() else {
                    return Err(Unserved::Call(
                        "ActivationClaim::release requires one claim argument",
                    )
                    .at_machine(self.machine_id));
                };
                let claim = self.lower_expression(*claim_arg)?;
                Ok(Some(Expression::new(
                    ExpressionKind::ReleaseActivationClaim {
                        claim: std::sync::Arc::new(claim),
                    },
                    None,
                    source,
                )))
            }
            symbol_resolved_trees::side_table::SealedBoundaryIntrinsic::ActivationClaimBytes => {
                let [claim_arg] = argument_handles.as_slice() else {
                    return Err(Unserved::Call(
                        "ActivationClaim::bytes requires one borrowed claim argument",
                    )
                    .at_machine(self.machine_id));
                };
                let place_expression = match self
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
                let view_type = result_type
                    .or(expected)
                    .unwrap_or_else(|| ValueType::record(view_record));
                Ok(Some(Expression::new(
                    ExpressionKind::CollectionView {
                        base: std::sync::Arc::new(place_expression),
                        access: language_core::ReferenceAccess::Mutable,
                        element: u8_ty,
                        contract: None,
                    },
                    Some(view_type),
                    source,
                )))
            }
            _ => unreachable!("non-claim intrinsics returned Ok(None) above"),
        }
    }

    pub(super) fn is_native_borrow_call_expr(&self, expression_handle: ExpressionHandle) -> bool {
        let Some(call) = self
            .context
            .syntax
            .expressions
            .call_if_present(expression_handle)
        else {
            return false;
        };
        let target_symbol = self
            .context
            .effective_expression_symbol(self.active_spec, expression_handle)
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
        matches!(
            self.context.resolved.sealed_boundary_intrinsic(sym),
            Some(
                symbol_resolved_trees::side_table::SealedBoundaryIntrinsic::NativeBorrowSharedAt
                    | symbol_resolved_trees::side_table::SealedBoundaryIntrinsic::NativeBorrowMutableAt
                    | symbol_resolved_trees::side_table::SealedBoundaryIntrinsic::NativeBorrowSharedSliceAt
                    | symbol_resolved_trees::side_table::SealedBoundaryIntrinsic::NativeBorrowMutableSliceAt
                    | symbol_resolved_trees::side_table::SealedBoundaryIntrinsic::NativeBorrowUpgrade
            )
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
        use symbol_resolved_trees::side_table::SealedBoundaryIntrinsic;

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
        let Some(operation) = (match self.context.resolved.sealed_boundary_intrinsic(sym) {
            Some(SealedBoundaryIntrinsic::NativeBorrowSharedAt) => Some(NativeBorrow::SharedAt),
            Some(SealedBoundaryIntrinsic::NativeBorrowMutableAt) => Some(NativeBorrow::MutableAt),
            Some(SealedBoundaryIntrinsic::NativeBorrowSharedSliceAt) => {
                Some(NativeBorrow::SharedSliceAt)
            }
            Some(SealedBoundaryIntrinsic::NativeBorrowMutableSliceAt) => {
                Some(NativeBorrow::MutableSliceAt)
            }
            Some(SealedBoundaryIntrinsic::NativeBorrowUpgrade) => Some(NativeBorrow::Upgrade),
            _ => None,
        }) else {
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
        let services: Vec<semantic_vocabulary::ServiceReachId> = self
            .context
            .lower_service_reaches(self.machine_id, machine_decl.service_reaches)?
            .into_iter()
            .map(|id| semantic_vocabulary::ServiceReachId(id.get() as u32))
            .collect();
        let argument_handles: Vec<ExpressionHandle> = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments)
            .to_vec();
        let (operand, element_count) = match operation {
            NativeBorrow::SharedSliceAt | NativeBorrow::MutableSliceAt => {
                let [addr_arg, count_arg] = argument_handles.as_slice() else {
                    return Err(Unserved::Call(
                        "native slice borrow requires address and element count",
                    )
                    .at_machine(self.machine_id));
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
                (operand, Some(std::sync::Arc::new(count)))
            }
            NativeBorrow::SharedAt | NativeBorrow::MutableAt => {
                let [addr_arg] = argument_handles.as_slice() else {
                    return Err(
                        Unserved::Call("native borrow requires one address argument")
                            .at_machine(self.machine_id),
                    );
                };
                let operand = self.lower_expression(*addr_arg)?;
                (operand, None)
            }
            NativeBorrow::Upgrade => {
                let [ref_arg] = argument_handles.as_slice() else {
                    return Err(Unserved::Call(
                        "upgrade_mutability requires one shared reference argument",
                    )
                    .at_machine(self.machine_id));
                };
                let mut operand = self.lower_expression(*ref_arg)?;
                // An explicit loan of a reference slot adds a descriptor
                // around the slot, even though the slot is itself a reference.
                let borrowed_cell = matches!(&operand.kind, ExpressionKind::Borrow { place, .. }
                    if place.result == operand.result && matches!(place.result, Some(ValueType::Record(record, ..))
                        if matches!(self.context.records.get(record).map(|row| &row.shape), Some(StorageShape::Reference { .. }))));
                let needs_ref_wrap = borrowed_cell
                    || !matches!(
                        operand.result,
                        Some(ValueType::Record(rec_id, _, _))
                            if matches!(
                                self.context.records.get(rec_id).map(|record| &record.shape),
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
                    let reference_type =
                        ValueType::Record(ref_rec, op_qual, crate::body::Regions::NONE);
                    if matches!(operand.kind, ExpressionKind::Borrow { .. }) {
                        operand.result = Some(reference_type);
                    } else {
                        operand = Expression {
                            call_context: None,
                            source: operand.source,
                            result: Some(reference_type),
                            kind: ExpressionKind::Borrow {
                                access: language_core::ReferenceAccess::Shared,
                                place: std::sync::Arc::new(operand),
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
            Unserved::Call("native borrow missing result type").at_machine(self.machine_id)
        })?;
        let resolved_result = match raw_result {
            ValueType::Record(rec_id, _, _)
                if matches!(
                    self.context.records.get(rec_id).map(|record| &record.shape),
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
        if operation == NativeBorrow::Upgrade
            && let Some(actual) = operand.result
            && actual.qualification().domains != resolved_result.qualification().domains
        {
            let type_argument = call.machine_arguments.first().or_else(|| {
                if call.callee.is_valid()
                    && let ExpressionNode::Name {
                        application: Some(application),
                        ..
                    } = self.context.syntax.expressions.expression(call.callee)
                {
                    application.arguments.first()
                } else {
                    None
                }
            });
            let carrier = type_argument
                .and_then(|argument| {
                    super::super::contracts::carrier_name_for_type_reference(
                        &self.context,
                        argument.type_reference,
                    )
                })
                .unwrap_or_else(|| "value".to_owned());
            let describe = |domains: crate::body::DomainSet| {
                if domains.is_empty() {
                    "no domain".to_owned()
                } else {
                    self.context.format_domain_set(domains, &carrier)
                }
            };
            return Err(crate::reject(
                self.machine_id,
                source,
                format!(
                    "this value's type carries {} and the borrow's referent type declares {}",
                    describe(actual.qualification().domains),
                    describe(resolved_result.qualification().domains),
                ),
            ));
        }
        Ok(Some(Expression::new(
            ExpressionKind::NativeBorrow {
                operation,
                operand: std::sync::Arc::new(operand),
                element_count,
                services: std::sync::Arc::from(services),
            },
            Some(resolved_result),
            source,
        )))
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
                return Ok(Some(Expression::new(
                    ExpressionKind::MachineAddress { machine },
                    Some(result),
                    source,
                )));
            }
        }
        let Some((query, operand)) =
            super::super::storage_location_operand(&self.context, handle, call)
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
            ExpressionKind::Borrow { place, .. } => std::sync::Arc::unwrap_or_clone(place),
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
                            element_value_type_for_record(&self.context, *referent, qualification)
                                .ok_or_else(invalid)?,
                        ),
                        kind: ExpressionKind::Referent(std::sync::Arc::new(argument)),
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
            return Err(
                Unserved::Expression("location query requires addressable storage")
                    .at_machine(self.machine_id),
            );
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
        Ok(Some(Expression::new(
            ExpressionKind::StorageLocation {
                query,
                place: std::sync::Arc::new(place),
                home,
                first_element,
                first_element_contract: first_element.map(|_| {
                    std::sync::Arc::new(default_index_contract(CollectionPrimitive::Read))
                }),
            },
            Some(result),
            source,
        )))
    }

    pub(super) fn try_lower_atomic_call(
        &mut self,
        expression: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let argument_handles: Vec<ExpressionHandle> = self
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
            && let [argument] = argument_handles.as_slice()
        {
            let value = self.lower_expression(*argument)?;
            let ordering = self.parse_fence_ordering(&value).ok_or_else(|| {
                crate::reject(
                    self.machine_id,
                    source,
                    "an atomic fence requires a statically known FenceOrdering case",
                )
            })?;
            return Ok(Some(Expression::new(
                ExpressionKind::Atomic(AtomicOperation::Fence(ordering)),
                None,
                source,
            )));
        }

        if intrinsic == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::SecretSelect)
            && let [cond_handle, true_handle, false_handle] = argument_handles.as_slice()
        {
            let condition = self.lower_expression(*cond_handle)?;
            let when_true = self.lower_expression(*true_handle)?;
            let when_false = self.lower_expression(*false_handle)?;
            let (
                Some(ValueType::Scalar(cond_scalar, cond_qual)),
                Some(ValueType::Scalar(true_scalar, true_qual)),
                Some(ValueType::Scalar(false_scalar, false_qual)),
            ) = (condition.result, when_true.result, when_false.result)
            else {
                return Err(crate::reject(
                    self.machine_id,
                    source,
                    "`select` requires a Boolean flag and two scalar alternatives",
                ));
            };
            if !cond_scalar.is_boolean() || true_scalar != false_scalar {
                return Err(crate::reject(
                    self.machine_id,
                    source,
                    "`select` requires a Boolean flag and matching scalar alternatives",
                ));
            }
            let combined_secrecy = cond_qual
                .secrecy
                .join(true_qual.secrecy)
                .join(false_qual.secrecy);
            let result_qual = true_qual.with_secrecy(combined_secrecy);
            return Ok(Some(Expression::new(
                ExpressionKind::ScalarSelect {
                    condition: std::sync::Arc::new(condition),
                    when_true: std::sync::Arc::new(when_true),
                    when_false: std::sync::Arc::new(when_false),
                },
                Some(ValueType::Scalar(true_scalar, result_qual)),
                source,
            )));
        }

        if intrinsic
            == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::SecretDeclassify)
            && let [value_handle] = argument_handles.as_slice()
        {
            let value = self.lower_expression(*value_handle)?;
            let Some(ValueType::Scalar(scalar, qual)) = value.result else {
                return Err(crate::reject(
                    self.machine_id,
                    source,
                    "`declassify` requires a secret scalar operand",
                ));
            };
            if !qual.secrecy.is_secret() {
                return Err(crate::reject(
                    self.machine_id,
                    source,
                    "`declassify` requires a secret scalar operand",
                ));
            }
            let key = self.context.resolve_assembly_service_key(
                super::super::context::IntrinsicService::Declassification,
            );
            let service = self.context.intern_service_key(self.machine_id, key)?;
            return Ok(Some(Expression::new(
                ExpressionKind::ScalarDeclassify {
                    value: std::sync::Arc::new(value),
                    service,
                },
                Some(ValueType::Scalar(
                    scalar,
                    qual.with_secrecy(semantic_vocabulary::ScalarSecrecy::Public),
                )),
                source,
            )));
        }

        // 2. Method calls on an `AtomicCell` receiver (`cell.value.load(...)`, `store(...)`, etc.)
        let (recv_handle, method_name): (ExpressionHandle, String) =
            if call.receiver.is_valid() && !call.target_is_static {
                (call.receiver, target_name.to_owned())
            } else if call.callee.is_valid()
                && let ExpressionNode::Member(member_handle) =
                    self.context.syntax.expressions.expression(call.callee)
            {
                let member = self.context.syntax.expressions.member(*member_handle);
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
        let resident_type = ValueType::Scalar(cell.scalar_type(), resident_qual);

        let lower_resident = |lowerer: &mut Self, handle| -> Checked<Expression> {
            let mut value = lowerer.lower_expression(handle)?;
            if value.result != Some(resident_type) && resident_qual.domains.is_empty() {
                lowerer.coerce_literal_expression(handle, &mut value, resident_type);
            } else if value.result != Some(resident_type)
                && let ExpressionNode::Cast(cast_handle) =
                    lowerer.context.syntax.expressions.expression(handle)
                && let cast = lowerer.context.syntax.expressions.cast(*cast_handle)
                && let ExpressionKind::Establish {
                    operand, clauses, ..
                } = &mut value.kind
                && let Some(application) = lowerer.cast_application(cast, cell.scalar_type())
                && resident_qual.domains.members().eq([application.instance])
            {
                let predicate = application.clauses.clone();
                let plain = ValueType::plain(cell.scalar_type());
                lowerer.coerce_literal_expression(
                    cast.value,
                    std::sync::Arc::make_mut(operand),
                    plain,
                );
                if operand.result == Some(plain) {
                    *clauses = std::sync::Arc::from(predicate);
                    value.result = Some(resident_type);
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
            if value.result != Some(resident_type) {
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
                if argument_handles.len() != 1 {
                    return Ok(None);
                }
                let Some(ordering) = self.parse_memory_ordering(argument_handles[0]) else {
                    return Ok(None);
                };
                (
                    terminal_psi::AtomicAccessEvent::Load { ordering },
                    Vec::new(),
                    language_core::atomic::AtomicExpressionResultCustody::Scalar,
                    Some(resident_type),
                )
            }
            AtomicCellMember::Store => {
                if argument_handles.len() != 2 {
                    return Ok(None);
                }
                let Some(ordering) = self.parse_memory_ordering(argument_handles[1]) else {
                    return Ok(None);
                };
                let stored_value = lower_resident(self, argument_handles[0])?;
                (
                    terminal_psi::AtomicAccessEvent::Store { value: 0, ordering },
                    vec![stored_value],
                    language_core::atomic::AtomicExpressionResultCustody::Scalar,
                    None,
                )
            }
            AtomicCellMember::Swap => {
                if argument_handles.len() != 2 {
                    return Ok(None);
                }
                let Some(ordering) = self.parse_memory_ordering(argument_handles[1]) else {
                    return Ok(None);
                };
                let swapped_value = lower_resident(self, argument_handles[0])?;
                (
                    terminal_psi::AtomicAccessEvent::Swap { value: 0, ordering },
                    vec![swapped_value],
                    language_core::atomic::AtomicExpressionResultCustody::Scalar,
                    Some(resident_type),
                )
            }
            AtomicCellMember::FetchAdd
            | AtomicCellMember::FetchSub
            | AtomicCellMember::FetchAnd
            | AtomicCellMember::FetchOr
            | AtomicCellMember::FetchXor => {
                if argument_handles.len() != 2 {
                    return Ok(None);
                }
                let Some(ordering) = self.parse_memory_ordering(argument_handles[1]) else {
                    return Ok(None);
                };
                let mut operand_value = self.lower_expression(argument_handles[0])?;
                let operand_type = ValueType::plain(cell.scalar_type());
                if operand_value.result != Some(operand_type) {
                    self.coerce_literal_expression(
                        argument_handles[0],
                        &mut operand_value,
                        operand_type,
                    );
                }
                if operand_value.result != Some(operand_type) {
                    return Err(crate::reject(
                        self.machine_id,
                        operand_value.source,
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
                    vec![operand_value],
                    language_core::atomic::AtomicExpressionResultCustody::Scalar,
                    Some(resident_type),
                )
            }
            AtomicCellMember::Exchange(outcome) => {
                if argument_handles.len() != 4 {
                    return Ok(None);
                }
                let Some(success) = self.parse_memory_ordering(argument_handles[2]) else {
                    return Ok(None);
                };
                let Some(failure) = self.parse_memory_ordering(argument_handles[3]) else {
                    return Ok(None);
                };
                let expected = lower_resident(self, argument_handles[0])?;
                let replacement = lower_resident(self, argument_handles[1])?;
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
                names.push(application.name.as_ref());
            }
            Some(crate::body::ResidentEstablishment {
                clauses: std::sync::Arc::from(clauses),
                const_values: std::sync::Arc::from([]),
                stated: Some(
                    terminal_check_tables::program::EstablishedCondition::AtomicResident(
                        names.join(", ").into_boxed_str(),
                    ),
                ),
            })
        } else {
            None
        };
        Ok(Some(Expression::new(
            ExpressionKind::Atomic(AtomicOperation::Access(AtomicAccess {
                place: std::sync::Arc::new(place),
                event,
                operands: std::sync::Arc::from(operands),
                result: custody,
                installs,
            })),
            expr_result,
            source,
        )))
    }

    pub(super) fn parse_memory_ordering(
        &self,
        expression_handle: ExpressionHandle,
    ) -> Option<language_core::atomic::MemoryOrdering> {
        let leaf = match self
            .context
            .syntax
            .expressions
            .expression(expression_handle)
        {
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
            ExpressionKind::Slot(slot) => self.scope.static_case(*slot),
            _ => None,
        }
    }

    fn parse_fence_ordering(&self, value: &Expression) -> Option<terminal_psi::FenceOrdering> {
        let ValueType::Record(record, ..) = value.result? else {
            return None;
        };
        let leaf: &str = self
            .context
            .record_metadata_for(record)?
            .case_names
            .get(self.static_case(value)?)?
            .as_ref();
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
        let Some(call) = self
            .context
            .syntax
            .expressions
            .call_if_present(member.receiver)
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
        let first_static_argument = call.machine_arguments.first().or_else(|| {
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
        let direct_fixed_width = self.spec_type_args.first().copied().and_then(|raw_arg| {
            if let Some(prepared_source::side_table::StaticSyntaxArgument::FixedWidthInt {
                signed,
                bits,
            }) = self.context.prepared.decode_syntax_argument(raw_arg)
            {
                let sign = if signed {
                    IntegerSign::Signed
                } else {
                    IntegerSign::Unsigned
                };
                IntegerType::new(sign, bits)
                    .ok()
                    .map(|int_ty| ValueType::plain(ScalarType::Integer(int_ty)))
            } else {
                None
            }
        });
        let (type_arg_ref, lowered_type) = if let Some(fixed_ty) = direct_fixed_width {
            (
                syntax_trees::types::TypeReferenceHandle::default(),
                fixed_ty,
            )
        } else {
            let (type_arg_ref, concrete_type_id) = if let Some(first_arg) = first_static_argument
                && first_arg.type_reference.is_valid()
                && let Some(raw_type_id) =
                    self.context.type_reference_type(first_arg.type_reference)
            {
                (
                    first_arg.type_reference,
                    substitute_generic_param_type(&self.context, raw_type_id, self.spec_type_args),
                )
            } else if let Some(spec_ty) = self.spec_type_args.first().copied().and_then(TypeId::new)
            {
                (syntax_trees::types::TypeReferenceHandle::default(), spec_ty)
            } else {
                return Ok(None);
            };
            let Some(lowered_type) = self.context.lower_type_for_reference(
                self.machine_id,
                type_arg_ref,
                concrete_type_id,
                self.spec_type_args,
            )?
            else {
                return Ok(None);
            };
            (type_arg_ref, lowered_type)
        };
        let field_name = member.member.as_str(self.context.syntax);
        if query_kind == IntrinsicDeclaration::IntegerBounds {
            let ValueType::Scalar(ScalarType::Integer(int_ty), qual) = lowered_type else {
                return Ok(None);
            };
            if !qual.is_none() {
                return Ok(None);
            }
            let _bits = int_ty.bits().ok_or_else(|| {
                crate::Unserved::Expression("bounds requires fixed-width integer")
                    .at_machine(self.machine_id)
            });
            if _bits.is_err() {
                return Ok(None);
            }
            let (compact, big) = if field_name == "minimum" {
                (int_ty.minimum_value(), int_ty.minimum_big())
            } else if field_name == "maximum" {
                (int_ty.maximum_value(), int_ty.maximum_big())
            } else {
                return Ok(None);
            };
            let kind = if let Some(bound_value) = compact {
                ExpressionKind::Integer(bound_value)
            } else {
                let Some(big) = big else {
                    return Ok(None);
                };
                ExpressionKind::WideInteger(std::sync::Arc::new(big))
            };
            return Ok(Some(Expression::new(
                kind,
                Some(result_type.unwrap_or(lowered_type)),
                source,
            )));
        }
        // `carrier::<T>()`
        let u64_ty = ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
        ));
        let boolean_type = ValueType::plain(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        ));
        let mut is_ref_qualified = false;
        let mut cursor = type_arg_ref;
        for _ in 0..16 {
            if !cursor.is_valid() {
                break;
            }
            match self.context.syntax.type_references.type_reference(cursor) {
                syntax_trees::types::TypeReferenceNode::Constrained { .. } => {
                    is_ref_qualified = true;
                    break;
                }
                syntax_trees::types::TypeReferenceNode::Named(_) => {
                    if let Some(sym) = self
                        .context
                        .resolved
                        .type_symbol(self.context.dense_index, cursor)
                        && let Some(item) = self.context.item_for_symbol(sym.raw())
                        && let syntax_trees::item::Item::TypeAlias(alias) =
                            self.context.syntax.items.item(item)
                    {
                        cursor = if alias.expansion.is_valid() {
                            alias.expansion
                        } else {
                            alias.authored_expansion
                        };
                        continue;
                    }
                    break;
                }
                _ => break,
            }
        }
        let (is_int, is_signed, is_fixed, is_qual, width_bits) = match lowered_type {
            ValueType::Scalar(ScalarType::Integer(int_ty), qual) if !int_ty.is_address() => (
                true,
                int_ty.sign() == IntegerSign::Signed,
                int_ty.bits().is_some(),
                !qual.is_none() || is_ref_qualified,
                u64::from(int_ty.bits().unwrap_or(0)),
            ),
            _ => (false, false, false, is_ref_qualified, 0u64),
        };
        let expression = match field_name {
            "integer" => Some(Expression::new(
                ExpressionKind::Boolean(is_int),
                Some(boolean_type),
                source,
            )),
            "signed" => Some(Expression::new(
                ExpressionKind::Boolean(is_signed),
                Some(boolean_type),
                source,
            )),
            "fixed_width" => Some(Expression::new(
                ExpressionKind::Boolean(is_fixed),
                Some(boolean_type),
                source,
            )),
            "qualified" => Some(Expression::new(
                ExpressionKind::Boolean(is_qual),
                Some(boolean_type),
                source,
            )),
            "width_bits" => Some(Expression::new(
                ExpressionKind::Integer(IntegerValue::Unsigned(u128::from(width_bits))),
                Some(u64_ty),
                source,
            )),
            _ => None,
        };
        Ok(expression)
    }

    pub(super) fn expression_semantic_domain(
        &self,
        handle: ExpressionHandle,
        expression: &Expression,
    ) -> Option<symbol_resolved_trees::side_table::SymbolId> {
        if let ExpressionNode::Cast(cast_handle) =
            self.context.syntax.expressions.expression(handle)
        {
            let cast = self.context.syntax.expressions.cast(*cast_handle);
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
        if let ExpressionKind::Slot(slot) = expression.kind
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
            super::super::views::issuer_plan(&self.context, policy),
            Some(super::super::access::Issuance::Unrestricted)
        )
    }
}
