// Cast-run accounting, binding-domain checks, canonical const evaluation, and parameterized result domains.

use super::*;

impl<'input> SideTableTyper<'input> {
    pub(super) fn check_cast_run(&mut self, handle: ExpressionHandle) {
        use language_core::cast_form::CastForm;

        let mut entries = Vec::new();
        let mut cursor = handle;
        while let ExpressionNode::Cast(cast_handle) = self.ast.expressions.expression(cursor) {
            let cast = self.ast.expressions.cast(*cast_handle);
            let CastForm::Entry(entry) = cast.form else {
                break;
            };
            entries.push((cursor, entry));
            cursor = cast.value;
            if entry.first {
                break;
            }
        }
        if entries.is_empty() {
            return;
        }
        entries.reverse();
        let base = cursor;
        let first_entry = entries[0].1;

        if first_entry.slice_element {
            let base_type = self
                .dense_index
                .expression_slot(base)
                .and_then(|slot| self.read_expression_type(slot));
            let is_borrowed_slice = base_type.is_some_and(|ty| {
                self.typed.type_pool.row(ty).is_some_and(|row| {
                    row.kind == TypeKind::Reference
                        && TypeId::new(row.data_first)
                            .and_then(|inner| self.typed.type_pool.kind(inner))
                            == Some(TypeKind::Slice)
                })
            });
            if !is_borrowed_slice {
                self.record_diagnostic(
                    TypeRefusalKind::InvalidCast,
                    self.ast.expressions.source_span(handle),
                    None,
                    base_type,
                    "slice-element domain cast requires a borrowed slice".to_owned(),
                );
                return;
            }
            if let Some(binding) = self.named_binding(base)
                && let Some((_, type_ref)) = self
                    .state_binding_type_refs
                    .iter()
                    .rev()
                    .find(|(name, _)| *name == binding.name_text)
                && let TypeReferenceNode::Reference { referee, .. } =
                    self.ast.type_references.type_reference(*type_ref)
                && let TypeReferenceNode::Slice {
                    element_type: element,
                } = self.ast.type_references.type_reference(*referee)
                && let Some(base_domains) = self.binding_domains(*element)
            {
                self.check_domain_run_accounting(handle, &base_domains, &entries);
            }
            return;
        }

        if let Some(base_domains) = self.known_supplied_domains(base) {
            self.check_domain_run_accounting(handle, &base_domains, &entries);
        }
    }

    pub(super) fn check_domain_run_accounting(
        &mut self,
        handle: ExpressionHandle,
        base_domains: &[SymbolId],
        entries: &[(ExpressionHandle, language_core::cast_form::CastEntry)],
    ) {
        use language_core::cast_form::CastEntryKind;

        let mut seen_written: Vec<SymbolId> = Vec::new();
        let mut added: Vec<SymbolId> = Vec::new();
        let mut removed: Vec<SymbolId> = Vec::new();
        let mut kept: Vec<SymbolId> = Vec::new();

        for &(entry_handle, entry) in entries {
            let Some(dom_sym) = self
                .resolved
                .expression_symbol(self.dense_index, entry_handle)
            else {
                return;
            };
            if !self.is_tracked_domain(dom_sym) {
                return;
            }
            let span = self.ast.expressions.source_span(entry_handle);
            let mut leaves = Vec::new();
            let mut seen = Vec::new();
            self.expand_domain_alias_leaves(dom_sym, &mut leaves, &mut seen);
            for &leaf in &leaves {
                if seen_written.contains(&leaf) {
                    let name = self.domain_short_name(leaf).to_owned();
                    self.record_diagnostic(
                        TypeRefusalKind::InvalidCast,
                        span,
                        None,
                        None,
                        format!("domain `{name}` is mentioned more than once in this cast"),
                    );
                    return;
                }
                seen_written.push(leaf);
            }
            match entry.kind {
                CastEntryKind::Add => {
                    for &leaf in &leaves {
                        if base_domains.contains(&leaf) {
                            let name = self.domain_short_name(leaf).to_owned();
                            self.record_diagnostic(
                                TypeRefusalKind::InvalidCast,
                                span,
                                None,
                                None,
                                format!(
                                    "domain `{name}` is already present; use `={name}` to keep it"
                                ),
                            );
                            return;
                        }
                        added.push(leaf);
                        let mut ancestors = Vec::new();
                        self.domain_ancestors(leaf, &mut ancestors);
                        for anc in ancestors {
                            if base_domains.contains(&anc) && !kept.contains(&anc) {
                                kept.push(anc);
                            }
                        }
                    }
                }
                CastEntryKind::Remove => {
                    for &leaf in &leaves {
                        if !base_domains.contains(&leaf) {
                            let name = self.domain_short_name(leaf).to_owned();
                            self.record_diagnostic(
                                TypeRefusalKind::InvalidCast,
                                span,
                                None,
                                None,
                                format!("cannot remove absent domain `{name}`: value does not carry `{name}`"),
                            );
                            return;
                        }
                        removed.push(leaf);
                    }
                }
                CastEntryKind::Keep => {
                    for &leaf in &leaves {
                        if !base_domains.contains(&leaf) {
                            let name = self.domain_short_name(leaf).to_owned();
                            self.record_diagnostic(
                                TypeRefusalKind::InvalidCast,
                                span,
                                None,
                                None,
                                format!("cannot keep absent domain `{name}`"),
                            );
                            return;
                        }
                        kept.push(leaf);
                        let mut ancestors = Vec::new();
                        self.domain_ancestors(leaf, &mut ancestors);
                        for anc in ancestors {
                            if base_domains.contains(&anc) && !kept.contains(&anc) {
                                kept.push(anc);
                            }
                        }
                    }
                }
            }
        }

        // Reject removing an ancestor while keeping or adding a descendant.
        for &sym in kept.iter().chain(added.iter()) {
            let mut ancestors = Vec::new();
            self.domain_ancestors(sym, &mut ancestors);
            for anc in ancestors {
                if removed.contains(&anc) {
                    let child_name = self.domain_short_name(sym).to_owned();
                    let anc_name = self.domain_short_name(anc).to_owned();
                    self.record_diagnostic(
                        TypeRefusalKind::InvalidCast,
                        self.ast.expressions.source_span(handle),
                        None,
                        None,
                        format!(
                            "cannot keep or add `{child_name}` while removing its ancestor `{anc_name}`"
                        ),
                    );
                    return;
                }
            }
        }

        // Every domain present on the operand must be accounted for (`=D` or `-D`).
        for &present in base_domains {
            if !kept.contains(&present) && !removed.contains(&present) {
                let name = self.domain_short_name(present).to_owned();
                self.record_diagnostic(
                    TypeRefusalKind::InvalidCast,
                    self.ast.expressions.source_span(handle),
                    None,
                    None,
                    format!("domain `{name}` is present on the operand and must be accounted for with `={name}` or `-{name}`"),
                );
                return;
            }
        }
    }

    pub(super) fn check_binding_domains(
        &mut self,
        carrier: TypeId,
        expected_ref: TypeReferenceHandle,
        value: ExpressionHandle,
        destination: Destination,
    ) {
        // Structural field initializers must already carry the declared
        // qualification, including a payload in a specialized sum case.
        if matches!(destination, Destination::Field { .. })
            && matches!(
                self.typed.type_pool.kind(carrier),
                Some(TypeKind::Data | TypeKind::GenericInstance)
            )
            && let Some(expected) = self.binding_domain(expected_ref)
            && self.known_supplied_domain(value) == Some(None)
            && let Some(message) = self.binding_domain_message(Some(expected), None, destination)
        {
            self.record_diagnostic(
                TypeRefusalKind::DomainConstraint,
                self.ast.expressions.source_span(value),
                Some(carrier),
                Some(carrier),
                message,
            );
            return;
        }
        let peeled_carrier = self.typed.type_pool.peel_references(carrier);
        if let Some(row) = self.typed.type_pool.row(peeled_carrier)
            && row.kind == TypeKind::GenericInstance
        {
            let unwrap_to_generic = |mut current_ref: TypeReferenceHandle| {
                for _ in 0..16 {
                    current_ref = self.unwrap_transparent_alias_ref(current_ref);
                    if !current_ref.is_valid() {
                        break;
                    }
                    match *self.ast.type_references.type_reference(current_ref) {
                        TypeReferenceNode::Reference { referee, .. } => current_ref = referee,
                        TypeReferenceNode::Constrained { base_type, .. } => current_ref = base_type,
                        TypeReferenceNode::FixedArray { .. }
                        | TypeReferenceNode::Slice { .. }
                        | TypeReferenceNode::Generic { .. }
                        | TypeReferenceNode::StaticSelection(_)
                        | TypeReferenceNode::ConstructorCarrier(_)
                        | TypeReferenceNode::Callable { .. }
                        | TypeReferenceNode::ConstExpression(_)
                        | TypeReferenceNode::Named(_)
                        | TypeReferenceNode::SomeOpening(_)
                        | TypeReferenceNode::Unit => break,
                    }
                }
                current_ref
            };
            if let Some(binding) = self.named_binding(value)
                && binding.type_reference.is_valid()
            {
                let actual_ref = binding.type_reference;
                let exp_gen = unwrap_to_generic(expected_ref);
                let act_gen = unwrap_to_generic(actual_ref);
                if let (
                    TypeReferenceNode::Generic {
                        arguments: exp_args,
                        ..
                    },
                    TypeReferenceNode::Generic {
                        arguments: act_args,
                        ..
                    },
                ) = (
                    self.ast.type_references.type_reference(exp_gen),
                    self.ast.type_references.type_reference(act_gen),
                ) {
                    let ast = self.ast;
                    let exp_handles = ast.type_references.type_reference_handles(*exp_args);
                    let act_handles = ast.type_references.type_reference_handles(*act_args);
                    let owner_sym = row.data_first;
                    for (index, (&e_arg, &a_arg)) in
                        exp_handles.iter().zip(act_handles.iter()).enumerate()
                    {
                        let is_open_param = |arg_ref: TypeReferenceHandle| {
                            self.dense_index
                                .type_reference_slot(arg_ref)
                                .and_then(|slot| self.read_type_reference_type(slot))
                                .is_some_and(|ty| {
                                    self.typed.type_pool.kind(ty) == Some(TypeKind::GenericParam)
                                })
                                || (matches!(
                                    self.ast.type_references.type_reference(arg_ref),
                                    TypeReferenceNode::Named(_)
                                ) && self
                                    .resolved
                                    .type_symbol(self.dense_index, arg_ref)
                                    .is_some_and(|sym| {
                                        self.generic_params.by_param_symbol(sym).is_some()
                                    }))
                        };
                        if is_open_param(e_arg) || is_open_param(a_arg) {
                            continue;
                        }
                        let e_doms = self.type_ref_domain_constraints(e_arg);
                        let a_doms = self.type_ref_domain_constraints(a_arg);
                        if e_doms != a_doms {
                            let owner_name =
                                self.data_names.get(owner_sym).copied().unwrap_or("value");
                            let param_name = self
                                .generic_params
                                .param_by_index(owner_sym, index as u32)
                                .map(|param| param.param_name.clone())
                                .unwrap_or_else(|| std::sync::Arc::from(format!("T{index}")));
                            let e_desc = self.format_type_ref_with_domains(e_arg);
                            let a_desc = self.format_type_ref_with_domains(a_arg);
                            self.record_diagnostic(
                                TypeRefusalKind::DomainConstraint,
                                self.ast.expressions.source_span(value),
                                Some(carrier),
                                Some(carrier),
                                format!(
                                    "requires `{owner_name}` with `{param_name} = {e_desc}`, but this value carries `{a_desc}`"
                                ),
                            );
                            return;
                        }
                    }
                }
            }
            return;
        }
        if !matches!(
            self.typed.type_pool.kind(carrier),
            Some(TypeKind::Int | TypeKind::Bool | TypeKind::Float)
        ) {
            return;
        }
        // Calls expose only parameterized result domains here. Other call
        // qualifications are checked on the lowered form, as in known_supplied_domains.
        if let ExpressionNode::Call(call) = self.ast.expressions.expression(value) {
            self.check_call_parameterized_result_domains(carrier, expected_ref, value, call);
            return;
        }
        let Some(supplied) = self.known_supplied_domains(value) else {
            return;
        };
        let Some(expected) = self.binding_domains(expected_ref) else {
            return;
        };
        if expected != supplied {
            let kind = TypeRefusalKind::DomainConstraint;
            let expected_first = expected.first().copied();
            let supplied_first = supplied.first().copied();
            let message = self
                .binding_domain_message(expected_first, supplied_first, destination)
                .unwrap_or_else(|| {
                    self.refusal_message(
                        kind,
                        Some(carrier),
                        Some(carrier),
                        destination,
                        Some(value),
                    )
                });
            self.record_diagnostic(
                kind,
                self.ast.expressions.source_span(value),
                Some(carrier),
                Some(carrier),
                message,
            );
        }
    }

    pub(super) fn eval_canonical_const_expr(
        &self,
        expression: ExpressionHandle,
        expected_type: Option<TypeId>,
        depth: usize,
    ) -> Option<application_identity::const_value::DecodedCanonicalConstValue> {
        use application_identity::const_value::DecodedCanonicalConstValue;
        use numeric_literals::LandedIntegerType;
        use numerics::integer_carrier::FixedInteger;
        if depth >= 16 || !expression.is_valid() {
            return None;
        }
        let int_ty = |ty: Option<TypeId>| -> LandedIntegerType {
            if let Some(ty) = ty
                && let Some(name) = self.typed.type_pool.scalar_name(ty)
                && let Some(fixed) = FixedInteger::from_decimal_spelling(&name)
            {
                return LandedIntegerType::Fixed(fixed);
            }
            LandedIntegerType::Fixed(FixedInteger::from_decimal_spelling("i32").expect("i32"))
        };
        match self.ast.expressions.expression(expression) {
            ExpressionNode::Integer(lit) => {
                let value = lit.decimal_value_i128()?;
                let expression_type = self
                    .dense_index
                    .expression_slot(expression)
                    .and_then(|slot| self.read_expression_type(slot))
                    .or(expected_type);
                Some(DecodedCanonicalConstValue::Integer {
                    integer_type: int_ty(expression_type),
                    value: value.into(),
                })
            }
            ExpressionNode::Boolean(flag) => Some(DecodedCanonicalConstValue::Boolean(*flag)),
            ExpressionNode::Name { .. } => {
                let symbol = self
                    .resolved
                    .expression_symbol(self.dense_index, expression)?;
                let Item::Const(const_def) = self.root_declaration(symbol)? else {
                    return None;
                };
                let const_type = const_def
                    .type_reference
                    .is_valid()
                    .then(|| {
                        self.dense_index
                            .type_reference_slot(const_def.type_reference)
                            .and_then(|slot| self.read_type_reference_type(slot))
                    })
                    .flatten()
                    .or(expected_type);
                self.eval_canonical_const_expr(const_def.value(), const_type, depth + 1)
            }
            ExpressionNode::StructLiteral(lit_handle) => {
                let lit = self.ast.expressions.struct_literal(*lit_handle);
                let data_sym = self
                    .resolved
                    .expression_symbol(self.dense_index, expression)?;
                let Item::Data(data) = self.root_declaration(data_sym)? else {
                    return None;
                };
                let type_name = Box::from(data.name.as_str(self.ast));
                let mut field_types = Vec::new();
                for member in self.ast.items.data_members(data.members) {
                    if let syntax_trees::item::DataMember::Field(field) = member {
                        let ty = self
                            .dense_index
                            .type_reference_slot(field.type_reference)
                            .and_then(|slot| self.read_type_reference_type(slot));
                        field_types.push((field.name.as_str(self.ast), ty));
                    }
                }
                let mut fields = Vec::new();
                for field in self.ast.expressions.struct_fields(lit.fields) {
                    let field_name = field.name.as_str(self.ast);
                    let fty = field_types
                        .iter()
                        .find_map(|&(name, ty)| (name == field_name).then_some(ty))
                        .flatten();
                    let decoded = self.eval_canonical_const_expr(field.value, fty, depth + 1)?;
                    fields.push((Box::from(field_name), decoded));
                }
                Some(DecodedCanonicalConstValue::Record { type_name, fields })
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        }
    }

    pub(super) fn normalized_parameterized_domain_set(
        &self,
        mut reference: TypeReferenceHandle,
    ) -> Option<(Vec<String>, bool)> {
        let mut saw_parameterized = false;
        while reference.is_valid() {
            reference = self.unwrap_transparent_alias_ref(reference);
            match *self.ast.type_references.type_reference(reference) {
                TypeReferenceNode::Reference { referee, .. } => reference = referee,
                TypeReferenceNode::Constrained { constraints, .. } => {
                    let mut entries = Vec::new();
                    for (ordinal, constraint) in self
                        .ast
                        .type_references
                        .constraints(constraints)
                        .iter()
                        .enumerate()
                    {
                        let domain_sym = self.resolved.constraint_domain(
                            self.dense_index,
                            reference,
                            ordinal,
                        )?;
                        let domain_name = self.domain_short_name(domain_sym);
                        let arguments = self
                            .ast
                            .type_references
                            .type_reference_handles(constraint.arguments);
                        if arguments.is_empty() {
                            entries.push(format!("{domain_name}#{}", domain_sym.raw()));
                            continue;
                        }
                        saw_parameterized = true;
                        let mut encoded_arguments = Vec::with_capacity(arguments.len());
                        for &arg_ref in arguments {
                            let decoded = match self.ast.type_references.type_reference(arg_ref) {
                                TypeReferenceNode::ConstExpression(expr) => {
                                    self.eval_canonical_const_expr(*expr, None, 0)?
                                }
                                TypeReferenceNode::Named(_) => {
                                    let symbol =
                                        self.resolved.type_symbol(self.dense_index, arg_ref)?;
                                    let Item::Const(const_def) = self.root_declaration(symbol)?
                                    else {
                                        return None;
                                    };
                                    self.eval_canonical_const_expr(const_def.value(), None, 0)?
                                }
                                TypeReferenceNode::Reference { .. }
                                | TypeReferenceNode::Constrained { .. }
                                | TypeReferenceNode::FixedArray { .. }
                                | TypeReferenceNode::Slice { .. }
                                | TypeReferenceNode::Generic { .. }
                                | TypeReferenceNode::StaticSelection(_)
                                | TypeReferenceNode::ConstructorCarrier(_)
                                | TypeReferenceNode::Callable { .. }
                                | TypeReferenceNode::SomeOpening(_)
                                | TypeReferenceNode::Unit => return None,
                            };
                            let canonical = application_identity::const_value::CanonicalConstValue::from_decoded(
                                &decoded,
                                "",
                            )?;
                            encoded_arguments.push(canonical.encoding);
                        }
                        entries.push(format!(
                            "{domain_name}#{}<{}>",
                            domain_sym.raw(),
                            encoded_arguments.join(",")
                        ));
                    }
                    entries.sort();
                    entries.dedup();
                    return Some((entries, saw_parameterized));
                }
                TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::Generic { .. }
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_)
                | TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::Named(_)
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::Unit => return Some((Vec::new(), false)),
            }
        }
        Some((Vec::new(), false))
    }

    fn check_call_parameterized_result_domains(
        &mut self,
        carrier: TypeId,
        expected_ref: TypeReferenceHandle,
        value: ExpressionHandle,
        call: &TableCallExpression,
    ) {
        let Some(callee_sym) = self
            .dense_index
            .expression_slot(value)
            .and_then(|slot| self.read_call_target(slot))
            .or_else(|| {
                call.callee
                    .is_valid()
                    .then(|| {
                        self.resolved
                            .expression_symbol(self.dense_index, call.callee)
                    })
                    .flatten()
                    .map(SymbolId::raw)
            })
        else {
            return;
        };
        let Some(machine) =
            SymbolId::new(callee_sym).and_then(|symbol| self.find_machine_for_symbol(symbol))
        else {
            return;
        };
        if !machine.type_parameters.is_empty() || machine.spelling.is_some() {
            return;
        }
        let Some(&entry_handle) = self.ast.items.state_handles(machine.states).first() else {
            return;
        };
        let entry_state = self.ast.items.state(entry_handle);
        let Some((actual_set, actual_param)) =
            self.normalized_parameterized_domain_set(entry_state.return_type)
        else {
            return;
        };
        let Some((expected_set, expected_param)) =
            self.normalized_parameterized_domain_set(expected_ref)
        else {
            return;
        };
        if !actual_param && !expected_param {
            return;
        }
        if actual_set != expected_set {
            let actual_text = actual_set.join(" & ");
            let expected_text = expected_set.join(" & ");
            self.record_diagnostic(
                TypeRefusalKind::DomainConstraint,
                self.ast.expressions.source_span(value),
                Some(carrier),
                Some(carrier),
                format!(
                    "this call's declared result-domain set does not equal its expected result-domain set; without an expected result, a call selects the empty set (declared result domains `{actual_text}`; expected `{expected_text}`)"
                ),
            );
        }
    }

    pub(super) fn check_binding_domain(
        &mut self,
        carrier: TypeId,
        expected: Option<SymbolId>,
        value: ExpressionHandle,
        destination: Destination,
    ) {
        if matches!(
            self.typed.type_pool.kind(carrier),
            Some(TypeKind::Int | TypeKind::Bool | TypeKind::Float)
        ) && let Some(supplied) = self.known_supplied_domain(value)
            && supplied != expected
        {
            let kind = TypeRefusalKind::DomainConstraint;
            let message = self
                .binding_domain_message(expected, supplied, destination)
                .unwrap_or_else(|| {
                    self.refusal_message(
                        kind,
                        Some(carrier),
                        Some(carrier),
                        destination,
                        Some(value),
                    )
                });
            self.record_diagnostic(
                kind,
                self.ast.expressions.source_span(value),
                Some(carrier),
                Some(carrier),
                message,
            );
        }
    }
}
