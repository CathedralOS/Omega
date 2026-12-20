// We type statements, track local bindings and domains, check return and struct-literal reference lifetimes, and bind match/destructure pattern fields.

use super::*;

enum DomainOperand<'a> {
    Binding(&'a LocalBindingEntry),
    DeclaredConstant(TypeReferenceHandle),
    Expression(ExpressionHandle),
}

impl<'input> SideTableTyper<'input> {
    pub(super) fn lookup_local(
        &self,
        symbol: Option<SymbolId>,
        name_text: &str,
    ) -> Option<&LocalBindingEntry> {
        self.local_bindings.iter().rev().find(|binding| {
            (symbol.is_some() && binding.symbol_id == symbol)
                || (!name_text.is_empty() && binding.name_text == name_text)
        })
    }

    pub(super) fn binding_domain(&self, reference: TypeReferenceHandle) -> Option<SymbolId> {
        if !reference.is_valid() {
            return None;
        }
        match self.ast.type_references.type_reference(reference) {
            TypeReferenceNode::Constrained { .. } => self
                .resolved
                .constraint_domain(self.dense_index, reference, 0)
                .or_else(|| self.resolved.type_symbol(self.dense_index, reference)),
            TypeReferenceNode::Reference { referee, .. } => self.binding_domain(*referee),
            TypeReferenceNode::Generic { arguments, .. } => {
                if self
                    .resolved
                    .type_symbol(self.dense_index, reference)
                    .and_then(|symbol| self.resolved.intrinsic(symbol.raw()))
                    == Some(IntrinsicDeclaration::Atomic)
                    && let [inner] = self.ast.type_references.type_reference_handles(*arguments)
                {
                    self.binding_domain(*inner)
                } else {
                    None
                }
            }
            TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Named(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => None,
        }
    }

    pub(super) fn named_binding(&self, value: ExpressionHandle) -> Option<&LocalBindingEntry> {
        let ExpressionNode::Name {
            members,
            application: None,
        } = self.ast.expressions.expression(value)
        else {
            return None;
        };
        let [name] = self.ast.expressions.identifier_path_members(*members) else {
            return None;
        };
        self.lookup_local(
            self.resolved.expression_symbol(self.dense_index, value),
            name.as_str(self.ast),
        )
    }

    // Match Stage 03 supplied_domain for expressions whose domain qualification is
    // directly known in Stage 03 (literals, entry/exit/carrier casts, membership
    // tests, and local/parameter bindings). Compound expressions (calls, binary/unary
    // ops, field/index reads, matches, blocks) return `None` here so Stage 05/06
    // verifies their domain qualification on the lowered form.
    fn is_compound_domain_symbol(&self, domain_sym: SymbolId) -> bool {
        self.domain_definition(domain_sym).is_some_and(|domain| {
            domain.alias.is_some() || domain.name.as_str(self.ast).matches("::").count() >= 2
        })
    }

    fn has_compound_domain_constraint(&self, reference: TypeReferenceHandle) -> bool {
        if !reference.is_valid() {
            return false;
        }
        let reference = self.unwrap_transparent_alias_ref(reference);
        if !reference.is_valid() {
            return false;
        }
        match self.ast.type_references.type_reference(reference) {
            TypeReferenceNode::Constrained { constraints, .. } => {
                if constraints.len() > 1 {
                    return true;
                }
                self.resolved
                    .constraint_domain(self.dense_index, reference, 0)
                    .or_else(|| self.resolved.type_symbol(self.dense_index, reference))
                    .is_some_and(|sym| self.is_compound_domain_symbol(sym))
            }
            TypeReferenceNode::Reference { referee, .. } => {
                self.has_compound_domain_constraint(*referee)
            }
            TypeReferenceNode::Generic { arguments, .. } => {
                if self
                    .resolved
                    .type_symbol(self.dense_index, reference)
                    .and_then(|symbol| self.resolved.intrinsic(symbol.raw()))
                    == Some(IntrinsicDeclaration::Atomic)
                    && let [inner] = self.ast.type_references.type_reference_handles(*arguments)
                {
                    self.has_compound_domain_constraint(*inner)
                } else {
                    false
                }
            }
            TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Named(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => false,
        }
    }

    fn binding_has_compound_domain(&self, binding: &LocalBindingEntry) -> bool {
        self.has_compound_domain_constraint(
            self.unwrap_transparent_alias_ref(binding.type_reference),
        )
    }

    // Inference diagnoses cycles, but a later use can still query the domains
    // of a refused constant. Follow each initializer at most once per query.
    fn domain_operand(
        &self,
        mut value: ExpressionHandle,
        visited: &mut Vec<SymbolId>,
    ) -> Option<DomainOperand<'_>> {
        while value.is_valid() {
            if !matches!(
                self.ast.expressions.expression(value),
                ExpressionNode::Name { .. }
            ) {
                return Some(DomainOperand::Expression(value));
            }
            if let Some(binding) = self.named_binding(value) {
                return Some(DomainOperand::Binding(binding));
            }
            let symbol = self.resolved.expression_symbol(self.dense_index, value)?;
            if visited.contains(&symbol) {
                return None;
            }
            let constant = self.ast.roots.items.iter().find_map(|&item| {
                let Item::Const(constant) = self.ast.items.item(item) else {
                    return None;
                };
                (self.resolved.item_symbol(self.dense_index, item) == Some(symbol))
                    .then_some(constant)
            })?;
            if constant.type_reference.is_valid() {
                return Some(DomainOperand::DeclaredConstant(constant.type_reference));
            }
            visited.push(symbol);
            value = constant.value();
        }
        None
    }

    pub(super) fn known_supplied_domain(
        &self,
        value: ExpressionHandle,
    ) -> Option<Option<SymbolId>> {
        use language_core::cast_form::{CastEntryKind, CastForm};

        let value = match self.domain_operand(value, &mut Vec::new())? {
            DomainOperand::Binding(binding) => {
                if binding.domain_unknown
                    || self.binding_has_compound_domain(binding)
                    || binding
                        .domain
                        .is_some_and(|symbol| self.is_compound_domain_symbol(symbol))
                {
                    return None;
                }
                return Some(binding.domain);
            }
            DomainOperand::DeclaredConstant(reference) => {
                if self.has_compound_domain_constraint(reference) {
                    return None;
                }
                return Some(
                    self.resolved
                        .constraint_domain(self.dense_index, reference, 0),
                );
            }
            DomainOperand::Expression(value) => value,
        };
        match self.ast.expressions.expression(value) {
            ExpressionNode::Cast(cast) => {
                if matches!(cast.form, CastForm::Entry(_))
                    && matches!(
                        self.ast.expressions.expression(cast.value),
                        ExpressionNode::Cast(inner) if matches!(inner.form, CastForm::Entry(_))
                    )
                {
                    return None;
                }
                match cast.form {
                    CastForm::Entry(entry) if entry.kind == CastEntryKind::Keep => None,
                    CastForm::Entry(entry) if entry.kind == CastEntryKind::Add => {
                        let sym = self.resolved.expression_symbol(self.dense_index, value)?;
                        if self.is_compound_domain_symbol(sym) {
                            None
                        } else {
                            Some(Some(sym))
                        }
                    }
                    CastForm::Entry(entry) if entry.kind == CastEntryKind::Remove => {
                        if self
                            .resolved
                            .expression_symbol(self.dense_index, value)
                            .is_some_and(|sym| self.is_compound_domain_symbol(sym))
                            || self.named_binding(cast.value).is_some_and(|binding| {
                                self.binding_has_compound_domain(binding)
                                    || binding
                                        .domain
                                        .is_some_and(|sym| self.is_compound_domain_symbol(sym))
                            })
                        {
                            None
                        } else {
                            Some(None)
                        }
                    }
                    CastForm::Value | CastForm::Recast(_) | CastForm::Entry(_) => Some(None),
                }
            }
            ExpressionNode::Integer(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Membership(_) => Some(None),
            ExpressionNode::Name { .. }
            | ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        }
    }

    pub(super) fn member_field_type_ref(
        &self,
        value: ExpressionHandle,
    ) -> Option<TypeReferenceHandle> {
        let ExpressionNode::Member(member) = self.ast.expressions.expression(value) else {
            return None;
        };
        let receiver_slot = self.dense_index.expression_slot(member.receiver)?;
        let receiver_ty = self.typed.expression_type(receiver_slot)?;
        let carrier = self.typed.type_pool.peel_references(receiver_ty);
        let owner = match self.typed.type_pool.row(carrier) {
            Some(row) if matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance) => {
                row.data_first
            }
            _ => return None,
        };
        let field_name = member.member.as_str(self.ast);
        self.data_fields
            .iter()
            .find(|entry| {
                entry.owner_symbol == owner
                    && ((!field_name.is_empty() && entry.field_name == field_name)
                        || (field_name.is_empty() && member.position == Some(entry.field_index)))
            })
            .map(|entry| entry.field_type_ref)
    }

    pub(super) fn supplied_domain(&self, value: ExpressionHandle) -> Option<SymbolId> {
        if let Some(domain) = self.known_supplied_domain(value).flatten() {
            return Some(domain);
        }
        let fref = self.member_field_type_ref(value)?;
        let unwrapped = self.unwrap_transparent_alias_ref(fref);
        self.binding_domain(fref)
            .or_else(|| self.binding_domain(unwrapped))
    }

    pub(super) fn is_policy_domain(&self, domain_sym: SymbolId) -> bool {
        self.domain_definition(domain_sym).is_some_and(|domain| {
            let short = domain
                .name
                .as_str(self.ast)
                .rsplit("::")
                .next()
                .unwrap_or("");
            matches!(short, "Wrapping" | "Saturating" | "Trapping")
                && !domain.type_parameters.is_empty()
        })
    }

    pub(super) fn domain_short_name(&self, domain_sym: SymbolId) -> &str {
        self.domain_definition(domain_sym)
            .map(|domain| {
                let full = domain.name.as_str(self.ast);
                full.rsplit("::").next().unwrap_or(full)
            })
            .unwrap_or("<domain>")
    }

    fn find_domain_symbol_by_name_and_carrier(
        &self,
        name: &str,
        carrier_prefix: &str,
    ) -> Option<SymbolId> {
        let qualified = if name.contains("::") || carrier_prefix.is_empty() {
            None
        } else {
            Some(format!("{carrier_prefix}::{name}"))
        };
        self.ast.roots.items.iter().find_map(|&item| {
            if let Item::Domain(domain) = self.ast.items.item(item) {
                let dname = domain.name.as_str(self.ast);
                if dname == name
                    || qualified.as_deref() == Some(dname)
                    || (!carrier_prefix.is_empty()
                        && dname.starts_with(carrier_prefix)
                        && dname.ends_with(&format!("::{name}")))
                {
                    return self.resolved.item_symbol(self.dense_index, item);
                }
            }
            None
        })
    }

    fn domain_ancestors(&self, domain_sym: SymbolId, out: &mut Vec<SymbolId>) {
        let Some(domain) = self.domain_definition(domain_sym) else {
            return;
        };
        let mut current_name = domain.name.as_str(self.ast);
        while let Some((prefix, _)) = current_name.rsplit_once("::") {
            if !prefix.contains("::") {
                break;
            }
            if let Some(parent_sym) = self.find_domain_symbol_by_name_and_carrier(prefix, "")
                && !out.contains(&parent_sym)
            {
                out.push(parent_sym);
            }
            current_name = prefix;
        }
    }

    fn expand_domain_alias_leaves(
        &self,
        sym: SymbolId,
        out: &mut Vec<SymbolId>,
        seen: &mut Vec<SymbolId>,
    ) {
        if seen.contains(&sym) {
            return;
        }
        seen.push(sym);
        let Some(domain) = self.domain_definition(sym) else {
            out.push(sym);
            return;
        };
        if let Some(alias) = domain.alias.as_ref() {
            let carrier_prefix = domain
                .name
                .as_str(self.ast)
                .split("::")
                .next()
                .unwrap_or("");
            for constituent in &alias.constituents {
                let parts = self.ast.items.identifier_path_members(*constituent);
                let joined = parts
                    .iter()
                    .map(|segment| segment.as_str(self.ast))
                    .collect::<Vec<_>>()
                    .join("::");
                if let Some(next_sym) =
                    self.find_domain_symbol_by_name_and_carrier(&joined, carrier_prefix)
                {
                    self.expand_domain_alias_leaves(next_sym, out, seen);
                }
            }
        } else {
            out.push(sym);
        }
    }

    pub(super) fn expand_domain_symbol_full(&self, sym: SymbolId, out: &mut Vec<SymbolId>) {
        let mut leaves = Vec::new();
        let mut seen = Vec::new();
        self.expand_domain_alias_leaves(sym, &mut leaves, &mut seen);
        for leaf in leaves {
            if !out.contains(&leaf) {
                out.push(leaf);
            }
            self.domain_ancestors(leaf, out);
        }
        out.sort_by_key(|s| s.raw());
        out.dedup();
    }

    pub(super) fn binding_domains(&self, reference: TypeReferenceHandle) -> Option<Vec<SymbolId>> {
        if !reference.is_valid() {
            return Some(Vec::new());
        }
        match self.ast.type_references.type_reference(reference) {
            TypeReferenceNode::Constrained { constraints, .. } => {
                let mut out = Vec::new();
                let count = self.ast.type_references.constraints(*constraints).len();
                for ordinal in 0..count {
                    let sym = self
                        .resolved
                        .constraint_domain(self.dense_index, reference, ordinal)
                        .or_else(|| {
                            (ordinal == 0)
                                .then(|| self.resolved.type_symbol(self.dense_index, reference))
                                .flatten()
                        });
                    let sym = sym?;
                    if !self.is_tracked_domain(sym) {
                        return None;
                    }
                    self.expand_domain_symbol_full(sym, &mut out);
                }
                Some(out)
            }
            TypeReferenceNode::Reference { referee, .. } => self.binding_domains(*referee),
            TypeReferenceNode::Generic { arguments, .. } => {
                if self
                    .resolved
                    .type_symbol(self.dense_index, reference)
                    .and_then(|symbol| self.resolved.intrinsic(symbol.raw()))
                    == Some(IntrinsicDeclaration::Atomic)
                    && let [inner] = self.ast.type_references.type_reference_handles(*arguments)
                {
                    self.binding_domains(*inner)
                } else {
                    Some(Vec::new())
                }
            }
            TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Named(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => Some(Vec::new()),
        }
    }

    // A domain Stage 03 can account for exactly: a declared, non-policy, non-const-indexed domain.
    fn is_tracked_domain(&self, sym: SymbolId) -> bool {
        self.domain_definition(sym).is_some_and(|domain| {
            self.ast
                .items
                .type_parameters(domain.type_parameters)
                .iter()
                .all(|param| matches!(param.kind, TypeParameterKind::Type))
                && domain.index_arguments.is_empty()
                && domain.access_policy.is_none()
                && domain.cleanup_selection.is_none()
        }) && !self.is_policy_domain(sym)
    }

    pub(super) fn known_policy_domain(&self, value: ExpressionHandle) -> Option<SymbolId> {
        if !value.is_valid() {
            return None;
        }
        if let Some(binding) = self.named_binding(value)
            && let Some((_, type_ref)) = self
                .state_binding_type_refs
                .iter()
                .rev()
                .find(|(name, _)| *name == binding.name_text)
            && type_ref.is_valid()
            && let TypeReferenceNode::Constrained { constraints, .. } =
                self.ast.type_references.type_reference(*type_ref)
        {
            let count = self.ast.type_references.constraints(*constraints).len();
            for ordinal in 0..count {
                let sym = self
                    .resolved
                    .constraint_domain(self.dense_index, *type_ref, ordinal)
                    .or_else(|| {
                        (ordinal == 0)
                            .then(|| self.resolved.type_symbol(self.dense_index, *type_ref))
                            .flatten()
                    });
                if let Some(sym) = sym
                    && self.is_policy_domain(sym)
                {
                    return Some(sym);
                }
            }
        }
        None
    }

    pub(super) fn known_supplied_domains(
        &self,
        mut value: ExpressionHandle,
    ) -> Option<Vec<SymbolId>> {
        use language_core::cast_form::{CastEntryKind, CastForm};

        let mut visited = Vec::new();
        let mut entries = Vec::new();
        let mut domains = loop {
            value = match self.domain_operand(value, &mut visited)? {
                DomainOperand::Binding(binding) => {
                    let reference = self.unwrap_transparent_alias_ref(binding.type_reference);
                    if !reference.is_valid() {
                        return None;
                    }
                    break self.binding_domains(reference)?;
                }
                DomainOperand::DeclaredConstant(reference) => {
                    break self.binding_domains(reference)?;
                }
                DomainOperand::Expression(value) => value,
            };
            match self.ast.expressions.expression(value) {
                ExpressionNode::Integer(_)
                | ExpressionNode::Float(_)
                | ExpressionNode::Boolean(_)
                | ExpressionNode::Membership(_) => break Vec::new(),
                ExpressionNode::Cast(cast) => match cast.form {
                    CastForm::Value => break Vec::new(),
                    CastForm::Entry(entry) if !entry.slice_element => {
                        let symbol = self.resolved.expression_symbol(self.dense_index, value)?;
                        if !self.is_tracked_domain(symbol) {
                            return None;
                        }
                        entries.push((entry.kind, symbol));
                        value = cast.value;
                    }
                    CastForm::Recast(_) | CastForm::Entry(_) => return None,
                },
                ExpressionNode::Name { .. }
                | ExpressionNode::Match(_)
                | ExpressionNode::Block(_)
                | ExpressionNode::SavedSubject(_)
                | ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::Atomic(_)
                | ExpressionNode::Binary(_)
                | ExpressionNode::Call(_)
                | ExpressionNode::UndeterminedNaN(_)
                | ExpressionNode::Indexed(_)
                | ExpressionNode::Member(_)
                | ExpressionNode::Borrow(_)
                | ExpressionNode::Range(_)
                | ExpressionNode::RequirementBinding(_)
                | ExpressionNode::StructLiteral(_)
                | ExpressionNode::String(_)
                | ExpressionNode::Unary(_)
                | ExpressionNode::TypeExpression(_)
                | ExpressionNode::ZeroValue(_) => return None,
            }
        };
        // Apply inner casts first, even when a constant separates two casts.
        for (kind, symbol) in entries.into_iter().rev() {
            match kind {
                CastEntryKind::Add => self.expand_domain_symbol_full(symbol, &mut domains),
                CastEntryKind::Remove => {
                    let mut leaves = Vec::new();
                    self.expand_domain_alias_leaves(symbol, &mut leaves, &mut Vec::new());
                    domains.retain(|existing| !leaves.contains(existing));
                }
                CastEntryKind::Keep => {}
            }
        }
        Some(domains)
    }

    pub(super) fn check_cast_run(&mut self, handle: ExpressionHandle) {
        use language_core::cast_form::CastForm;

        let mut entries = Vec::new();
        let mut cursor = handle;
        while let ExpressionNode::Cast(cast) = self.ast.expressions.expression(cursor) {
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
            let base_ty = self
                .dense_index
                .expression_slot(base)
                .and_then(|slot| self.typed.expression_type(slot));
            let is_borrowed_slice = base_ty.is_some_and(|ty| {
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
                    base_ty,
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

    fn check_domain_run_accounting(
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
        if let Some(row) = self.typed.type_pool.row(carrier)
            && row.kind == TypeKind::GenericInstance
        {
            let unwrap_to_generic = |mut r: TypeReferenceHandle| {
                for _ in 0..16 {
                    r = self.unwrap_transparent_alias_ref(r);
                    if !r.is_valid() {
                        break;
                    }
                    match *self.ast.type_references.type_reference(r) {
                        TypeReferenceNode::Reference { referee, .. } => r = referee,
                        TypeReferenceNode::Constrained { base_type, .. } => r = base_type,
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
                r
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
                    self.ast.type_references.type_reference(exp_gen).clone(),
                    self.ast.type_references.type_reference(act_gen).clone(),
                ) {
                    let exp_handles: Vec<TypeReferenceHandle> = self
                        .ast
                        .type_references
                        .type_reference_handles(exp_args)
                        .to_vec();
                    let act_handles: Vec<TypeReferenceHandle> = self
                        .ast
                        .type_references
                        .type_reference_handles(act_args)
                        .to_vec();
                    let owner_sym = row.data_first;
                    for (index, (&e_arg, &a_arg)) in
                        exp_handles.iter().zip(act_handles.iter()).enumerate()
                    {
                        let is_open_param = |arg_ref: TypeReferenceHandle| {
                            self.dense_index
                                .type_reference_slot(arg_ref)
                                .and_then(|slot| self.typed.type_reference_type(slot))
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
                                        self.generic_params
                                            .iter()
                                            .any(|gp| gp.param_symbol == Some(sym))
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
                                .iter()
                                .find(|p| {
                                    p.owner_symbol == owner_sym && p.param_index as usize == index
                                })
                                .map(|p| p.param_name.clone())
                                .unwrap_or_else(|| format!("T{index}"));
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
        if self.check_call_parameterized_result_domains(carrier, expected_ref, value) {
            return;
        }
        let Some(expected) = self.binding_domains(expected_ref) else {
            return;
        };
        let Some(supplied) = self.known_supplied_domains(value) else {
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

    fn eval_canonical_const_expr(
        &self,
        expr: ExpressionHandle,
        expected_type: Option<TypeId>,
        depth: usize,
    ) -> Option<application_identity::const_value::DecodedCanonicalConstValue> {
        use application_identity::const_value::DecodedCanonicalConstValue;
        use numeric_literals::LandedIntegerType;
        use numerics::integer_carrier::FixedInteger;
        if depth >= 16 || !expr.is_valid() {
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
        match self.ast.expressions.expression(expr) {
            ExpressionNode::Integer(lit) => {
                let value = lit.decimal_value_i128()?;
                let expr_ty = self
                    .dense_index
                    .expression_slot(expr)
                    .and_then(|slot| self.typed.expression_type(slot))
                    .or(expected_type);
                Some(DecodedCanonicalConstValue::Integer {
                    integer_type: int_ty(expr_ty),
                    value: value.into(),
                })
            }
            ExpressionNode::Boolean(flag) => Some(DecodedCanonicalConstValue::Boolean(*flag)),
            ExpressionNode::Name { .. } => {
                let sym = self.resolved.expression_symbol(self.dense_index, expr)?;
                let item = self
                    .ast
                    .roots
                    .items
                    .iter()
                    .copied()
                    .find(|&h| self.resolved.item_symbol(self.dense_index, h) == Some(sym))?;
                let Item::Const(const_def) = self.ast.items.item(item) else {
                    return None;
                };
                let const_ty = const_def
                    .type_reference
                    .is_valid()
                    .then(|| {
                        self.dense_index
                            .type_reference_slot(const_def.type_reference)
                            .and_then(|slot| self.typed.type_reference_type(slot))
                    })
                    .flatten()
                    .or(expected_type);
                self.eval_canonical_const_expr(const_def.value(), const_ty, depth + 1)
            }
            ExpressionNode::StructLiteral(lit) => {
                let data_sym = self.resolved.expression_symbol(self.dense_index, expr)?;
                let item =
                    self.ast.roots.items.iter().copied().find(|&h| {
                        self.resolved.item_symbol(self.dense_index, h) == Some(data_sym)
                    })?;
                let Item::Data(data) = self.ast.items.item(item) else {
                    return None;
                };
                let type_name = data.name.as_str(self.ast).to_owned();
                let mut field_types = Vec::new();
                for member in self.ast.items.data_members(data.members) {
                    if let syntax_trees::item::DataMember::Field(field) = member {
                        let ty = self
                            .dense_index
                            .type_reference_slot(field.type_reference)
                            .and_then(|slot| self.typed.type_reference_type(slot));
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
                    fields.push((field_name.to_owned(), decoded));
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

    fn normalized_parameterized_domain_set(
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
                        let args = self
                            .ast
                            .type_references
                            .type_reference_handles(constraint.arguments);
                        if args.is_empty() {
                            entries.push(format!("{domain_name}#{}", domain_sym.raw()));
                            continue;
                        }
                        saw_parameterized = true;
                        let mut encoded_args = Vec::with_capacity(args.len());
                        for &arg_ref in args {
                            let decoded = match self.ast.type_references.type_reference(arg_ref) {
                                TypeReferenceNode::ConstExpression(expr) => {
                                    self.eval_canonical_const_expr(*expr, None, 0)?
                                }
                                TypeReferenceNode::Named(_) => {
                                    let sym =
                                        self.resolved.type_symbol(self.dense_index, arg_ref)?;
                                    let item = self.ast.roots.items.iter().copied().find(|&h| {
                                        self.resolved.item_symbol(self.dense_index, h) == Some(sym)
                                    })?;
                                    let Item::Const(const_def) = self.ast.items.item(item) else {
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
                            encoded_args.push(canonical.encoding);
                        }
                        entries.push(format!(
                            "{domain_name}#{}<{}>",
                            domain_sym.raw(),
                            encoded_args.join(",")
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
    ) -> bool {
        let ExpressionNode::Call(call) = self.ast.expressions.expression(value) else {
            return false;
        };
        let Some(callee_sym) = self
            .dense_index
            .expression_slot(value)
            .and_then(|slot| self.typed.call_target_for_expression(slot))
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
            return false;
        };
        let Some(&item_handle) = self.ast.roots.items.iter().find(|&&h| {
            self.resolved
                .item_symbol(self.dense_index, h)
                .map(SymbolId::raw)
                == Some(callee_sym)
        }) else {
            return false;
        };
        let Item::Machine(machine) = self.ast.items.item(item_handle) else {
            return false;
        };
        if !machine.type_parameters.is_empty() || machine.spelling.is_some() {
            return false;
        }
        let Some(&entry_handle) = self.ast.items.state_handles(machine.states).first() else {
            return false;
        };
        let entry_state = self.ast.items.state(entry_handle);
        let Some((actual_set, actual_param)) =
            self.normalized_parameterized_domain_set(entry_state.return_type)
        else {
            return false;
        };
        let Some((expected_set, expected_param)) =
            self.normalized_parameterized_domain_set(expected_ref)
        else {
            return false;
        };
        if !actual_param && !expected_param {
            return false;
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
            return true;
        }
        true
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

    pub(super) fn type_statement(&mut self, handle: StatementHandle, return_type: TypeId) {
        match self.ast.statements.statement(handle) {
            StatementNode::LocalData(local) => {
                let local_name = local.name.as_str(self.ast);
                if local.pattern_fields.is_empty()
                    && self
                        .active_generic_params
                        .iter()
                        .any(|gp| gp.is_const && gp.param_name == local_name)
                {
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        local.name.source_span(),
                        None,
                        None,
                        format!(
                            "binding `{local_name}` conflicts with an existing name: a static value with this name is still visible"
                        ),
                    );
                }
                let is_record_pattern =
                    local.role == language_core::LocalBindingRole::RecordPattern;
                let mut pattern_variant_name: Option<String> = None;
                let mut annotated_type = if local.type_reference.is_valid() {
                    if is_record_pattern
                        && let Some(resolved_sym) = self
                            .resolved
                            .type_symbol(self.dense_index, local.type_reference)
                        && let Some((owner_sym, ordinal)) =
                            self.resolved.variant_owner(resolved_sym)
                        && let Some(&variant_index) =
                            self.data_variant_by_ordinal.get((owner_sym.raw(), ordinal))
                        && let Some(variant_entry) = self.data_variants.get(variant_index)
                    {
                        pattern_variant_name = Some(variant_entry.variant_name.to_owned());
                        match self
                            .ast
                            .type_references
                            .type_reference(local.type_reference)
                        {
                            TypeReferenceNode::Generic { arguments, .. } => {
                                let lowered_args: Option<Vec<u32>> = self
                                    .ast
                                    .type_references
                                    .type_reference_handles(*arguments)
                                    .iter()
                                    .map(|&arg| {
                                        self.lower_type_reference(arg, local.name.source_span())
                                            .map(TypeId::raw)
                                    })
                                    .collect();
                                lowered_args.map(|args| {
                                    self.typed
                                        .type_pool
                                        .intern_generic_instance(owner_sym.raw(), &args)
                                })
                            }
                            TypeReferenceNode::Named(_)
                            | TypeReferenceNode::Reference { .. }
                            | TypeReferenceNode::Constrained { .. }
                            | TypeReferenceNode::FixedArray { .. }
                            | TypeReferenceNode::Slice { .. }
                            | TypeReferenceNode::StaticSelection(_)
                            | TypeReferenceNode::ConstructorCarrier(_)
                            | TypeReferenceNode::Callable { .. }
                            | TypeReferenceNode::ConstExpression(_)
                            | TypeReferenceNode::SomeOpening(_)
                            | TypeReferenceNode::Unit => {
                                Some(self.typed.type_pool.intern_data(owner_sym.raw()))
                            }
                        }
                    } else {
                        self.lower_type_reference(local.type_reference, local.name.source_span())
                    }
                } else {
                    None
                };
                let outer = self.receiving.local;
                let initializer_type = if local.initial_value.is_valid() {
                    self.receiving.local = Some(local.name.as_str(self.ast));
                    let let_dest = if is_record_pattern || !local.pattern_fields.is_empty() {
                        Destination::RecordPattern
                    } else {
                        Destination::Local(local.type_reference)
                    };
                    if pattern_variant_name.is_some() {
                        // A case-headed `let` pattern may destructure either an owned sum
                        // value (`Shape`) or a borrowed sum (`@Shape` / `@mutable Shape`).
                        let init_ty = self.type_expression(local.initial_value, None);
                        if let (Some(expected_carrier), Some(actual_ty)) = (annotated_type, init_ty)
                        {
                            let peeled = self.typed.type_pool.peel_references(actual_ty);
                            if peeled == expected_carrier {
                                annotated_type = Some(actual_ty);
                                Some(actual_ty)
                            } else {
                                self.apply_at_destination(
                                    local.initial_value,
                                    expected_carrier,
                                    actual_ty,
                                    let_dest,
                                )
                            }
                        } else {
                            init_ty
                        }
                    } else if is_record_pattern && annotated_type.is_some() {
                        let init_ty = self.type_expression(local.initial_value, None);
                        if let (Some(expected), Some(actual)) = (annotated_type, init_ty) {
                            let expected_carrier = self.typed.type_pool.peel_references(expected);
                            let actual_carrier = self.typed.type_pool.peel_references(actual);
                            let expected_owner = self
                                .typed
                                .type_pool
                                .row(expected_carrier)
                                .filter(|row| {
                                    matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                                })
                                .map(|row| row.data_first);
                            let actual_owner = self
                                .typed
                                .type_pool
                                .row(actual_carrier)
                                .filter(|row| {
                                    matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                                })
                                .map(|row| row.data_first);
                            if let (Some(exp_sym), Some(act_sym)) = (expected_owner, actual_owner)
                                && exp_sym != act_sym
                            {
                                let exp_name = self
                                    .type_description(expected_carrier, 0, None)
                                    .unwrap_or_else(|| "record".to_owned());
                                let act_name = self
                                    .type_description(actual_carrier, 0, None)
                                    .unwrap_or_else(|| "record".to_owned());
                                let subject_desc = self.format_pattern_subject(local.initial_value);
                                let head_span = match self
                                    .ast
                                    .type_references
                                    .type_reference(local.type_reference)
                                {
                                    TypeReferenceNode::Named(ident)
                                    | TypeReferenceNode::Generic {
                                        base_name: ident, ..
                                    } => ident.source_span(),
                                    TypeReferenceNode::Reference { .. }
                                    | TypeReferenceNode::Constrained { .. }
                                    | TypeReferenceNode::FixedArray { .. }
                                    | TypeReferenceNode::Slice { .. }
                                    | TypeReferenceNode::StaticSelection(_)
                                    | TypeReferenceNode::ConstructorCarrier(_)
                                    | TypeReferenceNode::Callable { .. }
                                    | TypeReferenceNode::ConstExpression(_)
                                    | TypeReferenceNode::SomeOpening(_)
                                    | TypeReferenceNode::Unit => local.name.source_span(),
                                };
                                self.record_diagnostic(
                                    TypeRefusalKind::PatternMismatch,
                                    head_span,
                                    Some(expected_carrier),
                                    Some(actual_carrier),
                                    format!(
                                        "this pattern names `{exp_name}`, but `{subject_desc}` is a `{act_name}`"
                                    ),
                                );
                                Some(actual)
                            } else if expected_carrier == actual_carrier {
                                self.check_record_pattern_lifetimes(
                                    local.type_reference,
                                    local.initial_value,
                                    expected_carrier,
                                );
                                annotated_type = Some(actual);
                                Some(actual)
                            } else {
                                self.apply_at_destination(
                                    local.initial_value,
                                    expected,
                                    actual,
                                    let_dest,
                                )
                            }
                        } else {
                            init_ty
                        }
                    } else {
                        self.type_at_destination(local.initial_value, annotated_type, let_dest)
                    }
                } else {
                    None
                };
                let resolved_local_type = match (annotated_type, initializer_type) {
                    (Some(annotated), _) => Some(annotated),
                    (None, Some(inferred)) => Some(inferred),
                    (None, None) => {
                        self.record_refusal(
                            TypeRefusalKind::MissingAnnotation,
                            local.name.source_span(),
                            None,
                            None,
                        );
                        None
                    }
                };
                if let Some(local_type) = resolved_local_type {
                    if is_record_pattern {
                        self.check_positional_pattern_fields(
                            local_type,
                            local.pattern_fields,
                            Some(local.initial_value),
                            false,
                        );
                    }
                    if let Some(statement_slot) = self.dense_index.statement_slot(handle) {
                        let _ = self.typed.bind_local_type(statement_slot, local_type);
                    }
                    // Destructuring expands to unannotated locals initialized
                    // from field reads. Carry the selected field declaration
                    // through those bindings just as for a written annotation.
                    let binding_reference = if local.type_reference.is_valid() {
                        local.type_reference
                    } else {
                        self.dense_index
                            .expression_slot(local.initial_value)
                            .and_then(|slot| self.typed.binding_reference(slot))
                            .and_then(|slot| {
                                self.dense_index.type_references.handle_at(slot as usize)
                            })
                            .unwrap_or_default()
                    };
                    let domain = if local.type_reference.is_valid() {
                        let expected = self.binding_domain(local.type_reference);
                        if initializer_type.is_some() {
                            self.check_binding_domains(
                                local_type,
                                local.type_reference,
                                local.initial_value,
                                Destination::Local(local.type_reference),
                            );
                        }
                        expected
                    } else if binding_reference.is_valid() {
                        self.binding_domain(self.unwrap_transparent_alias_ref(binding_reference))
                    } else {
                        self.supplied_domain(local.initial_value)
                    };
                    if local.type_reference.is_valid() && local.initial_value.is_valid() {
                        self.check_struct_literal_field_lifetimes(
                            local.initial_value,
                            local.type_reference,
                            local_type,
                        );
                    }
                    let local_name = local.name.as_str(self.ast);
                    let local_lt = if local.type_reference.is_valid() {
                        self.state_binding_type_refs
                            .push((local_name, local.type_reference));
                        let init_opt = local
                            .initial_value
                            .is_valid()
                            .then_some(local.initial_value);
                        self.register_opened_package_binding(
                            local_name,
                            local.type_reference,
                            init_opt,
                        );
                        self.record_dependent_package_local(
                            local_name,
                            local.type_reference,
                            init_opt,
                        );
                        self.reference_lifetime(local.type_reference)
                    } else if local.initial_value.is_valid() {
                        if let Some(fref) = self.member_field_type_ref(local.initial_value)
                            && fref.is_valid()
                        {
                            self.state_binding_type_refs.push((local_name, fref));
                        }
                        self.expression_reference_lifetime(local.initial_value)
                    } else {
                        None
                    };
                    if local_lt.is_some() {
                        self.state_parameter_lifetimes.push((local_name, local_lt));
                    }
                    let local_symbol = self.resolved.local_symbol(self.dense_index, handle);
                    if let Some(symbol) = local_symbol {
                        self.bind_symbol_type(symbol, local_type);
                    }
                    let binding_index = self.local_bindings.len();
                    self.local_borrow_bindings
                        .retain(|(index, _)| *index < binding_index);
                    let borrows_local = local.initial_value.is_valid()
                        && self.expression_borrows_local(local.initial_value);
                    let domain_unknown = !local.type_reference.is_valid()
                        && domain.is_none()
                        && (!local.initial_value.is_valid()
                            || self.known_supplied_domain(local.initial_value).is_none());
                    self.local_bindings.push(LocalBindingEntry {
                        type_reference: binding_reference,
                        symbol_id: local_symbol,
                        name_text: local_name.to_owned(),
                        type_id: local_type,
                        domain,
                        domain_unknown,
                        is_parameter: false,
                    });
                    if borrows_local {
                        self.local_borrow_bindings
                            .push((binding_index, local_name.to_owned()));
                    }
                    if !local.pattern_fields.is_empty() {
                        self.bind_pattern_fields(
                            local_type,
                            pattern_variant_name.as_deref(),
                            local.pattern_fields,
                        );
                    }
                    self.typed.metrics.local_bindings_indexed =
                        self.typed.metrics.local_bindings_indexed.saturating_add(1);
                }
                self.receiving.local = outer;
            }
            StatementNode::Assignment(assignment) => {
                self.invalidate_opened_packages_for_write(assignment.target);
                if self.is_discard_assignment_target(assignment.target) {
                    let _ = self.type_expression(assignment.value, None);
                } else {
                    let target_type = self.type_expression(assignment.target, None);
                    if let Some(carrier) = self.type_at_destination(
                        assignment.value,
                        target_type,
                        Destination::Assignment,
                    ) && let Some(binding) = self.named_binding(assignment.target)
                        && !self.binding_has_compound_domain(binding)
                        && !binding
                            .domain
                            .is_some_and(|sym| self.is_compound_domain_symbol(sym))
                    {
                        self.check_binding_domain(
                            carrier,
                            binding.domain,
                            assignment.value,
                            Destination::Assignment,
                        );
                    }
                }
            }
            StatementNode::Call(call) => {
                let _ = self.type_expression(call.expression, None);
            }
            StatementNode::Expression(expression) => {
                let _ = self.type_expression(*expression, None);
            }
            StatementNode::Transition(transition) => {
                let saved_scope_depth = self.local_bindings.len();
                let saved_equations = self.active_type_equations.len();
                let saved_variants = self.active_match_variants.len();
                for pattern in self.ast.statements.transition_patterns(transition.patterns) {
                    let subject_type = if pattern.subject.is_valid() {
                        self.type_expression(pattern.subject, None)
                    } else {
                        None
                    };
                    self.type_destructure_pattern(
                        pattern.pattern,
                        subject_type,
                        pattern.subject.is_valid().then_some(pattern.subject),
                    );
                }
                if let TransitionGuardNode::When(guard) = transition.guard {
                    self.check_bool_condition(guard);
                }
                for target_handle in transition.targets() {
                    self.type_transition_target(target_handle, return_type);
                }
                self.active_match_variants.truncate(saved_variants);
                self.active_type_equations.truncate(saved_equations);
                self.local_bindings.truncate(saved_scope_depth);
            }
            StatementNode::Dispatch(dispatch_handle) => {
                let dispatch = self.ast.statements.dispatch(*dispatch_handle);
                let mut subject_types = Vec::new();
                for &subject in self.ast.statements.expression_handles(dispatch.subjects) {
                    subject_types.push(self.type_expression(subject, None).map(|ty| (subject, ty)));
                }
                for arm in &dispatch.arms {
                    let saved_scope_depth = self.local_bindings.len();
                    let saved_equations = self.active_type_equations.len();
                    let saved_variants = self.active_match_variants.len();
                    for (slot_index, slot) in arm.patterns.iter().enumerate() {
                        self.type_match_pattern(
                            slot.pattern,
                            subject_types.get(slot_index).copied().flatten(),
                        );
                    }
                    if let TransitionGuardNode::When(guard) = arm.guard {
                        self.check_bool_condition(guard);
                    }
                    self.type_transition_target(arm.target, return_type);
                    self.active_match_variants.truncate(saved_variants);
                    self.active_type_equations.truncate(saved_equations);
                    self.local_bindings.truncate(saved_scope_depth);
                }
            }
            StatementNode::AssemblyFact(fact) => {
                self.check_bool_condition(fact.expression);
            }
            StatementNode::ProofOutputBindingStatement(binding) => {
                let _ = self.type_expression(binding.call, None);
            }
            StatementNode::RootBinding(binding) => {
                if binding.receiver.is_valid() {
                    let _ = self.type_expression(binding.receiver, None);
                }
                if binding.implementation_operand.is_valid() {
                    let _ = self.type_expression(binding.implementation_operand, None);
                }
            }
            StatementNode::Assembly(asm_handle) => {
                let graph = self.ast.statements.assembly(*asm_handle);
                for block in self.ast.statements.assembly_blocks(graph.blocks) {
                    for &instruction in self
                        .ast
                        .statements
                        .assembly_instructions(block.instructions)
                    {
                        self.type_statement(instruction, return_type);
                    }
                }
            }
            StatementNode::AuthoredAssembly(_) => {}
        }
    }

    pub(super) fn type_transition_target(
        &mut self,
        target_handle: syntax_trees::statement::TransitionTargetHandle,
        return_type: TypeId,
    ) {
        match self.ast.statements.transition_target(target_handle) {
            TransitionTargetNode::Value(expression) => {
                let _ =
                    self.type_at_destination(*expression, Some(return_type), Destination::Result);
                self.check_return_reference_lifetime(*expression, return_type);
                if self.state_return_type_ref.is_valid() {
                    self.check_binding_domains(
                        return_type,
                        self.state_return_type_ref,
                        *expression,
                        Destination::Result,
                    );
                }
            }
            TransitionTargetNode::Named(expression) => {
                let _ = self.type_expression(*expression, None);
            }
            TransitionTargetNode::Terminal => {}
        }
    }

    pub(super) fn check_return_reference_lifetime(
        &mut self,
        expression: ExpressionHandle,
        return_type: TypeId,
    ) {
        if self.typed.type_pool.kind(return_type) != Some(TypeKind::Reference) {
            self.check_escaping_local_borrow_return(expression, return_type);
            if self.state_return_type_ref.is_valid() {
                self.check_struct_literal_field_lifetimes(
                    expression,
                    self.state_return_type_ref,
                    return_type,
                );
            }
            return;
        }
        self.typed.metrics.borrow_checks = self.typed.metrics.borrow_checks.saturating_add(1);
        if self.state_return_lifetime.is_some()
            && matches!(
                self.ast.expressions.expression(expression),
                ExpressionNode::Call(_)
            )
        {
            for source in self.returned_borrow_sources(expression) {
                self.check_reference_source(source, return_type);
            }
        } else {
            self.check_reference_source(expression, return_type);
        }
    }

    pub(super) fn check_reference_source(
        &mut self,
        expression: ExpressionHandle,
        return_type: TypeId,
    ) {
        match self.ast.expressions.expression(expression) {
            ExpressionNode::Name { members, .. } => {
                let Some(ret_lt) = self.state_return_lifetime else {
                    return;
                };
                if let Some(ident) = self
                    .ast
                    .expressions
                    .identifier_path_members(*members)
                    .last()
                {
                    let name = ident.as_str(self.ast);
                    if let Some((_, param_lt_opt)) = self
                        .state_parameter_lifetimes
                        .iter()
                        .rev()
                        .find(|(param_name, _)| *param_name == name)
                    {
                        let compatible = match param_lt_opt {
                            Some(parameter) => {
                                *parameter == ret_lt || *parameter == LifetimeBinding::Static
                            }
                            None => false,
                        };
                        if !compatible {
                            self.record_diagnostic(
                                TypeRefusalKind::InvalidLifetimeArgument,
                                self.ast.expressions.source_span(expression),
                                Some(return_type),
                                None,
                                self.receiving.describe("a result lifetime relates the returned view to the input of that lifetime, but this input does not provide it".into()),
                            );
                        }
                    }
                }
            }
            ExpressionNode::Borrow(borrow) => {
                if let ExpressionNode::Name { members, .. } =
                    self.ast.expressions.expression(borrow.target)
                    && let Some(ident) = self
                        .ast
                        .expressions
                        .identifier_path_members(*members)
                        .last()
                {
                    let name = ident.as_str(self.ast);
                    let is_local_non_param = self
                        .local_bindings
                        .iter()
                        .rev()
                        .find(|binding| binding.name_text == name)
                        .is_some_and(|binding| !binding.is_parameter);
                    if is_local_non_param {
                        self.record_diagnostic(
                            TypeRefusalKind::BorrowTarget,
                            self.ast.expressions.source_span(expression),
                            Some(return_type),
                            None,
                            format!("cannot return a borrow of local `{name}` because its storage ends when this machine returns"),
                        );
                    }
                }
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => {}
        }
    }

    pub(super) fn peel_layout_storage_type_ref(
        &self,
        mut type_ref: TypeReferenceHandle,
    ) -> TypeReferenceHandle {
        for _ in 0..8 {
            if !type_ref.is_valid() {
                break;
            }
            match self.ast.type_references.type_reference(type_ref) {
                TypeReferenceNode::Constrained { base_type, .. } => type_ref = *base_type,
                TypeReferenceNode::Generic { arguments, .. }
                    if self
                        .resolved
                        .type_symbol(self.dense_index, type_ref)
                        .and_then(|sym| self.resolved.intrinsic(sym.raw()))
                        == Some(IntrinsicDeclaration::LayoutStorage) =>
                {
                    if let Some(&inner) = self
                        .ast
                        .type_references
                        .type_reference_handles(*arguments)
                        .first()
                    {
                        type_ref = inner;
                    } else {
                        break;
                    }
                }
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::FixedArray { .. }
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
        type_ref
    }

    pub(super) fn data_field_type_ref_and_lifetime_map(
        &self,
        carrier_ref: TypeReferenceHandle,
    ) -> Option<(ItemHandle, Vec<(String, LifetimeBinding)>)> {
        let unwrapped = self.peel_layout_storage_type_ref(carrier_ref);
        let TypeReferenceNode::Generic {
            lifetime_arguments, ..
        } = self.ast.type_references.type_reference(unwrapped)
        else {
            return None;
        };
        if lifetime_arguments.is_empty() {
            return None;
        }
        let owner_sym = self.resolved.type_symbol(self.dense_index, unwrapped)?;
        let data_item = self.ast.roots.items.iter().copied().find(|&item| {
            self.resolved.item_symbol(self.dense_index, item) == Some(owner_sym)
                && matches!(self.ast.items.item(item), Item::Data(_))
        })?;
        let Item::Data(data_def) = self.ast.items.item(data_item) else {
            return None;
        };
        let mut map = Vec::new();
        for (lt_param, lt_arg) in data_def
            .lifetime_parameters
            .iter()
            .zip(lifetime_arguments.iter())
        {
            if let Some(binding) = self.lifetime_binding(lt_arg.as_str(self.ast)) {
                map.push((lt_param.as_str(self.ast).to_owned(), binding));
            }
        }
        (!map.is_empty()).then_some((data_item, map))
    }

    pub(super) fn expression_reference_lifetime(
        &self,
        expr: ExpressionHandle,
    ) -> Option<LifetimeBinding> {
        if !expr.is_valid() {
            return None;
        }
        match self.ast.expressions.expression(expr) {
            ExpressionNode::Name { members, .. } => {
                let ident = self
                    .ast
                    .expressions
                    .identifier_path_members(*members)
                    .last()?;
                let name = ident.as_str(self.ast);
                self.state_parameter_lifetimes
                    .iter()
                    .rev()
                    .find(|(binding_name, _)| *binding_name == name)
                    .and_then(|(_, lt)| *lt)
            }
            ExpressionNode::Member(member) => {
                let ExpressionNode::Name { members, .. } =
                    self.ast.expressions.expression(member.receiver)
                else {
                    return None;
                };
                let ident = self
                    .ast
                    .expressions
                    .identifier_path_members(*members)
                    .last()?;
                let obj_name = ident.as_str(self.ast);
                let obj_type_ref = self
                    .state_binding_type_refs
                    .iter()
                    .rev()
                    .find(|(binding_name, _)| *binding_name == obj_name)
                    .map(|(_, tr)| *tr)?;
                let (data_item, lt_map) =
                    self.data_field_type_ref_and_lifetime_map(obj_type_ref)?;
                let Item::Data(data_def) = self.ast.items.item(data_item) else {
                    return None;
                };
                let field_name = member.member.as_str(self.ast);
                let field_type_ref = self
                    .ast
                    .items
                    .data_members(data_def.members)
                    .iter()
                    .find_map(|m| match m {
                        DataMember::Field(f) if f.name.as_str(self.ast) == field_name => {
                            Some(f.type_reference)
                        }
                        DataMember::Field(_) | DataMember::Variant(_) | DataMember::Retired(_) => {
                            None
                        }
                    })?;
                let field_unwrapped = self.peel_layout_storage_type_ref(field_type_ref);
                if let TypeReferenceNode::Reference {
                    lifetime: Some(field_lt),
                    ..
                } = self.ast.type_references.type_reference(field_unwrapped)
                {
                    let lt_name = field_lt.as_str(self.ast);
                    lt_map
                        .iter()
                        .find(|(param, _)| param == lt_name)
                        .map(|(_, binding)| *binding)
                } else {
                    None
                }
            }
            ExpressionNode::Cast(cast)
                if matches!(cast.form, language_core::cast_form::CastForm::Entry(_)) =>
            {
                self.expression_reference_lifetime(cast.value)
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        }
    }

    pub(super) fn check_struct_literal_field_lifetimes(
        &mut self,
        expression: ExpressionHandle,
        expected_type_ref: TypeReferenceHandle,
        expected_type: TypeId,
    ) {
        if !expression.is_valid() || !expected_type_ref.is_valid() {
            return;
        }
        let ExpressionNode::StructLiteral(struct_literal) =
            self.ast.expressions.expression(expression)
        else {
            return;
        };
        let Some((data_item, lt_map)) =
            self.data_field_type_ref_and_lifetime_map(expected_type_ref)
        else {
            return;
        };
        let Item::Data(data_def) = self.ast.items.item(data_item) else {
            return;
        };
        let fields = self.ast.expressions.struct_fields(struct_literal.fields);
        let data_members = self.ast.items.data_members(data_def.members);
        for field in fields {
            let field_name = field.name.as_str(self.ast);
            let Some(field_type_ref) = data_members.iter().find_map(|m| match m {
                DataMember::Field(f) if f.name.as_str(self.ast) == field_name => {
                    Some(f.type_reference)
                }
                DataMember::Field(_) | DataMember::Variant(_) | DataMember::Retired(_) => None,
            }) else {
                continue;
            };
            let field_unwrapped = self.peel_layout_storage_type_ref(field_type_ref);
            let TypeReferenceNode::Reference {
                lifetime: Some(field_lt),
                ..
            } = self.ast.type_references.type_reference(field_unwrapped)
            else {
                continue;
            };
            let lt_name = field_lt.as_str(self.ast);
            let Some(expected_lt) = lt_map
                .iter()
                .find(|(param, _)| param == lt_name)
                .map(|(_, binding)| *binding)
            else {
                continue;
            };
            let Some(actual_lt) = self.expression_reference_lifetime(field.value) else {
                continue;
            };
            if let (LifetimeBinding::Parameter(exp_idx), LifetimeBinding::Parameter(act_idx)) =
                (expected_lt, actual_lt)
                && exp_idx != act_idx
            {
                let reason = self.receiving.describe(
                    "this view is of the region of another lifetime of the machine than the field it initializes names: nothing relates two lifetimes of one machine".to_owned(),
                );
                self.record_diagnostic(
                    TypeRefusalKind::InvalidLifetimeArgument,
                    self.ast.expressions.source_span(field.value),
                    Some(expected_type),
                    None,
                    reason,
                );
            }
        }
    }

    pub(super) fn type_match_pattern(
        &mut self,
        pattern: MatchPattern,
        subject: Option<(ExpressionHandle, TypeId)>,
    ) {
        let subject_type = subject.map(|(_, ty)| ty);
        match pattern {
            MatchPattern::Wildcard => {}
            MatchPattern::Value(value) => {
                // Domain pattern arm (e.g. `Cell::Ready -> ...`): if the pattern name resolves
                // to a declared domain, it refines the scrutinee without requiring a value match.
                if let ExpressionNode::Name { .. } = self.ast.expressions.expression(value)
                    && let Some(sym) = self.resolved.expression_symbol(self.dense_index, value)
                    && self.domain_carrier_types.contains_key(sym.raw())
                {
                    if let (Some(slot), Some(subj_ty)) =
                        (self.dense_index.expression_slot(value), subject_type)
                    {
                        let _ = self.typed.bind_expression_type(slot, subj_ty);
                    }
                    return;
                }
                let expected_pattern_type =
                    subject_type.map(|ty| self.typed.type_pool.peel_references(ty));
                if let (Some((subject, actual)), Some(expected)) = (subject, expected_pattern_type)
                    && matches!(
                        self.typed.type_pool.kind(expected),
                        Some(TypeKind::Int | TypeKind::Bool | TypeKind::Float)
                    )
                    && self.refuse_implicit_read(subject, actual, expected)
                {
                    return;
                }
                if (self.resolved_variant(value).is_some()
                    || matches!(
                        self.ast.expressions.expression(value),
                        ExpressionNode::Name {
                            application: Some(app),
                            ..
                        } if app.member.is_valid()
                    ))
                    && let Some(expected_subj) = expected_pattern_type
                {
                    if let Some(pattern_ty) = self.type_expression(value, None)
                        && pattern_ty != expected_subj
                    {
                        let _ = self.apply_at_destination(
                            value,
                            pattern_ty,
                            expected_subj,
                            Destination::Pattern,
                        );
                    }
                } else {
                    let _ = self.type_at_destination(
                        value,
                        expected_pattern_type,
                        Destination::Pattern,
                    );
                }
            }
            MatchPattern::Destructure(destructure) => {
                self.type_destructure_pattern(
                    destructure,
                    subject_type,
                    subject.map(|(expr, _)| expr),
                );
            }
        }
    }

    // A saved projection keeps the head that introduced the binding. Another
    // match on the same sum can be active when the binding is read.
    pub(super) fn pattern_variant(&self, head: ExpressionHandle) -> Option<(u32, &str)> {
        self.resolved_variant(head)
            .map(|variant| (variant.owner_symbol, variant.variant_name))
    }

    pub(super) fn type_destructure_pattern(
        &mut self,
        destructure: TableDestructurePattern,
        subject_type: Option<TypeId>,
        subject_expr: Option<ExpressionHandle>,
    ) {
        let mut pattern_type = subject_type;
        if destructure.application_type.is_valid()
            && let Some(lowered) =
                self.lower_type_reference(destructure.application_type, SourceSpan::default())
        {
            if let Some(subject_ty) = subject_type {
                let peeled_subject = self.typed.type_pool.peel_references(subject_ty);
                if peeled_subject != lowered && destructure.head.is_valid() {
                    let _ = self.apply_at_destination(
                        destructure.head,
                        lowered,
                        peeled_subject,
                        Destination::Pattern,
                    );
                }
            }
            pattern_type = Some(lowered);
        }
        let mut variant_name = None;
        if destructure.head.is_valid() {
            variant_name = self
                .resolved_variant(destructure.head)
                .map(|variant| variant.variant_name);
            let head_type = if variant_name.is_some() {
                let expected = pattern_type.map(|ty| self.typed.type_pool.peel_references(ty));
                self.type_at_destination(destructure.head, expected, Destination::Pattern)
            } else {
                self.type_expression(destructure.head, pattern_type)
            };
            pattern_type = pattern_type.or(head_type);
        }
        if destructure.subject_binding.is_valid()
            && let ExpressionNode::Name { members, .. } =
                self.ast.expressions.expression(destructure.subject_binding)
            && let Some(ident) = self
                .ast
                .expressions
                .identifier_path_members(*members)
                .first()
        {
            let bound_ty = pattern_type.unwrap_or(TypeId::UNIT);
            let sym = self
                .resolved
                .expression_symbol(self.dense_index, destructure.subject_binding);
            if let Some(s) = sym {
                self.bind_symbol_type(s, bound_ty);
            }
            self.local_bindings.push(LocalBindingEntry {
                type_reference: destructure.application_type,
                symbol_id: sym,
                name_text: ident.as_str(self.ast).to_owned(),
                type_id: bound_ty,
                domain: None,
                domain_unknown: true,
                is_parameter: false,
            });
        }
        if let Some(target_ty) = pattern_type {
            if let Some(var_name) = variant_name {
                let carrier = self.typed.type_pool.peel_references(target_ty);
                if let Some(row) = self.typed.type_pool.row(carrier)
                    && matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                {
                    self.active_match_variants
                        .push((row.data_first, var_name.to_owned()));
                }
                self.push_case_type_equations_for_variant(target_ty, var_name);
            }
            let positional_failed = !destructure.subject_binding.is_valid()
                && variant_name.is_none()
                && self.check_positional_pattern_fields(
                    target_ty,
                    destructure.fields,
                    subject_expr,
                    destructure.has_rest,
                );
            if !positional_failed
                && !destructure.subject_binding.is_valid()
                && !destructure.has_rest
            {
                self.check_destructure_field_completeness(target_ty, variant_name, destructure);
            }
            let bind_target_ty = if subject_type.is_some_and(|st| {
                self.typed.type_pool.row(st).is_some_and(|row| {
                    row.kind == TypeKind::Reference && row.data_second == REFERENCE_ACCESS_MUTABLE
                })
            }) && self.typed.type_pool.kind(target_ty)
                != Some(TypeKind::Reference)
            {
                self.typed
                    .type_pool
                    .intern_reference(target_ty, REFERENCE_ACCESS_MUTABLE)
            } else {
                target_ty
            };
            self.bind_pattern_fields(bind_target_ty, variant_name, destructure.fields);
        } else {
            for field in self.ast.expressions.match_fields(destructure.fields) {
                match &field.action {
                    MatchFieldAction::Bind(bound_ident) => {
                        self.local_bindings.push(LocalBindingEntry {
                            type_reference: TypeReferenceHandle::invalid(),
                            symbol_id: None,
                            name_text: bound_ident.as_str(self.ast).to_owned(),
                            type_id: TypeId::UNIT,
                            domain: None,
                            domain_unknown: true,
                            is_parameter: false,
                        });
                    }
                    MatchFieldAction::Equal(value) => {
                        let _ = self.type_expression(*value, None);
                    }
                    MatchFieldAction::Waive => {}
                }
            }
        }
        if destructure.guard.is_valid() {
            self.check_bool_condition(destructure.guard);
        }
    }

    fn check_record_pattern_lifetimes(
        &mut self,
        pattern_head: TypeReferenceHandle,
        subject_expr: ExpressionHandle,
        expected_carrier: TypeId,
    ) {
        let Some((_, expected_map)) = self.data_field_type_ref_and_lifetime_map(pattern_head)
        else {
            return;
        };
        let actual_type_ref = match self.ast.expressions.expression(subject_expr) {
            ExpressionNode::Name { members, .. } => {
                let path = self.ast.expressions.identifier_path_members(*members);
                if path.len() == 1 {
                    let name = path[0].as_str(self.ast);
                    self.state_binding_type_refs
                        .iter()
                        .rev()
                        .find(|(binding_name, _)| *binding_name == name)
                        .map(|(_, type_ref)| *type_ref)
                } else {
                    None
                }
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        };
        let Some(mut actual_tr) = actual_type_ref else {
            return;
        };
        while let TypeReferenceNode::Reference { referee, .. }
        | TypeReferenceNode::Constrained {
            base_type: referee, ..
        } = self.ast.type_references.type_reference(actual_tr)
        {
            actual_tr = *referee;
        }
        let Some((_, actual_map)) = self.data_field_type_ref_and_lifetime_map(actual_tr) else {
            return;
        };
        for (lt_param, exp_binding) in &expected_map {
            let Some((_, act_binding)) = actual_map.iter().find(|(p, _)| p == lt_param) else {
                continue;
            };
            if let (LifetimeBinding::Parameter(exp_idx), LifetimeBinding::Parameter(act_idx)) =
                (exp_binding, act_binding)
                && exp_idx != act_idx
            {
                self.record_diagnostic(
                    TypeRefusalKind::PatternMismatch,
                    self.ast.expressions.source_span(subject_expr),
                    Some(expected_carrier),
                    Some(expected_carrier),
                    "this view is of the region of another lifetime of the machine than the record pattern names: nothing relates two lifetimes of one machine".to_owned(),
                );
                return;
            }
        }
    }

    fn format_pattern_subject(&self, expr: ExpressionHandle) -> String {
        match self.ast.expressions.expression(expr) {
            ExpressionNode::Name { members, .. } => self
                .ast
                .expressions
                .identifier_path_members(*members)
                .iter()
                .map(|ident| ident.as_str(self.ast))
                .collect::<Vec<_>>()
                .join("::"),
            ExpressionNode::Member(member) => format!(
                "{}.{}",
                self.format_pattern_subject(member.receiver),
                member.member.as_str(self.ast)
            ),
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => "this subject".to_owned(),
        }
    }

    fn check_positional_pattern_fields(
        &mut self,
        target_type: TypeId,
        fields_span: arena::HandleSpan<syntax_trees::expression::TableMatchField>,
        subject_expr: Option<ExpressionHandle>,
        has_rest_flag: bool,
    ) -> bool {
        let written_fields = self.ast.expressions.match_fields(fields_span);
        let has_positional = written_fields
            .iter()
            .any(|field| matches!(field.selector, language_core::PatternSelector::Position(_)));
        if !has_positional {
            return false;
        }
        let has_rest = has_rest_flag
            || written_fields
                .iter()
                .any(|field| matches!(field.selector, language_core::PatternSelector::Rest));
        let first_span = written_fields
            .first()
            .map(|field| field.member.source_span())
            .unwrap_or_default();
        let subject_desc = subject_expr
            .map(|expr| self.format_pattern_subject(expr))
            .unwrap_or_else(|| "this subject".to_owned());
        let carrier = self.typed.type_pool.peel_references(target_type);
        let owner_symbol = match self.typed.type_pool.row(carrier) {
            Some(row) if matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance) => {
                row.data_first
            }
            _ => {
                self.record_diagnostic(
                    TypeRefusalKind::PatternMismatch,
                    first_span,
                    Some(carrier),
                    None,
                    format!(
                        "a positional pattern decomposes a record into its fields, and `{subject_desc}` is not a record"
                    ),
                );
                return true;
            }
        };
        let type_name = self
            .type_description(carrier, 0, None)
            .unwrap_or_else(|| "record".to_owned());
        let has_variants = self
            .data_variants
            .iter()
            .any(|variant| variant.owner_symbol == owner_symbol);
        let field_count = self
            .data_fields
            .iter()
            .filter(|field| field.owner_symbol == owner_symbol)
            .count();
        if has_variants && field_count == 0 {
            self.record_diagnostic(
                TypeRefusalKind::PatternMismatch,
                first_span,
                Some(carrier),
                None,
                format!(
                    "a positional pattern decomposes a record into its fields, and `{subject_desc}` is the sum `{type_name}`: match its cases instead"
                ),
            );
            return true;
        }
        let component_count = written_fields
            .iter()
            .filter(|field| matches!(field.selector, language_core::PatternSelector::Position(_)))
            .count();
        if component_count > field_count {
            let extra_span = written_fields
                .iter()
                .find(|field| {
                    matches!(
                        field.selector,
                        language_core::PatternSelector::Position(pos) if pos as usize >= field_count
                    )
                })
                .map(|field| field.member.source_span())
                .unwrap_or(first_span);
            self.record_diagnostic(
                TypeRefusalKind::PatternMismatch,
                extra_span,
                Some(carrier),
                None,
                format!(
                    "this pattern has {component_count} components, but `{type_name}` has only {field_count} fields"
                ),
            );
            return true;
        }
        if !has_rest && component_count < field_count {
            let comp_word = if component_count == 1 {
                "component"
            } else {
                "components"
            };
            self.record_diagnostic(
                TypeRefusalKind::PatternMismatch,
                first_span,
                Some(carrier),
                None,
                format!(
                    "this pattern has {component_count} {comp_word}, but `{type_name}` has {field_count} fields: give every field a place in declaration order, or end the pattern with `..` to waive the rest"
                ),
            );
            return true;
        }
        false
    }

    fn check_destructure_field_completeness(
        &mut self,
        target_type: TypeId,
        variant_name: Option<&str>,
        destructure: TableDestructurePattern,
    ) {
        let written_fields = self.ast.expressions.match_fields(destructure.fields);
        if written_fields
            .iter()
            .any(|field| matches!(field.selector, language_core::PatternSelector::Rest))
        {
            return;
        }
        let carrier = self.typed.type_pool.peel_references(target_type);
        let owner_symbol = match self.typed.type_pool.row(carrier) {
            Some(row) if matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance) => {
                row.data_first
            }
            _ => return,
        };
        let span = if destructure.head.is_valid() {
            self.ast.expressions.source_span(destructure.head)
        } else {
            written_fields
                .first()
                .map(|field| field.member.source_span())
                .unwrap_or_default()
        };
        if let Some(var_name) = variant_name {
            let Some(variant) = self.lookup_variant_by_owner_and_name(owner_symbol, var_name)
            else {
                return;
            };
            let missing_field = variant
                .fields
                .iter()
                .find(|declared| {
                    !written_fields.iter().enumerate().any(|(position, field)| {
                        let member = field.member.as_str(self.ast);
                        let matched = match field.selector {
                            language_core::PatternSelector::Name => member == declared.field_name,
                            language_core::PatternSelector::Position(pos) => {
                                pos == declared.field_index
                            }
                            language_core::PatternSelector::Rest => true,
                        };
                        matched || (member.is_empty() && position as u32 == declared.field_index)
                    })
                })
                .map(|declared| declared.field_name.to_owned());
            if let Some(missing) = missing_field {
                self.record_diagnostic(
                    TypeRefusalKind::PatternMismatch,
                    span,
                    Some(carrier),
                    None,
                    format!("pattern omits payload field `{missing}` without `..`"),
                );
            }
        } else {
            let missing_field = self
                .data_fields
                .iter()
                .filter(|declared| declared.owner_symbol == owner_symbol)
                .find(|declared| {
                    !written_fields.iter().enumerate().any(|(position, field)| {
                        let member = field.member.as_str(self.ast);
                        let matched = match field.selector {
                            language_core::PatternSelector::Name => member == declared.field_name,
                            language_core::PatternSelector::Position(pos) => {
                                pos == declared.field_index
                            }
                            language_core::PatternSelector::Rest => true,
                        };
                        matched || (member.is_empty() && position as u32 == declared.field_index)
                    })
                })
                .map(|declared| declared.field_name.to_owned());
            if let Some(missing) = missing_field {
                self.record_diagnostic(
                    TypeRefusalKind::PatternMismatch,
                    span,
                    Some(carrier),
                    None,
                    format!("pattern omits field `{missing}` without `..`"),
                );
            }
        }
    }

    pub(super) fn bind_pattern_fields(
        &mut self,
        target_type: TypeId,
        variant_name: Option<&str>,
        fields: arena::HandleSpan<syntax_trees::expression::TableMatchField>,
    ) {
        let carrier = self.typed.type_pool.peel_references(target_type);
        let (owner_symbol, bindings) = match self.typed.type_pool.row(carrier) {
            Some(row) if row.kind == TypeKind::Data => (Some(row.data_first), Vec::new()),
            Some(row) if row.kind == TypeKind::GenericInstance => {
                let type_args = self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third)
                    .to_vec();
                let bindings =
                    generic_bindings_for_owner(&self.generic_params, row.data_first, &type_args);
                (Some(row.data_first), bindings)
            }
            _ => (None, Vec::new()),
        };

        for (position, field) in self.ast.expressions.match_fields(fields).iter().enumerate() {
            let field_name = field.member.as_str(self.ast);
            let field_declaration = owner_symbol.and_then(|owner| {
                if let Some(var_name) = variant_name
                    && let Some(variant) = self.lookup_variant_by_owner_and_name(owner, var_name)
                {
                    return variant
                        .fields
                        .iter()
                        .find(|pf| {
                            (!field_name.is_empty() && pf.field_name == field_name)
                                || (field_name.is_empty() && pf.field_index == position as u32)
                        })
                        .map(|payload| (payload.field_type, payload.field_type_ref));
                }
                let position = field_name.is_empty().then_some(position as u32);
                let declaration = self.data_field(owner, field_name, position)?;
                Some((declaration.field_type, declaration.field_type_ref))
            });
            let field_reference = field_declaration
                .map_or(TypeReferenceHandle::invalid(), |(_, reference)| reference);
            let raw_field_type = field_declaration.map(|(ty, _)| ty);
            let field_domain = self.binding_domain(field_reference).or_else(|| {
                self.binding_domain(self.unwrap_transparent_alias_ref(field_reference))
            });
            let field_domain_unknown = field_domain.is_none()
                && (raw_field_type.is_none()
                    || raw_field_type.is_some_and(|ty| {
                        self.typed
                            .type_pool
                            .kind(self.typed.type_pool.peel_references(ty))
                            == Some(TypeKind::GenericParam)
                    })
                    || (field_reference.is_valid()
                        && self.has_compound_domain_constraint(field_reference)));
            let mut field_type =
                raw_field_type.map(|ty| substitute_type(&mut self.typed.type_pool, ty, &bindings));
            let target_is_mutable_ref = self.typed.type_pool.row(target_type).is_some_and(|row| {
                row.kind == TypeKind::Reference && row.data_second == REFERENCE_ACCESS_MUTABLE
            });
            if target_is_mutable_ref
                && let Some(ft) = field_type
                && matches!(
                    self.typed.type_pool.kind(ft),
                    Some(TypeKind::Data | TypeKind::GenericInstance | TypeKind::Array)
                )
            {
                field_type = Some(
                    self.typed
                        .type_pool
                        .intern_reference(ft, REFERENCE_ACCESS_MUTABLE),
                );
            }
            let field_type_ref = if variant_name.is_none() {
                owner_symbol.and_then(|owner| {
                    self.data_fields
                        .iter()
                        .find(|entry| {
                            entry.owner_symbol == owner
                                && ((!field_name.is_empty() && entry.field_name == field_name)
                                    || (field_name.is_empty()
                                        && entry.field_index == position as u32))
                        })
                        .map(|entry| entry.field_type_ref)
                })
            } else {
                None
            };
            match &field.action {
                MatchFieldAction::Bind(bound_ident) => {
                    let bound_name = bound_ident.as_str(self.ast);
                    if let Some(type_ref) = field_type_ref
                        && type_ref.is_valid()
                    {
                        self.state_binding_type_refs.push((bound_name, type_ref));
                    }
                    self.local_bindings.push(LocalBindingEntry {
                        type_reference: field_reference,
                        symbol_id: None,
                        name_text: bound_name.to_owned(),
                        type_id: field_type.unwrap_or(TypeId::UNIT),
                        domain: field_domain,
                        domain_unknown: field_domain_unknown,
                        is_parameter: false,
                    });
                }
                MatchFieldAction::Equal(value) => {
                    let _ = self.type_expression_with_expected(*value, field_type);
                }
                MatchFieldAction::Waive => {}
            }
        }
    }

    pub(super) fn check_bool_condition(&mut self, expression: ExpressionHandle) {
        let Some(condition_type) = self.type_expression(expression, Some(TypeId::BOOL)) else {
            return;
        };
        if !self.is_boolean_carrier(condition_type)
            && condition_type != TypeId::NEVER
            && !self.refuse_implicit_read(expression, condition_type, TypeId::BOOL)
        {
            self.record_refusal(
                TypeRefusalKind::NonBoolCondition,
                self.ast.expressions.source_span(expression),
                Some(TypeId::BOOL),
                Some(condition_type),
            );
        }
    }

    fn collect_some_openings_in_type_ref(
        &self,
        handle: TypeReferenceHandle,
        names: &mut Vec<&'input str>,
        symbols: &mut Vec<SymbolId>,
        depth: u8,
    ) {
        if !handle.is_valid() || depth > 12 {
            return;
        }
        match self.ast.type_references.type_reference(handle) {
            TypeReferenceNode::SomeOpening(ident) => {
                names.push(ident.as_str(self.ast));
                if let Some(sym) = self.resolved.type_symbol(self.dense_index, handle) {
                    symbols.push(sym);
                }
            }
            TypeReferenceNode::Reference { referee, .. } => {
                self.collect_some_openings_in_type_ref(*referee, names, symbols, depth + 1);
            }
            TypeReferenceNode::Constrained { base_type, .. } => {
                self.collect_some_openings_in_type_ref(*base_type, names, symbols, depth + 1);
            }
            TypeReferenceNode::FixedArray { element_type, .. }
            | TypeReferenceNode::Slice { element_type } => {
                self.collect_some_openings_in_type_ref(*element_type, names, symbols, depth + 1);
            }
            TypeReferenceNode::Generic { arguments, .. } => {
                for &arg in self.ast.type_references.type_reference_handles(*arguments) {
                    self.collect_some_openings_in_type_ref(arg, names, symbols, depth + 1);
                }
            }
            TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Named(_)
            | TypeReferenceNode::Unit => {}
        }
    }

    fn type_ref_mentions_any_witness(
        &self,
        handle: TypeReferenceHandle,
        names: &[&str],
        symbols: &[SymbolId],
        depth: u8,
    ) -> bool {
        if !handle.is_valid() || depth > 12 {
            return false;
        }
        match self.ast.type_references.type_reference(handle) {
            TypeReferenceNode::Named(ident) => {
                let text = ident.as_str(self.ast);
                names.contains(&text)
                    || self
                        .resolved
                        .type_symbol(self.dense_index, handle)
                        .is_some_and(|sym| symbols.contains(&sym))
            }
            TypeReferenceNode::Reference { referee, .. } => {
                self.type_ref_mentions_any_witness(*referee, names, symbols, depth + 1)
            }
            TypeReferenceNode::Constrained { base_type, .. } => {
                self.type_ref_mentions_any_witness(*base_type, names, symbols, depth + 1)
            }
            TypeReferenceNode::FixedArray { element_type, .. }
            | TypeReferenceNode::Slice { element_type } => {
                self.type_ref_mentions_any_witness(*element_type, names, symbols, depth + 1)
            }
            TypeReferenceNode::Generic { arguments, .. } => self
                .ast
                .type_references
                .type_reference_handles(*arguments)
                .iter()
                .any(|&arg| self.type_ref_mentions_any_witness(arg, names, symbols, depth + 1)),
            TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => false,
        }
    }

    pub(super) fn type_ref_mentions_opened_witness(&self, handle: TypeReferenceHandle) -> bool {
        self.state_opened_packages.iter().any(|pkg| {
            self.type_ref_mentions_any_witness(handle, &pkg.witness_names, &pkg.witness_symbols, 0)
        })
    }

    pub(super) fn register_opened_package_binding(
        &mut self,
        binder_name: &'input str,
        type_ref: TypeReferenceHandle,
        initializer: Option<ExpressionHandle>,
    ) {
        let mut witness_names = Vec::new();
        let mut witness_symbols = Vec::new();
        self.collect_some_openings_in_type_ref(
            type_ref,
            &mut witness_names,
            &mut witness_symbols,
            0,
        );
        if witness_names.is_empty() && witness_symbols.is_empty() {
            return;
        }
        let collection_root = initializer.and_then(|mut expr| {
            for _ in 0..4 {
                match self.ast.expressions.expression(expr) {
                    ExpressionNode::Borrow(borrow) => expr = borrow.target,
                    ExpressionNode::Indexed(indexed) => {
                        if let ExpressionNode::Name { members, .. } =
                            self.ast.expressions.expression(indexed.collection)
                        {
                            let path = self.ast.expressions.identifier_path_members(*members);
                            if path.len() == 1 {
                                return Some(path[0].as_str(self.ast));
                            }
                        }
                        return None;
                    }
                    ExpressionNode::Match(_)
                    | ExpressionNode::Block(_)
                    | ExpressionNode::SavedSubject(_)
                    | ExpressionNode::ArrayLiteral(_)
                    | ExpressionNode::Atomic(_)
                    | ExpressionNode::Binary(_)
                    | ExpressionNode::Boolean(_)
                    | ExpressionNode::Cast(_)
                    | ExpressionNode::Call(_)
                    | ExpressionNode::Float(_)
                    | ExpressionNode::UndeterminedNaN(_)
                    | ExpressionNode::Integer(_)
                    | ExpressionNode::Membership(_)
                    | ExpressionNode::Member(_)
                    | ExpressionNode::Name { .. }
                    | ExpressionNode::Range(_)
                    | ExpressionNode::RequirementBinding(_)
                    | ExpressionNode::StructLiteral(_)
                    | ExpressionNode::String(_)
                    | ExpressionNode::Unary(_)
                    | ExpressionNode::TypeExpression(_)
                    | ExpressionNode::ZeroValue(_) => return None,
                }
            }
            None
        });
        self.state_opened_packages.push(super::OpenedPackageState {
            binder_name,
            witness_names,
            witness_symbols,
            collection_root,
            dependent_locals: Vec::new(),
            invalidated: false,
        });
    }

    fn record_dependent_package_local(
        &mut self,
        local_name: &'input str,
        type_ref: TypeReferenceHandle,
        initializer: Option<ExpressionHandle>,
    ) {
        if self.state_opened_packages.is_empty() {
            return;
        }
        let recv_name = initializer.and_then(|expr| {
            if let ExpressionNode::Member(member) = self.ast.expressions.expression(expr)
                && let ExpressionNode::Name { members, .. } =
                    self.ast.expressions.expression(member.receiver)
            {
                let path = self.ast.expressions.identifier_path_members(*members);
                if path.len() == 1 {
                    return Some(path[0].as_str(self.ast));
                }
            }
            None
        });
        for idx in 0..self.state_opened_packages.len() {
            let pkg_binder = self.state_opened_packages[idx].binder_name;
            let mentions = {
                let pkg = &self.state_opened_packages[idx];
                self.type_ref_mentions_any_witness(
                    type_ref,
                    &pkg.witness_names,
                    &pkg.witness_symbols,
                    0,
                )
            };
            if mentions || recv_name == Some(pkg_binder) {
                self.state_opened_packages[idx]
                    .dependent_locals
                    .push(local_name);
            }
        }
    }

    fn invalidate_opened_packages_for_write(&mut self, target: ExpressionHandle) {
        if self.state_opened_packages.is_empty() || !target.is_valid() {
            return;
        }
        match self.ast.expressions.expression(target) {
            ExpressionNode::Unary(unary)
                if unary.operator == syntax_trees::expression::UnaryOperator::Dereference =>
            {
                if let ExpressionNode::Name { members, .. } =
                    self.ast.expressions.expression(unary.operand)
                {
                    let path = self.ast.expressions.identifier_path_members(*members);
                    if path.len() == 1 {
                        let name = path[0].as_str(self.ast);
                        for pkg in &mut self.state_opened_packages {
                            if pkg.binder_name == name {
                                pkg.invalidated = true;
                            }
                        }
                    }
                }
            }
            ExpressionNode::Indexed(indexed) => {
                if let ExpressionNode::Name { members, .. } =
                    self.ast.expressions.expression(indexed.collection)
                {
                    let path = self.ast.expressions.identifier_path_members(*members);
                    if path.len() == 1 {
                        let name = path[0].as_str(self.ast);
                        for pkg in &mut self.state_opened_packages {
                            if pkg.collection_root == Some(name) {
                                pkg.invalidated = true;
                            }
                        }
                    }
                }
            }
            ExpressionNode::Name { members, .. } => {
                let path = self.ast.expressions.identifier_path_members(*members);
                if path.len() == 1 {
                    let name = path[0].as_str(self.ast);
                    for pkg in &mut self.state_opened_packages {
                        if pkg.binder_name == name || pkg.collection_root == Some(name) {
                            pkg.invalidated = true;
                        }
                    }
                }
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => {}
        }
    }
}
