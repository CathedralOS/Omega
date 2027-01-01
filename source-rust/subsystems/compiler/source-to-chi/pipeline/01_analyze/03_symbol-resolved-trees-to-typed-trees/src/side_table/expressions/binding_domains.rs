// Local-binding lookup, domain constraint resolution, expansion, and supplied-domain queries.

use super::*;

#[inline]
fn has_at_least_two_double_colons(bytes: &[u8]) -> bool {
    let mut found = 0u8;
    let mut cursor = 0usize;
    while cursor + 1 < bytes.len() {
        if bytes[cursor] == b':' && bytes[cursor + 1] == b':' {
            found += 1;
            if found >= 2 {
                return true;
            }
            cursor += 2;
        } else {
            cursor += 1;
        }
    }
    false
}

#[inline]
fn last_double_colon_segment(text: &str) -> &str {
    let bytes = text.as_bytes();
    let mut cursor = bytes.len();
    while cursor >= 2 {
        if bytes[cursor - 2] == b':' && bytes[cursor - 1] == b':' {
            return &text[cursor..];
        }
        cursor -= 1;
    }
    text
}

enum DomainOperand<'a> {
    Binding(&'a LocalBindingEntry<'a>),
    DeclaredConstant(TypeReferenceHandle),
    Expression(ExpressionHandle),
}

impl<'input> SideTableTyper<'input> {
    pub(super) fn check_callable_binding_machine_collision(
        &mut self,
        name: &str,
        binding_type: TypeId,
        span: SourceSpan,
    ) {
        if name.is_empty() || name == "_" {
            return;
        }
        let carrier = self.typed.type_pool.peel_references(binding_type);
        if self.typed.type_pool.kind(carrier) != Some(TypeKind::Machine) {
            return;
        }
        let collides_nested = self
            .active_machine_states
            .iter()
            .any(|(machine_name, _)| *machine_name == name);
        let collides_same_file = self.ast.roots.items.iter().any(|&item_handle| {
            matches!(
                self.ast.items.item(item_handle),
                Item::Machine(machine)
                    if machine.name.source_span().source_id == span.source_id
                        && machine.name.as_str(self.ast) == name
            )
        });
        if collides_nested || collides_same_file {
            self.record_diagnostic(
                TypeRefusalKind::ContractMismatch,
                span,
                None,
                Some(binding_type),
                format!(
                    "callable binding `{name}` collides with a visible machine of the same name; rename the binding"
                ),
            );
        }
    }

    pub(super) fn lookup_local(
        &self,
        symbol: Option<SymbolId>,
        name_text: &str,
    ) -> Option<&LocalBindingEntry<'input>> {
        match (symbol, name_text.is_empty()) {
            (Some(sym), false) => {
                self.local_bindings.iter().rev().find(|binding| {
                    binding.symbol_id == Some(sym) || binding.name_text == name_text
                })
            }
            (Some(sym), true) => self
                .local_bindings
                .iter()
                .rev()
                .find(|binding| binding.symbol_id == Some(sym)),
            (None, false) => self
                .local_bindings
                .iter()
                .rev()
                .find(|binding| binding.name_text == name_text),
            (None, true) => None,
        }
    }

    pub(super) fn constrained_binding(
        &self,
        reference: TypeReferenceHandle,
        expand_aliases: bool,
    ) -> Option<TypeReferenceHandle> {
        let reference = if expand_aliases {
            self.unwrap_transparent_alias_ref(reference)
        } else {
            reference
        };
        if !reference.is_valid() {
            return None;
        }
        match self.ast.type_references.type_reference(reference) {
            TypeReferenceNode::Constrained { .. } => Some(reference),
            TypeReferenceNode::Reference { referee, .. } => {
                self.constrained_binding(*referee, expand_aliases)
            }
            TypeReferenceNode::Generic { arguments, .. } => {
                if self
                    .resolved
                    .type_symbol(self.dense_index, reference)
                    .and_then(|symbol| self.resolved.intrinsic(symbol.raw()))
                    == Some(IntrinsicDeclaration::Atomic)
                    && let [inner] = self.ast.type_references.type_reference_handles(*arguments)
                {
                    self.constrained_binding(*inner, expand_aliases)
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

    pub(super) fn binding_constraint(
        &self,
        reference: TypeReferenceHandle,
        ordinal: usize,
    ) -> Option<SymbolId> {
        self.resolved
            .constraint_domain(self.dense_index, reference, ordinal)
            .or_else(|| {
                (ordinal == 0)
                    .then(|| self.resolved.type_symbol(self.dense_index, reference))
                    .flatten()
            })
    }

    pub(super) fn binding_domain(&self, reference: TypeReferenceHandle) -> Option<SymbolId> {
        self.binding_constraint(self.constrained_binding(reference, false)?, 0)
    }

    pub(super) fn named_binding(
        &self,
        value: ExpressionHandle,
    ) -> Option<&LocalBindingEntry<'input>> {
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
    pub(super) fn is_compound_domain_symbol(&self, domain_sym: SymbolId) -> bool {
        self.domain_definition(domain_sym).is_some_and(|domain| {
            domain.alias.is_some()
                || has_at_least_two_double_colons(domain.name.as_str(self.ast).as_bytes())
        })
    }

    pub(super) fn has_compound_domain_constraint(&self, reference: TypeReferenceHandle) -> bool {
        let Some(reference) = self.constrained_binding(reference, true) else {
            return false;
        };
        matches!(self.ast.type_references.type_reference(reference),
            TypeReferenceNode::Constrained { constraints, .. } if constraints.len() > 1)
            || self
                .binding_constraint(reference, 0)
                .is_some_and(|symbol| self.is_compound_domain_symbol(symbol))
    }

    pub(super) fn binding_has_compound_domain(&self, binding: &LocalBindingEntry<'_>) -> bool {
        self.has_compound_domain_constraint(
            self.unwrap_transparent_alias_ref(binding.type_reference),
        )
    }

    // Inference diagnoses cycles, but a later use can still query the domains
    // of a refused constant. Follow each initializer at most once per query.
    fn domain_operand(
        &self,
        mut value: ExpressionHandle,
        visited: &mut arena::EpochMarks,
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
            let Item::Const(constant) = self.root_declaration(symbol)? else {
                return None;
            };
            if constant.type_reference.is_valid() {
                return Some(DomainOperand::DeclaredConstant(constant.type_reference));
            }
            let index = symbol.raw() - 1;
            if index as usize >= visited.len() || !visited.mark(index) {
                return None;
            }
            value = constant.value();
        }
        None
    }

    pub(super) fn known_supplied_domain(
        &self,
        value: ExpressionHandle,
    ) -> Option<Option<SymbolId>> {
        use language_core::cast_form::{CastEntryKind, CastForm};

        let operand = {
            let mut visited = self.domain_visits.borrow_mut();
            visited.clear_and_resize(self.const_values_by_symbol.len());
            self.domain_operand(value, &mut visited)?
        };
        let value = match operand {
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
            ExpressionNode::Cast(cast_handle) => {
                let cast = self.ast.expressions.cast(*cast_handle);
                if matches!(cast.form, CastForm::Entry(_))
                    && matches!(
                        self.ast.expressions.expression(cast.value),
                        ExpressionNode::Cast(inner_handle)
                            if matches!(
                                self.ast.expressions.cast(*inner_handle).form,
                                CastForm::Entry(_)
                            )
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
            | ExpressionNode::Membership(_)
            | ExpressionNode::StructLiteral(_) => Some(None),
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
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        }
    }

    pub(super) fn member_field(
        &self,
        value: ExpressionHandle,
    ) -> Option<(TypeId, TypeReferenceHandle)> {
        let ExpressionNode::Member(member_handle) = self.ast.expressions.expression(value) else {
            return None;
        };
        let member = self.ast.expressions.member(*member_handle);
        let receiver_slot = self.dense_index.expression_slot(member.receiver)?;
        let receiver_type = self.read_expression_type(receiver_slot)?;
        let carrier = self.typed.type_pool.peel_references(receiver_type);
        let owner = match self.typed.type_pool.row(carrier) {
            Some(row) if matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance) => {
                row.data_first
            }
            _ => return None,
        };
        let field_name = member.member.as_str(self.ast);
        let position = if field_name.is_empty() {
            Some(member.position?)
        } else {
            None
        };
        let field = self.data_field(owner, field_name, position)?;
        Some((field.field_type, field.field_type_ref))
    }

    // A concrete field without a domain is known to be plain. Substitution
    // and compound constraints can still supply domains at specialization.
    pub(super) fn field_domain_unresolved(
        &self,
        type_id: TypeId,
        reference: TypeReferenceHandle,
    ) -> bool {
        let pool = &self.typed.type_pool;
        pool.kind(pool.peel_references(type_id)) == Some(TypeKind::GenericParam)
            || self.has_compound_domain_constraint(reference)
    }

    pub(super) fn supplied_domain(&self, value: ExpressionHandle) -> Option<SymbolId> {
        if let Some(domain) = self.known_supplied_domain(value).flatten() {
            return Some(domain);
        }
        let (_, fref) = self.member_field(value)?;
        let unwrapped = self.unwrap_transparent_alias_ref(fref);
        self.binding_domain(fref)
            .or_else(|| self.binding_domain(unwrapped))
    }

    pub(super) fn is_policy_domain(&self, domain_sym: SymbolId) -> bool {
        self.domain_definition(domain_sym).is_some_and(|domain| {
            let short = last_double_colon_segment(domain.name.as_str(self.ast));
            matches!(short, "Wrapping" | "Saturating" | "Trapping")
                && !domain.type_parameters.is_empty()
        })
    }

    pub(super) fn domain_short_name(&self, domain_sym: SymbolId) -> &str {
        self.domain_definition(domain_sym)
            .map(|domain| last_double_colon_segment(domain.name.as_str(self.ast)))
            .unwrap_or("<domain>")
    }

    pub(super) fn find_domain_symbol_by_name_and_carrier(
        &self,
        name: &str,
        carrier_prefix: &str,
    ) -> Option<SymbolId> {
        let qualified = if name.contains("::") || carrier_prefix.is_empty() {
            None
        } else {
            Some(format!("{carrier_prefix}::{name}"))
        };
        self.all_domain_items.iter().find_map(|&item| {
            if let Item::Domain(domain) = self.ast.items.item(item) {
                let dname = domain.name.as_str(self.ast);
                if dname == name
                    || qualified.as_deref() == Some(dname)
                    || (!carrier_prefix.is_empty()
                        && dname.starts_with(carrier_prefix)
                        && dname
                            .strip_suffix(name)
                            .is_some_and(|prefix| prefix.ends_with("::")))
                {
                    return self.resolved.item_symbol(self.dense_index, item);
                }
            }
            None
        })
    }

    pub(super) fn domain_ancestors(&self, domain_sym: SymbolId, out: &mut Vec<SymbolId>) {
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

    pub(super) fn expand_domain_alias_leaves(
        &self,
        symbol: SymbolId,
        out: &mut Vec<SymbolId>,
        seen: &mut Vec<SymbolId>,
    ) {
        if seen.contains(&symbol) {
            return;
        }
        seen.push(symbol);
        let Some(domain) = self.domain_definition(symbol) else {
            out.push(symbol);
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
            out.push(symbol);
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
        out.sort_by_key(|symbol| symbol.raw());
        out.dedup();
    }

    pub(super) fn binding_domains(&self, reference: TypeReferenceHandle) -> Option<Vec<SymbolId>> {
        let mut domains = Vec::new();
        let Some(reference) = self.constrained_binding(reference, false) else {
            return Some(domains);
        };
        let TypeReferenceNode::Constrained { constraints, .. } =
            self.ast.type_references.type_reference(reference)
        else {
            return None;
        };
        for ordinal in 0..self.ast.type_references.constraints(*constraints).len() {
            let symbol = self.binding_constraint(reference, ordinal)?;
            if !self.is_tracked_domain(symbol) {
                return None;
            }
            self.expand_domain_symbol_full(symbol, &mut domains);
        }
        Some(domains)
    }

    // A domain Stage 03 can account for exactly: a declared, non-const-indexed,
    // access-policy-free domain (including arithmetic policy domains).
    pub(super) fn is_tracked_domain(&self, symbol: SymbolId) -> bool {
        self.domain_definition(symbol).is_some_and(|domain| {
            self.ast
                .items
                .type_parameters(domain.type_parameters)
                .iter()
                .all(|parameter| matches!(parameter.kind, TypeParameterKind::Type))
                && domain.index_arguments.is_empty()
                && domain.access_policy.is_none()
        })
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
                if let Some(sym) = self.binding_constraint(*type_ref, ordinal)
                    && self.is_policy_domain(sym)
                {
                    return Some(sym);
                }
            }
        }
        None
    }

    pub(super) fn known_supplied_domains(&self, value: ExpressionHandle) -> Option<Vec<SymbolId>> {
        self.known_supplied_domains_with_depth(value, 0)
    }

    fn known_supplied_domains_with_depth(
        &self,
        mut value: ExpressionHandle,
        depth: u8,
    ) -> Option<Vec<SymbolId>> {
        use language_core::cast_form::{CastEntryKind, CastForm};

        if depth >= 16 {
            return None;
        }
        let mut entries = Vec::new();
        let mut domains = loop {
            let operand = {
                let mut visited = self.domain_visits.borrow_mut();
                visited.clear_and_resize(self.const_values_by_symbol.len());
                self.domain_operand(value, &mut visited)?
            };
            value = match operand {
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
                | ExpressionNode::Membership(_)
                | ExpressionNode::StructLiteral(_) => break Vec::new(),
                ExpressionNode::Cast(cast_handle) => {
                    let cast = self.ast.expressions.cast(*cast_handle);
                    match cast.form {
                        CastForm::Value => break Vec::new(),
                        CastForm::Entry(entry) if !entry.slice_element => {
                            let symbol =
                                self.resolved.expression_symbol(self.dense_index, value)?;
                            if !self.is_tracked_domain(symbol) {
                                return None;
                            }
                            entries.push((entry.kind, symbol));
                            value = cast.value;
                        }
                        CastForm::Recast(_) | CastForm::Entry(_) => return None,
                    }
                }
                ExpressionNode::Binary(binary) => {
                    if self
                        .dense_index
                        .expression_slot(value)
                        .and_then(|slot| self.read_call_target(slot))
                        .is_some()
                    {
                        return None;
                    }
                    match binary.operator {
                        BinaryOperator::And
                        | BinaryOperator::Or
                        | BinaryOperator::Equal
                        | BinaryOperator::NotEqual
                        | BinaryOperator::Less
                        | BinaryOperator::LessOrEqual
                        | BinaryOperator::Greater
                        | BinaryOperator::GreaterOrEqual => break Vec::new(),
                        BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight => {
                            let left =
                                self.known_supplied_domains_with_depth(binary.left, depth + 1)?;
                            if left.len() <= 1
                                && left.iter().all(|&domain| self.is_policy_domain(domain))
                            {
                                break left;
                            }
                            return None;
                        }
                        BinaryOperator::Add
                        | BinaryOperator::Subtract
                        | BinaryOperator::Multiply
                        | BinaryOperator::Divide
                        | BinaryOperator::Modulo
                        | BinaryOperator::BitwiseAnd
                        | BinaryOperator::BitwiseOr
                        | BinaryOperator::BitwiseXor => {
                            let left =
                                self.known_supplied_domains_with_depth(binary.left, depth + 1)?;
                            let right =
                                self.known_supplied_domains_with_depth(binary.right, depth + 1)?;
                            let left_domains_supported = left.len() <= 1
                                && left.iter().all(|&domain| self.is_policy_domain(domain));
                            let right_domains_supported = right.len() <= 1
                                && right.iter().all(|&domain| self.is_policy_domain(domain));
                            if !left_domains_supported || !right_domains_supported {
                                return None;
                            }
                            match (left.first().copied(), right.first().copied()) {
                                (None, None) => break Vec::new(),
                                (Some(policy), None) | (None, Some(policy)) => break vec![policy],
                                (Some(left_policy), Some(right_policy))
                                    if left_policy == right_policy =>
                                {
                                    break vec![left_policy];
                                }
                                (Some(_), Some(_)) => return None,
                            }
                        }
                    }
                }
                ExpressionNode::Unary(unary) => match unary.operator {
                    UnaryOperator::LogicalNot => break Vec::new(),
                    UnaryOperator::BitwiseNot => {
                        let operand =
                            self.known_supplied_domains_with_depth(unary.operand, depth + 1)?;
                        if operand.len() <= 1
                            && operand.iter().all(|&domain| self.is_policy_domain(domain))
                        {
                            break operand;
                        }
                        return None;
                    }
                    UnaryOperator::Dereference => return None,
                },
                ExpressionNode::Name { .. }
                | ExpressionNode::Match(_)
                | ExpressionNode::Block(_)
                | ExpressionNode::SavedSubject(_)
                | ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::Atomic(_)
                | ExpressionNode::Call(_)
                | ExpressionNode::UndeterminedNaN(_)
                | ExpressionNode::Indexed(_)
                | ExpressionNode::Member(_)
                | ExpressionNode::Borrow(_)
                | ExpressionNode::Range(_)
                | ExpressionNode::RequirementBinding(_)
                | ExpressionNode::String(_)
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
}
