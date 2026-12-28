// Named package-opening bindings, operation-record literal validation, and service reaches.

use super::*;

impl<'input> SideTableTyper<'input> {
    pub(super) fn record_expression_type(&mut self, handle: ExpressionHandle, type_id: TypeId) {
        if let Some(slot) = self.dense_index.expression_slot(handle) {
            self.write_expression_type(slot, type_id);
        }
        self.bump_typed_expressions();
    }

    pub(super) fn append_named_opening_bindings(
        &mut self,
        receiver: ExpressionHandle,
        owner_symbol: u32,
        bindings: &mut Vec<(u32, TypeId)>,
    ) {
        let ExpressionNode::Name {
            members,
            application: None,
        } = self.ast.expressions.expression(receiver)
        else {
            return;
        };
        let [identifier] = self.ast.expressions.identifier_path_members(*members) else {
            return;
        };
        let binding_name = identifier.as_str(self.ast);
        let Some(mut type_ref) = self
            .state_binding_type_refs
            .iter()
            .rev()
            .find(|(name, _)| *name == binding_name)
            .map(|(_, reference)| *reference)
        else {
            return;
        };
        loop {
            match self.ast.type_references.type_reference(type_ref) {
                TypeReferenceNode::Reference { referee, .. } => type_ref = *referee,
                TypeReferenceNode::Constrained { base_type, .. } => type_ref = *base_type,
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
        let TypeReferenceNode::Generic { arguments, .. } =
            self.ast.type_references.type_reference(type_ref)
        else {
            return;
        };
        let argument_handles = self.ast.type_references.type_reference_handles(*arguments);
        for (argument_index, &argument_handle) in argument_handles.iter().enumerate() {
            if !matches!(
                self.ast.type_references.type_reference(argument_handle),
                TypeReferenceNode::SomeOpening(_)
            ) {
                continue;
            }
            let Some(opened_symbol) = self.resolved.type_symbol(self.dense_index, argument_handle)
            else {
                continue;
            };
            let Some(param_symbol) = self
                .generic_params
                .param_by_index(owner_symbol, argument_index as u32)
                .filter(|entry| entry.public_index.is_none())
                .and_then(|entry| entry.param_symbol)
            else {
                continue;
            };
            let opened_type = self
                .symbol_type(opened_symbol)
                .unwrap_or_else(|| self.typed.type_pool.intern_data(opened_symbol.raw()));
            bindings.push((param_symbol.raw(), opened_type));
        }
    }

    pub(super) fn validate_operation_record_literal(
        &mut self,
        owner_symbol: u32,
        struct_literal: &syntax_trees::expression::TableStructLiteral,
        span: SourceSpan,
    ) {
        let Some(Item::Trait(trait_def)) =
            SymbolId::new(owner_symbol).and_then(|symbol| self.root_declaration(symbol))
        else {
            return;
        };
        let base_trait = trait_def
            .refines
            .and_then(|ref_h| self.resolved.type_symbol(self.dense_index, ref_h))
            .and_then(|symbol| {
                let Item::Trait(base) = self.root_declaration(symbol)? else {
                    return None;
                };
                Some(base)
            });
        let effective_trait = base_trait.unwrap_or(trait_def);
        let wildcard_reach_closed = trait_def.refinement_clauses.iter().any(|clause| {
            clause.requirement.is_none()
                && !clause
                    .signature
                    .service_reach_keyword_source_spans
                    .is_empty()
        });
        let wildcard_allowed_reaches: Vec<SymbolId> = trait_def
            .refinement_clauses
            .iter()
            .filter(|clause| clause.requirement.is_none())
            .flat_map(|clause| {
                self.ast
                    .type_references
                    .type_reference_handles(clause.signature.service_reaches)
                    .iter()
                    .filter_map(|&reach_ref| self.resolved.type_symbol(self.dense_index, reach_ref))
            })
            .collect();

        for &sig_handle in self.ast.items.state_signatures(effective_trait.machines) {
            let signature = self.ast.items.state_signature(sig_handle);
            let method_name = signature.name.as_str(self.ast);
            if !signature.type_parameters.is_empty() {
                self.record_diagnostic(
                    TypeRefusalKind::ContractMismatch,
                    span,
                    None,
                    None,
                    format!(
                        "runtime operation record cannot materialize open generic member `{method_name}`"
                    ),
                );
                return;
            }
            let matching_clause = trait_def.refinement_clauses.iter().find(|clause| {
                clause
                    .requirement
                    .as_ref()
                    .is_some_and(|req| req.as_str(self.ast) == method_name)
            });
            let reach_closed = !signature.service_reach_keyword_source_spans.is_empty()
                || wildcard_reach_closed
                || matching_clause.is_some_and(|clause| {
                    !clause
                        .signature
                        .service_reach_keyword_source_spans
                        .is_empty()
                });
            if !reach_closed {
                self.record_diagnostic(
                    TypeRefusalKind::ContractMismatch,
                    span,
                    None,
                    None,
                    "runtime callable has an open service ceiling; write `reaches none` for empty reach or name the permitted services".to_owned(),
                );
                return;
            }
            let mut allowed_reaches: Vec<SymbolId> = self
                .ast
                .type_references
                .type_reference_handles(signature.service_reaches)
                .iter()
                .filter_map(|&reach_ref| self.resolved.type_symbol(self.dense_index, reach_ref))
                .collect();
            if wildcard_reach_closed {
                allowed_reaches = wildcard_allowed_reaches.clone();
            }
            if let Some(clause) = matching_clause
                && !clause
                    .signature
                    .service_reach_keyword_source_spans
                    .is_empty()
            {
                allowed_reaches = self
                    .ast
                    .type_references
                    .type_reference_handles(clause.signature.service_reaches)
                    .iter()
                    .filter_map(|&reach_ref| self.resolved.type_symbol(self.dense_index, reach_ref))
                    .collect();
            }
            for field in self.ast.expressions.struct_fields(struct_literal.fields) {
                if field.name.as_str(self.ast) != method_name {
                    continue;
                }
                let Some(val_sym) = self
                    .resolved
                    .expression_symbol(self.dense_index, field.value)
                else {
                    continue;
                };
                let selected_reaches = self.machine_service_reaches_for_symbol(val_sym);
                if selected_reaches
                    .iter()
                    .any(|service| !allowed_reaches.contains(service))
                {
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        field.name.source_span(),
                        None,
                        None,
                        "selected machine exceeds the callable service ceiling".to_owned(),
                    );
                }
            }
        }
    }

    pub(super) fn machine_service_reaches_for_symbol(&self, symbol: SymbolId) -> Vec<SymbolId> {
        if let Some(Item::Machine(machine)) = self.root_declaration(symbol) {
            return self
                .ast
                .type_references
                .type_reference_handles(machine.service_reaches)
                .iter()
                .filter_map(|&reach_ref| self.resolved.type_symbol(self.dense_index, reach_ref))
                .collect();
        }
        if let Some(owner) = self.resolved.conformance_member_owner(symbol)
            && let Some(Item::Conformance(conf)) = self.root_declaration(owner)
        {
            for (ordinal, member) in self
                .ast
                .items
                .conformance_members(conf.members)
                .iter()
                .enumerate()
            {
                if let syntax_trees::item::ConformanceMember::Machine(machine) = member
                    && self
                        .resolved
                        .conformance_member_symbol(owner.raw(), ordinal)
                        == Some(symbol)
                {
                    return self
                        .ast
                        .type_references
                        .type_reference_handles(machine.service_reaches)
                        .iter()
                        .filter_map(|&reach_ref| {
                            self.resolved.type_symbol(self.dense_index, reach_ref)
                        })
                        .collect();
                }
            }
        }
        Vec::new()
    }
}
