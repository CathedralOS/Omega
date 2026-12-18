//! Boundary retained-custody and escaping-local-borrow checks for Stage 03.
//!
//! 1. **Outbound custody (`wiki/spec/build/foreign_storage.md#outbound-custody`):**
//!    A boundary trait requirement cannot turn a borrowed input (a reference or a
//!    lifetime-carrying value) into owned content-bearing custody. Any content-bearing
//!    domain on the result, on a result field, or in an `ensures result in D` fact must
//!    either come from an owned input carrying `D`, or be carried by a reference / a
//!    result type whose lifetime arguments name the borrowed input's lifetime.
//! 2. **Escaping local borrows (`wiki/spec/language/lifetimes.md#returned-views`):**
//!    When a machine's declared return type carries one of the machine's declared
//!    lifetimes (either directly as `@'a T` or on a lifetime-parameterized data type
//!    like `Pending<'a>`), returning a borrow of local non-parameter storage â€” directly
//!    or through a call whose result lifetime is tied to that borrowed argument â€” is
//!    refused with `Storage for `<name>` does not outlive the call`.

use super::{
    CapabilityContractKind, DataDefinition, DataMember, ExpressionHandle, ExpressionNode, Item,
    SideTableTyper, StateSignature, SymbolId, TraitDefinition, TypeId, TypeReferenceHandle,
    TypeReferenceNode, TypeRefusalKind,
};

/// One formal as the outbound custody rule reads it.
struct CustodyInput {
    name: String,
    /// A reference, or a value whose type carries a lifetime argument: it
    /// holds a loan rather than owned content.
    borrowed: bool,
    lifetimes: Vec<String>,
    /// Content-bearing domains its type declares, at any field depth.
    domains: Vec<SymbolId>,
}

/// A content-bearing domain on part of a boundary requirement's result.
struct CustodyOutput {
    domain: SymbolId,
    carrier: TypeReferenceHandle,
    through_field: bool,
}

/// Bounds the walk through nested field types.
const FIELD_DEPTH: usize = 8;

impl SideTableTyper<'_> {
    /// Reject any boundary trait requirement whose result declares content-bearing
    /// custody that no owned input carries and no result lifetime ties to the
    /// borrowed input it can only come from.
    pub(super) fn check_boundary_retained_custody(&mut self) {
        let content_domains = self.collect_content_bearing_domains();
        if content_domains.is_empty() {
            return;
        }
        let mut diagnostics = Vec::new();
        for &item_handle in &self.ast.roots.items {
            let Item::Trait(trait_def) = self.ast.items.item(item_handle) else {
                continue;
            };
            if !trait_def.is_boundary {
                continue;
            }
            for &sig_handle in self.ast.items.state_signatures(trait_def.machines) {
                let signature = self.ast.items.state_signature(sig_handle);
                if let Some((span, message)) =
                    self.check_requirement_custody(trait_def, signature, &content_domains)
                {
                    diagnostics.push((span, message));
                }
            }
        }
        for (span, message) in diagnostics {
            self.record_diagnostic(TypeRefusalKind::ContractMismatch, span, None, None, message);
        }
    }

    fn collect_content_bearing_domains(&self) -> Vec<SymbolId> {
        let mut domains = Vec::new();
        for &item_handle in &self.ast.roots.items {
            let Item::Machine(machine) = self.ast.items.item(item_handle) else {
                continue;
            };
            let is_content_projection = self
                .ast
                .items
                .satisfies_clauses(machine.satisfies)
                .iter()
                .any(|clause| {
                    let trait_name = clause.trait_name.as_str(self.ast);
                    (trait_name == "Content" || trait_name.ends_with("::Content"))
                        && clause
                            .requirement
                            .as_ref()
                            .is_some_and(|req| req.as_str(self.ast) == "project")
                });
            if !is_content_projection {
                continue;
            }
            let Some(machine_symbol) = self.resolved.item_symbol(self.dense_index, item_handle)
            else {
                continue;
            };
            if let Some(owner_domain) = self.resolved.attached_owner(machine_symbol)
                && !domains.contains(&owner_domain)
            {
                domains.push(owner_domain);
            }
        }
        domains
    }

    fn check_requirement_custody(
        &self,
        declaration: &TraitDefinition,
        signature: &StateSignature,
        content_domains: &[SymbolId],
    ) -> Option<(source_text::SourceSpan, String)> {
        let inputs: Vec<CustodyInput> = self
            .ast
            .items
            .state_parameters(signature.parameters)
            .iter()
            .map(|&param_handle| {
                let param = self.ast.items.state_parameter(param_handle);
                self.custody_input(
                    param.name.as_str(self.ast),
                    param.type_reference,
                    content_domains,
                )
            })
            .collect();
        let source = inputs
            .iter()
            .find(|input| input.borrowed && !input.domains.is_empty())?;
        let mut outputs = Vec::new();
        self.content_outputs(
            signature.return_type,
            false,
            0,
            content_domains,
            &mut outputs,
        );
        for contract in self.ast.items.capability_contracts(signature.contracts) {
            if !matches!(contract.kind, CapabilityContractKind::Ensures) {
                continue;
            }
            for fact in self.ast.items.proof_facts(contract.facts) {
                let (value_expression, domain_members, expression_handle) = match fact {
                    super::ProofFact::Membership(membership) => (
                        membership.value,
                        self.ast.items.identifier_path_members(membership.domain),
                        None,
                    ),
                    super::ProofFact::Expression(handle) => {
                        match self.ast.expressions.expression(*handle) {
                            ExpressionNode::Membership(membership) => (
                                membership.value,
                                self.ast
                                    .expressions
                                    .identifier_path_members(membership.domain),
                                Some(*handle),
                            ),
                            _ => continue,
                        }
                    }
                };
                if !self.expression_names_reserved_result(value_expression) {
                    continue;
                }
                let Some(domain_symbol) =
                    self.resolve_membership_domain_symbol(domain_members, expression_handle)
                else {
                    continue;
                };
                if content_domains.contains(&domain_symbol) {
                    outputs.push(CustodyOutput {
                        domain: domain_symbol,
                        carrier: signature.return_type,
                        through_field: false,
                    });
                }
            }
        }
        for output in outputs {
            if inputs
                .iter()
                .any(|input| !input.borrowed && input.domains.contains(&output.domain))
            {
                continue;
            }
            let carried = self.carrier_lifetimes(output.carrier);
            if self.is_reference_type_ref(output.carrier)
                || inputs.iter().any(|input| {
                    input.borrowed
                        && input
                            .lifetimes
                            .iter()
                            .any(|lifetime| carried.contains(lifetime))
                })
            {
                continue;
            }
            return Some((
                signature.name.source_span(),
                format!(
                    concat!(
                        "callable `{}::{}` returns content-bearing custody `{}` sourced only from ",
                        "borrowed parameter `{}`{}: an owned result cannot retain a borrowed input's ",
                        "content; consume an owned input that carries it, or return a result whose ",
                        "lifetime names the borrow",
                    ),
                    declaration.name.as_str(self.ast),
                    signature.name.as_str(self.ast),
                    self.custody_domain_label(output.domain),
                    source.name,
                    if output.through_field {
                        " through a structural field"
                    } else {
                        ""
                    },
                ),
            ));
        }
        None
    }

    fn custody_input(
        &self,
        name: &str,
        reference: TypeReferenceHandle,
        content_domains: &[SymbolId],
    ) -> CustodyInput {
        let mut domains = Vec::new();
        let mut outputs = Vec::new();
        self.content_outputs(reference, false, 0, content_domains, &mut outputs);
        for output in outputs {
            if !domains.contains(&output.domain) {
                domains.push(output.domain);
            }
        }
        let (borrowed, lifetimes) = match self.unconstrained_type_ref(reference) {
            Some(TypeReferenceNode::Reference { lifetime, .. }) => (
                true,
                lifetime
                    .iter()
                    .map(|ident| ident.as_str(self.ast).to_owned())
                    .collect(),
            ),
            _ => {
                let lifetimes = self.carrier_lifetimes(reference);
                (!lifetimes.is_empty(), lifetimes)
            }
        };
        CustodyInput {
            name: name.to_owned(),
            borrowed,
            lifetimes,
            domains,
        }
    }

    fn unconstrained_type_ref(
        &self,
        mut reference: TypeReferenceHandle,
    ) -> Option<&TypeReferenceNode> {
        loop {
            if !reference.is_valid() {
                return None;
            }
            match self.ast.type_references.type_reference(reference) {
                TypeReferenceNode::Constrained { base_type, .. } => reference = *base_type,
                node => return Some(node),
            }
        }
    }

    fn is_reference_type_ref(&self, reference: TypeReferenceHandle) -> bool {
        matches!(
            self.unconstrained_type_ref(reference),
            Some(TypeReferenceNode::Reference { .. })
        )
    }

    /// Lifetime arguments written on the carrier itself.
    fn carrier_lifetimes(&self, reference: TypeReferenceHandle) -> Vec<String> {
        match self.unconstrained_type_ref(reference) {
            Some(TypeReferenceNode::Generic {
                lifetime_arguments, ..
            }) => lifetime_arguments
                .iter()
                .map(|ident| ident.as_str(self.ast).to_owned())
                .collect(),
            Some(TypeReferenceNode::Reference {
                lifetime: Some(lifetime),
                ..
            }) => vec![lifetime.as_str(self.ast).to_owned()],
            _ => Vec::new(),
        }
    }

    fn custody_domain_label(&self, domain: SymbolId) -> String {
        for &item_handle in &self.ast.roots.items {
            if self.resolved.item_symbol(self.dense_index, item_handle) == Some(domain)
                && let Item::Domain(definition) = self.ast.items.item(item_handle)
            {
                return definition.name.as_str(self.ast).to_owned();
            }
        }
        "the domain".to_owned()
    }

    fn expression_names_reserved_result(&self, expression: ExpressionHandle) -> bool {
        let ExpressionNode::Name {
            members,
            application: None,
        } = self.ast.expressions.expression(expression)
        else {
            return false;
        };
        let [member] = self.ast.expressions.identifier_path_members(*members) else {
            return false;
        };
        member.as_str(self.ast) == "result"
    }

    fn resolve_membership_domain_symbol(
        &self,
        domain_members: &[syntax_trees::identifier::Identifier],
        expression_handle: Option<ExpressionHandle>,
    ) -> Option<SymbolId> {
        let proof_symbol = domain_members
            .last()
            .and_then(|member| {
                let span = member.source_span();
                let mut matches = self
                    .resolved
                    .proof_memberships
                    .iter()
                    .filter_map(|&(position, symbol)| (position == span).then_some(symbol));
                let selected = matches.next()?;
                matches.all(|symbol| symbol == selected).then_some(selected)
            })
            .or_else(|| {
                expression_handle
                    .and_then(|handle| self.resolved.expression_symbol(self.dense_index, handle))
            });
        if proof_symbol.is_some() {
            return proof_symbol;
        }
        let full_name = domain_members
            .iter()
            .map(|ident| ident.as_str(self.ast))
            .collect::<Vec<_>>()
            .join("::");
        let find_by_name = |candidate: &str| {
            let mut found = None;
            for &item_handle in &self.ast.roots.items {
                let Item::Domain(definition) = self.ast.items.item(item_handle) else {
                    continue;
                };
                let Some(symbol) = self.resolved.item_symbol(self.dense_index, item_handle) else {
                    continue;
                };
                if definition.name.as_str(self.ast) == candidate
                    || self.resolved.domain_named(symbol.raw(), candidate)
                {
                    if found.is_some() {
                        return None;
                    }
                    found = Some(symbol);
                }
            }
            found
        };
        if let Some(found) = find_by_name(&full_name) {
            return Some(found);
        }
        if domain_members.len() >= 2 {
            let first = domain_members[0].as_str(self.ast);
            if first.starts_with('|') && first.ends_with('|') {
                let unqualified = domain_members[1..]
                    .iter()
                    .map(|ident| ident.as_str(self.ast))
                    .collect::<Vec<_>>()
                    .join("::");
                return find_by_name(&unqualified);
            }
        }
        None
    }

    fn data_definition_by_symbol(&self, symbol: SymbolId) -> Option<&DataDefinition> {
        for &item_handle in &self.ast.roots.items {
            if self.resolved.item_symbol(self.dense_index, item_handle) == Some(symbol)
                && let Item::Data(definition) = self.ast.items.item(item_handle)
            {
                return Some(definition);
            }
        }
        None
    }

    /// Each content-bearing domain the written type declares, with the
    /// carrier that holds it, descending into record fields.
    fn content_outputs(
        &self,
        reference: TypeReferenceHandle,
        through_field: bool,
        depth: usize,
        content_domains: &[SymbolId],
        outputs: &mut Vec<CustodyOutput>,
    ) {
        if !reference.is_valid() || depth > FIELD_DEPTH {
            return;
        }
        let mut carrier = reference;
        loop {
            match self.ast.type_references.type_reference(carrier) {
                TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                } => {
                    for (ordinal, _) in self
                        .ast
                        .type_references
                        .constraints(*constraints)
                        .iter()
                        .enumerate()
                    {
                        if let Some(domain_symbol) =
                            self.resolved
                                .constraint_domain(self.dense_index, carrier, ordinal)
                            && content_domains.contains(&domain_symbol)
                        {
                            outputs.push(CustodyOutput {
                                domain: domain_symbol,
                                carrier: reference,
                                through_field,
                            });
                        }
                    }
                    carrier = *base_type;
                }
                TypeReferenceNode::Reference { referee, .. } => carrier = *referee,
                _ => break,
            }
        }
        let Some(symbol) = self.resolved.type_symbol(self.dense_index, carrier) else {
            return;
        };
        let Some(data) = self.data_definition_by_symbol(symbol) else {
            return;
        };
        for member in self.ast.items.data_members(data.members) {
            if let DataMember::Field(field) = member {
                self.content_outputs(
                    field.type_reference,
                    true,
                    depth + 1,
                    content_domains,
                    outputs,
                );
            }
        }
    }

    /// Collect all lifetime names written anywhere in a declared type reference.
    pub(super) fn written_lifetimes_in_type_ref(
        &self,
        reference: TypeReferenceHandle,
        lifetimes: &mut Vec<String>,
    ) {
        if !reference.is_valid() {
            return;
        }
        match self.ast.type_references.type_reference(reference) {
            TypeReferenceNode::Reference {
                referee, lifetime, ..
            } => {
                if let Some(lifetime) = lifetime {
                    lifetimes.push(lifetime.as_str(self.ast).to_owned());
                }
                self.written_lifetimes_in_type_ref(*referee, lifetimes);
            }
            TypeReferenceNode::Generic {
                lifetime_arguments,
                arguments,
                ..
            } => {
                lifetimes.extend(
                    lifetime_arguments
                        .iter()
                        .map(|name| name.as_str(self.ast).to_owned()),
                );
                for &argument in self.ast.type_references.type_reference_handles(*arguments) {
                    self.written_lifetimes_in_type_ref(argument, lifetimes);
                }
            }
            TypeReferenceNode::Constrained { base_type, .. } => {
                self.written_lifetimes_in_type_ref(*base_type, lifetimes);
            }
            TypeReferenceNode::FixedArray { element_type, .. }
            | TypeReferenceNode::Slice { element_type } => {
                self.written_lifetimes_in_type_ref(*element_type, lifetimes);
            }
            _ => {}
        }
    }

    pub(super) fn type_ref_has_declared_lifetime(&self, reference: TypeReferenceHandle) -> bool {
        let mut lifetimes = Vec::new();
        self.written_lifetimes_in_type_ref(reference, &mut lifetimes);
        lifetimes
            .iter()
            .any(|name| self.active_lifetimes.iter().any(|active| active == name))
    }

    /// Check whether a returned value borrows local non-parameter storage to
    /// satisfy a declared lifetime on the enclosing state's return type.
    pub(super) fn check_escaping_local_borrow_return(
        &mut self,
        expression: ExpressionHandle,
        return_type: TypeId,
    ) {
        if !self.state_return_has_declared_lifetime {
            return;
        }
        let unwrapped = self.unwrap_transparent_return_expr(expression);
        if let ExpressionNode::StructLiteral(literal) = self.ast.expressions.expression(unwrapped) {
            for field in self.ast.expressions.struct_fields(literal.fields) {
                self.check_escaping_local_borrow_return(field.value, return_type);
            }
            return;
        }
        match self.ast.expressions.expression(unwrapped) {
            ExpressionNode::Borrow(borrow) => {
                if let Some(name) = self.local_non_param_borrow_target(borrow.target) {
                    self.record_diagnostic(
                        TypeRefusalKind::BorrowTarget,
                        self.ast.expressions.source_span(unwrapped),
                        Some(return_type),
                        None,
                        format!(
                            "Storage for `{name}` does not outlive the call, so local storage cannot establish that promise"
                        ),
                    );
                }
            }
            ExpressionNode::Call(call) => {
                let Some((callee_params, callee_return)) =
                    self.callee_signature_refs(unwrapped, call.callee)
                else {
                    return;
                };
                let mut callee_result_lifetimes = Vec::new();
                self.written_lifetimes_in_type_ref(callee_return, &mut callee_result_lifetimes);
                if callee_result_lifetimes.is_empty() {
                    return;
                }
                let call_arguments = self.ast.expressions.expression_handles(call.arguments);
                let mut param_lifetimes = Vec::new();
                let mut violation = None;
                for (position, &param_handle) in callee_params.iter().enumerate() {
                    let param = self.ast.items.state_parameter(param_handle);
                    param_lifetimes.clear();
                    self.written_lifetimes_in_type_ref(param.type_reference, &mut param_lifetimes);
                    if !param_lifetimes
                        .iter()
                        .any(|name| callee_result_lifetimes.contains(name))
                    {
                        continue;
                    }
                    let Some(&arg_handle) = call_arguments.get(position) else {
                        continue;
                    };
                    let unwrapped_arg = self.unwrap_transparent_return_expr(arg_handle);
                    if let ExpressionNode::Borrow(borrow) =
                        self.ast.expressions.expression(unwrapped_arg)
                        && let Some(name) = self.local_non_param_borrow_target(borrow.target)
                    {
                        violation = Some((self.ast.expressions.source_span(unwrapped_arg), name));
                        break;
                    }
                }
                if let Some((span, name)) = violation {
                    self.record_diagnostic(
                        TypeRefusalKind::BorrowTarget,
                        span,
                        Some(return_type),
                        None,
                        format!(
                            "Storage for `{name}` does not outlive the call, so local storage cannot establish that promise"
                        ),
                    );
                }
            }
            _ => {}
        }
    }

    fn unwrap_transparent_return_expr(&self, mut handle: ExpressionHandle) -> ExpressionHandle {
        for _ in 0..8 {
            match self.ast.expressions.expression(handle) {
                ExpressionNode::Cast(cast)
                    if matches!(cast.form, language_core::cast_form::CastForm::Entry(_)) =>
                {
                    handle = cast.value;
                }
                _ => break,
            }
        }
        handle
    }

    fn local_non_param_borrow_target(&self, target: ExpressionHandle) -> Option<String> {
        // A range borrows the array storage itself. A local reference or
        // slice, in contrast, can forward externally owned backing storage.
        let (target, indexed) = match self.ast.expressions.expression(target) {
            ExpressionNode::Indexed(indexed) => (indexed.collection, true),
            _ => (target, false),
        };
        let ExpressionNode::Name { members, .. } = self.ast.expressions.expression(target) else {
            return None;
        };
        let ident = self
            .ast
            .expressions
            .identifier_path_members(*members)
            .last()?;
        let name = ident.as_str(self.ast);
        let symbol = self.resolved.expression_symbol(self.dense_index, target);
        let is_local_non_param = self
            .local_bindings
            .iter()
            .rev()
            .find(|binding| binding.name_text == name)
            .is_some_and(|binding| {
                !binding.is_parameter
                    && (!indexed
                        || (binding.symbol_id == symbol
                            && self.typed.type_pool.kind(binding.type_id)
                                == Some(super::TypeKind::Array)))
            });
        is_local_non_param.then(|| name.to_owned())
    }

    fn callee_signature_refs(
        &self,
        call_handle: ExpressionHandle,
        callee_handle: ExpressionHandle,
    ) -> Option<(
        &[syntax_trees::item::StateParameterHandle],
        TypeReferenceHandle,
    )> {
        if let Some(slot) = self.dense_index.expression_slot(call_handle)
            && let Some(method_id) = self.typed.trait_method(slot)
            && let Some(schema) = self
                .trait_schemas
                .iter()
                .find(|schema| schema.symbol_id == method_id.trait_symbol)
            && let Some(method) = schema.methods.get(method_id.signature_index as usize)
        {
            let sig = self.ast.items.state_signature(method.signature_handle);
            return Some((
                self.ast.items.state_parameters(sig.parameters),
                sig.return_type,
            ));
        }
        let symbol = self
            .resolved
            .expression_symbol(self.dense_index, call_handle)
            .or_else(|| {
                self.resolved
                    .expression_symbol(self.dense_index, callee_handle)
            })?;
        for &item_handle in &self.ast.roots.items {
            if self.resolved.item_symbol(self.dense_index, item_handle) == Some(symbol)
                && let Item::Machine(machine) = self.ast.items.item(item_handle)
                && let Some(&first_state_handle) =
                    self.ast.items.state_handles(machine.states).first()
            {
                let state = self.ast.items.state(first_state_handle);
                return Some((
                    self.ast.items.state_parameters(state.parameters),
                    state.return_type,
                ));
            }
        }
        None
    }
}
