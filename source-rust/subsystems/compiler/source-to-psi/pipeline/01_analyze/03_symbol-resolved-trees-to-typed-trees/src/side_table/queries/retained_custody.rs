// We enforce outbound boundary custody (borrowed inputs cannot yield owned content-bearing custody) and reject local non-parameter borrows escaping through a machine's declared return lifetime.

use super::{
    CapabilityContractKind, DataDefinition, DataMember, ExpressionHandle, ExpressionNode, Item,
    LifetimeBinding, SideTableTyper, StateSignature, SymbolId, TraitDefinition, TypeId, TypeKind,
    TypeReferenceHandle, TypeReferenceNode, TypeRefusalKind,
};
use syntax_trees::{SyntaxTrees, identifier::Identifier};

// Keep the first operand in a register. Only branching walks need arena
// storage. No handles escape a walk, including an early positive verdict.
struct CustodyWalk<'walk> {
    next: Option<(ExpressionHandle, bool)>,
    spill: std::cell::RefMut<'walk, arena::Arena<(ExpressionHandle, bool)>>,
}

impl CustodyWalk<'_> {
    fn push(&mut self, operand: (ExpressionHandle, bool)) {
        if let Some(previous) = self.next.replace(operand) {
            self.spill.insert(previous);
        }
    }

    fn pop(&mut self) -> Option<(ExpressionHandle, bool)> {
        let operand = self.next.take()?;
        if let Some(&previous) = self.spill.storage_slice().last() {
            self.next = Some(previous);
            let remaining = self.spill.len() - 1;
            self.spill.rewind_appended(remaining);
        }
        Some(operand)
    }
}

struct CustodyInput<'input> {
    name: &'input str,           // Parameter spelling used in diagnostic messages.
    borrowed: bool, // True for `@T` or any type carrying a lifetime argument (holds a loan, not owned content).
    lifetimes: Vec<&'input str>, // Lifetime names bound on this input; matched against result carriers.
    domains: Vec<SymbolId>, // Content-bearing domains declared on this parameter at any field depth.
}

struct CustodyOutput {
    domain: SymbolId, // Content-bearing domain demanded by the result or an `ensures result in D` fact.
    carrier: TypeReferenceHandle, // The type reference carrying `domain`, checked for reference/lifetime ties.
    through_field: bool, // True when discovered inside a nested record field rather than directly on the return type.
}

// Bounds recursive field-type walks so cyclic or deeply nested data definitions cannot diverge.
const FIELD_DEPTH: usize = 8;

impl<'input> SideTableTyper<'input> {
    fn custody_walk(&self, expression: ExpressionHandle, outer: bool) -> CustodyWalk<'_> {
        let mut spill = self.custody_work.borrow_mut();
        if !spill.storage_slice().is_empty() {
            spill.rewind_appended(0);
        }
        CustodyWalk {
            next: Some((expression, outer)),
            spill,
        }
    }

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
                    (trait_name == "Measure" || trait_name.ends_with("::Measure"))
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
                            ExpressionNode::Membership(membership_handle) => {
                                let membership =
                                    self.ast.expressions.membership(*membership_handle);
                                (
                                    membership.value,
                                    self.ast
                                        .expressions
                                        .identifier_path_members(membership.domain),
                                    Some(*handle),
                                )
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
                            | ExpressionNode::Member(_)
                            | ExpressionNode::Borrow(_)
                            | ExpressionNode::Name { .. }
                            | ExpressionNode::Range(_)
                            | ExpressionNode::RequirementBinding(_)
                            | ExpressionNode::StructLiteral(_)
                            | ExpressionNode::String(_)
                            | ExpressionNode::Unary(_)
                            | ExpressionNode::TypeExpression(_)
                            | ExpressionNode::ZeroValue(_) => continue,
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
        name: &'input str,
        reference: TypeReferenceHandle,
        content_domains: &[SymbolId],
    ) -> CustodyInput<'input> {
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
                    .map(|ident| ident.as_str(self.ast))
                    .collect(),
            ),
            _ => {
                let lifetimes = self.carrier_lifetimes(reference);
                (!lifetimes.is_empty(), lifetimes)
            }
        };
        CustodyInput {
            name,
            borrowed,
            lifetimes,
            domains,
        }
    }

    fn unconstrained_type_ref(
        &self,
        mut reference: TypeReferenceHandle,
    ) -> Option<&'input TypeReferenceNode> {
        loop {
            if !reference.is_valid() {
                return None;
            }
            match self.ast.type_references.type_reference(reference) {
                TypeReferenceNode::Constrained { base_type, .. } => reference = *base_type,
                node @ TypeReferenceNode::Reference { .. }
                | node @ TypeReferenceNode::FixedArray { .. }
                | node @ TypeReferenceNode::Slice { .. }
                | node @ TypeReferenceNode::Generic { .. }
                | node @ TypeReferenceNode::StaticSelection(_)
                | node @ TypeReferenceNode::ConstructorCarrier(_)
                | node @ TypeReferenceNode::Callable { .. }
                | node @ TypeReferenceNode::ConstExpression(_)
                | node @ TypeReferenceNode::Named(_)
                | node @ TypeReferenceNode::SomeOpening(_)
                | node @ TypeReferenceNode::Unit => return Some(node),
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
    fn carrier_lifetimes(&self, reference: TypeReferenceHandle) -> Vec<&'input str> {
        match self.unconstrained_type_ref(reference) {
            Some(TypeReferenceNode::Generic {
                lifetime_arguments, ..
            }) => lifetime_arguments
                .iter()
                .map(|ident| ident.as_str(self.ast))
                .collect(),
            Some(TypeReferenceNode::Reference {
                lifetime: Some(lifetime),
                ..
            }) => vec![lifetime.as_str(self.ast)],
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

    pub(super) fn resolve_membership_domain_symbol(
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

    pub(super) fn data_definition_by_symbol(
        &self,
        symbol: SymbolId,
    ) -> Option<&'input DataDefinition> {
        let Item::Data(definition) = self.root_declaration(symbol)? else {
            return None;
        };
        Some(definition)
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
    #[deny(clippy::wildcard_enum_match_arm)]
    pub(super) fn written_lifetimes_in_type_ref<'a>(
        &self,
        reference: TypeReferenceHandle,
        lifetimes: &mut Vec<&'a str>,
    ) where
        'input: 'a,
    {
        Self::collect_written_lifetimes(self.ast, reference, lifetimes);
    }

    #[deny(clippy::wildcard_enum_match_arm)]
    fn collect_written_lifetimes<'a>(
        ast: &'a syntax_trees::SyntaxTrees,
        reference: TypeReferenceHandle,
        lifetimes: &mut Vec<&'a str>,
    ) {
        if !reference.is_valid() {
            return;
        }
        match ast.type_references.type_reference(reference) {
            TypeReferenceNode::Reference {
                referee, lifetime, ..
            } => {
                if let Some(lifetime) = lifetime {
                    lifetimes.push(lifetime.as_str(ast));
                }
                Self::collect_written_lifetimes(ast, *referee, lifetimes);
            }
            TypeReferenceNode::Generic {
                lifetime_arguments,
                arguments,
                ..
            } => {
                lifetimes.extend(lifetime_arguments.iter().map(|name| name.as_str(ast)));
                for &argument in ast.type_references.type_reference_handles(*arguments) {
                    Self::collect_written_lifetimes(ast, argument, lifetimes);
                }
            }
            TypeReferenceNode::StaticSelection(argument)
            | TypeReferenceNode::ConstructorCarrier(argument) => {
                Self::collect_written_lifetimes_in_static_argument(ast, argument, lifetimes);
            }
            TypeReferenceNode::Callable { signature } => {
                if signature.is_valid() {
                    let sig = ast.items.state_signature(*signature);
                    for &param_handle in ast.items.state_parameters(sig.parameters) {
                        let parameter = ast.items.state_parameter(param_handle);
                        Self::collect_written_lifetimes(ast, parameter.type_reference, lifetimes);
                    }
                    Self::collect_written_lifetimes(ast, sig.return_type, lifetimes);
                }
            }
            TypeReferenceNode::Constrained { base_type, .. } => {
                Self::collect_written_lifetimes(ast, *base_type, lifetimes);
            }
            TypeReferenceNode::FixedArray { element_type, .. }
            | TypeReferenceNode::Slice { element_type } => {
                Self::collect_written_lifetimes(ast, *element_type, lifetimes);
            }
            TypeReferenceNode::Named(_)
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => {}
        }
    }

    fn has_any_written_lifetime(&self, reference: TypeReferenceHandle) -> bool {
        if !reference.is_valid() {
            return false;
        }
        match self.ast.type_references.type_reference(reference) {
            TypeReferenceNode::Reference {
                referee, lifetime, ..
            } => lifetime.is_some() || self.has_any_written_lifetime(*referee),
            TypeReferenceNode::Generic {
                lifetime_arguments,
                arguments,
                ..
            } => {
                !lifetime_arguments.is_empty()
                    || self
                        .ast
                        .type_references
                        .type_reference_handles(*arguments)
                        .iter()
                        .any(|&argument| self.has_any_written_lifetime(argument))
            }
            TypeReferenceNode::StaticSelection(argument)
            | TypeReferenceNode::ConstructorCarrier(argument) => {
                self.has_any_written_lifetime_in_static_argument(argument)
            }
            TypeReferenceNode::Callable { signature } => {
                signature.is_valid() && {
                    let sig = self.ast.items.state_signature(*signature);
                    self.ast
                        .items
                        .state_parameters(sig.parameters)
                        .iter()
                        .any(|&param_handle| {
                            self.has_any_written_lifetime(
                                self.ast.items.state_parameter(param_handle).type_reference,
                            )
                        })
                        || self.has_any_written_lifetime(sig.return_type)
                }
            }
            TypeReferenceNode::Constrained { base_type, .. } => {
                self.has_any_written_lifetime(*base_type)
            }
            TypeReferenceNode::FixedArray { element_type, .. }
            | TypeReferenceNode::Slice { element_type } => {
                self.has_any_written_lifetime(*element_type)
            }
            TypeReferenceNode::Named(_)
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => false,
        }
    }

    fn has_any_written_lifetime_in_static_argument(
        &self,
        argument: &syntax_trees::expression::StaticMachineArgument,
    ) -> bool {
        (argument.type_reference.is_valid()
            && self.has_any_written_lifetime(argument.type_reference))
            || argument.application.as_ref().is_some_and(|application| {
                !application.lifetime_arguments.is_empty()
                    || application
                        .arguments
                        .iter()
                        .any(|nested| self.has_any_written_lifetime_in_static_argument(nested))
            })
    }

    fn collect_written_lifetimes_in_static_argument<'a>(
        ast: &'a syntax_trees::SyntaxTrees,
        argument: &'a syntax_trees::expression::StaticMachineArgument,
        lifetimes: &mut Vec<&'a str>,
    ) {
        if argument.type_reference.is_valid() {
            Self::collect_written_lifetimes(ast, argument.type_reference, lifetimes);
        }
        if let Some(application) = &argument.application {
            lifetimes.extend(
                application
                    .lifetime_arguments
                    .iter()
                    .map(|name| name.as_str(ast)),
            );
            for nested in application.arguments.iter() {
                Self::collect_written_lifetimes_in_static_argument(ast, nested, lifetimes);
            }
        }
    }

    pub(super) fn type_ref_has_declared_lifetime(&self, reference: TypeReferenceHandle) -> bool {
        if self.active_lifetimes.is_empty() || !self.has_any_written_lifetime(reference) {
            return false;
        }
        let mut lifetimes = Vec::new();
        self.written_lifetimes_in_type_ref(reference, &mut lifetimes);
        lifetimes
            .iter()
            .any(|name| self.active_lifetimes.contains(name))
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
        for source in self.returned_borrow_sources(expression) {
            if let ExpressionNode::Borrow(borrow) = self.ast.expressions.expression(source)
                && let Some(name) = self.local_non_param_borrow_target(borrow.target)
            {
                self.record_diagnostic(
                    TypeRefusalKind::BorrowTarget,
                    self.ast.expressions.source_span(source),
                    Some(return_type),
                    None,
                    format!(
                        "Storage for `{name}` does not outlive the call, so local storage cannot establish that promise"
                    ),
                );
            }
        }
    }

    /// Substitute actual arguments for every formal carrying the result
    /// lifetime. Each call has its own binders, even when names coincide.
    /// A nested call can reorder the inputs or return an independent view.
    pub(super) fn returned_borrow_sources(
        &self,
        expression: ExpressionHandle,
    ) -> Vec<ExpressionHandle> {
        let mut pending = self.custody_walk(expression, false);
        let mut sources = Vec::new();
        let mut result_lifetimes: Vec<&str> = Vec::new();
        let mut param_lifetimes: Vec<&str> = Vec::new();
        while let Some((expr, _)) = pending.pop() {
            let expr = self.unwrap_transparent_return_expr(expr);
            if let ExpressionNode::StructLiteral(literal_handle) =
                self.ast.expressions.expression(expr)
            {
                let literal = self.ast.expressions.struct_literal(*literal_handle);
                for field in self
                    .ast
                    .expressions
                    .struct_fields(literal.fields)
                    .iter()
                    .rev()
                {
                    pending.push((field.value, false));
                }
                continue;
            }
            let ExpressionNode::Call(call) = self.ast.expressions.expression(expr) else {
                sources.push(expr);
                continue;
            };
            let Some((params, result)) = self.callee_signature_refs(expr, call.callee, None) else {
                continue;
            };
            let actuals = self.ast.expressions.expression_handles(call.arguments);
            // A reference binds its outer lifetime. An owned carrier
            // can retain several borrows inside the declared result.
            result_lifetimes.clear();
            if self.state_return_lifetime.is_some() {
                if let Some(name) = self.reference_lifetime_name(result) {
                    result_lifetimes.push(name);
                }
            } else {
                Self::collect_written_lifetimes(self.ast, result, &mut result_lifetimes);
            }
            if result_lifetimes.is_empty() {
                continue;
            }
            for (&parameter, &actual) in params.iter().zip(actuals).rev() {
                let param = self.ast.items.state_parameter(parameter);
                param_lifetimes.clear();
                if self.state_return_lifetime.is_some() {
                    if let Some(name) = self.reference_lifetime_name(param.type_reference) {
                        param_lifetimes.push(name);
                    }
                } else {
                    Self::collect_written_lifetimes(
                        self.ast,
                        param.type_reference,
                        &mut param_lifetimes,
                    );
                }
                if param_lifetimes
                    .iter()
                    .any(|name| result_lifetimes.contains(name))
                {
                    pending.push((actual, false));
                }
            }
        }
        sources
    }

    fn unwrap_transparent_return_expr(&self, mut handle: ExpressionHandle) -> ExpressionHandle {
        for _ in 0..8 {
            match self.ast.expressions.expression(handle) {
                ExpressionNode::Cast(cast_handle)
                    if matches!(
                        self.ast.expressions.cast(*cast_handle).form,
                        language_core::cast_form::CastForm::Entry(_)
                    ) =>
                {
                    handle = self.ast.expressions.cast(*cast_handle).value;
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
                | ExpressionNode::Name { .. }
                | ExpressionNode::Range(_)
                | ExpressionNode::RequirementBinding(_)
                | ExpressionNode::StructLiteral(_)
                | ExpressionNode::String(_)
                | ExpressionNode::Unary(_)
                | ExpressionNode::TypeExpression(_)
                | ExpressionNode::ZeroValue(_) => break,
            }
        }
        handle
    }

    fn local_non_param_borrow_target(&self, target: ExpressionHandle) -> Option<String> {
        // A range borrows the array storage itself. A local reference or
        // slice, in contrast, can forward externally owned backing storage.
        let (target, indexed) = match self.ast.expressions.expression(target) {
            ExpressionNode::Indexed(indexed) => (indexed.collection, true),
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
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => (target, false),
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
        let is_local_non_parameter = self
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
        is_local_non_parameter.then(|| name.to_owned())
    }

    fn callee_signature_refs(
        &self,
        call_handle: ExpressionHandle,
        callee_handle: ExpressionHandle,
        resolved_owner: Option<u32>,
    ) -> Option<(
        &[syntax_trees::item::StateParameterHandle],
        TypeReferenceHandle,
    )> {
        let call_slot = self.dense_index.expression_slot(call_handle);
        if let Some(slot) = call_slot
            && let Some(method_id) = self.read_trait_method(slot)
            && let Some(schema) = self.find_trait_schema(method_id.trait_symbol)
            && let Some(method) = schema.methods.get(method_id.signature_index as usize)
        {
            let signature = self.ast.items.state_signature(method.signature_handle);
            return Some((
                self.ast.items.state_parameters(signature.parameters),
                signature.return_type,
            ));
        }
        let symbol = resolved_owner
            .and_then(SymbolId::new)
            .or_else(|| {
                call_slot
                    .and_then(|slot| self.read_call_target(slot))
                    .and_then(SymbolId::new)
            })
            .or_else(|| {
                self.resolved
                    .expression_symbol(self.dense_index, call_handle)
            })
            .or_else(|| {
                callee_handle
                    .is_valid()
                    .then(|| {
                        self.resolved
                            .expression_symbol(self.dense_index, callee_handle)
                    })
                    .flatten()
            })?;
        let machine = self.find_machine_for_symbol(symbol)?;
        let &first = self.ast.items.state_handles(machine.states).first()?;
        let state = self.ast.items.state(first);
        Some((
            self.ast.items.state_parameters(state.parameters),
            state.return_type,
        ))
    }

    pub(super) fn initializer_custody(
        &self,
        initializer: ExpressionHandle,
        reference: TypeReferenceHandle,
        binding_type: TypeId,
    ) -> (bool, Vec<LifetimeBinding>) {
        if !initializer.is_valid() {
            return (false, Vec::new());
        }
        // Both walks follow actual arguments exclusively through lifetimes
        // written on the selected result. Resolve that shared edge once.
        if let ExpressionNode::Call(call) = self.ast.expressions.expression(initializer)
            && let Some((_, result)) = self.callee_signature_refs(initializer, call.callee, None)
            && !self.has_any_written_lifetime(result)
        {
            return (false, Vec::new());
        }
        (
            self.expression_borrows_local(initializer),
            self.carried_lifetimes_for_binding(initializer, reference, binding_type),
        )
    }

    pub(super) fn expression_borrows_local(&self, expression: ExpressionHandle) -> bool {
        let mut pending = self.custody_walk(expression, false);
        let mut result_lifetimes: Vec<&str> = Vec::new();
        let mut param_lifetimes: Vec<&str> = Vec::new();
        while let Some((expr, _)) = pending.pop() {
            let expr = self.unwrap_transparent_return_expr(expr);
            match self.ast.expressions.expression(expr) {
                ExpressionNode::Borrow(borrow) => {
                    if self.local_non_param_borrow_target(borrow.target).is_some() {
                        return true;
                    }
                }
                ExpressionNode::Name { members, .. } => {
                    if let Some(ident) = self
                        .ast
                        .expressions
                        .identifier_path_members(*members)
                        .last()
                    {
                        let name = ident.as_str(self.ast);
                        if let Some((index, binding)) = self
                            .local_bindings
                            .iter()
                            .enumerate()
                            .rev()
                            .find(|(_, binding)| binding.name_text == name)
                            && !binding.is_parameter
                            && self
                                .local_borrow_bindings
                                .iter()
                                .any(|(b_idx, b_name)| *b_idx == index && *b_name == name)
                        {
                            return true;
                        }
                    }
                }
                ExpressionNode::StructLiteral(literal_handle) => {
                    let literal = self.ast.expressions.struct_literal(*literal_handle);
                    for field in self
                        .ast
                        .expressions
                        .struct_fields(literal.fields)
                        .iter()
                        .rev()
                    {
                        pending.push((field.value, false));
                    }
                }
                ExpressionNode::Call(call) => {
                    let Some((params, result)) =
                        self.callee_signature_refs(expr, call.callee, None)
                    else {
                        continue;
                    };
                    result_lifetimes.clear();
                    self.written_lifetimes_in_type_ref(result, &mut result_lifetimes);
                    if result_lifetimes.is_empty() {
                        continue;
                    }
                    let actuals = self.ast.expressions.expression_handles(call.arguments);
                    for (&parameter, &actual) in params.iter().zip(actuals).rev() {
                        let param = self.ast.items.state_parameter(parameter);
                        param_lifetimes.clear();
                        self.written_lifetimes_in_type_ref(
                            param.type_reference,
                            &mut param_lifetimes,
                        );
                        if param_lifetimes
                            .iter()
                            .any(|name| result_lifetimes.contains(name))
                        {
                            pending.push((actual, false));
                        }
                    }
                }
                ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::Atomic(_)
                | ExpressionNode::Binary(_)
                | ExpressionNode::Block(_)
                | ExpressionNode::Boolean(_)
                | ExpressionNode::Cast(_)
                | ExpressionNode::Float(_)
                | ExpressionNode::UndeterminedNaN(_)
                | ExpressionNode::Indexed(_)
                | ExpressionNode::Integer(_)
                | ExpressionNode::Match(_)
                | ExpressionNode::Member(_)
                | ExpressionNode::Membership(_)
                | ExpressionNode::Range(_)
                | ExpressionNode::RequirementBinding(_)
                | ExpressionNode::SavedSubject(_)
                | ExpressionNode::String(_)
                | ExpressionNode::TypeExpression(_)
                | ExpressionNode::Unary(_)
                | ExpressionNode::ZeroValue(_) => {}
            }
        }
        false
    }

    fn expression_carries_parameter_lifetime(
        &self,
        expression: ExpressionHandle,
        on_outer_reference: bool,
    ) -> bool {
        let expr = self.unwrap_transparent_return_expr(expression);
        let expr = if !on_outer_reference
            && let ExpressionNode::Borrow(borrow) = self.ast.expressions.expression(expr)
        {
            self.unwrap_transparent_return_expr(borrow.target)
        } else {
            expr
        };
        let ExpressionNode::Name { members, .. } = self.ast.expressions.expression(expr) else {
            return false;
        };
        let Some(ident) = self
            .ast
            .expressions
            .identifier_path_members(*members)
            .last()
        else {
            return false;
        };
        let name = ident.as_str(self.ast);
        let is_param = self
            .local_bindings
            .iter()
            .rev()
            .find(|binding| binding.name_text == name)
            .is_some_and(|binding| binding.is_parameter);
        if !is_param {
            return false;
        }
        let Some(&(_, type_ref)) = self
            .state_binding_type_refs
            .iter()
            .rev()
            .find(|(binding_name, _)| *binding_name == name)
        else {
            return false;
        };
        let mut names = Vec::new();
        self.written_lifetimes_in_type_ref(type_ref, &mut names);
        !names.is_empty()
    }

    fn callee_lifetime_parameters(
        &self,
        call_handle: ExpressionHandle,
        callee_handle: ExpressionHandle,
        resolved_owner: Option<u32>,
    ) -> Option<&[Identifier]> {
        let call_slot = self.dense_index.expression_slot(call_handle);
        if let Some(slot) = call_slot
            && let Some(method_id) = self.read_trait_method(slot)
            && let Some(schema) = self.find_trait_schema(method_id.trait_symbol)
            && let Some(method) = schema.methods.get(method_id.signature_index as usize)
        {
            let signature = self.ast.items.state_signature(method.signature_handle);
            return Some(&signature.lifetime_parameters);
        }
        let symbol = resolved_owner
            .and_then(SymbolId::new)
            .or_else(|| {
                call_slot
                    .and_then(|slot| self.read_call_target(slot))
                    .and_then(SymbolId::new)
            })
            .or_else(|| {
                self.resolved
                    .expression_symbol(self.dense_index, call_handle)
            })
            .or_else(|| {
                callee_handle
                    .is_valid()
                    .then(|| {
                        self.resolved
                            .expression_symbol(self.dense_index, callee_handle)
                    })
                    .flatten()
            })?;
        let machine = self.find_machine_for_symbol(symbol)?;
        Some(&machine.lifetime_parameters)
    }

    fn static_argument_pins_lifetime(
        ast: &SyntaxTrees,
        argument: &syntax_trees::expression::StaticMachineArgument,
        lifetime: &str,
        writable: bool,
    ) -> bool {
        if argument.type_reference.is_valid()
            && Self::type_ref_pins_lifetime_behind_writable(
                ast,
                argument.type_reference,
                lifetime,
                writable,
            )
        {
            return true;
        }
        argument.application.as_ref().is_some_and(|app| {
            (writable
                && app
                    .lifetime_arguments
                    .iter()
                    .any(|ident| ident.as_str(ast) == lifetime))
                || app.arguments.iter().any(|nested| {
                    Self::static_argument_pins_lifetime(ast, nested, lifetime, writable)
                })
        })
    }

    fn type_ref_pins_lifetime_behind_writable(
        ast: &SyntaxTrees,
        type_ref: TypeReferenceHandle,
        lifetime: &str,
        behind_writable: bool,
    ) -> bool {
        let mut stack = vec![(type_ref, behind_writable)];
        let mut steps = 0usize;
        while let Some((current, writable)) = stack.pop() {
            if !current.is_valid() || steps >= 64 {
                continue;
            }
            steps += 1;
            match ast.type_references.type_reference(current) {
                TypeReferenceNode::Reference {
                    access,
                    referee,
                    lifetime: ref_lt,
                } => {
                    if writable
                        && ref_lt
                            .as_ref()
                            .is_some_and(|ident| ident.as_str(ast) == lifetime)
                    {
                        return true;
                    }
                    let next_writable = writable
                        || matches!(
                            access,
                            language_core::ReferenceAccess::Mutable
                                | language_core::ReferenceAccess::WriteOnly
                        );
                    stack.push((*referee, next_writable));
                }
                TypeReferenceNode::Generic {
                    lifetime_arguments,
                    arguments,
                    ..
                } => {
                    if writable
                        && lifetime_arguments
                            .iter()
                            .any(|ident| ident.as_str(ast) == lifetime)
                    {
                        return true;
                    }
                    for &arg in ast.type_references.type_reference_handles(*arguments) {
                        stack.push((arg, writable));
                    }
                }
                TypeReferenceNode::StaticSelection(selection)
                | TypeReferenceNode::ConstructorCarrier(selection) => {
                    if Self::static_argument_pins_lifetime(ast, selection, lifetime, writable) {
                        return true;
                    }
                }
                TypeReferenceNode::FixedArray { element_type, .. }
                | TypeReferenceNode::Slice { element_type }
                | TypeReferenceNode::Constrained {
                    base_type: element_type,
                    ..
                } => stack.push((*element_type, writable)),
                TypeReferenceNode::Callable { signature } => {
                    if signature.is_valid() {
                        let sig = ast.items.state_signature(*signature);
                        // Contravariant callback parameters require exact lifetime match.
                        for &param_handle in ast.items.state_parameters(sig.parameters) {
                            let parameter = ast.items.state_parameter(param_handle);
                            stack.push((parameter.type_reference, true));
                        }
                        if sig.return_type.is_valid() {
                            stack.push((sig.return_type, writable));
                        }
                    }
                }
                TypeReferenceNode::Named(_)
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::Unit => {}
            }
        }
        false
    }

    fn push_unique_parameter_lifetime(out: &mut Vec<LifetimeBinding>, binding: LifetimeBinding) {
        if matches!(binding, LifetimeBinding::Parameter(_)) && !out.contains(&binding) {
            out.push(binding);
        }
    }

    fn collect_written_parameter_lifetimes(
        &self,
        type_ref: TypeReferenceHandle,
        on_outer_reference: bool,
        out: &mut Vec<LifetimeBinding>,
    ) {
        if !type_ref.is_valid() {
            return;
        }
        let mut peeled = type_ref;
        for _ in 0..8 {
            if let TypeReferenceNode::Constrained { base_type, .. } =
                self.ast.type_references.type_reference(peeled)
            {
                peeled = *base_type;
            } else {
                break;
            }
        }
        if on_outer_reference {
            if let Some(binding) = self.reference_lifetime(peeled) {
                Self::push_unique_parameter_lifetime(out, binding);
            }
            return;
        }
        let inner_ref = if let TypeReferenceNode::Reference { referee, .. } =
            self.ast.type_references.type_reference(peeled)
        {
            *referee
        } else {
            peeled
        };
        let mut names = Vec::new();
        Self::collect_written_lifetimes(self.ast, inner_ref, &mut names);
        for name in names {
            if let Some(binding) = self.lifetime_binding(name) {
                Self::push_unique_parameter_lifetime(out, binding);
            }
        }
    }

    fn collect_written_type_names<'a>(
        ast: &'a SyntaxTrees,
        reference: TypeReferenceHandle,
        out: &mut Vec<&'a str>,
    ) {
        let mut stack = vec![reference];
        let mut steps = 0usize;
        while let Some(current) = stack.pop() {
            if !current.is_valid() || steps >= 64 {
                continue;
            }
            steps += 1;
            match ast.type_references.type_reference(current) {
                TypeReferenceNode::Named(ident) => {
                    let name = ident.as_str(ast);
                    if !out.contains(&name) {
                        out.push(name);
                    }
                }
                TypeReferenceNode::Reference { referee, .. }
                | TypeReferenceNode::FixedArray {
                    element_type: referee,
                    ..
                }
                | TypeReferenceNode::Slice {
                    element_type: referee,
                }
                | TypeReferenceNode::Constrained {
                    base_type: referee, ..
                } => stack.push(*referee),
                TypeReferenceNode::Generic { arguments, .. } => {
                    for &arg in ast.type_references.type_reference_handles(*arguments) {
                        stack.push(arg);
                    }
                }
                TypeReferenceNode::StaticSelection(selection)
                | TypeReferenceNode::ConstructorCarrier(selection) => {
                    if selection.type_reference.is_valid() {
                        stack.push(selection.type_reference);
                    }
                    if let Some(app) = &selection.application {
                        for arg in app.arguments.iter() {
                            if arg.type_reference.is_valid() {
                                stack.push(arg.type_reference);
                            }
                        }
                    }
                }
                TypeReferenceNode::Callable { signature } => {
                    if signature.is_valid() {
                        let sig = ast.items.state_signature(*signature);
                        for &param_handle in ast.items.state_parameters(sig.parameters) {
                            stack.push(ast.items.state_parameter(param_handle).type_reference);
                        }
                        if sig.return_type.is_valid() {
                            stack.push(sig.return_type);
                        }
                    }
                }
                TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::Unit => {}
            }
        }
    }

    fn carrier_generic_arguments(
        &self,
        carrier: TypeReferenceHandle,
    ) -> Option<(Vec<&'input str>, Vec<TypeReferenceHandle>)> {
        match self.ast.type_references.type_reference(carrier) {
            TypeReferenceNode::Generic {
                lifetime_arguments,
                arguments,
                ..
            } => Some((
                lifetime_arguments
                    .iter()
                    .map(|ident| ident.as_str(self.ast))
                    .collect(),
                self.ast
                    .type_references
                    .type_reference_handles(*arguments)
                    .to_vec(),
            )),
            TypeReferenceNode::StaticSelection(selection)
            | TypeReferenceNode::ConstructorCarrier(selection) => {
                if let Some(app) = &selection.application {
                    let mut type_arguments = Vec::with_capacity(app.arguments.len());
                    for argument in app.arguments.iter() {
                        type_arguments.push(argument.type_reference);
                    }
                    Some((
                        app.lifetime_arguments
                            .iter()
                            .map(|ident| ident.as_str(self.ast))
                            .collect(),
                        type_arguments,
                    ))
                } else {
                    Some((Vec::new(), Vec::new()))
                }
            }
            TypeReferenceNode::Named(_) => Some((Vec::new(), Vec::new())),
            TypeReferenceNode::Reference { .. }
            | TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => None,
        }
    }

    fn resolve_lifetime_in_env(
        &self,
        env: Option<&[(&'input str, Option<LifetimeBinding>)]>,
        name: &'input str,
    ) -> Option<LifetimeBinding> {
        match env {
            None => self.lifetime_binding(name),
            Some(bindings) => bindings
                .iter()
                .rev()
                .find(|(formal, _)| *formal == name)
                .and_then(|(_, binding)| *binding),
        }
    }

    fn resolve_member_projected_type_and_env(
        &self,
        expression: ExpressionHandle,
    ) -> Option<(
        TypeReferenceHandle,
        Option<Vec<(&'input str, Option<LifetimeBinding>)>>,
    )> {
        let mut chain: Vec<(Option<u32>, &'input str)> = Vec::new();
        let mut cursor = expression;
        for _ in 0..FIELD_DEPTH {
            let unwrapped = self.unwrap_transparent_return_expr(cursor);
            let unwrapped = if let ExpressionNode::Borrow(borrow) =
                self.ast.expressions.expression(unwrapped)
            {
                self.unwrap_transparent_return_expr(borrow.target)
            } else {
                unwrapped
            };
            match self.ast.expressions.expression(unwrapped) {
                ExpressionNode::Member(member_handle) => {
                    let member = self.ast.expressions.member(*member_handle);
                    chain.push((member.position, member.member.as_str(self.ast)));
                    cursor = member.receiver;
                }
                ExpressionNode::Name { members, .. } => {
                    let ident = self
                        .ast
                        .expressions
                        .identifier_path_members(*members)
                        .last()?;
                    let binding_name = ident.as_str(self.ast);
                    let &(_, root_ref) = self
                        .state_binding_type_refs
                        .iter()
                        .rev()
                        .find(|(candidate_name, _)| *candidate_name == binding_name)?;
                    if !root_ref.is_valid() || chain.is_empty() {
                        return None;
                    }
                    let mut current_ref = root_ref;
                    let mut env: Option<Vec<(&'input str, Option<LifetimeBinding>)>> = None;
                    for &(position, field_name) in chain.iter().rev() {
                        let mut carrier = current_ref;
                        for _ in 0..FIELD_DEPTH {
                            let mut peeled = carrier;
                            for _ in 0..8 {
                                match self.ast.type_references.type_reference(peeled) {
                                    TypeReferenceNode::Constrained { base_type, .. } => {
                                        peeled = *base_type;
                                    }
                                    TypeReferenceNode::Reference { referee, .. } => {
                                        peeled = *referee;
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
                                    | TypeReferenceNode::Unit => break,
                                }
                            }
                            carrier = peeled;
                            let symbol = self.resolved.type_symbol(self.dense_index, carrier)?;
                            match self.root_declaration(symbol)? {
                                Item::TypeAlias(alias) => {
                                    if !self
                                        .ast
                                        .items
                                        .type_parameters(alias.type_parameters)
                                        .is_empty()
                                    {
                                        return None;
                                    }
                                    let (lt_args, _) = self.carrier_generic_arguments(carrier)?;
                                    if lt_args.len() != alias.lifetime_parameters.len() {
                                        return None;
                                    }
                                    let next_env: Vec<_> = alias
                                        .lifetime_parameters
                                        .iter()
                                        .zip(lt_args)
                                        .map(|(formal, actual)| {
                                            (
                                                formal.as_str(self.ast),
                                                self.resolve_lifetime_in_env(
                                                    env.as_deref(),
                                                    actual,
                                                ),
                                            )
                                        })
                                        .collect();
                                    env = Some(next_env);
                                    carrier = if alias.expansion.is_valid() {
                                        alias.expansion
                                    } else {
                                        alias.authored_expansion
                                    };
                                }
                                Item::Data(data) => {
                                    let (lt_args, type_arguments) =
                                        self.carrier_generic_arguments(carrier)?;
                                    if lt_args.len() != data.lifetime_parameters.len() {
                                        return None;
                                    }
                                    let mut field_ref = None;
                                    let mut field_ordinal = 0u32;
                                    for member in self.ast.items.data_members(data.members) {
                                        let DataMember::Field(field) = member else {
                                            continue;
                                        };
                                        let matched = match position {
                                            Some(pos) => field_ordinal == pos,
                                            None => field.name.as_str(self.ast) == field_name,
                                        };
                                        if matched {
                                            field_ref = Some(field.type_reference);
                                            break;
                                        }
                                        field_ordinal += 1;
                                    }
                                    let field_ref = field_ref?;
                                    let external_type_parameters: Vec<_> = self
                                        .ast
                                        .items
                                        .type_parameters(data.type_parameters)
                                        .iter()
                                        .filter(|param| {
                                            !matches!(
                                                param.kind,
                                                syntax_trees::item::TypeParameterKind::SomeType
                                            )
                                        })
                                        .collect();
                                    let peeled_field = self.peel_layout_storage_type_ref(field_ref);
                                    if let TypeReferenceNode::Named(ident) =
                                        self.ast.type_references.type_reference(peeled_field)
                                        && let Some(param_idx) =
                                            external_type_parameters.iter().position(|p| {
                                                p.name.as_str(self.ast) == ident.as_str(self.ast)
                                            })
                                    {
                                        let &arg_ref = type_arguments.get(param_idx)?;
                                        if !arg_ref.is_valid() {
                                            return None;
                                        }
                                        current_ref = arg_ref;
                                        break;
                                    }
                                    if !external_type_parameters.is_empty() {
                                        let mut written_types = Vec::new();
                                        Self::collect_written_type_names(
                                            self.ast,
                                            field_ref,
                                            &mut written_types,
                                        );
                                        for (param_idx, param) in
                                            external_type_parameters.iter().enumerate()
                                        {
                                            let parameter_name = param.name.as_str(self.ast);
                                            if !written_types.contains(&parameter_name) {
                                                continue;
                                            }
                                            let &arg_ref = type_arguments.get(param_idx)?;
                                            if arg_ref.is_valid() {
                                                let mut arg_lts = Vec::new();
                                                Self::collect_written_lifetimes(
                                                    self.ast,
                                                    arg_ref,
                                                    &mut arg_lts,
                                                );
                                                if !arg_lts.is_empty() {
                                                    return None;
                                                }
                                            }
                                        }
                                    }
                                    let next_env: Vec<_> = data
                                        .lifetime_parameters
                                        .iter()
                                        .zip(lt_args)
                                        .map(|(formal, actual)| {
                                            (
                                                formal.as_str(self.ast),
                                                self.resolve_lifetime_in_env(
                                                    env.as_deref(),
                                                    actual,
                                                ),
                                            )
                                        })
                                        .collect();
                                    env = Some(next_env);
                                    current_ref = field_ref;
                                    break;
                                }
                                Item::Capability(_)
                                | Item::Conformance(_)
                                | Item::Const(_)
                                | Item::Domain(_)
                                | Item::Measure(_)
                                | Item::Package(_)
                                | Item::Use(_)
                                | Item::Machine(_)
                                | Item::Trait(_) => return None,
                            }
                        }
                    }
                    return Some((current_ref, env));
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
                | ExpressionNode::ZeroValue(_) => return None,
            }
        }
        None
    }

    fn collect_positional_inner_lifetimes(
        &self,
        actual: ExpressionHandle,
        formal_inner_lifetimes: &[&str],
        target_lifetime: &str,
        out: &mut Vec<LifetimeBinding>,
    ) -> bool {
        if formal_inner_lifetimes.is_empty() {
            return false;
        }
        let unwrapped = self.unwrap_transparent_return_expr(actual);
        let target_expression =
            if let ExpressionNode::Borrow(borrow) = self.ast.expressions.expression(unwrapped) {
                self.unwrap_transparent_return_expr(borrow.target)
            } else {
                unwrapped
            };
        let (type_ref, env) = match self.ast.expressions.expression(target_expression) {
            ExpressionNode::Name { members, .. } => {
                let Some(ident) = self
                    .ast
                    .expressions
                    .identifier_path_members(*members)
                    .last()
                else {
                    return false;
                };
                let binding_name = ident.as_str(self.ast);
                let Some(&(_, type_ref)) = self
                    .state_binding_type_refs
                    .iter()
                    .rev()
                    .find(|(candidate_name, _)| *candidate_name == binding_name)
                else {
                    return false;
                };
                (type_ref, None)
            }
            ExpressionNode::Member(_) => {
                let Some((projected_ref, env)) =
                    self.resolve_member_projected_type_and_env(target_expression)
                else {
                    return false;
                };
                (projected_ref, env)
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
            | ExpressionNode::ZeroValue(_) => return false,
        };
        if !type_ref.is_valid() {
            return false;
        }
        let mut peeled = type_ref;
        for _ in 0..8 {
            if let TypeReferenceNode::Constrained { base_type, .. } =
                self.ast.type_references.type_reference(peeled)
            {
                peeled = *base_type;
            } else {
                break;
            }
        }
        let inner_ref = if let TypeReferenceNode::Reference { referee, .. } =
            self.ast.type_references.type_reference(peeled)
        {
            *referee
        } else {
            peeled
        };
        let mut actual_inner_names = Vec::new();
        Self::collect_written_lifetimes(self.ast, inner_ref, &mut actual_inner_names);
        if actual_inner_names.len() != formal_inner_lifetimes.len() {
            return false;
        }
        for (position, &formal_name) in formal_inner_lifetimes.iter().enumerate() {
            if formal_name == target_lifetime
                && let Some(binding) =
                    self.resolve_lifetime_in_env(env.as_deref(), actual_inner_names[position])
            {
                Self::push_unique_parameter_lifetime(out, binding);
            }
        }
        true
    }

    pub(super) fn collect_expression_carried_lifetimes(
        &self,
        expression: ExpressionHandle,
        on_outer_reference: bool,
        out: &mut Vec<LifetimeBinding>,
    ) {
        let mut pending = self.custody_walk(expression, on_outer_reference);
        let mut result_lifetimes: Vec<&str> = Vec::new();
        let mut param_inner_lifetimes: Vec<&str> = Vec::new();
        let mut steps = 0usize;
        while let Some((raw_expr, on_outer)) = pending.pop() {
            if !raw_expr.is_valid() || steps >= 64 {
                continue;
            }
            steps += 1;
            let expr = self.unwrap_transparent_return_expr(raw_expr);
            let expr = if !on_outer
                && let ExpressionNode::Borrow(borrow) = self.ast.expressions.expression(expr)
            {
                self.unwrap_transparent_return_expr(borrow.target)
            } else {
                expr
            };
            match self.ast.expressions.expression(expr) {
                ExpressionNode::Name { members, .. } => {
                    let Some(ident) = self
                        .ast
                        .expressions
                        .identifier_path_members(*members)
                        .last()
                    else {
                        continue;
                    };
                    let name = ident.as_str(self.ast);
                    let mut found_explicit = false;
                    if let Some(&(_, type_ref)) = self
                        .state_binding_type_refs
                        .iter()
                        .rev()
                        .find(|(binding_name, _)| *binding_name == name)
                    {
                        let before = out.len();
                        self.collect_written_parameter_lifetimes(type_ref, on_outer, out);
                        found_explicit = out.len() > before;
                    }
                    if !found_explicit
                        && let Some((binding_index, binding)) = self
                            .local_bindings
                            .iter()
                            .enumerate()
                            .rev()
                            .find(|(_, binding)| binding.name_text == name)
                        && !binding.is_parameter
                        && let Some((_, carried)) = self
                            .local_carried_lifetimes
                            .iter()
                            .rev()
                            .find(|(idx, _)| *idx == binding_index)
                    {
                        for &lt in carried {
                            Self::push_unique_parameter_lifetime(out, lt);
                        }
                    }
                }
                ExpressionNode::Call(call) => {
                    let Some((params, result)) =
                        self.callee_signature_refs(expr, call.callee, None)
                    else {
                        continue;
                    };
                    result_lifetimes.clear();
                    let mut peeled_result = result;
                    for _ in 0..8 {
                        if let TypeReferenceNode::Constrained { base_type, .. } =
                            self.ast.type_references.type_reference(peeled_result)
                        {
                            peeled_result = *base_type;
                        } else {
                            break;
                        }
                    }
                    if on_outer {
                        if let Some(name) = self.reference_lifetime_name(peeled_result) {
                            result_lifetimes.push(name);
                        }
                    } else {
                        let inner_result = if let TypeReferenceNode::Reference { referee, .. } =
                            self.ast.type_references.type_reference(peeled_result)
                        {
                            *referee
                        } else {
                            peeled_result
                        };
                        Self::collect_written_lifetimes(
                            self.ast,
                            inner_result,
                            &mut result_lifetimes,
                        );
                    }
                    if result_lifetimes.is_empty() {
                        continue;
                    }
                    let actuals = self.ast.expressions.expression_handles(call.arguments);
                    for (&parameter, &actual) in params.iter().zip(actuals).rev() {
                        let mut parameter_ref =
                            self.ast.items.state_parameter(parameter).type_reference;
                        for _ in 0..8 {
                            if let TypeReferenceNode::Constrained { base_type, .. } =
                                self.ast.type_references.type_reference(parameter_ref)
                            {
                                parameter_ref = *base_type;
                            } else {
                                break;
                            }
                        }
                        let (parameter_outer, parameter_inner_ref) =
                            if let TypeReferenceNode::Reference {
                                referee, lifetime, ..
                            } = self.ast.type_references.type_reference(parameter_ref)
                            {
                                (lifetime.as_ref().map(|lt| lt.as_str(self.ast)), *referee)
                            } else {
                                (None, parameter_ref)
                            };
                        if parameter_outer.is_some_and(|lt| result_lifetimes.contains(&lt)) {
                            pending.push((actual, true));
                        }
                        param_inner_lifetimes.clear();
                        Self::collect_written_lifetimes(
                            self.ast,
                            parameter_inner_ref,
                            &mut param_inner_lifetimes,
                        );
                        if param_inner_lifetimes
                            .iter()
                            .any(|lt| result_lifetimes.contains(lt))
                        {
                            pending.push((actual, false));
                        }
                    }
                }
                ExpressionNode::StructLiteral(literal_handle) => {
                    let literal = self.ast.expressions.struct_literal(*literal_handle);
                    for field in self
                        .ast
                        .expressions
                        .struct_fields(literal.fields)
                        .iter()
                        .rev()
                    {
                        pending.push((field.value, true));
                        pending.push((field.value, false));
                    }
                }
                ExpressionNode::Member(member_handle) => {
                    if on_outer && let Some(lt) = self.expression_reference_lifetime(expr) {
                        Self::push_unique_parameter_lifetime(out, lt);
                    } else {
                        let member = self.ast.expressions.member(*member_handle);
                        let receiver = self.unwrap_transparent_return_expr(member.receiver);
                        if member.position.is_none()
                            && let ExpressionNode::StructLiteral(lit_handle) =
                                self.ast.expressions.expression(receiver)
                            && let Some(field) = self
                                .ast
                                .expressions
                                .struct_fields(
                                    self.ast.expressions.struct_literal(*lit_handle).fields,
                                )
                                .iter()
                                .find(|field| {
                                    field.name.as_str(self.ast) == member.member.as_str(self.ast)
                                })
                        {
                            pending.push((field.value, on_outer));
                        } else if let Some((field_ref, env)) =
                            self.resolve_member_projected_type_and_env(expr)
                        {
                            let mut peeled = field_ref;
                            for _ in 0..8 {
                                if let TypeReferenceNode::Constrained { base_type, .. } =
                                    self.ast.type_references.type_reference(peeled)
                                {
                                    peeled = *base_type;
                                } else {
                                    break;
                                }
                            }
                            if on_outer {
                                if let TypeReferenceNode::Reference {
                                    lifetime: Some(lt), ..
                                } = self.ast.type_references.type_reference(peeled)
                                    && let Some(binding) = self.resolve_lifetime_in_env(
                                        env.as_deref(),
                                        lt.as_str(self.ast),
                                    )
                                {
                                    Self::push_unique_parameter_lifetime(out, binding);
                                }
                            } else {
                                let inner_ref =
                                    if let TypeReferenceNode::Reference { referee, .. } =
                                        self.ast.type_references.type_reference(peeled)
                                    {
                                        *referee
                                    } else {
                                        peeled
                                    };
                                let mut names = Vec::new();
                                Self::collect_written_lifetimes(self.ast, inner_ref, &mut names);
                                for name in names {
                                    if let Some(binding) =
                                        self.resolve_lifetime_in_env(env.as_deref(), name)
                                    {
                                        Self::push_unique_parameter_lifetime(out, binding);
                                    }
                                }
                            }
                        } else {
                            pending.push((member.receiver, false));
                        }
                    }
                }
                ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::Atomic(_)
                | ExpressionNode::Binary(_)
                | ExpressionNode::Block(_)
                | ExpressionNode::Boolean(_)
                | ExpressionNode::Borrow(_)
                | ExpressionNode::Cast(_)
                | ExpressionNode::Float(_)
                | ExpressionNode::UndeterminedNaN(_)
                | ExpressionNode::Indexed(_)
                | ExpressionNode::Integer(_)
                | ExpressionNode::Match(_)
                | ExpressionNode::Membership(_)
                | ExpressionNode::Range(_)
                | ExpressionNode::RequirementBinding(_)
                | ExpressionNode::SavedSubject(_)
                | ExpressionNode::String(_)
                | ExpressionNode::TypeExpression(_)
                | ExpressionNode::Unary(_)
                | ExpressionNode::ZeroValue(_) => {}
            }
        }
    }

    pub(super) fn carried_lifetimes_for_binding(
        &self,
        initializer: ExpressionHandle,
        type_reference: TypeReferenceHandle,
        binding_type: TypeId,
    ) -> Vec<LifetimeBinding> {
        let mut carried = Vec::new();
        let is_ref = self.typed.type_pool.kind(binding_type) == Some(TypeKind::Reference)
            || (type_reference.is_valid()
                && matches!(
                    self.ast
                        .type_references
                        .type_reference(self.peel_layout_storage_type_ref(type_reference)),
                    TypeReferenceNode::Reference { .. }
                ));
        if is_ref {
            self.collect_expression_carried_lifetimes(initializer, true, &mut carried);
        }
        self.collect_expression_carried_lifetimes(initializer, false, &mut carried);
        carried
    }

    pub(super) fn check_explicit_binding_carried_lifetimes(
        &mut self,
        type_reference: TypeReferenceHandle,
        initializer: ExpressionHandle,
        binding_type: TypeId,
        carried_lifetimes: &[LifetimeBinding],
    ) {
        let mut explicit_names = Vec::new();
        self.written_lifetimes_in_type_ref(type_reference, &mut explicit_names);
        if explicit_names.is_empty() {
            return;
        }
        let mut explicit_bindings = Vec::new();
        for name in explicit_names {
            if let Some(binding) = self.lifetime_binding(name) {
                Self::push_unique_parameter_lifetime(&mut explicit_bindings, binding);
            }
        }
        if explicit_bindings.is_empty() {
            return;
        }
        if carried_lifetimes.iter().any(|lt| {
            matches!(lt, LifetimeBinding::Parameter(_)) && !explicit_bindings.contains(lt)
        }) {
            self.record_diagnostic(
                TypeRefusalKind::InvalidLifetimeArgument,
                self.ast.expressions.source_span(initializer),
                Some(binding_type),
                None,
                self.receiving.describe(
                    "cannot store a value carrying an unrelated lifetime under this explicit lifetime annotation: nothing relates distinct lifetimes of one machine"
                        .to_owned(),
                ),
            );
        }
    }

    pub(super) fn record_assignment_carried_lifetimes(
        &mut self,
        target: ExpressionHandle,
        value: ExpressionHandle,
        target_type: Option<TypeId>,
    ) {
        let ExpressionNode::Name { members, .. } = self.ast.expressions.expression(target) else {
            return;
        };
        let Some(ident) = self
            .ast
            .expressions
            .identifier_path_members(*members)
            .last()
        else {
            return;
        };
        let name = ident.as_str(self.ast);
        let Some((binding_index, binding)) = self
            .local_bindings
            .iter()
            .enumerate()
            .rev()
            .find(|(_, binding)| binding.name_text == name)
        else {
            return;
        };
        if binding.is_parameter {
            return;
        }
        let binding_type_ref = binding.type_reference;
        let resolved_type = target_type.unwrap_or(binding.type_id);
        let carried = self.carried_lifetimes_for_binding(value, binding_type_ref, resolved_type);
        if carried.is_empty() {
            return;
        }
        if binding_type_ref.is_valid() {
            self.check_explicit_binding_carried_lifetimes(
                binding_type_ref,
                value,
                resolved_type,
                &carried,
            );
        }
        if let Some((_, existing)) = self
            .local_carried_lifetimes
            .iter_mut()
            .rev()
            .find(|(idx, _)| *idx == binding_index)
        {
            for lt in carried {
                Self::push_unique_parameter_lifetime(existing, lt);
            }
        } else {
            self.local_carried_lifetimes.push((binding_index, carried));
        }
    }

    /// Rejects calls where two formal parameters share one callee lifetime and
    /// one receives a caller-provided parameter while another receives a borrow
    /// of a local value that cannot outlive that parameter's region, or where a
    /// callee lifetime is pinned (behind a writable referent, contravariant
    /// callback parameter, or explicit static lifetime argument) and arguments
    /// supply distinct unrelated caller lifetimes.
    pub(super) fn check_shared_call_lifetimes(
        &mut self,
        call_handle: ExpressionHandle,
        resolved_owner: Option<u32>,
        argument_handles: &[ExpressionHandle],
        span: source_text::SourceSpan,
    ) {
        if argument_handles.is_empty() {
            return;
        }
        let (callee_handle, explicit_call_lifetimes): (ExpressionHandle, &[Identifier]) =
            if let ExpressionNode::Call(call) = self.ast.expressions.expression(call_handle) {
                let explicit = if !call.lifetime_arguments.is_empty() {
                    &call.lifetime_arguments[..]
                } else if call.callee.is_valid()
                    && let ExpressionNode::Name {
                        application: Some(app),
                        ..
                    } = self.ast.expressions.expression(call.callee)
                {
                    &app.lifetime_arguments[..]
                } else {
                    &[]
                };
                (call.callee, explicit)
            } else {
                (ExpressionHandle::invalid(), &[])
            };
        if argument_handles.len() < 2 && explicit_call_lifetimes.is_empty() {
            return;
        }
        let Some((params, _)) =
            self.callee_signature_refs(call_handle, callee_handle, resolved_owner)
        else {
            return;
        };
        if params.len() != argument_handles.len() {
            return;
        }
        if !params.iter().any(|&param_handle| {
            self.has_any_written_lifetime(
                self.ast.items.state_parameter(param_handle).type_reference,
            )
        }) {
            return;
        }
        let callee_lifetime_parameters =
            self.callee_lifetime_parameters(call_handle, callee_handle, resolved_owner);
        let mut parameter_outer_lifetimes: Vec<Option<&'input str>> =
            Vec::with_capacity(params.len());
        let mut parameter_inner_lifetimes: Vec<Vec<&'input str>> = Vec::with_capacity(params.len());
        let mut distinct_lifetimes: Vec<&'input str> = Vec::new();
        for &param_handle in params {
            let parameter = self.ast.items.state_parameter(param_handle);
            let mut type_ref = parameter.type_reference;
            while type_ref.is_valid() {
                if let TypeReferenceNode::Constrained { base_type, .. } =
                    self.ast.type_references.type_reference(type_ref)
                {
                    type_ref = *base_type;
                } else {
                    break;
                }
            }
            let (outer, inner_ref) = if let TypeReferenceNode::Reference {
                referee, lifetime, ..
            } = self.ast.type_references.type_reference(type_ref)
            {
                (lifetime.as_ref().map(|lt| lt.as_str(self.ast)), *referee)
            } else {
                (None, type_ref)
            };
            let mut inner = Vec::new();
            Self::collect_written_lifetimes(self.ast, inner_ref, &mut inner);
            if let Some(name) = outer
                && !distinct_lifetimes.contains(&name)
            {
                distinct_lifetimes.push(name);
            }
            for &name in &inner {
                if !distinct_lifetimes.contains(&name) {
                    distinct_lifetimes.push(name);
                }
            }
            parameter_outer_lifetimes.push(outer);
            parameter_inner_lifetimes.push(inner);
        }
        for &lifetime in &distinct_lifetimes {
            let mut has_parameter_region = false;
            let mut has_local_borrow = false;
            let mut pinned_by_writable = false;
            let mut pinned_lifetimes: Vec<LifetimeBinding> = Vec::new();
            let mut all_lifetimes: Vec<LifetimeBinding> = Vec::new();

            if let Some(lt_params) = callee_lifetime_parameters
                && let Some(pos) = lt_params
                    .iter()
                    .position(|parameter| parameter.as_str(self.ast) == lifetime)
                && let Some(explicit_arg) = explicit_call_lifetimes.get(pos)
                && let Some(binding) = self.lifetime_binding(explicit_arg.as_str(self.ast))
            {
                Self::push_unique_parameter_lifetime(&mut pinned_lifetimes, binding);
                Self::push_unique_parameter_lifetime(&mut all_lifetimes, binding);
            }

            for index in 0..params.len() {
                let on_outer = parameter_outer_lifetimes[index] == Some(lifetime);
                let on_inner = parameter_inner_lifetimes[index].contains(&lifetime);
                if !on_outer && !on_inner {
                    continue;
                }
                let actual = argument_handles[index];
                if self.expression_carries_parameter_lifetime(actual, on_outer) {
                    has_parameter_region = true;
                } else {
                    let check_expression = if !on_outer
                        && let ExpressionNode::Borrow(borrow) = self
                            .ast
                            .expressions
                            .expression(self.unwrap_transparent_return_expr(actual))
                    {
                        borrow.target
                    } else {
                        actual
                    };
                    if self.expression_borrows_local(check_expression) {
                        has_local_borrow = true;
                    }
                }
                let parameter_ref = self.ast.items.state_parameter(params[index]).type_reference;
                let pins_here = Self::type_ref_pins_lifetime_behind_writable(
                    self.ast,
                    parameter_ref,
                    lifetime,
                    false,
                );
                if pins_here {
                    pinned_by_writable = true;
                }
                if on_outer {
                    self.collect_expression_carried_lifetimes(actual, true, &mut all_lifetimes);
                    if pins_here {
                        self.collect_expression_carried_lifetimes(
                            actual,
                            true,
                            &mut pinned_lifetimes,
                        );
                    }
                }
                if on_inner {
                    if !self.collect_positional_inner_lifetimes(
                        actual,
                        &parameter_inner_lifetimes[index],
                        lifetime,
                        &mut all_lifetimes,
                    ) {
                        self.collect_expression_carried_lifetimes(
                            actual,
                            false,
                            &mut all_lifetimes,
                        );
                    }
                    if pins_here
                        && !self.collect_positional_inner_lifetimes(
                            actual,
                            &parameter_inner_lifetimes[index],
                            lifetime,
                            &mut pinned_lifetimes,
                        )
                    {
                        self.collect_expression_carried_lifetimes(
                            actual,
                            false,
                            &mut pinned_lifetimes,
                        );
                    }
                }
            }
            if has_parameter_region && has_local_borrow {
                self.record_diagnostic(
                    TypeRefusalKind::InvalidLifetimeArgument,
                    span,
                    None,
                    None,
                    self.receiving.describe(
                        "a local borrow cannot satisfy the same lifetime as a caller-provided parameter"
                            .to_owned(),
                    ),
                );
                return;
            }
            if (pinned_by_writable || !pinned_lifetimes.is_empty())
                && let Some(&first_pinned) = pinned_lifetimes.first()
                && all_lifetimes.iter().any(|&lt| lt != first_pinned)
            {
                self.record_diagnostic(
                    TypeRefusalKind::InvalidLifetimeArgument,
                    span,
                    None,
                    None,
                    self.receiving.describe(
                        "call requires matching lifetimes for a pinned referent, but nothing relates distinct lifetimes of one machine"
                            .to_owned(),
                    ),
                );
                return;
            }
        }
    }
}
