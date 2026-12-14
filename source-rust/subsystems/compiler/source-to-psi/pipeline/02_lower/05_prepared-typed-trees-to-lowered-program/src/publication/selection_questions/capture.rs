//! Selection capture state, product-input formation, and runtime/designated call recording.

use super::{
    CompletedOperators, Membership, RawDependencyKind, RawDesignationInput, RawSelectionDependency,
    RawSelectionQuestions, RawSelectionRole, RawSelectionTarget, SelectionCaptureError,
};
use crate::declaration_selection::{
    AuthoredDeclarationSelectionLateBinding, AuthoredDeclarationSelectionTarget,
};
use crate::source_selections::AuthoredDeclarationSelectionOccurrenceId;
use crate::source_state::TypedTrees;
use crate::source_state::callable_values::RuntimeCallBinding;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
use crate::source_state::references::{DeclarationSelection, StaticArgumentCall};
use crate::source_state::statement::{StatementHandle, StatementNode};
use crate::source_state::static_applications::StaticMachineApplicationHandle;
use crate::source_state::types::{ProductTypeInput, TypeOperandOrigin, TypeReferenceHandle};
use symbols::{SymbolHandle, SymbolKind};

#[derive(Clone, Copy)]
pub(super) struct RuntimeSelection {
    pub(super) occurrence: AuthoredDeclarationSelectionOccurrenceId,
    pub(super) node: crate::source_state::SourceNode,
    pub(super) binding: RuntimeCallBinding,
}

pub(super) struct ExpressionScope {
    pub(super) expression: ExpressionHandle,
    pub(super) description: bool,
    pub(super) designated: Vec<(
        AuthoredDeclarationSelectionOccurrenceId,
        RawDesignationInput,
    )>,
    pub(super) runtime: Option<RuntimeSelection>,
}
pub(super) struct Capture<'a> {
    pub(super) typed: &'a TypedTrees,
    pub(super) admitted: &'a DeclarationSelection,
    pub(super) bodies: &'a DeclarationSelection,
    pub(super) completed_operators: &'a CompletedOperators,
    pub(super) signature_views: &'a [crate::source_state::signature::StateSignature],
    pub(super) active_signature_view: Option<&'a crate::source_state::signature::StateSignature>,
    pub(super) closed_signature_templates: Vec<SymbolHandle>,
    /// Template requirements whose clauses only their own check form reads
    /// (`Elaboration::generic_templates`), sorted by symbol.
    pub(super) template_requirements: Vec<SymbolHandle>,
    pub(super) output: RawSelectionQuestions,
    pub(super) owner: SymbolHandle,
    /// The machine an applied requirement view is read for, while it is
    /// visited: its references to implementation binders belong there.
    pub(super) dependency_owner: Option<SymbolHandle>,
    pub(super) scopes: Vec<SymbolHandle>,
    pub(super) expressions: Vec<ExpressionScope>,
    pub(super) statement: Option<StatementHandle>,
    pub(super) runtime_statement: Option<RuntimeSelection>,
    pub(super) seen_declarations: Membership<SymbolHandle>,
    pub(super) seen_signatures: Membership<SymbolHandle>,
    pub(super) seen_questions: Membership<(
        SymbolHandle,
        AuthoredDeclarationSelectionOccurrenceId,
        RawSelectionRole,
        Option<RawDesignationInput>,
        Option<(u8, u32, u32)>,
    )>,
    pub(super) seen_dependencies: Membership<(
        SymbolHandle,
        SymbolHandle,
        RawSelectionRole,
        RawDependencyKind,
    )>,
    pub(super) seen_expressions: Membership<(SymbolHandle, ExpressionHandle, bool)>,
    pub(super) seen_types: Membership<(SymbolHandle, SymbolHandle, TypeReferenceHandle)>,
    pub(super) product_inputs: &'a FormedProductInputs,
    pub(super) product_alias_instances: &'a Membership<TypeReferenceHandle>,
    pub(super) seen_facts: Membership<(
        SymbolHandle,
        arena::Handle<crate::source_state::domain::ProofFact>,
    )>,
    pub(super) next_authored_symbol: Option<(SymbolHandle, RawSelectionRole)>,
    pub(super) error: Option<SelectionCaptureError>,
}

/// A Build-selected alias carries its Product input on the written application.
/// Its expansion may name declarations private to the file defining the alias.
pub(super) fn product_alias_input(
    typed: &TypedTrees,
    alias: &crate::source_state::type_aliases::TypeAliasApplication,
) -> Result<Option<ProductTypeInput>, &'static str> {
    use crate::source_state::types::TypeReferenceNode;

    if alias.instance == alias.application
        || !typed
            .type_reference_table
            .contains_type_reference(alias.application)
    {
        return Err("source selection traversed a stale alias application");
    }
    let TypeOperandOrigin::ProductInput(input) =
        typed.type_reference_table.operand_origin(alias.application)
    else {
        return Ok(None);
    };
    let matches_head = match typed.type_reference_table.type_reference(alias.application) {
        TypeReferenceNode::Named { symbol, .. } => {
            *symbol == alias.declaration
                && alias.arguments.is_empty()
                && alias.lifetime_arguments.is_empty()
        }
        TypeReferenceNode::Generic {
            base_symbol,
            arguments,
            lifetime_arguments,
            ..
        } => {
            *base_symbol == alias.declaration
                && *arguments == alias.arguments
                && *lifetime_arguments == alias.lifetime_arguments
        }
        _ => false,
    };
    if !matches_head
        || input.occurrence != alias.reference
        || input.declaration != alias.declaration
        || !typed.symbols.symbols().nodes().is_valid(alias.declaration)
        || typed.symbols.get(alias.declaration).kind != SymbolKind::TypeAlias
        || typed
            .symbols
            .symbol_provenance_source_span(alias.declaration)
            != Some(alias.declaration_source)
        || typed
            .type_reference_table
            .type_reference_handles(alias.arguments)
            .len()
            != alias.arguments.len()
    {
        return Err("a Product alias does not match its authored type occurrence");
    }
    Ok(Some(*input))
}

#[derive(Default)]
pub(super) struct FormedProductInputs {
    pub(super) types: Membership<ProductTypeInput>,
    pub(super) heads: Membership<(StaticMachineApplicationHandle, SymbolHandle, SymbolHandle)>,
}

/// Program-wide Product alias instances and formed Product operand inputs
/// derived once per `TypedTrees` and borrowed across all selection-capture
/// calls (closure, generic forms, and conformance witnesses).
pub(crate) struct SharedProductInputs {
    pub(super) product_alias_instances: Membership<TypeReferenceHandle>,
    pub(super) product_inputs: FormedProductInputs,
}

impl SharedProductInputs {
    pub(crate) fn build(typed: &TypedTrees) -> Self {
        // Ordinary references need no additional walk over the alias table.
        // Retain malformed rows here so their first actual use reports the error.
        let product_alias_instances: Membership<TypeReferenceHandle> = typed
            .type_reference_table
            .type_alias_applications_after(0)
            .filter(|alias| !matches!(product_alias_input(typed, alias), Ok(None)))
            .map(|alias| alias.instance)
            .collect();
        let product_inputs = formed_product_inputs(typed, &product_alias_instances);
        Self {
            product_alias_instances,
            product_inputs,
        }
    }
}

/// The same live selection that supplied the normalized argument must contain
/// this type or domain occurrence. An unrelated argument, a stale lookup or a type
/// merely carrying the same name cannot authorize the rejoined reference.
pub(super) fn formed_product_inputs(
    typed: &TypedTrees,
    product_alias_instances: &Membership<TypeReferenceHandle>,
) -> FormedProductInputs {
    use crate::declaration_selection::product_operands::ProductOperandConstraint;
    use crate::source_state::types::{TypeConstraintNode, TypeReferenceNode};

    let mut inputs = FormedProductInputs::default();
    for handle in typed.live_product_operand_applications() {
        let selected = typed.product_operand_applications.get(handle);
        if let Some(head) = selected.selected_head(typed) {
            inputs
                .heads
                .insert((selected.supplying_application, selected.owner, head));
        }
        if let Some(scope_head) = selected.selected_scope_head(typed) {
            inputs
                .heads
                .insert((selected.supplying_application, selected.owner, scope_head));
        }
        let Some(application) = &selected.argument.application else {
            continue;
        };
        let graphs = selected.operand.application.as_deref().into_iter().chain(
            selected
                .environment
                .iter()
                .map(|environment| &environment.graph),
        );
        let mut names = Membership::default();
        let mut domain_names = Membership::default();
        for graph in graphs {
            names.extend(graph.names.iter().map(|(_, name)| name.source_span));
            for (_, constraint) in graph.constraints.iter() {
                if let ProductOperandConstraint::Domain { name, .. } = constraint
                    && graph.names.is_valid(*name)
                {
                    domain_names.insert(graph.names.get(*name).source_span);
                }
            }
        }
        let mut retain = |input: &ProductTypeInput, declaration, written: &Membership<_>| {
            if input.operand == selected.operand.source_span
                && input.declaration == declaration
                && written.contains(&input.occurrence)
            {
                inputs.types.insert(*input);
            }
        };
        let parameters = typed
            .data_type_parameters
            .span_or_empty(selected.declaration_parameters);
        for (formal, actual) in parameters.iter().zip(application.arguments.iter()) {
            if formal.kind != crate::source_state::data::TypeParameterKind::Type
                || !actual.type_reference.is_valid()
            {
                continue;
            }
            for reference in
                crate::source_state::references::type_reference_inputs(typed, actual.type_reference)
                    .types
            {
                if let TypeOperandOrigin::ProductInput(input) =
                    typed.type_reference_table.operand_origin(reference)
                {
                    retain(&input, typed.type_reference_symbol(reference), &names);
                }
                if product_alias_instances.contains(&reference) {
                    for alias in typed
                        .type_reference_table
                        .type_alias_applications(reference)
                    {
                        if let Ok(Some(input)) = product_alias_input(typed, alias) {
                            retain(&input, alias.declaration, &names);
                        }
                    }
                }
                if let TypeReferenceNode::Constrained { constraints, .. } =
                    typed.type_reference_table.type_reference(reference)
                {
                    for constraint in typed.type_reference_table.constraints(*constraints) {
                        if let TypeConstraintNode::Domain(domain) = constraint
                            && let Some(input) = domain.product_input.as_deref()
                        {
                            retain(input, domain.symbol, &domain_names);
                        }
                    }
                }
            }
        }
    }
    inputs
}

impl Capture<'_> {
    pub(super) fn describing(&self) -> bool {
        self.expressions
            .last()
            .is_some_and(|scope| scope.description)
    }

    pub(super) fn description_operand(&self, expression: ExpressionHandle) -> bool {
        use crate::source_state::references::StaticArgumentRole;
        if self.describing() {
            return true;
        }
        let call = if let Some(scope) = self.expressions.last() {
            let ExpressionNode::Call(call) =
                self.typed.expression_table.expression(scope.expression)
            else {
                return false;
            };
            StaticArgumentCall::Expression(scope.expression, call)
        } else if let Some(statement) = self.statement {
            let StatementNode::Call(call) = self.typed.statement_table.statement(statement) else {
                return false;
            };
            StaticArgumentCall::Statement(call)
        } else {
            return false;
        };
        if crate::source_state::reflection::construction::declaration_query_argument_role(
            self.typed, call,
        ) != StaticArgumentRole::DeclarationDescription
        {
            return false;
        }
        match call {
            StaticArgumentCall::Expression(_, call) => self
                .typed
                .expression_table
                .expression_handles(call.arguments),
            StaticArgumentCall::Statement(call) => self
                .typed
                .statement_table
                .expression_handles(call.arguments),
        }
        .contains(&expression)
    }

    pub(super) fn fail(&mut self, reason: impl Into<String>) {
        self.fail_at(reason, None);
    }

    pub(super) fn fail_at(
        &mut self,
        reason: impl Into<String>,
        source_span: Option<source_text::SourceSpan>,
    ) {
        if self.error.is_none() {
            self.error = Some(SelectionCaptureError {
                detail: reason.into(),
                source_span,
            });
        }
    }

    pub(super) fn valid_symbol(&mut self, symbol: SymbolHandle, role: &str) -> bool {
        if !symbol.is_valid() || !self.typed.symbols.symbols().nodes().is_valid(symbol) {
            let expression = self.expressions.last().map(|scope| scope.expression);
            let span = expression
                .map(|expression| self.typed.expression_table.source_span(expression))
                .or_else(|| {
                    self.typed
                        .symbols
                        .symbols()
                        .nodes()
                        .is_valid(self.owner)
                        .then(|| self.typed.symbols.symbol_source_span(self.owner))
                        .flatten()
                });
            let mut reason = format!(
                "source selection {role} has a missing or stale declaration coordinate {symbol:?}; \
                 lexical owner {:?}, expression {expression:?}, statement {:?}, source {span:?}",
                self.owner, self.statement,
            );
            if let Some(expression) = expression
                && let ExpressionNode::Name(path) =
                    self.typed.expression_table.expression(expression)
            {
                reason.push_str(&format!(
                    "; name {:?} in {:?}; head {:?}, target {:?}, result owner {:?}, members {:?}, static application {:?}",
                    self.typed.expression_table.display_name(expression),
                    self.typed.symbols.symbols().nodes().is_valid(self.owner)
                        .then(|| self.typed.symbols.display_path(self.owner, "::")),
                    path.head_symbol,
                    path.symbol,
                    path.reserved_result_of,
                    self.typed.expression_table.name_path_member_symbols(path.member_symbols),
                    path.static_application,
                ));
            }
            self.fail(reason);
            false
        } else {
            true
        }
    }

    pub(super) fn dependency(
        &mut self,
        target: SymbolHandle,
        role: RawSelectionRole,
        kind: RawDependencyKind,
    ) {
        if !self.valid_symbol(target, "referenced declaration") {
            return;
        }
        // The supplier owns substituted arguments. Formals still in the
        // admitted signature belong to the member or its declaring schema.
        let parent = self.typed.symbols.get(target).parent;
        let declared_by_schema = self.active_signature_view.is_some_and(|view| {
            self.typed
                .trait_machine_signature(view.symbol)
                .is_some_and(|(declaration, _)| {
                    parent == declaration.symbol
                        && self
                            .typed
                            .trait_type_parameters(declaration)
                            .iter()
                            .any(|parameter| parameter.symbol == target)
                })
        });
        let owner = if parent == self.owner || declared_by_schema {
            self.owner
        } else {
            self.dependency_owner.unwrap_or(self.owner)
        };
        if !self.valid_symbol(owner, "dependency owner") {
            return;
        }
        let row = RawSelectionDependency {
            lexical_owner: owner,
            target,
            role,
            kind,
        };
        if self.seen_dependencies.insert((owner, target, role, kind)) {
            self.output.dependencies.push(row);
        }
    }

    pub(super) fn target(&mut self, symbol: SymbolHandle) -> Option<RawSelectionTarget> {
        if !self.valid_symbol(symbol, "authored target") {
            return None;
        }
        let row = self.typed.symbols.get(symbol);
        if !self.describing()
            && matches!(
                row.kind,
                SymbolKind::Parameter
                    | SymbolKind::TypeParameter
                    | SymbolKind::MachineParameter
                    | SymbolKind::ConformanceParameter
                    | SymbolKind::PropositionParameter
                    | SymbolKind::PropositionMachineParameter
                    | SymbolKind::Local
            )
        {
            if !row.parent.is_valid() || !self.typed.symbols.symbols().nodes().is_valid(row.parent)
            {
                self.fail("local selection has no exact declaration owner");
                return None;
            }
            return Some(RawSelectionTarget::LocalBinding {
                symbol,
                owner: row.parent,
            });
        }
        Some(RawSelectionTarget::Declaration(symbol))
    }

    pub(super) fn runtime_call(
        &self,
        node: crate::source_state::SourceNode,
        call: StaticArgumentCall<'_>,
    ) -> Result<Option<RuntimeSelection>, SelectionCaptureError> {
        let (binding, occurrence, conflicting) = match call {
            StaticArgumentCall::Expression(_, call) => (
                call.runtime_call,
                call.authored_call_selection,
                call.target_symbol.is_valid()
                    || call.receiver.is_valid()
                    || call.authored_call_binding.is_some()
                    || call.authored_machine_application.is_valid()
                    || call.static_machine_parameter.is_valid()
                    || call.static_requirement_dispatch.is_some()
                    || call.requirement_application.is_valid()
                    || call.build_selection.is_valid(),
            ),
            StaticArgumentCall::Statement(call) => (
                call.runtime_call,
                call.authored_call_selection,
                call.target_symbol.is_valid()
                    || !call.receiver.is_empty()
                    || call.receiver_root_symbol.is_valid()
                    || call.receiver_symbol.is_valid()
                    || call.authored_machine_application.is_valid()
                    || call.static_machine_parameter.is_valid()
                    || call.static_requirement_dispatch.is_some(),
            ),
        };
        let Some(binding) = binding else {
            return Ok(None);
        };
        if conflicting {
            return Err(SelectionCaptureError::new(
                "runtime call retains conflicting nominal or static routing".into(),
            ));
        }
        let occurrence = occurrence.ok_or_else(|| {
            SelectionCaptureError::new("runtime call has no exact authored Call occurrence".into())
        })?;
        if let crate::source_state::SourceNode::Expression(expression) = node
            && !self
                .typed
                .expression_table
                .authored_selection_occurrences(expression)
                .any(|attached| attached == occurrence)
        {
            return Err(SelectionCaptureError::new(
                "runtime call does not retain its own Call occurrence attachment".into(),
            ));
        }
        let row = self
            .typed
            .authored_declaration_selections()
            .get(occurrence)
            .ok_or_else(|| {
                SelectionCaptureError::new("runtime call lost its own authored occurrence".into())
            })?;
        if row.kind() != crate::declaration_selection::AuthoredDeclarationSelectionKind::Call
            || !matches!(
                row.target(),
                AuthoredDeclarationSelectionTarget::Resolved(_)
                    | AuthoredDeclarationSelectionTarget::LateBound(
                        AuthoredDeclarationSelectionLateBinding::CheckedCall
                    )
            )
        {
            return Err(SelectionCaptureError::new(
                "runtime call occurrence has no computed-call source target".into(),
            ));
        }
        if !self
            .typed
            .expression_table
            .expression_is_valid(binding.callee)
        {
            return Err(SelectionCaptureError::new(
                "runtime call has a stale evaluated callee".into(),
            ));
        }
        let signature = binding
            .signature(self.typed)
            .map_err(|reason| SelectionCaptureError::new(reason.into()))?;
        let contract = self.typed.runtime_callable_contracts.get(binding.contract);
        if !signature.symbol.is_valid()
            || !self
                .typed
                .symbols
                .symbols()
                .nodes()
                .is_valid(signature.symbol)
            || !contract.lexical_owner.is_valid()
            || !self
                .typed
                .symbols
                .symbols()
                .nodes()
                .is_valid(contract.lexical_owner)
            || self
                .typed
                .state_parameters
                .span(signature.parameters)
                .is_none()
            || self
                .typed
                .data_type_parameters
                .span(signature.type_parameters)
                .is_none()
            || self
                .typed
                .signature_contracts
                .span(signature.contracts)
                .is_none()
            || self
                .typed
                .signature_invokes
                .span(signature.invokes)
                .is_none()
        {
            return Err(SelectionCaptureError::new(
                "runtime call has no current complete signature namespace".into(),
            ));
        }
        Ok(Some(RuntimeSelection {
            occurrence,
            node,
            binding,
        }))
    }

    pub(super) fn designated(
        &self,
        expression: ExpressionHandle,
    ) -> Result<
        Vec<(
            AuthoredDeclarationSelectionOccurrenceId,
            RawDesignationInput,
        )>,
        SelectionCaptureError,
    > {
        use crate::source_state::expression::BuildSelectionPhase;
        let Some(inputs) = self
            .typed
            .expression_table
            .build_selection_inputs(expression)
            .map_err(|reason| SelectionCaptureError::new(reason.into()))?
        else {
            return Ok(Vec::new());
        };
        let ExpressionNode::Call(call) = self.typed.expression_table.expression(expression) else {
            return Err(SelectionCaptureError::new(
                "Build input commitment is not on a call expression".into(),
            ));
        };
        if inputs.request != call.build_selection || inputs.lexical_owner != self.owner {
            return Err(SelectionCaptureError::new(
                "Build input commitment names another request or lexical owner".into(),
            ));
        }
        let (owner, _) = self
            .typed
            .trait_machine_signature(call.target_symbol)
            .ok_or_else(|| {
                SelectionCaptureError::new(
                    "Build selection has no exact protocol declaration".into(),
                )
            })?;
        if !owner.is_boundary
            || !crate::source_symbols::is_build_protocol(
                &self.typed.symbols,
                owner.symbol,
                language_core::build_protocol::SELECTION_PROTOCOL,
            )
        {
            return Err(SelectionCaptureError::new(
                "Build selection does not name its compiler-owned protocol".into(),
            ));
        }
        if inputs.phase == BuildSelectionPhase::Preparation {
            if !inputs.inputs.is_empty() {
                return Err(SelectionCaptureError::new(
                    "Build preparation carries commit designation inputs".into(),
                ));
            }
            return Ok(Vec::new());
        }
        if inputs.inputs.is_empty() {
            return Ok(Vec::new());
        }
        let use_sets = inputs.inputs.len() > 8;
        let attached_set = use_sets.then(|| {
            self.typed
                .expression_table
                .authored_selection_occurrences(expression)
                .collect::<Membership<_>>()
        });
        let mut designated: Vec<(
            AuthoredDeclarationSelectionOccurrenceId,
            RawDesignationInput,
        )> = Vec::with_capacity(inputs.inputs.len());
        let mut seen = Membership::default();
        for input in &inputs.inputs {
            let row = self
                .typed
                .authored_declaration_selections()
                .get(input.occurrence)
                .ok_or_else(|| {
                    SelectionCaptureError::new(
                        "Build input commitment lost its exact authored occurrence".into(),
                    )
                })?;
            let is_attached = match &attached_set {
                Some(set) => set.contains(&input.occurrence),
                None => self
                    .typed
                    .expression_table
                    .authored_selection_occurrences(expression)
                    .any(|occurrence| occurrence == input.occurrence),
            };
            if row.target() != input.target || !is_attached {
                return Err(SelectionCaptureError::new("Build input commitment differs from its retained occurrence target or attachment".into()));
            }
            if let Some(resolved) = input.resolved_target {
                if !resolved.is_valid() || !self.typed.symbols.symbols().nodes().is_valid(resolved)
                {
                    return Err(SelectionCaptureError::new(
                        "Build input resolution names a stale declaration".into(),
                    ));
                }
                match row.target() {
                    AuthoredDeclarationSelectionTarget::Resolved(selected)
                        if selected.selected_symbol() != resolved =>
                    {
                        return Err(SelectionCaptureError::new(
                            "Build input resolution conflicts with its resolved ledger target"
                                .into(),
                        ));
                    }
                    AuthoredDeclarationSelectionTarget::Intrinsic(_) => {
                        return Err(SelectionCaptureError::new(
                            "Build intrinsic input also claims a declaration resolution".into(),
                        ));
                    }
                    _ => {}
                }
            }
            if row
                .top_level_static_argument_position()
                .is_some_and(|position| u32::try_from(position) != Ok(input.argument_ordinal))
            {
                return Err(SelectionCaptureError::new(
                    "Build input commitment changed the original static argument ordinal".into(),
                ));
            }
            let duplicate = if use_sets {
                !seen.insert(input.occurrence)
            } else {
                designated
                    .iter()
                    .any(|(occurrence, _)| *occurrence == input.occurrence)
            };
            if duplicate {
                return Err(SelectionCaptureError::new(
                    "Build input commitment repeats an authored occurrence".into(),
                ));
            }
            designated.push((
                input.occurrence,
                RawDesignationInput {
                    expression,
                    request: inputs.request,
                    argument_ordinal: input.argument_ordinal,
                    resolved_target: input.resolved_target,
                },
            ));
        }
        Ok(designated)
    }
}
