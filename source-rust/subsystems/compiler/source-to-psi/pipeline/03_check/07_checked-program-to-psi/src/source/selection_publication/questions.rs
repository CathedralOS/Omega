//! Build-site, form-selection and physical-join capture for accepted source forms.

use super::SelectionSourceView;
use crate::source_state::references::StaticArgumentRole;
use diagnostics::Diagnostic;
use lowered_source_publication::selection_questions::{
    RawDependencyKind, RawDesignationInput, RawSelectionQuestion, RawSelectionQuestions,
    RawSelectionRole, RawSelectionTarget,
};
use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
use semantic_vocabulary::source_selections::{
    BuildCallSite, SelectionForm, SelectionJoin, SelectionNode, SelectionOccurrence,
    SelectionProductDesignation, SelectionPurpose, SelectionQuestion, SelectionQuestions,
    SelectionReference, SelectionRole,
};
use semantic_vocabulary::{
    CallableInvocationSite, ContractId, InvocationSite, MachineId, SelectionQuestionId,
    TargetMachineCallable,
};
use symbols::SymbolHandle;
use terminal_psi::{OperationKind, TerminalModule};

use super::declarations::{Declarations, intrinsic_identity};
use super::{CleanupSelectionBinding, refused, selection_context};

type BuildSiteKey = (u32, u32, u32, u32);
type RequirementKey = (MachineId, ContractId, MachineId);

fn build_site_key(
    owner: SymbolHandle,
    expression: crate::source_state::expression::ExpressionHandle,
) -> BuildSiteKey {
    (
        owner.arena_index(),
        owner.generation(),
        expression.arena_index(),
        expression.generation(),
    )
}

pub(super) struct RequirementSelections<'source> {
    entries: Vec<(
        RequirementKey,
        &'source terminal_check_tables::program::Selected,
    )>,
}

impl<'source> RequirementSelections<'source> {
    fn from_elaboration(
        selections: &'source [terminal_check_tables::program::Selected],
    ) -> Result<Self, Diagnostic> {
        let mut entries: Vec<(
            RequirementKey,
            &'source terminal_check_tables::program::Selected,
        )> = Vec::new();
        for selection in selections {
            let Some(required) = selection.required_contract else {
                continue;
            };
            entries.push((
                (selection.caller, required, selection.implementation),
                selection,
            ));
        }
        if entries.len() > 1 {
            if !entries.is_sorted_by_key(|(key, _)| *key) {
                entries.sort_unstable_by_key(|(key, _)| *key);
            }
            for pair in entries.windows(2) {
                if pair[0].0 == pair[1].0 && pair[0].1 != pair[1].1 {
                    return Err(refused(
                        "requirement call has competing retained selections",
                    ));
                }
            }
            entries.dedup_by_key(|(key, _)| *key);
        }
        Ok(Self { entries })
    }

    pub(super) fn get(
        &self,
        key: &RequirementKey,
    ) -> Option<&&'source terminal_check_tables::program::Selected> {
        self.entries
            .binary_search_by_key(key, |(existing, _)| *existing)
            .ok()
            .map(|index| &self.entries[index].1)
    }

    #[cfg(test)]
    pub(super) fn insert(
        &mut self,
        key: RequirementKey,
        selection: &'source terminal_check_tables::program::Selected,
    ) -> Option<&'source terminal_check_tables::program::Selected> {
        match self
            .entries
            .binary_search_by_key(&key, |(existing, _)| *existing)
        {
            Ok(index) => Some(std::mem::replace(&mut self.entries[index].1, selection)),
            Err(index) => {
                self.entries.insert(index, (key, selection));
                None
            }
        }
    }
}

pub(super) struct Questions<'source> {
    source: SelectionSourceView<'source>,
    module: &'source TerminalModule,
    generated_accessors: arena::IdSet<semantic_vocabulary::BoundaryMachineId>,
    declarations: Declarations<'source>,
    exact_toolchain_sources:
        std::cell::OnceCell<Result<Vec<(source_text::SourceId, [u8; 32])>, String>>,
    operation_records: crate::source_state::type_identity::OperationRecordTable,
    pub(super) output: SelectionQuestions,
    /// The source correspondence of every emitted invocation, ordered by its
    /// `(machine, site)` so each lookup is a binary search over the calls
    /// instead of a scan of all of them.
    calls_by_site: Vec<&'source crate::source_state::SourceCallCorrespondence>,
    build_sites: Vec<(BuildSiteKey, BuildCallSite)>,
    pub(super) requirements: RequirementSelections<'source>,
}

impl<'source> Questions<'source> {
    pub(super) fn new(
        source: SelectionSourceView<'source>,
        module: &'source TerminalModule,
    ) -> Result<Self, Diagnostic> {
        let requirements =
            RequirementSelections::from_elaboration(&source.elaboration().selections)?;
        let generated_accessors = crate::provider_supply::generated_accessor_boundaries(module);
        let declarations = Declarations::new(source, module, &generated_accessors)?;
        let mut calls_by_site: Vec<_> = source.correspondence().calls.iter().collect();
        if calls_by_site.len() > 1
            && !calls_by_site.is_sorted_by_key(|call| (call.machine, call.site))
        {
            calls_by_site.sort_unstable_by_key(|call| (call.machine, call.site));
        }
        Ok(Self {
            source,
            module,
            generated_accessors,
            declarations,
            exact_toolchain_sources: Default::default(),
            operation_records: Default::default(),
            output: SelectionQuestions::default(),
            calls_by_site,
            build_sites: Vec::new(),
            requirements,
        })
    }

    pub(super) fn invocation_consent(
        &self,
        consent: Option<&dyn crate::source_inputs::InvocationSourceConsent>,
    ) -> Result<Vec<SelectionQuestionId>, Diagnostic> {
        let Some(consent) = consent else {
            return Ok(Vec::new());
        };
        if self.module.identities.invocation_scope().is_none() {
            return Err(refused("captured source consent requires an invocation"));
        }
        let sources = self
            .source
            .source()
            .symbols
            .source_map()
            .ok_or_else(|| refused("captured source consent lost its actual source map"))?;
        let mut questions = Vec::new();
        for (id, row) in self.output.questions.iter() {
            let requester = self
                .output
                .declarations
                .get(row.occurrence.lexical_owner)
                .ok_or_else(|| refused("captured selection lost its lexical declaration"))?;
            if requester.custody != DeclarationCustody::UnownedUser
                || requester.purpose != SelectionPurpose::Build
            {
                continue;
            }
            let requester_span = self
                .declarations
                .source_span(row.occurrence.lexical_owner)?;
            let selected_span = match &row.selected {
                SelectionReference::Declaration(selected)
                    if row.purpose == SelectionPurpose::Build =>
                {
                    let selected_row =
                        self.output.declarations.get(*selected).ok_or_else(|| {
                            refused("captured selection lost its selected declaration")
                        })?;
                    match selected_row.custody {
                        DeclarationCustody::UnownedUser
                            if selected_row.purpose == SelectionPurpose::Build =>
                        {
                            self.declarations.source_span(*selected)?
                        }
                        DeclarationCustody::Package(_)
                            if selected_row.purpose == SelectionPurpose::Product =>
                        {
                            let selected_span = self.declarations.source_span(*selected)?;
                            if consent.allows_supplied_library(
                                &sources,
                                requester_span,
                                selected_span,
                            ) {
                                questions.push(id);
                            }
                            continue;
                        }
                        DeclarationCustody::Toolchain => requester_span,
                        _ => continue,
                    }
                }
                SelectionReference::Intrinsic { .. }
                | SelectionReference::LocalBinding { .. }
                | SelectionReference::RuntimeContract { .. }
                    if row.purpose == SelectionPurpose::Build =>
                {
                    requester_span
                }
                SelectionReference::ProductInput { .. }
                    if row.purpose == SelectionPurpose::Product
                        && matches!(row.role, SelectionRole::ProductDesignation(_)) =>
                {
                    // Retain the Build author's inert request. No Product
                    // declaration or package edge is admitted by this consent.
                    requester_span
                }
                _ => continue,
            };
            if consent.allows_selection(
                &sources,
                requester_span,
                selected_span,
                source_provenance::DependencyScope::Build,
            ) {
                questions.push(id);
            }
        }
        Ok(questions)
    }

    /// Every source correspondence recorded for this emitted invocation.
    fn origins_at(
        &self,
        machine: MachineId,
        site: InvocationSite,
    ) -> &[&'source crate::source_state::SourceCallCorrespondence] {
        let key = (machine, site);
        let start = self
            .calls_by_site
            .partition_point(|call| (call.machine, call.site) < key);
        let count =
            self.calls_by_site[start..].partition_point(|call| (call.machine, call.site) == key);
        &self.calls_by_site[start..start + count]
    }

    pub(super) fn typed_origin(
        &self,
        machine: MachineId,
        site: InvocationSite,
    ) -> Result<crate::source_state::SourceCallCorrespondence, Diagnostic> {
        let mut calls = self.origins_at(machine, site).iter();
        let call = calls.next().ok_or_else(|| {
            let declaration = self
                .source
                .elaboration()
                .machines
                .get(machine)
                .map(|symbol| self.source.source().symbols.display_path(*symbol, "::"));
            refused(format_args!(
                "source invocation lost its typed occurrence or original lexical owner: machine {machine:?}, site {site:?}, declaration {declaration:?}"
            ))
        })?;
        if calls.next().is_some() {
            return Err(refused(
                "source invocation has competing authored correspondences",
            ));
        }
        Ok(**call)
    }

    fn toolchain_sources(&self) -> Result<&[(source_text::SourceId, [u8; 32])], Diagnostic> {
        self.exact_toolchain_sources
            .get_or_init(|| {
                self.source
                    .source()
                    .symbols
                    .toolchain_source_identities()
                    .map(<[(source_text::SourceId, [u8; 32])]>::to_vec)
            })
            .as_deref()
            .map_err(refused)
    }

    pub(super) fn source_target(
        &self,
        target: TargetMachineCallable,
    ) -> Result<SymbolHandle, Diagnostic> {
        let elaboration = &self.source.elaboration();
        match target {
            TargetMachineCallable::Machine(machine) => elaboration.machines.get(machine),
            TargetMachineCallable::Boundary(boundary) => elaboration.boundaries.get(boundary),
        }
        .copied()
        .ok_or_else(|| refused("invoked declaration has no exact source correspondence"))
    }

    fn node(node: crate::source_state::SourceNode) -> SelectionNode {
        match node {
            crate::source_state::SourceNode::Expression(expression) => SelectionNode::Expression {
                index: expression.arena_index(),
                generation: expression.generation(),
            },
            crate::source_state::SourceNode::Statement(statement) => SelectionNode::Statement {
                index: statement.arena_index(),
                generation: statement.generation(),
            },
        }
    }

    fn execution_question(
        &mut self,
        owner: SymbolHandle,
        node: crate::source_state::SourceNode,
        selected: SelectionReference,
        role: SelectionRole,
    ) -> Result<SelectionQuestionId, Diagnostic> {
        let lexical_owner = self.declarations.declaration(&mut self.output, owner)?;
        Ok(self.output.questions.push(SelectionQuestion {
            form: SelectionForm::Published,
            occurrence: SelectionOccurrence {
                lexical_owner,
                node: Self::node(node),
            },
            selected,
            purpose: self.declarations.purpose(owner)?,
            role,
        }))
    }

    fn cast_reference(
        &mut self,
        owner: SymbolHandle,
        cast: &crate::source_state::expression::TableCastExpression,
        target: semantic_vocabulary::source_selections::SelectionCallTarget,
    ) -> Result<SelectionReference, Diagnostic> {
        use language_core::sealed_intrinsics::SealedIntrinsic;
        use semantic_vocabulary::source_selections::SelectionCallTarget;

        let SelectionCallTarget::Declared(target @ TargetMachineCallable::Boundary(_)) = target
        else {
            return Err(refused(
                "a carrier cast must select a Core conversion boundary",
            ));
        };
        let typed = self.source.source();
        let meaning = typed
            .cast_numeric_conversion(cast)
            .ok_or_else(|| refused("numeric conversion lost its typed cast carriers"))?;
        let selected = self.source_target(target)?;
        if typed.symbols.sealed_intrinsic(selected)
            != Some(SealedIntrinsic::FloatOperationRequirement)
            || typed.numeric_intrinsic_execution(selected) != Some(meaning)
        {
            return Err(refused(
                "emitted conversion differs from the exact Core operation for this cast",
            ));
        }
        self.declarations.symbol_reference(
            &mut self.output,
            owner,
            selected,
            StaticArgumentRole::ValueDependency,
        )
    }

    pub(super) fn invocation_reference(
        &mut self,
        owner: SymbolHandle,
        node: crate::source_state::SourceNode,
        target: semantic_vocabulary::source_selections::SelectionCallTarget,
    ) -> Result<SelectionReference, Diagnostic> {
        let typed = self.source.source();
        let (runtime, parameter, dispatch, source_target) = match node {
            crate::source_state::SourceNode::Expression(expression) => {
                if !typed.expression_table.expression_is_valid(expression) {
                    return Err(refused("invocation source expression is stale"));
                }
                use crate::source_state::expression::ExpressionNode;
                let occurrence = typed.expression_table.expression(expression);
                if let ExpressionNode::Cast(cast) = occurrence {
                    return self.cast_reference(owner, cast, target);
                }
                let ExpressionNode::Call(call) = occurrence else {
                    return Err(refused("emitted invocation source is no call expression"));
                };
                let source_target = call
                    .quotient_operation
                    .as_ref()
                    .map_or(call.target_symbol, |op| op.representative_operation.symbol);
                (
                    call.runtime_call,
                    call.static_machine_parameter,
                    call.static_requirement_dispatch.as_ref(),
                    source_target,
                )
            }
            crate::source_state::SourceNode::Statement(statement) => {
                if !typed.statement_table.statement_is_valid(statement) {
                    return Err(refused("invocation source statement is stale"));
                }
                match typed.statement_table.statement(statement) {
                    crate::source_state::statement::StatementNode::Call(call) => (
                        call.runtime_call,
                        call.static_machine_parameter,
                        call.static_requirement_dispatch.as_ref(),
                        call.target_symbol,
                    ),
                    crate::source_state::statement::StatementNode::Transition(transition) => {
                        if !typed
                            .statement_table
                            .transition_target_is_valid(transition.target)
                        {
                            return Err(refused("invocation source transition target is stale"));
                        }
                        let crate::source_state::statement::TransitionTargetNode::Named {
                            path,
                            static_machine_parameter,
                            ..
                        } = typed.statement_table.transition_target(transition.target)
                        else {
                            return Err(refused(
                                "emitted invocation source is no named transition call",
                            ));
                        };
                        (None, *static_machine_parameter, None, path.symbol)
                    }
                    _ => return Err(refused("emitted invocation source is no call statement")),
                }
            }
        };
        match target {
            semantic_vocabulary::source_selections::SelectionCallTarget::Selected {
                contract,
                ..
            } => {
                let runtime = runtime.ok_or_else(|| {
                    refused("selected invocation has no actual runtime source callee")
                })?;
                runtime.signature(typed).map_err(refused)?;
                let identity = typed
                    .runtime_callable_contract_identity(runtime.contract, &[])
                    .map_err(refused)?;
                let retained = self
                    .module
                    .execution
                    .callables
                    .contract(contract)
                    .ok_or_else(|| {
                        refused("selected invocation names no retained callable contract")
                    })?;
                if self.module.identities.text(retained.identity) != Some(identity.as_str()) {
                    return Err(refused("selected invocation changes its source contract"));
                }
                // Calling a structural interface does not select its lexical
                // definition's package or an implementation body. The actual
                // holder and header references retain their own source reads.
                Ok(SelectionReference::RuntimeContract { identity })
            }
            semantic_vocabulary::source_selections::SelectionCallTarget::Declared(target) => {
                if runtime.is_some() {
                    return Err(refused(
                        "runtime source callee became a declared invocation",
                    ));
                }
                let selected = self.source_target(target)?;
                if parameter.is_valid() {
                    return self.declarations.symbol_reference(
                        &mut self.output,
                        owner,
                        parameter,
                        StaticArgumentRole::ValueDependency,
                    );
                }
                if let Some(dispatch) = dispatch {
                    if dispatch.realization_machine != selected {
                        return Err(refused(
                            "static delegation selected a different implementation body",
                        ));
                    }
                    if dispatch.evidence_parameter.is_valid() {
                        return self.declarations.symbol_reference(
                            &mut self.output,
                            owner,
                            dispatch.evidence_parameter,
                            StaticArgumentRole::ValueDependency,
                        );
                    }
                } else if source_target != selected {
                    // Source calls may name an entry while publication names
                    // its machine, including a bodyless boundary machine. Use
                    // the dictionary's exact emitted-entry correspondence for
                    // both physical forms; another declaration still refuses.
                    if self.declarations.dictionary_symbol(source_target)? != selected {
                        return Err(super::refused_with(
                            diagnostics::PublicationRefusalKind::DeclarationSelectionTargetMismatch,
                            format_args!(
                                "declared invocation differs from its exact source selection: source {} ({source_target:?}), emitted {} ({selected:?}), owner {} ({owner:?}), occurrence {node:?}",
                                typed.symbols.display_path(source_target, "::"),
                                typed.symbols.display_path(selected, "::"),
                                typed.symbols.display_path(owner, "::"),
                            ),
                        ));
                    }
                }
                if let TargetMachineCallable::Boundary(boundary) = target {
                    let elaboration = &self.source.elaboration();
                    let owner_slot = elaboration.boundary_owners.get(boundary).copied();
                    let declaring_trait = typed
                        .trait_machine_signature(selected)
                        .map(|(trait_definition, _)| trait_definition.symbol);
                    if let Some(slot) = owner_slot
                        && declaring_trait.is_some()
                        && owner_slot != declaring_trait
                    {
                        let checked = self
                            .module
                            .boundary_machine(boundary)
                            .and_then(|row| row.declaration.as_ref())
                            .and_then(|decl| {
                                self.module
                                    .identities
                                    .text(decl.source.semantic_declaration)
                            })
                            .ok_or_else(|| {
                                refused("checked boundary lost its semantic identity")
                            })?;
                        let declaration = self.declarations.slot_boundary_declaration(
                            &mut self.output,
                            boundary,
                            slot,
                            selected,
                            checked,
                        )?;
                        return Ok(SelectionReference::Declaration(declaration));
                    }
                }
                self.declarations.symbol_reference(
                    &mut self.output,
                    owner,
                    selected,
                    StaticArgumentRole::ValueDependency,
                )
            }
        }
    }

    // A named call selects a public requirement and a separate body. Read the
    // retained association rather than treating the requirement as that body.
    fn requirement_reference(
        &mut self,
        source: crate::source_state::SourceCallCorrespondence,
        required: ContractId,
        target: semantic_vocabulary::source_selections::SelectionCallTarget,
    ) -> Result<SelectionReference, Diagnostic> {
        use crate::source_state::references::StaticArgumentCall;
        use semantic_vocabulary::source_selections::SelectionCallTarget;

        let SelectionCallTarget::Declared(TargetMachineCallable::Machine(body)) = target else {
            return Err(refused(
                "public requirement has no declared implementation body",
            ));
        };
        let typed = self.source.source();
        let elaboration = &self.source.elaboration();
        if elaboration.machines.get(source.source_member) != Some(&source.owner)
            || !typed.symbols.symbols().nodes().is_valid(source.owner)
        {
            return Err(refused("requirement call lost its original source owner"));
        }
        let selection = self
            .requirements
            .get(&(source.source_member, required, body))
            .copied()
            .ok_or_else(|| {
                super::refused_with(
                    diagnostics::PublicationRefusalKind::RequirementCallAssociationLost,
                    "requirement call lost its exact caller, public header and body association",
                )
            })?;
        let call = match source.source {
            crate::source_state::SourceNode::Expression(expression)
                if typed.expression_table.expression_is_valid(expression) =>
            {
                let crate::source_state::expression::ExpressionNode::Call(call) =
                    typed.expression_table.expression(expression)
                else {
                    return Err(refused("requirement source is no call expression"));
                };
                if call.runtime_call.is_some() {
                    return Err(refused("runtime source callee became a requirement call"));
                }
                StaticArgumentCall::Expression(expression, call)
            }
            crate::source_state::SourceNode::Statement(statement)
                if typed.statement_table.statement_is_valid(statement) =>
            {
                let crate::source_state::statement::StatementNode::Call(call) =
                    typed.statement_table.statement(statement)
                else {
                    return Err(refused("requirement source is no call statement"));
                };
                if call.runtime_call.is_some() {
                    return Err(refused("runtime source callee became a requirement call"));
                }
                StaticArgumentCall::Statement(call)
            }
            _ => return Err(refused("requirement call has a stale source occurrence")),
        };
        let lexical_owner = call.lexical_owner(typed);
        let owner = if lexical_owner == SymbolHandle::invalid() {
            source.owner
        } else {
            lexical_owner
        };
        if !typed.symbols.symbols().nodes().is_valid(owner) {
            return Err(refused("requirement call lost its supplying declaration"));
        }
        let signature = typed
            .source_call_requirement_signature(owner, call)
            .map_err(refused)?;
        let (declaring, _) = typed
            .trait_machine_signature(signature.symbol)
            .ok_or_else(|| refused("requirement call lost its exact declaring trait"))?;
        let identity = typed.trait_requirement_callable_identity_text(declaring, signature);
        let declaration = self
            .module
            .declaration_contract(required)
            .and_then(|contract| contract.declaration.as_ref())
            .ok_or_else(|| refused("requirement call lost its retained public declaration"))?;
        if self.module.identities.text(declaration.callable) != Some(identity.as_str()) {
            return Err(refused(
                "requirement call changes its source public signature",
            ));
        }
        let (mut operand, mut supplier) = typed
            .source_call_selected_operand_with_records(owner, call, Some(&self.operation_records))
            .map_err(refused)?;
        let retained = selection
            .source_operand
            .as_ref()
            .ok_or_else(|| refused("requirement call lost its retained implementation operand"))?;
        // A copied helper names the selected implementation, but its enclosing
        // application supplied the record value. Rejoin that same argument
        // before comparing the supplier retained during source checking.
        let record = typed
            .source_call_record_operand_with_records(
                source.owner,
                call,
                &operand,
                supplier,
                self.toolchain_sources()?,
                Some(&self.operation_records),
            )
            .map_err(refused)?;
        match (record, retained.static_record.as_ref()) {
            (Some(record), Some(expected))
                if record.parameter == expected.parameter
                    && record.application == expected.application =>
            {
                operand = std::borrow::Cow::Owned(record.operand);
                supplier = record.supplier;
            }
            (None, None) => {}
            _ => {
                return Err(super::refused_with(
                    diagnostics::PublicationRefusalKind::RequirementCallRecordSchemaChanged,
                    "requirement call changes its retained record parameter or schema",
                ));
            }
        }
        let identity = typed
            .declared_static_operand_identity_with_records(
                crate::source_state::type_identity::DeclaredStaticOperandIdentityRequest {
                    operand:
                        crate::source_state::type_identity::IndexIdentityArgument::StaticArgument(
                            &operand,
                        ),
                    lexical_owner: supplier,
                    binders: &[],
                    lifetime_binders: &[],
                    exact_toolchain_sources: self.toolchain_sources()?,
                },
                Some(&self.operation_records),
            )
            .and_then(|identity| typed.type_identity_text(identity))
            .filter(|identity| !identity.is_empty())
            .ok_or_else(|| {
                refused("requirement call lost its complete implementation operand identity")
            })?;
        if identity != retained.identity || supplier != retained.supplier {
            return Err(super::refused_with(
                diagnostics::PublicationRefusalKind::RequirementCallOperandChanged,
                "requirement call changes its retained implementation operand or supplier",
            ));
        }
        let selected = if selection.parameter.is_valid() {
            let (dispatch, entered) = match call {
                StaticArgumentCall::Expression(_, call) => (
                    call.static_requirement_dispatch.as_ref(),
                    call.target_symbol,
                ),
                StaticArgumentCall::Statement(call) => (
                    call.static_requirement_dispatch.as_ref(),
                    call.target_symbol,
                ),
            };
            let dispatch = dispatch
                .ok_or_else(|| refused("requirement call lost its actual parameter dispatch"))?;
            if dispatch.evidence_parameter != selection.parameter
                || dispatch.declaring_trait != selection.declaring_trait
                || dispatch.requirement != selection.requirement
            {
                return Err(super::refused_with(
                    diagnostics::PublicationRefusalKind::RequirementCallOperandChanged,
                    "requirement call changes its retained parameter selection",
                ));
            }
            let target = self.source_target(TargetMachineCallable::Machine(body))?;
            let entry = typed
                .machine_by_symbol(target)
                .and_then(|machine| typed.machine_states(machine).first())
                .ok_or_else(|| refused("requirement call has no body entry"))?;
            // A const-generic requirement enters a copy of its realization.
            // The call names that exact copy and its entry must map back to
            // the entry selected by the conformance.
            if (entered != target && entered != entry.symbol)
                || !typed.instantiated_machine_state_matches(
                    target,
                    dispatch.realization_machine,
                    dispatch.realization_state,
                    entry.symbol,
                )
            {
                return Err(refused(
                    "requirement call changed its selected realization or entry",
                ));
            }
            let (bound, supplying) = typed
                .selected_implementation_operand(owner, selection.parameter)
                .map_err(refused)?;
            if operand.as_ref() != bound || supplier != supplying {
                return Err(refused(
                    "requirement call changes its implementation operand or supplier",
                ));
            }
            selection.parameter
        } else {
            self.source_target(TargetMachineCallable::Machine(body))?
        };
        self.declarations.symbol_reference(
            &mut self.output,
            source.owner,
            selected,
            StaticArgumentRole::ValueDependency,
        )
    }

    pub(super) fn retain_invocation(
        &mut self,
        machine: MachineId,
        site: InvocationSite,
        target: semantic_vocabulary::source_selections::SelectionCallTarget,
        required: Option<ContractId>,
    ) -> Result<(), Diagnostic> {
        let source = self.typed_origin(machine, site)?;
        let (owner, node) = (source.owner, source.source);
        let selected = if let Some(required) = required {
            self.requirement_reference(source, required, target)?
        } else {
            self.invocation_reference(owner, node, target)?
        };
        let question = self.execution_question(owner, node, selected, SelectionRole::Executable)?;
        let original_caller = self.declarations.declaration(&mut self.output, owner)?;
        self.output.joins.push(SelectionJoin::Invocation {
            question,
            original_caller,
            machine,
            site: CallableInvocationSite::Invocation(site),
            target,
        });
        Ok(())
    }

    /// Cleanup calls use the carrier author's actual choice, including its
    /// type application and static arguments, rather than a caller expression.
    fn cleanup_bindings(&mut self) -> Result<Vec<CleanupSelectionBinding>, Diagnostic> {
        let source = self.source;
        if !source
            .correspondence()
            .records
            .iter()
            .any(|record| record.cleanup.is_some())
        {
            return Ok(Vec::new());
        }
        let typed = source.source();
        let mut questions = self
            .output
            .questions
            .iter()
            .filter_map(|(id, question)| {
                let SelectionReference::Declaration(target) = question.selected else {
                    return None;
                };
                (question.form == SelectionForm::Published).then_some((
                    (
                        question.occurrence.lexical_owner,
                        question.occurrence.node,
                        target,
                    ),
                    id,
                ))
            })
            .collect::<Vec<_>>();
        if questions.len() > 1 && !questions.is_sorted_by_key(|(key, _)| *key) {
            questions.sort_unstable_by_key(|(key, _)| *key);
        }
        let mut bindings = Vec::new();
        for record in &source.correspondence().records {
            let Some(cleanup) = &record.cleanup else {
                continue;
            };
            let subject = typed
                .closed_data_field_definition(cleanup.selection.subject)
                .ok_or_else(|| refused("cleanup source lost its actual carrier application"))?;
            if subject.symbol != record.declaration {
                return Err(refused(
                    "cleanup source differs from its actual carrier application",
                ));
            }
            if let Some(application) = &record.application {
                let actual = typed
                    .closed_data_field_definition(application.reference)
                    .ok_or_else(|| {
                        refused("cleanup carrier has no retained complete application")
                    })?;
                if actual != subject {
                    return Err(refused("cleanup carrier changed its complete application"));
                }
            } else if subject.generic_instance.is_some() || !subject.type_parameters.is_empty() {
                return Err(refused(
                    "applied cleanup carrier lost its complete type arguments",
                ));
            }
            let application = cleanup.selection.application;
            if !typed
                .expression_table
                .static_machine_application_is_valid(application)
            {
                return Err(refused(
                    "cleanup source lost its selected static application",
                ));
            }
            let registered = typed
                .expression_table
                .static_machine_application(application)
                .registration_operation;
            let target = self.source_target(TargetMachineCallable::Machine(cleanup.target))?;
            if self.declarations.dictionary_symbol(registered)? != target {
                return Err(refused(
                    "cleanup application differs from its selected executable",
                ));
            }
            let occurrence = cleanup
                .selection
                .authorization
                .ok_or_else(|| refused("cleanup source lost its authored selection occurrence"))?;
            let ledger = typed
                .authored_declaration_selections()
                .get(occurrence)
                .ok_or_else(|| refused("cleanup source selection is outside its typed owner"))?;
            if ledger.kind() != crate::declaration_selection::AuthoredDeclarationSelectionKind::DomainCleanupSelection {
                return Err(refused("cleanup source occurrence is not a cleanup choice"));
            }
            let author = self
                .declarations
                .declaration(&mut self.output, record.declaration)?;
            let selected = self.declarations.declaration(&mut self.output, target)?;
            let node = SelectionNode::AuthoredSelection {
                occurrence: occurrence.ordinal(),
                partition: ledger
                    .compiler_partition()
                    .map(|partition| partition.ordinal()),
            };
            let key = (author, node, selected);
            let start = questions.partition_point(|(candidate, _)| *candidate < key);
            let end =
                start + questions[start..].partition_point(|(candidate, _)| *candidate == key);
            let [(_, question)] = &questions[start..end] else {
                return Err(refused(
                    "cleanup application has no unique captured source question",
                ));
            };
            bindings.push(CleanupSelectionBinding {
                carrier: record.record,
                author,
                question: *question,
                target: cleanup.target,
            });
        }
        if bindings.len() > 1 {
            if !bindings.is_sorted_by_key(|binding| binding.carrier) {
                bindings.sort_unstable_by_key(|binding| binding.carrier);
            }
            if bindings
                .windows(2)
                .any(|pair| pair[0].carrier == pair[1].carrier)
            {
                return Err(refused(
                    "cleanup carrier has competing source application choices",
                ));
            }
        }
        Ok(bindings)
    }

    pub(super) fn retain_physical_joins(&mut self) -> Result<(), Diagnostic> {
        use semantic_vocabulary::source_selections::SelectionCallTarget;
        let cleanup_bindings = self.cleanup_bindings()?;
        let module = self.module;
        let elaboration = &self.source.elaboration();
        let correspondence = self.source.correspondence();
        let constructions = &correspondence.constructions;
        let mut successors = Vec::new();
        for machine in &module.machines {
            let sources = elaboration.sources.get(machine.id).ok_or_else(|| {
                refused("source machine lost its emitted identity correspondence")
            })?;
            if sources.heads.windows(2).any(|pair| pair[0].0 >= pair[1].0) {
                return Err(refused(
                    "source component heads are not in exact block order",
                ));
            }
            // The entry's own origin comes first, then each folded head's.
            let entry = (machine.entry, machine.id);
            let heads = sources.heads.iter().copied().filter(|&head| head != entry);
            for (head, original) in std::iter::once(entry).chain(heads) {
                let symbol = *elaboration.machines.get(original).ok_or_else(|| {
                    refused(if (head, original) == entry {
                        "emitted machine has no source declaration"
                    } else {
                        "folded head has no original source declaration"
                    })
                })?;
                let declaration = self.declarations.declaration(&mut self.output, symbol)?;
                self.output.joins.push(SelectionJoin::Machine {
                    declaration,
                    machine: machine.id,
                    head,
                });
            }
            for block in &machine.blocks {
                for operation in &block.operations {
                    let site = InvocationSite::Operation(operation.id);
                    if let Some(call) = operation.declared_invocation() {
                        if !matches!(
                            call.callee,
                            TargetMachineCallable::Boundary(boundary)
                                if self.generated_accessors.contains(boundary)
                        ) {
                            self.retain_invocation(
                                machine.id,
                                site,
                                SelectionCallTarget::Declared(call.callee),
                                call.required_contract,
                            )?;
                        }
                    } else if let Some(call) = operation.kind.callable_invocation() {
                        self.retain_invocation(
                            machine.id,
                            site,
                            SelectionCallTarget::Selected {
                                contract: call.contract,
                                selector: call.callee,
                            },
                            None,
                        )?;
                    }
                    if let OperationKind::SelectMachine { descriptor } = operation.kind {
                        let emitted_site = (machine.id, operation.id);
                        let start = constructions.partition_point(|(emitted, selected, _, _)| {
                            (*emitted, *selected) < emitted_site
                        });
                        let end = start
                            + constructions[start..].partition_point(
                                |(emitted, selected, _, _)| (*emitted, *selected) == emitted_site,
                            );
                        let (owner, expression) = match &constructions[start..end] {
                            [(_, _, owner, expression)] => (*owner, *expression),
                            [] => {
                                return Err(refused(
                                    "machine selection has no exact expression occurrence",
                                ));
                            }
                            _ => {
                                return Err(refused(
                                    "machine selection has competing source occurrences",
                                ));
                            }
                        };
                        let node = crate::source_state::SourceNode::Expression(expression);
                        let is_machine_value = match self
                            .source
                            .source()
                            .expression_table
                            .expression(expression)
                        {
                            crate::source_state::expression::ExpressionNode::MachineValue(_) => {
                                true
                            }
                            crate::source_state::expression::ExpressionNode::Name(path) => self
                                .source
                                .source()
                                .named_const_declaration(path)
                                .is_some_and(|constant| {
                                    constant.materialized_initializer.is_valid()
                                        && matches!(
                                            self.source
                                                .source()
                                                .expression_table
                                                .expression(constant.materialized_initializer),
                                            crate::source_state::expression::ExpressionNode::MachineValue(_)
                                        )
                                }),
                            _ => false,
                        };
                        if !is_machine_value {
                            return Err(refused(
                                "descriptor constructor differs from its source expression",
                            ));
                        }
                        let selected = module
                            .execution
                            .callables
                            .descriptor(descriptor)
                            .ok_or_else(|| refused("selected descriptor has no retained row"))?;
                        let target =
                            self.source_target(TargetMachineCallable::Machine(selected.machine))?;
                        let declaration =
                            self.declarations.declaration(&mut self.output, target)?;
                        let question = self.execution_question(
                            owner,
                            node,
                            SelectionReference::Declaration(declaration),
                            SelectionRole::MachineValue,
                        )?;
                        self.output.joins.push(SelectionJoin::Descriptor {
                            question,
                            descriptor,
                            selected: declaration,
                            machine: machine.id,
                            operation: operation.id,
                        });
                    }
                }
                for (edge, actions) in block.terminator.cleanup_rosters() {
                    for (ordinal, action) in actions.iter().enumerate() {
                        let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) =
                            action
                        else {
                            continue;
                        };
                        let position = cleanup_bindings
                            .binary_search_by_key(&cleanup.structural_type, |binding| {
                                binding.carrier
                            })
                            .map_err(|_| {
                                refused("cleanup action lost its exact carrier source application")
                            })?;
                        let binding = &cleanup_bindings[position];
                        if binding.target != cleanup.cleanup_machine {
                            return Err(refused(
                                "cleanup action changed its selected source target",
                            ));
                        }
                        self.output.joins.push(SelectionJoin::Invocation {
                            question: binding.question,
                            original_caller: binding.author,
                            machine: machine.id,
                            site: CallableInvocationSite::CleanupAction {
                                edge,
                                action_ordinal: u32::try_from(ordinal).map_err(|_| {
                                    refused("cleanup action ordinal exceeds its namespace")
                                })?,
                            },
                            target: SelectionCallTarget::Declared(TargetMachineCallable::Machine(
                                binding.target,
                            )),
                        });
                    }
                }
                if let Some((site, call)) = block.terminator.declared_invocation() {
                    self.retain_invocation(
                        machine.id,
                        site,
                        SelectionCallTarget::Declared(call.callee),
                        call.required_contract,
                    )?;
                }
            }
            let folded_calls = &correspondence.folded_calls;
            let start = folded_calls.partition_point(|call| call.machine < machine.id);
            let calls = &folded_calls[start..];
            let count = calls.partition_point(|call| call.machine == machine.id);
            if count == 0 {
                continue;
            }
            successors.clear();
            successors.extend(
                machine
                    .blocks
                    .iter()
                    .flat_map(|block| block.terminator.successor_edge_iter()),
            );
            if successors.len() > 1 && !successors.is_sorted_by_key(|(edge, _)| *edge) {
                successors.sort_unstable_by_key(|(edge, _)| *edge);
            }
            for call in &calls[..count] {
                let (edge, owner, node) = (call.site, call.owner, call.source);
                let Ok(position) = successors.binary_search_by_key(&edge, |(edge, _)| *edge) else {
                    continue;
                };
                let head = successors[position].1;
                let Ok(head_index) = sources
                    .heads
                    .binary_search_by_key(&head, |(block, _)| *block)
                else {
                    continue;
                };
                let original = sources.heads[head_index].1;
                let target = *elaboration
                    .machines
                    .get(original)
                    .ok_or_else(|| refused("folded target lost its original source declaration"))?;
                let selected = self.invocation_reference(
                    owner,
                    node,
                    SelectionCallTarget::Declared(TargetMachineCallable::Machine(original)),
                )?;
                let question =
                    self.execution_question(owner, node, selected, SelectionRole::Executable)?;
                let original_caller = self.declarations.declaration(&mut self.output, owner)?;
                let original_target = self.declarations.declaration(&mut self.output, target)?;
                self.output.joins.push(SelectionJoin::FoldedCall {
                    question,
                    original_caller,
                    original_target,
                    machine: machine.id,
                    edge,
                    head,
                });
            }
        }
        for (boundary, symbol) in elaboration.boundaries.iter() {
            if self.generated_accessors.contains(boundary) {
                continue;
            }
            let owner = elaboration.boundary_owners.get(boundary).copied();
            let declaring_trait = self
                .source
                .source()
                .trait_machine_signature(*symbol)
                .map(|(trait_definition, _)| trait_definition.symbol);
            let declaration = if let Some(slot) = owner
                && declaring_trait.is_some()
                && owner != declaring_trait
            {
                let checked = self
                    .module
                    .boundary_machine(boundary)
                    .and_then(|row| row.declaration.as_ref())
                    .and_then(|decl| {
                        self.module
                            .identities
                            .text(decl.source.semantic_declaration)
                    })
                    .ok_or_else(|| refused("checked boundary lost its semantic identity"))?;
                self.declarations.slot_boundary_declaration(
                    &mut self.output,
                    boundary,
                    slot,
                    *symbol,
                    checked,
                )?
            } else {
                self.declarations.declaration(&mut self.output, *symbol)?
            };
            self.output.joins.push(SelectionJoin::Boundary {
                declaration,
                boundary,
            });
        }
        for record in &self.source.correspondence().records {
            let declaration = self
                .declarations
                .declaration(&mut self.output, record.declaration)?;
            self.output.joins.push(SelectionJoin::Structure {
                declaration,
                structural_type: record.record,
                storage_identity: record.storage_identity.clone(),
            });
        }
        Ok(())
    }
    pub(super) fn retain_build_sites(&mut self) -> Result<(), Diagnostic> {
        for machine in &self.module.machines {
            for call in machine.boundary_invocations() {
                let InvocationSite::Operation(operation) = call.site else {
                    continue;
                };
                let origin = match self.origins_at(machine.id, call.site) {
                    [] => continue,
                    [origin] => *origin,
                    _ => {
                        return Err(refused(
                            "one Build input occurrence has competing source sites",
                        ));
                    }
                };
                let (owner, crate::source_state::SourceNode::Expression(expression)) =
                    (origin.owner, origin.source)
                else {
                    continue;
                };
                if self
                    .source
                    .source()
                    .expression_table
                    .build_selection_inputs(expression)
                    .map_err(refused)?
                    .is_some()
                {
                    let site = BuildCallSite {
                        machine: machine.id,
                        operation,
                        boundary: call.boundary,
                    };
                    self.build_sites
                        .push((build_site_key(owner, expression), site));
                }
            }
        }
        if self.build_sites.len() > 1 {
            if !self.build_sites.is_sorted_by_key(|(key, _)| *key) {
                self.build_sites.sort_unstable_by_key(|(key, _)| *key);
            }
            if self
                .build_sites
                .windows(2)
                .any(|pair| pair[0].0 == pair[1].0)
            {
                return Err(refused(
                    "one Build input occurrence has multiple emitted sites",
                ));
            }
        }
        Ok(())
    }

    pub(super) fn retain_form(
        &mut self,
        form: SelectionForm,
        raw: &RawSelectionQuestions,
    ) -> Result<(), Diagnostic> {
        for &declaration in &raw.declarations {
            self.declarations
                .declaration(&mut self.output, declaration)
                .map_err(|error| {
                    selection_context(error, format_args!("captured declaration {declaration:?}"))
                })?;
        }
        for question in &raw.questions {
            self.authored_question(form, question).map_err(|error| {
                selection_context(
                    error,
                    format_args!(
                        "authored occurrence {:?}, lexical owner {:?}, target {:?}",
                        question.occurrence, question.lexical_owner, question.target,
                    ),
                )
            })?;
        }
        for dependency in &raw.dependencies {
            if dependency.role == RawSelectionRole::ProductDesignation {
                return Err(refused(
                    "Product dependency has no exact retained input commitment",
                ));
            }
            let owner = self
                .declarations
                .declaration(&mut self.output, dependency.lexical_owner)
                .map_err(|error| {
                    selection_context(
                        error,
                        format_args!("dependency owner {:?}", dependency.lexical_owner),
                    )
                })?;
            let selected = self
                .declarations
                .symbol_reference(
                    &mut self.output,
                    dependency.lexical_owner,
                    dependency.target,
                    if dependency.kind == RawDependencyKind::Description {
                        StaticArgumentRole::DeclarationDescription
                    } else {
                        StaticArgumentRole::ValueDependency
                    },
                )
                .map_err(|error| {
                    selection_context(
                        error,
                        format_args!(
                            "dependency from {:?} to {:?} ({:?})",
                            dependency.lexical_owner, dependency.target, dependency.kind,
                        ),
                    )
                })?;
            self.output.questions.push(SelectionQuestion {
                form,
                occurrence: SelectionOccurrence {
                    lexical_owner: owner,
                    node: SelectionNode::Declaration {
                        index: dependency.lexical_owner.arena_index(),
                        generation: dependency.lexical_owner.generation(),
                    },
                },
                selected,
                purpose: self.declarations.purpose(dependency.lexical_owner)?,
                // A reference inventory is not itself an invocation. Actual
                // calls and code construction receive exact physical joins.
                role: match dependency.kind {
                    RawDependencyKind::Layout => SelectionRole::Type,
                    _ => SelectionRole::Declaration,
                },
            });
        }
        Ok(())
    }

    fn authored_question(
        &mut self,
        form: SelectionForm,
        raw: &RawSelectionQuestion,
    ) -> Result<(), Diagnostic> {
        let typed = self.source.source();
        let ledger = typed
            .authored_declaration_selections()
            .get(raw.occurrence)
            .ok_or_else(|| refused("captured authored selection lost its exact ledger row"))?;
        let owner = self
            .declarations
            .declaration(&mut self.output, raw.lexical_owner)?;
        let designation = match (raw.role, raw.designation) {
            (RawSelectionRole::Execution, None) => None,
            (RawSelectionRole::ProductDesignation, Some(input)) => {
                Some(self.product_designation(form, raw, input)?)
            }
            _ => {
                return Err(refused(
                    "selection role disagrees with its retained Product input",
                ));
            }
        };
        let selected = match raw.target {
            RawSelectionTarget::Declaration(symbol) => {
                // Build records a request; Product selects its declaration after
                // the package join. The input commitment retains this exact symbol.
                if let Some(designation) = designation.as_ref()
                    && self.module.identities.invocation_scope().is_some()
                    && self.declarations.purpose(raw.lexical_owner)? == SelectionPurpose::Build
                {
                    if raw.designation.and_then(|input| input.resolved_target) != Some(symbol) {
                        return Err(refused(
                            "resolved Product designation differs from its exact retained input",
                        ));
                    }
                    SelectionReference::ProductInput {
                        input_selection: designation.input_selection,
                    }
                } else {
                    self.declarations.symbol_reference(
                        &mut self.output,
                        raw.lexical_owner,
                        symbol,
                        StaticArgumentRole::DeclarationDescription,
                    )?
                }
            }
            RawSelectionTarget::LocalBinding { symbol, owner } => self.declarations.local_binding(
                &mut self.output,
                raw.lexical_owner,
                symbol,
                owner,
            )?,
            RawSelectionTarget::CoreIntegerOperator(application) => {
                SelectionReference::Declaration(
                    self.declarations
                        .core_integer_operator(&mut self.output, application)?,
                )
            }
            RawSelectionTarget::Intrinsic(intrinsic) => SelectionReference::Intrinsic {
                identity: intrinsic_identity(&intrinsic, "authored-intrinsic-v1:")?,
            },
            RawSelectionTarget::ProductInput { input, .. } => {
                if raw.designation != Some(input) {
                    return Err(refused(
                        "inert Product reference names another input occurrence",
                    ));
                }
                SelectionReference::ProductInput {
                    input_selection: designation
                        .as_ref()
                        .ok_or_else(|| {
                            refused("unresolved reference has no authenticated Product designation")
                        })?
                        .input_selection,
                }
            }
            RawSelectionTarget::RuntimeCall { binding, .. } => {
                binding.signature(typed).map_err(refused)?;
                SelectionReference::RuntimeContract {
                    identity: typed
                        .runtime_callable_contract_identity(binding.contract, &[])
                        .map_err(refused)?,
                }
            }
        };
        let (purpose, role) = match designation {
            Some(designation) => (
                SelectionPurpose::Product,
                SelectionRole::ProductDesignation(designation),
            ),
            None => (
                self.declarations.purpose(raw.lexical_owner)?,
                if matches!(raw.target, RawSelectionTarget::RuntimeCall { .. }) {
                    SelectionRole::Contract
                } else {
                    SelectionRole::Declaration
                },
            ),
        };
        self.output.questions.push(SelectionQuestion {
            form,
            occurrence: SelectionOccurrence {
                lexical_owner: owner,
                node: SelectionNode::AuthoredSelection {
                    occurrence: raw.occurrence.ordinal(),
                    partition: ledger
                        .compiler_partition()
                        .map(|partition| partition.ordinal()),
                },
            },
            selected,
            purpose,
            role,
        });
        Ok(())
    }

    fn product_designation(
        &mut self,
        form: SelectionForm,
        raw: &RawSelectionQuestion,
        input: RawDesignationInput,
    ) -> Result<SelectionProductDesignation, Diagnostic> {
        use ::wire::digest_encoder::DomainDigestEncoder;
        let typed = self.source.source();
        let retained = typed
            .expression_table
            .build_selection_inputs(input.expression)
            .map_err(refused)?
            .ok_or_else(|| refused("Product input has no exact source association"))?;
        if retained.lexical_owner != raw.lexical_owner || retained.request != input.request {
            return Err(refused(
                "Product input belongs to another source owner or request",
            ));
        }
        let mut inputs = retained.inputs.iter().filter(|selected| {
            selected.occurrence == raw.occurrence
                && selected.argument_ordinal == input.argument_ordinal
        });
        let (Some(selected), None) = (inputs.next(), inputs.next()) else {
            return Err(refused(
                "Product input has no unique exact occurrence and ordinal",
            ));
        };
        if selected.resolved_target != input.resolved_target {
            return Err(refused(
                "Product input changed its resolver-owned selected declaration",
            ));
        }
        // A generic helper's own check form shares the authored call with
        // each published application, so only the published form may read
        // the emitted site. The check form's request never runs.
        let site = if form == SelectionForm::Published {
            let key = build_site_key(raw.lexical_owner, input.expression);
            let index = self
                .build_sites
                .binary_search_by_key(&key, |(existing, _)| *existing)
                .map_err(|_| refused("Product input has no exact emitted Build site"))?;
            Some(self.build_sites[index].1)
        } else {
            None
        };
        let encoded = record_storage::encode(selected, Default::default()).map_err(refused)?;
        let owner = self.declarations.identity(raw.lexical_owner)?;
        let request = typed
            .expression_table
            .build_selection_request(input.request)
            .ok_or_else(|| refused("Product input lost its complete request"))?;
        let request_bytes = record_storage::encode(request, Default::default()).map_err(refused)?;
        let mut digest = DomainDigestEncoder::new(b"omega.source-product-input.v1\0");
        digest.bytes(owner.as_bytes());
        digest.bytes(&encoded);
        digest.bytes(&request_bytes);
        let input_selection = digest.finish();
        let crate::source_state::expression::ExpressionNode::Call(call) =
            typed.expression_table.expression(input.expression)
        else {
            return Err(refused("Product input is attached to no actual call"));
        };
        let static_application = if call.authored_machine_application.is_valid() {
            if !typed
                .expression_table
                .static_machine_application_is_valid(call.authored_machine_application)
            {
                return Err(refused("Product input has a stale static application"));
            }
            let application = typed
                .expression_table
                .static_machine_application(call.authored_machine_application);
            let encoded =
                record_storage::encode(application, Default::default()).map_err(refused)?;
            let mut digest =
                DomainDigestEncoder::new(b"omega.source-product-static-application.v1\0");
            digest.bytes(owner.as_bytes());
            digest.bytes(&encoded);
            Some(digest.finish())
        } else {
            None
        };
        Ok(SelectionProductDesignation {
            site,
            operand: input.argument_ordinal,
            input_selection,
            static_application,
        })
    }
}
