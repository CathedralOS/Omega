//! Build-site, form-selection and physical-join capture for accepted source forms.

use super::SelectionSourceView;
use super::context::{InvocationNodeSummary, RequirementCallValidationRequest};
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
            .context()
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
                .map(|symbol| self.source.context().symbol_display_path(*symbol));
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
        numeric_conversion: Option<numerics::intrinsics::NumericIntrinsic>,
        target: semantic_vocabulary::source_selections::SelectionCallTarget,
    ) -> Result<SelectionReference, Diagnostic> {
        use semantic_vocabulary::source_selections::SelectionCallTarget;

        let SelectionCallTarget::Declared(target @ TargetMachineCallable::Boundary(_)) = target
        else {
            return Err(refused(
                "a carrier cast must select a Core conversion boundary",
            ));
        };
        let meaning = numeric_conversion
            .ok_or_else(|| refused("numeric conversion lost its typed cast carriers"))?;
        let selected = self.source_target(target)?;
        if !self
            .source
            .context()
            .check_cast_target_boundary(selected, meaning)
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
        let context = self.source.context();
        let (runtime_contract_identity, parameter, dispatch, source_target) =
            match context.classify_invocation_node(node)? {
                InvocationNodeSummary::Cast { numeric_conversion } => {
                    return self.cast_reference(owner, numeric_conversion, target);
                }
                InvocationNodeSummary::Call {
                    runtime_contract_identity,
                    static_machine_parameter,
                    static_requirement_dispatch,
                    source_target,
                } => (
                    runtime_contract_identity,
                    static_machine_parameter,
                    static_requirement_dispatch,
                    source_target,
                ),
            };
        match target {
            semantic_vocabulary::source_selections::SelectionCallTarget::Selected {
                contract,
                ..
            } => {
                let identity = runtime_contract_identity
                    .ok_or_else(|| {
                        refused("selected invocation has no actual runtime source callee")
                    })?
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
                if runtime_contract_identity.is_some() {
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
                if let Some((realization_machine, evidence_parameter)) = dispatch {
                    if realization_machine != selected {
                        return Err(refused(
                            "static delegation selected a different implementation body",
                        ));
                    }
                    if evidence_parameter.is_valid() {
                        return self.declarations.symbol_reference(
                            &mut self.output,
                            owner,
                            evidence_parameter,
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
                                context.symbol_display_path(source_target),
                                context.symbol_display_path(selected),
                                context.symbol_display_path(owner),
                            ),
                        ));
                    }
                }
                if let TargetMachineCallable::Boundary(boundary) = target {
                    let elaboration = &self.source.elaboration();
                    let owner_slot = elaboration.boundary_owners.get(boundary).copied();
                    let declaring_trait = context.declaring_trait_of_signature(selected);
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
        use semantic_vocabulary::source_selections::SelectionCallTarget;

        let SelectionCallTarget::Declared(TargetMachineCallable::Machine(body)) = target else {
            return Err(refused(
                "public requirement has no declared implementation body",
            ));
        };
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
        let target_symbol = self.source_target(TargetMachineCallable::Machine(body))?;
        let selected =
            self.source
                .context()
                .validate_requirement_call(RequirementCallValidationRequest {
                    module: self.module,
                    elaboration: self.source.elaboration(),
                    source,
                    required,
                    body,
                    target_symbol,
                    selection,
                })?;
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
        let context = source.context();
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
            let validated = context.validate_cleanup_binding(record)?;
            let target = self.source_target(TargetMachineCallable::Machine(cleanup.target))?;
            if self.declarations.dictionary_symbol(validated.registered)? != target {
                return Err(refused(
                    "cleanup application differs from its selected executable",
                ));
            }
            let author = self
                .declarations
                .declaration(&mut self.output, record.declaration)?;
            let selected = self.declarations.declaration(&mut self.output, target)?;
            let node = SelectionNode::AuthoredSelection {
                occurrence: validated.occurrence_ordinal,
                partition: validated.partition_ordinal,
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
                        if !self
                            .source
                            .context()
                            .is_machine_value_expression(expression)
                        {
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
            let declaring_trait = self.source.context().declaring_trait_of_signature(*symbol);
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
                    .context()
                    .has_build_selection_inputs(expression)?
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
        let context = self.source.context();
        let partition = context.authored_selection_partition(raw.occurrence)?;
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
                SelectionReference::RuntimeContract {
                    identity: context.runtime_call_contract_identity(binding)?,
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
                    partition,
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
        let owner = self.declarations.identity(raw.lexical_owner)?;
        let (input_selection, static_application) =
            self.source.context().compute_product_designation_digests(
                owner.as_str(),
                raw.lexical_owner,
                raw.occurrence,
                input,
            )?;
        Ok(SelectionProductDesignation {
            site,
            operand: input.argument_ordinal,
            input_selection,
            static_application,
        })
    }
}
