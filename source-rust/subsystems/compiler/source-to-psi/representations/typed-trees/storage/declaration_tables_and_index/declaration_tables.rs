use crate::source_state::ClosedConformanceApplicationSite::Occurrence;

use crate::source_state::mathematical::MathematicalDefinition;
use crate::source_state::name::Identifier;
use crate::source_state::static_applications::StaticMachineApplicationHandle;
use crate::source_state::static_applications::StaticMachineBindingValue;
use crate::source_state::types::TypeReferenceHandle;
use crate::source_state::{ClosedConformanceApplication, ClosedConformanceApplicationSite};
use crate::source_state::{TypedTrees, proof_fact_source_span_index};
use crate::source_state::{data, domain, measure, proposition, signature};
use crate::source_symbols::JoinedPath;
use arena::{Handle, HandleSpan};

pub type ConformanceSite<'a> = (
    ClosedConformanceApplicationSite,
    symbols::SymbolHandle,
    StaticMachineApplicationHandle,
    &'a ClosedConformanceApplication,
);

#[derive(Clone, Copy, Default)]
pub(crate) enum LifetimeTemplateCandidates {
    #[default]
    Absent,
    One(symbols::SymbolHandle),
    Ambiguous,
}

impl LifetimeTemplateCandidates {
    pub(crate) fn include(&mut self, template: symbols::SymbolHandle) {
        *self = match self {
            Self::Absent => Self::One(template),
            Self::One(_) | Self::Ambiguous => Self::Ambiguous,
        };
    }
}

impl TypedTrees {
    pub fn declaration_scope_parent(&self, owner: symbols::SymbolHandle) -> symbols::SymbolHandle {
        self.declaration_scope_parent_for_lifetime_owner(self.lifetime_declaration_owner(owner))
    }

    pub(crate) fn declaration_scope_parent_for_lifetime_owner(
        &self,
        owner: symbols::SymbolHandle,
    ) -> symbols::SymbolHandle {
        if !owner.is_valid() {
            return owner;
        }
        let enclosing = self.symbols.get(owner).declaration_owner;
        if enclosing.is_valid()
            && self
                .conformance_by_symbol(enclosing)
                .is_some_and(|conformance| {
                    conformance.rows.iter().any(|row| {
                        row.source.owns_realization() && row.realization_machine == owner
                    })
                })
        {
            return enclosing;
        }
        self.symbols.get(owner).parent
    }

    /// The unapplied map whose member physically contains this declaration.
    /// Generated roots live in a separate tree with their map arguments bound.
    pub fn enclosing_source_conformance(
        &self,
        mut machine: symbols::SymbolHandle,
    ) -> Option<&crate::source_state::trait_definition::Conformance> {
        while machine.is_valid() {
            if let Some((map, _)) = self.owned_conformance_realization(machine) {
                return Some(map);
            }
            let parent = self.symbols.get(machine).parent;
            if !parent.is_valid() {
                return None;
            }
            machine = self.machine_by_own_or_state_symbol(parent)?.symbol;
        }
        None
    }

    pub fn owned_conformance_realization(
        &self,
        machine: symbols::SymbolHandle,
    ) -> Option<(
        &crate::source_state::trait_definition::Conformance,
        &crate::source_state::trait_definition::ConformanceRow,
    )> {
        if !machine.is_valid() {
            return None;
        }
        let owner = self.symbols.get(machine).declaration_owner;
        if !owner.is_valid() {
            return None;
        }
        let implementation = self.conformance_by_symbol(owner)?;
        let mut rows = implementation
            .rows
            .iter()
            .filter(|row| row.source.owns_realization() && row.realization_machine == machine);
        let row = rows.next()?;
        rows.next().is_none().then_some((implementation, row))
    }

    /// Both a machine's written conformance and an inline implementation member
    /// run through the requirement they declare. A separately selected machine
    /// has no such declaration in its own body.
    pub fn machine_declares_requirement(
        &self,
        machine: symbols::SymbolHandle,
        owner: symbols::SymbolHandle,
        requirement: symbols::SymbolHandle,
    ) -> bool {
        self.machine_by_symbol(machine).is_some_and(|declared| {
            self.machine_trait_conformances(declared)
                .iter()
                .any(|edge| edge.symbol == owner && edge.requirement_symbol == requirement)
        }) || self
            .owned_conformance_realization(machine)
            .is_some_and(|(_, row)| row.declaring_trait == owner && row.requirement == requirement)
    }

    pub fn owned_conformance_requirement_scope(
        &self,
        realization: symbols::SymbolHandle,
        declaring_trait: symbols::SymbolHandle,
        requirement: symbols::SymbolHandle,
    ) -> Option<crate::source_state::trait_definition::AppliedTraitScope<'_>> {
        let (implementation, row) = self.owned_conformance_realization(realization)?;
        if row.declaring_trait != declaring_trait || row.requirement != requirement {
            return None;
        }
        let machine = self.machine_by_symbol(realization)?;
        let entry = self.machine_states(machine).first()?;
        if entry.symbol != row.realization_state {
            return None;
        }
        crate::source_state::trait_definition::AppliedTraitScope::from_conformance(
            self,
            implementation,
        )?
        .declaring_scope(self, declaring_trait)
    }

    pub fn live_conformance_occurrence_applications(&self) -> Vec<StaticMachineApplicationHandle> {
        crate::source_state::references::collect_program_conformance_occurrences(self)
    }

    pub fn live_product_operand_applications(
        &self,
    ) -> Vec<Handle<crate::source_state::product_operand::ProductOperandApplication>> {
        if self.product_operand_applications.is_empty() {
            return Vec::new();
        }
        let mut authors = self
            .product_operand_applications
            .iter()
            .filter_map(|(_, row)| {
                row.role?;
                let symbol = self.symbols.authored_origin(row.owner);
                Some((symbol.arena_index(), symbol.generation()))
            })
            .collect::<Vec<_>>();
        let mut live = if authors.is_empty() {
            Vec::new()
        } else {
            if authors.len() > 1 && !authors.windows(2).all(|pair| pair[0] < pair[1]) {
                authors.sort_unstable();
                authors.dedup();
            }
            let occurrences = crate::source_state::product_operand::selections_in_machines(
                self,
                self.machines().iter().filter(|machine| {
                    let author = self.symbols.authored_origin(machine.symbol);
                    let key = (author.arena_index(), author.generation());
                    if authors.len() == 1 {
                        authors[0] == key
                    } else {
                        authors.binary_search(&key).is_ok()
                    }
                }),
            );
            if occurrences.is_empty() {
                Vec::new()
            } else {
                self.product_operand_applications
                    .iter()
                    .filter_map(|(handle, selected)| {
                        let role = selected.role?;
                        let author = self.symbols.authored_origin(selected.owner);
                        occurrences
                            .iter()
                            .any(|occurrence| {
                                self.symbols.authored_origin(occurrence.machine) == author
                                    && occurrence.request.operands.iter().enumerate().any(
                                        |(ordinal, operand)| {
                                            occurrence
                                                .request
                                                .operation
                                                .product_operand_role(ordinal)
                                                == Some(role)
                                                && self.same_product_operand_source(
                                                    operand,
                                                    &selected.operand,
                                                )
                                        },
                                    )
                            })
                            .then_some(handle)
                    })
                    .collect::<Vec<_>>()
            }
        };
        for handle in self
            .retained_product_application_handles
            .span_or_empty(self.roots.retained_product_applications)
        {
            if self.product_operand_applications.is_valid(*handle) && !live.contains(handle) {
                live.push(*handle);
            }
        }
        live
    }

    pub(crate) fn closed_conformance_application_sites_from_occurrences(
        &self,
        occurrences: &[StaticMachineApplicationHandle],
    ) -> Vec<ConformanceSite<'_>> {
        self.closed_conformance_application_sites_matching(|_| true, Some(occurrences))
    }

    fn closed_conformance_application_sites_matching(
        &self,
        includes_owner: impl Fn(symbols::SymbolHandle) -> bool,
        known_live: Option<&[StaticMachineApplicationHandle]>,
    ) -> Vec<ConformanceSite<'_>> {
        let mut sites = Vec::new();
        for (s, receipt) in self.machine_specializations.iter().enumerate() {
            if !includes_owner(receipt.instance) {
                continue;
            }
            for (a, application) in receipt.conformance_applications.iter().enumerate() {
                sites.push((
                    crate::source_state::ClosedConformanceApplicationSite::Invocation {
                        specialization: s,
                        application: a,
                    },
                    receipt.instance,
                    receipt.binding_application,
                    application,
                ));
            }
        }
        let mut occurrences = self
            .expression_table
            .static_machine_applications()
            .filter(|(_, source)| includes_owner(source.lexical_owner))
            .filter_map(|(handle, source)| {
                let application = source
                    .conformance_selection
                    .as_ref()?
                    .application
                    .as_deref()?;
                Some((handle, source.lexical_owner, application))
            })
            .peekable();
        if occurrences.peek().is_some() {
            let discovered;
            let live = match known_live {
                Some(occurrences) => occurrences,
                None => {
                    discovered = self.live_conformance_occurrence_applications();
                    &discovered
                }
            };
            for (handle, owner, application) in occurrences {
                if live
                    .binary_search_by_key(&handle.arena_index(), |live| live.arena_index())
                    .is_ok_and(|position| live[position] == handle)
                {
                    sites.push((Occurrence(handle), owner, handle, application));
                }
            }
        }
        for (handle, selected) in self.trait_implementation_applications.iter() {
            let source = self.static_machine_application(selected.supplying_application);
            if !includes_owner(source.lexical_owner) {
                continue;
            }
            sites.push((
                crate::source_state::ClosedConformanceApplicationSite::TraitArgument(handle),
                source.lexical_owner,
                selected.supplying_application,
                &selected.application,
            ));
        }
        for handle in self.live_product_operand_applications() {
            let selected = self.product_operand_applications.get(handle);
            let Some(application) = selected.implementation.as_ref() else {
                continue;
            };
            let source = self.static_machine_application(selected.supplying_application);
            if !includes_owner(source.lexical_owner) {
                continue;
            }
            sites.push((
                crate::source_state::ClosedConformanceApplicationSite::ProductOperand(handle),
                source.lexical_owner,
                selected.supplying_application,
                application,
            ));
        }
        for (handle, selected) in self.data_implementation_applications.iter() {
            if includes_owner(selected.lexical_owner) {
                sites.push((
                    crate::source_state::ClosedConformanceApplicationSite::DataArgument(handle),
                    selected.lexical_owner,
                    selected.supplying_application,
                    &selected.application,
                ));
            }
        }
        sites
    }

    pub fn retain_live_trait_implementation_applications(
        &mut self,
        removed: impl Fn(symbols::SymbolHandle) -> bool,
    ) {
        if self.data_implementation_applications.is_empty()
            && self.trait_implementation_applications.is_empty()
        {
            return;
        }
        let owner_removed = |mut owner: symbols::SymbolHandle| {
            while owner.is_valid() {
                if removed(owner) {
                    return true;
                }
                owner = self.symbols.get(owner).parent;
            }
            false
        };
        if !self.data_implementation_applications.is_empty() {
            let supply_key = |handle: StaticMachineApplicationHandle| {
                (handle.arena_index(), handle.generation())
            };
            let mut captured_supplies = Vec::new();
            for (_, capture) in self.captured_machine_applications.iter() {
                if capture
                    .declarations
                    .iter()
                    .any(|declaration| self.machine_by_symbol(declaration.instance).is_some())
                {
                    captured_supplies.push((
                        capture.supplying_application,
                        &capture.conformance_application,
                    ));
                }
            }
            if captured_supplies.len() > 1
                && !captured_supplies.is_sorted_by_key(|(supply, _)| supply_key(*supply))
            {
                captured_supplies.sort_unstable_by_key(|(supply, _)| supply_key(*supply));
            }
            let selected = self
                .data_implementation_applications
                .iter()
                .filter(|(_, selected)| {
                    !owner_removed(selected.lexical_owner)
                        || match captured_supplies.as_slice() {
                            [] => false,
                            [(supply, application)] => {
                                *supply == selected.supplying_application
                                    && **application == selected.application
                            }
                            _ => {
                                let target = supply_key(selected.supplying_application);
                                let start = captured_supplies
                                    .partition_point(|(supply, _)| supply_key(*supply) < target);
                                captured_supplies[start..]
                                    .iter()
                                    .take_while(|(supply, _)| {
                                        *supply == selected.supplying_application
                                    })
                                    .any(|(_, application)| **application == selected.application)
                            }
                        }
                })
                .map(|(_, selected)| selected.clone())
                .collect::<Vec<_>>();
            if selected.len() != self.data_implementation_applications.len() {
                let mut applications = arena::Arena::new();
                applications.insert_many(selected);
                self.data_implementation_applications = applications.into();
            }
        }
        if self.trait_implementation_applications.is_empty() {
            return;
        }
        let known_live = self
            .trait_implementation_applications
            .iter()
            .filter(|(_, selected)| {
                let source_owner = selected.source_scope.supplying_owner();
                let supplying_owner = if selected.supplying_application.is_valid() {
                    self.expression_table
                        .static_machine_application(selected.supplying_application)
                        .lexical_owner
                } else {
                    symbols::SymbolHandle::invalid()
                };
                !(owner_removed(source_owner) && owner_removed(supplying_owner))
            })
            .map(|(_, selected)| selected.clone())
            .collect::<Vec<_>>();
        if known_live.len() != self.trait_implementation_applications.len() {
            let mut applications = arena::Arena::default();
            applications.insert_many(known_live);
            self.trait_implementation_applications = applications.into();
        }
        if self.trait_implementation_applications.is_empty() {
            return;
        }
        let roots = self.applied_trait_roots();
        let selected = self
            .trait_implementation_applications
            .iter()
            .filter(|(_, selected)| {
                let Some(scope) = selected.source_scope.scope(self) else {
                    return true;
                };
                let mut live = false;
                for root in &roots {
                    root.visit(self, &mut |current| {
                        if !live
                            && current.argument_owner == scope.argument_owner
                            && current.same_application(self, &scope)
                        {
                            live = true;
                        }
                    });
                    if live {
                        break;
                    }
                }
                live
            })
            .map(|(_, selected)| selected.clone())
            .collect::<Vec<_>>();
        if selected.len() != self.trait_implementation_applications.len() {
            let mut applications = arena::Arena::default();
            applications.insert_many(selected);
            self.trait_implementation_applications = applications.into();
        }
    }

    pub fn specialization_binding(
        &self,
        specialization: &crate::source_state::MachineSpecialization,
        parameter: symbols::SymbolHandle,
    ) -> Option<&StaticMachineBindingValue> {
        let mut bindings = self
            .static_machine_application_bindings(specialization.binding_application)
            .iter()
            .filter(|binding| binding.parameter == parameter);
        let selected = bindings.next()?;
        bindings.next().is_none().then_some(&selected.value)
    }

    pub fn executable_application_template(
        &self,
        instance: symbols::SymbolHandle,
    ) -> Result<Option<symbols::SymbolHandle>, &'static str> {
        Ok(self
            .machine_instantiation(instance)?
            .map(|application| application.template()))
    }

    /// Reads a generated callable's exact declaration from its retained
    /// application, not from symbol provenance. Entry correspondence belongs
    /// to the application just as the machine and its arguments do.
    pub fn executable_callable_template(
        &self,
        callable: symbols::SymbolHandle,
    ) -> Result<Option<symbols::SymbolHandle>, &'static str> {
        if !callable.is_valid() || !self.symbols.symbols().nodes().is_valid(callable) {
            return Err("executable callable has no retained symbol");
        }
        let symbol = self.symbols.get(callable);
        if symbol.kind != symbols::SymbolKind::State {
            return self.executable_application_template(callable);
        }
        let Some(application) = self.machine_instantiation(symbol.parent)? else {
            return Ok(None);
        };
        application.entry_template(self, callable).map(Some)
    }

    pub fn lifetime_declaration_owner(
        &self,
        owner: symbols::SymbolHandle,
    ) -> symbols::SymbolHandle {
        self.lifetime_declaration_owner_with_templates(
            owner,
            |owner| {
                let mut candidates = LifetimeTemplateCandidates::Absent;
                for application in self.machine_specializations.for_instance(owner) {
                    candidates.include(application.template);
                    if matches!(candidates, LifetimeTemplateCandidates::Ambiguous) {
                        return candidates;
                    }
                }
                for &(handle, position) in self
                    .captured_machine_applications
                    .declarations_for_instance(owner)
                {
                    let template = self.captured_machine_applications.get(handle).declarations
                        [position as usize]
                        .template;
                    candidates.include(template);
                    if matches!(candidates, LifetimeTemplateCandidates::Ambiguous) {
                        break;
                    }
                }
                candidates
            },
            |symbol| self.retained_static_machine_contract(symbol).is_some(),
        )
    }

    pub(crate) fn lifetime_declaration_owner_with_templates(
        &self,
        mut owner: symbols::SymbolHandle,
        mut templates_for: impl FnMut(symbols::SymbolHandle) -> LifetimeTemplateCandidates,
        mut retained_contract: impl FnMut(symbols::SymbolHandle) -> bool,
    ) -> symbols::SymbolHandle {
        let mut first_seen: Option<symbols::SymbolHandle> = None;
        let mut visited = Vec::new();
        if let Some(application) = self.closed_requirement_application(owner) {
            owner = application.template;
        }
        loop {
            let mut templates = templates_for(owner);
            if let Some(original) = retained_contract(owner)
                .then(|| {
                    let original = self.symbols.get(owner).generated_from;
                    (original.is_valid() && retained_contract(original)).then_some(original)
                })
                .flatten()
            {
                templates.include(original);
            }
            let template = match templates {
                LifetimeTemplateCandidates::Absent => break,
                LifetimeTemplateCandidates::One(template) => template,
                LifetimeTemplateCandidates::Ambiguous => {
                    return symbols::SymbolHandle::invalid();
                }
            };
            if let Some(first) = first_seen {
                if first == owner || visited.contains(&owner) {
                    return symbols::SymbolHandle::invalid();
                }
                visited.push(owner);
            } else {
                first_seen = Some(owner);
            }
            owner = template;
        }
        owner
    }
    crate::source_state::typed_tree_table! {
        const_declarations => const_declarations(crate::source_state::constant::ConstDeclaration) [push_const_declaration];
        data_definitions => data_definitions(data::DataDefinition) [push_data_definition], inline;
        type_aliases => type_aliases(crate::source_state::type_aliases::TypeAliasDefinition) [push_type_alias_definition], inline;
        domain_definitions => domain_definitions(domain::DomainDefinition) [push_domain_definition];
        propositions => propositions(proposition::PropositionDefinition) [push_proposition];
        mathematical_definitions => mathematical_definitions(MathematicalDefinition);
        measures => measures(measure::MeasureDefinition) [push_measure];
        operators => operators(crate::source_state::operator::OperatorDefinition) [push_operator];
    }

    pub fn retain_authored_declaration_selections(
        &mut self,
        selections: crate::source_selections::AuthoredDeclarationSelections,
    ) {
        self.tables.authored_declaration_selections = selections;
    }

    /// Retain one resolved source selection without copying the program's
    /// complete selection table. A failed finalization changes no row.
    pub fn finalize_authored_declaration_selection(
        &mut self,
        occurrence: crate::source_selections::AuthoredDeclarationSelectionOccurrenceId,
        binding: crate::declaration_selection::AuthoredDeclarationSelectionLateBinding,
        selected: symbols::SymbolHandle,
    ) -> Result<(), crate::source_selections::AuthoredDeclarationSelectionFinalizationError> {
        self.tables
            .authored_declaration_selections
            .finalize_late_bound(occurrence, binding, selected)
    }

    pub fn authored_declaration_selections(
        &self,
    ) -> &crate::source_selections::AuthoredDeclarationSelections {
        &self.tables.authored_declaration_selections
    }

    /// Complete an existing typed intrinsic occurrence without inventing a
    /// nominal declaration or changing an already selected target.
    pub fn finalize_authored_intrinsic_selection(
        &mut self,
        occurrence: crate::source_selections::AuthoredDeclarationSelectionOccurrenceId,
        binding: crate::declaration_selection::AuthoredDeclarationSelectionLateBinding,
        intrinsic: crate::declaration_selection::AuthoredDeclarationSelectionIntrinsic,
    ) -> Result<(), crate::source_selections::AuthoredDeclarationSelectionFinalizationError> {
        self.tables
            .authored_declaration_selections
            .finalize_intrinsic(occurrence, binding, intrinsic)
    }

    /// A qualified value name selects its constant at the leaf. Its head
    /// can instead denote the module that owns that declaration.
    pub fn named_const_declaration(
        &self,
        path: &crate::source_state::expression::TableNamePath,
    ) -> Option<&crate::source_state::constant::ConstDeclaration> {
        if path.static_application.is_valid()
            || path.reserved_result_of.is_valid()
            || !self.symbols.symbols().nodes().is_valid(path.symbol)
            || self.symbols.get(path.symbol).kind != symbols::SymbolKind::Const
        {
            return None;
        }
        self.const_declaration_by_symbol(path.symbol)
    }

    pub fn expression_const_declaration(
        &self,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> Result<Option<&crate::source_state::constant::ConstDeclaration>, &'static str> {
        let occurrences = self
            .expression_table
            .authored_selection_occurrences(expression);
        if occurrences.len() == 0 {
            return Ok(None);
        }
        let expected_span = self.expression_table.source_span(expression);
        let mut declaration: Option<&crate::source_state::constant::ConstDeclaration> = None;
        for occurrence in occurrences {
            let selection = self
                .authored_declaration_selections()
                .get(occurrence)
                .ok_or("constant use has a missing declaration selection")?;
            if selection.source_span() != expected_span {
                continue;
            }
            let target = selection.target();
            let Some(selected) = target.as_resolved() else {
                continue;
            };
            let Some(current) = self.const_declaration_by_symbol(selected.selected_symbol()) else {
                continue;
            };
            if declaration.is_some_and(|previous| previous.symbol != current.symbol) {
                return Err("constant use selects multiple declarations");
            }
            declaration = Some(current);
        }
        Ok(declaration)
    }

    pub fn record_late_bound_authored_declaration_selection(
        &mut self,
        source_span: source_text::SourceSpan,
        exposure: crate::declaration_selection::AuthoredDeclarationSelectionExposure,
        kind: crate::declaration_selection::AuthoredDeclarationSelectionKind,
        binding: crate::declaration_selection::AuthoredDeclarationSelectionLateBinding,
    ) -> Result<
        crate::source_selections::AuthoredDeclarationSelectionOccurrenceId,
        crate::source_selections::AuthoredDeclarationSelectionRecordError,
    > {
        self.tables
            .authored_declaration_selections
            .record_late_bound(source_span, exposure, kind, binding)
    }

    /// Close one retained source choice through its existing ledger
    /// protocol without copying every unrelated selection in the cohort.
    pub fn finalize_late_bound_authored_declaration_selection(
        &mut self,
        occurrence: crate::source_selections::AuthoredDeclarationSelectionOccurrenceId,
        expected: crate::declaration_selection::AuthoredDeclarationSelectionLateBinding,
        selected: symbols::SymbolHandle,
    ) -> Result<(), crate::source_selections::AuthoredDeclarationSelectionFinalizationError> {
        self.tables
            .authored_declaration_selections
            .finalize_late_bound(occurrence, expected, selected)
    }

    pub fn record_resolved_authored_declaration_selection_once(
        &mut self,
        source_span: source_text::SourceSpan,
        exposure: crate::declaration_selection::AuthoredDeclarationSelectionExposure,
        kind: crate::declaration_selection::AuthoredDeclarationSelectionKind,
        selected_symbol: symbols::SymbolHandle,
    ) -> Result<
        crate::source_selections::AuthoredDeclarationSelectionOccurrenceId,
        crate::source_selections::AuthoredDeclarationSelectionRecordError,
    > {
        if let Some(existing) = self
            .tables
            .authored_declaration_selections
            .resolved_occurrence(source_span, exposure, kind, selected_symbol)
        {
            return Ok(existing);
        }
        self.tables.authored_declaration_selections.record_resolved(
            source_span,
            exposure,
            kind,
            selected_symbol,
        )
    }

    pub fn retain_data_application_definition(
        &mut self,
        application: TypeReferenceHandle,
        definition: data::DataDefinition,
        is_closed: bool,
    ) {
        let target = self.type_reference_table.type_reference_count();
        let current = self.tables.data_application_definitions.len();
        if current < target {
            self.tables.data_application_definitions.extend_shared(
                target - current,
                crate::source_state::DataApplicationView::default(),
            );
        }
        let row = Handle::from_parts(application.arena_index(), application.generation());
        let definition = self
            .tables
            .data_definitions
            .insert_application_view(definition);
        self.tables.data_application_definitions.set(
            row,
            crate::source_state::DataApplicationView {
                definition,
                is_closed,
            },
        );
    }

    /// Remove the retained open view of a source occurrence before its
    /// producer rebuilds it with a newly settled argument.
    pub fn discard_open_data_application(&mut self, application: TypeReferenceHandle) {
        if self.data_application_definition(application).is_some()
            && !self.data_application_is_closed(application)
        {
            let row = Handle::from_parts(application.arena_index(), application.generation());
            self.tables
                .data_application_definitions
                .set(row, crate::source_state::DataApplicationView::default());
        }
    }

    pub fn data_application_definition(
        &self,
        application: TypeReferenceHandle,
    ) -> Option<&data::DataDefinition> {
        if !self.contains_type_reference(application) {
            return None;
        }
        // The view table grows only when a view is retained, so a
        // reference past its end has no view yet rather than a stale row.
        let row = Handle::from_parts(application.arena_index(), application.generation());
        let definition = self
            .tables
            .data_application_definitions
            .try_get(row)?
            .definition;
        self.tables
            .data_definitions
            .is_valid(definition)
            .then(|| self.tables.data_definitions.get(definition))
    }

    pub(crate) fn set_data_application_closed(
        &mut self,
        application: TypeReferenceHandle,
        closed: bool,
    ) {
        let row = Handle::from_parts(application.arena_index(), application.generation());
        self.tables
            .data_application_definitions
            .get_mut(row)
            .is_closed = closed;
    }

    pub fn data_application_is_closed(&self, application: TypeReferenceHandle) -> bool {
        let row = Handle::from_parts(application.arena_index(), application.generation());
        self.tables
            .data_application_definitions
            .try_get(row)
            .is_some_and(|view| view.is_closed)
    }

    pub fn data_definition_by_name_str(&self, name: &str) -> Option<&data::DataDefinition> {
        self.data_definitions()
            .iter()
            .find(|definition| definition.name.as_str() == name)
    }

    crate::source_state::declaration_columns! {
        data_type_parameters(data_definition: data::DataDefinition)
            -> rows[data::TypeParameter] = data_type_parameters.type_parameters;
        #[inline]
        data_members(data_definition: data::DataDefinition)
            -> rows[data::DataMember] = data_members.members
            [push_data_member];
        #[inline]
        data_payload_fields(variant: data::DataVariant)
            -> rows[data::DataField] = data_payload_fields.payload
            [push_data_payload_field];
        domain_type_parameters(domain: domain::DomainDefinition)
            -> rows[data::TypeParameter] = data_type_parameters.type_parameters;
        proposition_binders(proposition: proposition::PropositionDefinition)
            -> rows[proposition::PropositionBinder] = proposition_binders.binders
            [push_proposition_binder];
        proposition_parameters(proposition: proposition::PropositionDefinition)
            -> rows[signature::StateParameter] = state_parameters.parameters
            [push_proposition_parameter];
        proof_facts(domain: domain::DomainDefinition)
            -> rows[domain::ProofFact] = proof_facts.facts;
        operator_type_parameters(operator: crate::source_state::operator::OperatorDefinition)
            -> rows[data::TypeParameter] = data_type_parameters.type_parameters;
        operator_parameters(operator: crate::source_state::operator::OperatorDefinition)
            -> rows[signature::StateParameter] = state_parameters.parameters
            [push_operator_parameter];
        operator_contracts(operator: crate::source_state::operator::OperatorDefinition)
            -> rows[signature::SignatureContract] = signature_contracts.contracts
            [push_operator_contract];
    }

    crate::source_state::declaration_columns! {
        append push_mathematical_parameter(
            definition: MathematicalDefinition,
            crate::source_state::mathematical::MathematicalParameter
        ) = mathematical_parameters.parameters;
        append push_measure_path_member(
            measure: measure::MeasureDefinition,
            Identifier
        ) = measure_path_members.name;
        append push_operator_path_member(
            operator: crate::source_state::operator::OperatorDefinition,
            Identifier
        ) = operator_path_members.name;
    }

    pub fn data_member_fields<'a>(
        &'a self,
        members: impl IntoIterator<Item = &'a data::DataMember> + 'a,
    ) -> impl Iterator<Item = &'a data::DataField> + 'a {
        members.into_iter().flat_map(|member| match member {
            data::DataMember::Field(field) => {
                arena::RootRows::from_slice(std::slice::from_ref(field))
            }
            data::DataMember::Variant(variant) => self.data_payload_fields(variant),
        })
    }

    pub fn domain_operators(
        &self,
        domain: &domain::DomainDefinition,
    ) -> arena::RootRows<'_, crate::source_state::operator::OperatorDefinition> {
        self.operators.span_or_empty(domain.operators)
    }

    #[cfg(test)]
    pub fn push_domain_operator(
        &mut self,
        domain: &mut domain::DomainDefinition,
        value: crate::source_state::operator::OperatorDefinition,
    ) {
        self.operators.append_to_span(&mut domain.operators, value);
    }

    pub fn data_field(
        &self,
        definition: &data::DataDefinition,
        symbol: symbols::SymbolHandle,
    ) -> Option<&data::DataField> {
        self.data_members(definition).iter().find_map(|member| {
            let data::DataMember::Field(field) = member else {
                return None;
            };
            (field.symbol == symbol).then_some(field)
        })
    }

    pub fn field_owner(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> Option<(&data::DataDefinition, &data::DataField)> {
        for (data_position, member_position, payload_position) in
            self.data_field_positions_for_symbol(symbol)
        {
            if payload_position != u32::MAX {
                continue;
            }
            let definition = self.data_definitions().get(data_position as usize)?;
            let data::DataMember::Field(field) = self
                .data_members(definition)
                .get(member_position as usize)?
            else {
                continue;
            };
            return Some((definition, field));
        }
        None
    }

    pub fn variant_owner(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> Option<(&data::DataDefinition, &data::DataVariant)> {
        let (data_position, member_position) = self.data_variant_position_for_symbol(symbol)?;
        let definition = self.data_definitions().get(data_position as usize)?;
        let data::DataMember::Variant(variant) = self
            .data_members(definition)
            .get(member_position as usize)?
        else {
            return None;
        };
        Some((definition, variant))
    }

    pub fn data_payload_field_by_symbol(
        &self,
        variant: &data::DataVariant,
        symbol: symbols::SymbolHandle,
    ) -> Option<&data::DataField> {
        self.data_payload_fields(variant)
            .iter()
            .find(|candidate| candidate.symbol == symbol)
    }

    pub fn domain_definition(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> Option<&domain::DomainDefinition> {
        self.domain_position_by_symbol(symbol)
            .map(|position| self.domain_definitions().at(position))
    }

    pub fn proof_fact_source_span(
        &self,
        handle: Handle<domain::ProofFact>,
    ) -> Option<source_text::SourceSpan> {
        self.tables
            .proof_fact_source_spans
            .get(proof_fact_source_span_index(handle))
            .copied()
            .flatten()
    }

    pub fn set_proof_fact_source_span(
        &mut self,
        handle: Handle<domain::ProofFact>,
        source_span: source_text::SourceSpan,
    ) {
        let index = proof_fact_source_span_index(handle);
        self.tables.proof_fact_source_spans.resize(index + 1, None);
        self.tables.proof_fact_source_spans[index] = Some(source_span);
    }

    pub fn proposition_definition_by_symbol(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> Option<&proposition::PropositionDefinition> {
        self.proposition_position_by_symbol(symbol)
            .map(|position| self.propositions().at(position))
    }

    pub fn mathematical_definition_by_symbol(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> Option<&MathematicalDefinition> {
        self.mathematical_definition_position_by_symbol(symbol)
            .map(|position| self.mathematical_definitions().at(position))
    }

    pub fn push_mathematical_definition(&mut self, definition: MathematicalDefinition) {
        self.tables
            .mathematical_definitions
            .append_to_span(&mut self.roots.mathematical_definitions, definition);
    }

    pub fn mathematical_parameters(
        &self,
        span: HandleSpan<crate::source_state::mathematical::MathematicalParameter>,
    ) -> arena::RootRows<'_, crate::source_state::mathematical::MathematicalParameter> {
        self.tables.mathematical_parameters.span_or_empty(span)
    }

    pub fn insert_mathematical_type(
        &mut self,
        ty: crate::source_state::mathematical::MathematicalType,
    ) -> crate::source_state::mathematical::MathematicalTypeHandle {
        self.tables.mathematical_types.insert(ty)
    }

    pub fn mathematical_type(
        &self,
        handle: crate::source_state::mathematical::MathematicalTypeHandle,
    ) -> &crate::source_state::mathematical::MathematicalType {
        self.tables.mathematical_types.get(handle)
    }

    pub fn domain_path_members(
        &self,
        span: HandleSpan<Identifier>,
    ) -> arena::RootRows<'_, Identifier> {
        self.domain_path_members.span_or_empty(span)
    }

    pub fn measure_path_members(
        &self,
        span: HandleSpan<Identifier>,
    ) -> arena::RootRows<'_, Identifier> {
        self.measure_path_members.span_or_empty(span)
    }

    pub fn operator_definition_by_symbol(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> Option<&crate::source_state::operator::OperatorDefinition> {
        let position = self
            .tables
            .operators
            .first_position_for_symbol(self.roots.operators, symbol)?;
        self.operators().get(position)
    }

    pub fn operator_definitions_by_symbol(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> impl Iterator<Item = &crate::source_state::operator::OperatorDefinition> + '_ {
        self.tables
            .operators
            .definitions_in_roster_by_symbol(self.roots.operators, symbol)
    }

    pub fn push_machine_token_binding(
        &mut self,
        view: crate::source_state::operator::OperatorDefinition,
    ) {
        self.tables
            .operators
            .append_to_span(&mut self.roots.machine_token_bindings, view);
    }

    pub fn machine_token_bindings(
        &self,
    ) -> arena::RootRows<'_, crate::source_state::operator::OperatorDefinition> {
        self.tables
            .operators
            .span_or_empty(self.roots.machine_token_bindings)
    }

    pub fn machine_token_binding_by_symbol(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> Option<&crate::source_state::operator::OperatorDefinition> {
        let position = self
            .tables
            .operators
            .first_position_for_symbol(self.roots.machine_token_bindings, symbol)?;
        self.machine_token_bindings().get(position)
    }

    pub fn machine_token_bindings_by_symbol(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> impl Iterator<Item = &crate::source_state::operator::OperatorDefinition> + '_ {
        self.tables
            .operators
            .definitions_in_roster_by_symbol(self.roots.machine_token_bindings, symbol)
    }

    pub fn all_operators(
        &self,
    ) -> impl Iterator<Item = &crate::source_state::operator::OperatorDefinition> + '_ {
        self.operators().iter().chain(
            self.domain_definitions()
                .iter()
                .flat_map(|domain| self.domain_operators(domain)),
        )
    }

    pub fn operator_path_members(
        &self,
        span: HandleSpan<Identifier>,
    ) -> arena::RootRows<'_, Identifier> {
        self.operator_path_members.span_or_empty(span)
    }

    pub fn operator_path_string(&self, span: HandleSpan<Identifier>) -> String {
        self.operator_path_members(span).joined_path()
    }
}

impl TypedTrees {
    #[cfg(test)]
    pub fn retain_designated_static_type_argument(
        &mut self,
        owner: symbols::SymbolHandle,
        reference: TypeReferenceHandle,
        source_span: source_text::SourceSpan,
    ) {
        let row = crate::source_state::DesignatedStaticTypeArgument {
            owner,
            reference,
            source_span,
        };
        if !self
            .tables
            .designated_static_type_arguments
            .iter()
            .any(|(_, prior)| prior == &row)
        {
            self.tables.designated_static_type_arguments.insert(row);
        }
    }
    pub fn designated_static_type_arguments(
        &self,
    ) -> impl Iterator<Item = &crate::source_state::DesignatedStaticTypeArgument> {
        self.tables
            .designated_static_type_arguments
            .iter()
            .map(|(_, row)| row)
    }
}

#[cfg(test)]
mod captured_evidence_retention_tests {
    use super::*;

    #[test]
    fn captured_supply_keeps_only_its_exact_application_without_executing_the_owner() {
        let mut symbols = crate::source_symbols::SymbolTableBuilder::default();
        let owner = symbols.insert_root(
            symbols::SymbolKind::Machine,
            symbols::SymbolNameRef::Static("source"),
        );
        let instance = symbols.insert_root(
            symbols::SymbolKind::Machine,
            symbols::SymbolNameRef::Static("captured"),
        );
        let constructor = symbols.insert_root(
            symbols::SymbolKind::Data,
            symbols::SymbolNameRef::Static("StorageConstructor"),
        );
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        program.push_machine(crate::source_state::machine::Machine {
            symbol: instance,
            ..Default::default()
        });
        let source_application = program.type_reference_table.insert(
            crate::source_state::types::TypeReferenceNode::Named {
                symbol: constructor,
                name: crate::source_state::name::Identifier::generated("StorageConstructor"),
            },
        );
        let supplying = program.expression_table.retain_static_machine_application(
            constructor,
            Default::default(),
            &[],
        );
        program
            .expression_table
            .static_machine_application_mut(supplying)
            .lexical_owner = owner;
        let application = crate::source_state::ClosedConformanceApplication {
            trait_arguments: vec!["exact".to_owned()],
            ..Default::default()
        };
        let selected = crate::source_state::DataImplementationApplication {
            source_application,
            lexical_owner: owner,
            supplying_application: supplying,
            application: application.clone(),
            ..Default::default()
        };
        program
            .data_implementation_applications
            .insert(selected.clone());
        let mut wrong_supplier = selected.clone();
        wrong_supplier.supplying_application =
            crate::source_state::static_applications::StaticMachineApplicationHandle::from_parts(
                3, 2,
            );
        program
            .data_implementation_applications
            .insert(wrong_supplier);
        let mut wrong_application = selected.clone();
        wrong_application.application.trait_arguments = vec!["other".to_owned()];
        program
            .data_implementation_applications
            .insert(wrong_application);
        program.captured_machine_applications.insert(
            crate::source_state::CapturedMachineApplication {
                declarations: vec![crate::source_state::CapturedMachineDeclaration {
                    instance,
                    ..Default::default()
                }],
                supplying_application: supplying,
                supplying_call: Default::default(),
                conformance_application: application,
                closed_members: Vec::new(),
            },
        );
        program.retain_live_trait_implementation_applications(|symbol| symbol == owner);
        assert!(program.machine_by_symbol(owner).is_none());
        assert_eq!(program.data_implementation_applications.len(), 1);
        assert_eq!(
            program
                .data_implementation_applications
                .iter()
                .next()
                .unwrap()
                .1,
            &selected
        );

        let references = crate::source_state::references::collect_program_references(&program);
        assert!(references.symbols.contains(&constructor));
        assert!(references.descriptor_symbols.contains(&owner));
        assert!(!references.symbols.contains(&owner));

        program.roots.machines = Default::default();
        program.retain_live_trait_implementation_applications(|symbol| symbol == owner);
        assert!(program.data_implementation_applications.is_empty());
    }
}
