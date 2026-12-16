//! Reference and type-occurrence collectors over `TypedTrees`.

use super::*;

// Constructing a descriptor retains code and all of its static dependencies.
// Visiting those dependencies must not turn construction into an invocation.
pub(super) struct CodeSelectionReferences<'visit, References>(pub(super) &'visit mut References);

impl<References: TypedReferences> Extend<SymbolHandle> for CodeSelectionReferences<'_, References> {
    fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: T) {
        self.0.extend(symbols);
    }
}

impl<References: TypedReferences> TypedReferences for CodeSelectionReferences<'_, References> {
    fn callable_use(&mut self, symbol: SymbolHandle) {
        self.0.code_selection(symbol);
    }
    fn code_selection(&mut self, symbol: SymbolHandle) {
        self.0.code_selection(symbol);
    }
    fn machine_value_dependencies(
        &mut self,
        program: &TypedTrees,
        value: &crate::source_state::callable_values::MachineValue,
    ) {
        // Nested selections already have this reference role. Reuse the visitor
        // so recursive type/expression walks do not create another Rust wrapper
        // type at every level, while every dependency remains code selection.
        visit_machine_value_dependencies(program, self, value);
    }
    fn callable_signature(&mut self, signature: &crate::source_state::signature::StateSignature) {
        self.0.callable_signature(signature);
    }
    fn expands_nominal_callback_binders(&self) -> bool {
        self.0.expands_nominal_callback_binders()
    }
    fn callable_signature_contents(
        &mut self,
        signature: &crate::source_state::signature::StateSignature,
    ) -> bool {
        self.0.callable_signature_contents(signature)
    }
    fn callable_contract(
        &mut self,
        contract: crate::source_state::callable_values::RuntimeCallableContractHandle,
    ) -> bool {
        self.0.callable_contract(contract)
    }
    fn enter_lexical_scope(&mut self, owner: SymbolHandle) {
        self.0.enter_lexical_scope(owner);
    }
    fn leave_lexical_scope(&mut self) {
        self.0.leave_lexical_scope();
    }
    fn authored_selection(
        &mut self,
        occurrence: crate::source_state::AuthoredDeclarationSelectionOccurrenceId,
    ) {
        self.0.authored_selection(occurrence);
    }
    fn product_type_input(
        &mut self,
        input: crate::source_state::types::ProductTypeInput,
        symbol: SymbolHandle,
    ) {
        self.0.product_type_input(input, symbol);
    }
    fn product_application_head(
        &mut self,
        application: StaticMachineApplicationHandle,
        declaration: SymbolHandle,
    ) {
        self.0.product_application_head(application, declaration);
    }
    fn static_application(
        &mut self,
        application: StaticMachineApplicationHandle,
        formation_owner: SymbolHandle,
    ) {
        self.0.static_application(application, formation_owner);
    }
    fn formation_owner(&mut self, owner: SymbolHandle) {
        self.0.formation_owner(owner);
    }
    fn declaration_description_dependency(&mut self, symbol: SymbolHandle) {
        self.0.declaration_description_dependency(symbol);
    }
    fn layout_realization_dependency(&mut self, symbol: SymbolHandle) {
        self.0.layout_realization_dependency(symbol);
    }
    fn derived_declaration_references(&self) -> bool {
        self.0.derived_declaration_references()
    }
    fn published_data_layouts(&self) -> bool {
        self.0.published_data_layouts()
    }
    fn inferred_type_references(&self) -> bool {
        self.0.inferred_type_references()
    }
    fn declaration(&mut self, symbol: SymbolHandle) -> bool {
        self.0.declaration(symbol)
    }
    fn expression(&mut self, expression: ExpressionHandle) -> bool {
        self.0.expression(expression)
    }
    fn leave_expression(&mut self, expression: ExpressionHandle) {
        self.0.leave_expression(expression);
    }
    fn statement_handle(&mut self, statement: StatementHandle) {
        self.0.statement_handle(statement);
    }
    fn statement(&mut self, statement: &StatementNode) -> bool {
        self.0.statement(statement)
    }
    fn statement_expression(&mut self, role: StatementRootRole) -> bool {
        self.0.statement_expression(role)
    }
    fn call_arguments(&mut self, program: &TypedTrees, call: StaticArgumentCall<'_>) -> bool {
        self.0.call_arguments(program, call)
    }
    fn type_reference(&mut self, reference: TypeReferenceHandle) -> bool {
        self.0.type_reference(reference)
    }
    fn type_alias_application(
        &mut self,
        program: &TypedTrees,
        application: &crate::source_state::type_aliases::TypeAliasApplication,
    ) -> bool {
        self.0.type_alias_application(program, application)
    }
    fn type_expression(&mut self, expression: ExpressionHandle) -> bool {
        self.0.type_expression(expression)
    }
    fn proof_fact(&mut self, fact: arena::Handle<ProofFact>) -> bool {
        self.0.proof_fact(fact)
    }
    fn mathematical_type(&mut self, reference: MathematicalTypeHandle) -> bool {
        self.0.mathematical_type(reference)
    }
}

pub(super) fn visit_machine_value_dependencies(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    value: &crate::source_state::callable_values::MachineValue,
) {
    // A direct machine value has no conformance row. An explicit requirement
    // binding or standalone declared conformer carries `requirement` without a
    // `satisfies` block conformance; a conformance without its requirement
    // still emits both so capture rejects the missing mate.
    match (value.conformance.is_valid(), value.requirement.is_valid()) {
        (true, _) => retained.extend([value.conformance, value.requirement]),
        (false, true) => retained.extend([value.requirement]),
        (false, false) => {}
    }
    if let Some(binding) = &value.requirement_binding {
        retained.extend([binding.trait_symbol, binding.declaring_trait_symbol]);
        for &argument in &binding.trait_arguments {
            visit_type_reference(program, retained, argument);
        }
    }
    visit_type_reference(program, retained, value.type_reference);
    visit_static_argument(program, retained, &value.selected);
    visit_static_machine_bindings(program, retained, value.application);
}

pub struct ProgramReferences {
    pub declarations: Vec<SymbolHandle>,
    pub symbols: crate::storage::HandleSet<symbols::Symbol>,
    pub callable_uses: crate::storage::HandleSet<symbols::Symbol>,
    pub descriptor_symbols: crate::storage::HandleSet<symbols::Symbol>,
    pub expressions: crate::storage::HandleSet<ExpressionNode>,
    pub statements: crate::storage::HandleSet<StatementNode>,
    pub type_references: Vec<TypeReferenceHandle>,
    pub proof_facts: Vec<arena::Handle<ProofFact>>,
    /// Sorted, deduplicated authored selection occurrences referenced by the collected items.
    pub authored_selection_occurrences:
        Vec<crate::source_state::AuthoredDeclarationSelectionOccurrenceId>,
}
#[derive(Default)]
pub(super) struct ReferenceCollector {
    pub(super) selection: DeclarationSelection,
    pub(super) declarations: Vec<SymbolHandle>,
    pub(super) symbols: crate::storage::HandleSet<symbols::Symbol>,
    pub(super) callable_uses: crate::storage::HandleSet<symbols::Symbol>,
    pub(super) descriptor_symbols: crate::storage::HandleSet<symbols::Symbol>,
    pub(super) classify_static_arguments: Option<StaticArgumentClassifier>,
    pub(super) skip_proof_operands: bool,
    pub(super) skip_published_data_layouts: bool,
    pub(super) statements: crate::storage::HandleSet<StatementNode>,
    pub(super) expressions: crate::storage::HandleSet<ExpressionNode>,
    pub(super) track_new_expressions: bool,
    pub(super) new_expressions: crate::storage::HandleSet<ExpressionNode>,
    pub(super) types: crate::storage::HandleSet<TypeReferenceNode>,
    pub(super) describing_alias_arguments: bool,
    pub(super) alias_argument_types: crate::storage::HandleSet<TypeReferenceNode>,
    pub(super) alias_argument_expressions: crate::storage::HandleSet<ExpressionNode>,
    pub(super) facts: crate::storage::HandleSet<ProofFact>,
    pub(super) mathematical_types:
        crate::storage::HandleSet<crate::source_state::mathematical::MathematicalType>,
    pub(super) authored_selection_occurrences:
        Vec<crate::source_state::AuthoredDeclarationSelectionOccurrenceId>,
}

impl ReferenceCollector {
    pub(super) fn clear_reuse(&mut self) {
        self.declarations.clear();
        self.symbols.clear();
        self.callable_uses.clear();
        self.descriptor_symbols.clear();
        self.statements.clear();
        self.expressions.clear();
        self.new_expressions.clear();
        self.types.clear();
        self.alias_argument_types.clear();
        self.alias_argument_expressions.clear();
        self.facts.clear();
        self.mathematical_types.clear();
        self.authored_selection_occurrences.clear();
    }
}
impl Extend<SymbolHandle> for ReferenceCollector {
    fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: T) {
        self.symbols.extend(symbols);
    }
}
impl TypedReferences for ReferenceCollector {
    fn published_data_layouts(&self) -> bool {
        !self.skip_published_data_layouts
    }
    fn visit_proof_operands(&self) -> bool {
        !self.skip_proof_operands
    }

    fn type_alias_application(
        &mut self,
        program: &TypedTrees,
        application: &crate::source_state::type_aliases::TypeAliasApplication,
    ) -> bool {
        if self.describing_alias_arguments {
            return true;
        }
        let mut description = ReferenceCollector {
            describing_alias_arguments: true,
            skip_proof_operands: self.skip_proof_operands,
            skip_published_data_layouts: self.skip_published_data_layouts,
            ..ReferenceCollector::default()
        };
        description.declaration_description_dependency(application.supplied_operand_owner);
        visit_type_reference(program, &mut description, application.application);
        self.descriptor_symbols.extend(description.symbols);
        self.descriptor_symbols
            .extend(description.descriptor_symbols);
        self.authored_selection_occurrences
            .extend(description.authored_selection_occurrences);
        self.alias_argument_types.extend(description.types);
        self.alias_argument_types
            .extend(description.alias_argument_types);
        self.alias_argument_expressions
            .extend(description.expressions);
        self.alias_argument_expressions
            .extend(description.alias_argument_expressions);
        false
    }
    fn statement_handle(&mut self, handle: StatementHandle) {
        self.statements.insert(handle);
    }
    fn callable_use(&mut self, symbol: SymbolHandle) {
        if symbol.is_valid() {
            self.callable_uses.insert(symbol);
        }
    }
    fn declaration_description_dependency(&mut self, symbol: SymbolHandle) {
        if symbol.is_valid() {
            self.descriptor_symbols.insert(symbol);
        }
    }
    fn call_arguments(&mut self, program: &TypedTrees, call: StaticArgumentCall<'_>) -> bool {
        if !self.classify_static_arguments.is_some_and(|classify| {
            classify(program, call) == StaticArgumentRole::DeclarationDescription
        }) {
            return true;
        }
        let mut description = ReferenceCollector::default();
        for argument in call.arguments(program) {
            visit_static_argument(program, &mut description, argument);
        }
        visit_static_machine_bindings(program, &mut description, call.application());
        self.descriptor_symbols.extend(description.symbols);
        self.authored_selection_occurrences
            .extend(description.authored_selection_occurrences);
        false
    }
    fn authored_selection(
        &mut self,
        occurrence: crate::source_state::AuthoredDeclarationSelectionOccurrenceId,
    ) {
        self.authored_selection_occurrences.push(occurrence);
    }
    fn declaration(&mut self, symbol: SymbolHandle) -> bool {
        if !self.selection.contains(symbol) {
            return false;
        }
        self.declarations.push(symbol);
        true
    }
    fn expression(&mut self, handle: ExpressionHandle) -> bool {
        let inserted = self.expressions.insert(handle);
        if inserted && self.track_new_expressions {
            self.new_expressions.insert(handle);
        }
        inserted
    }
    fn type_reference(&mut self, handle: TypeReferenceHandle) -> bool {
        self.types.insert(handle)
    }
    fn proof_fact(&mut self, handle: arena::Handle<ProofFact>) -> bool {
        self.facts.insert(handle)
    }
    fn mathematical_type(&mut self, handle: MathematicalTypeHandle) -> bool {
        self.mathematical_types.insert(handle)
    }
}
pub fn collect_type_symbol_dependencies(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
) -> Vec<SymbolHandle> {
    let mut references = ReferenceCollector::default();
    visit_type_reference(program, &mut references, reference);
    let mut symbols = references.symbols.into_iter().collect::<Vec<_>>();
    if symbols.len() > 1 {
        symbols.sort_unstable_by_key(|symbol| (symbol.arena_index(), symbol.generation()));
    }
    symbols
}

pub fn collect_program_references(program: &TypedTrees) -> ProgramReferences {
    collect_selected_program_references(program, &DeclarationSelection::default())
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct TypeOccurrence {
    pub lexical_owner: SymbolHandle,
    pub reference: TypeReferenceHandle,
}

pub fn collect_program_type_occurrences(program: &TypedTrees) -> Vec<TypeOccurrence> {
    collect_selected_program_type_occurrences(program, &DeclarationSelection::default())
}

pub fn collect_selected_program_type_occurrences(
    program: &TypedTrees,
    selection: &DeclarationSelection,
) -> Vec<TypeOccurrence> {
    type_occurrences_in(program, selection).types
}

/// Ordinary storage occurrences and the source and target types of
/// checked storage recasts restricted to declarations in `selection`
/// so layout inventory skips unreached toolchain declarations.
pub fn collect_layout_type_occurrences_in(
    program: &TypedTrees,
    selection: &DeclarationSelection,
) -> (Vec<TypeOccurrence>, Vec<TypeOccurrence>) {
    let occurrences = type_occurrences_with(program, selection, true);
    let mut recasts = Vec::new();
    for occurrence in &occurrences.seen_expressions.rows {
        let ExpressionNode::Cast(cast) = program.expression_table.expression(occurrence.reference)
        else {
            continue;
        };
        if !cast.form.is_recast() {
            continue;
        }
        let root = cast.recast_storage_type;
        let source = program.contains_type_reference(root).then(|| {
            let reference = program
                .type_reference_table
                .unconstrained_type_reference(root);
            match program.type_reference_node(reference) {
                TypeReferenceNode::Reference { referee, .. } => *referee,
                _ => reference,
            }
        });
        for reference in source.into_iter().chain(std::iter::once(cast.target_type)) {
            if program.contains_type_reference(reference) {
                recasts.push(TypeOccurrence {
                    lexical_owner: occurrence.owner,
                    reference,
                });
            }
        }
    }
    (occurrences.types, recasts)
}

pub(super) fn type_occurrences_in(
    program: &TypedTrees,
    selection: &DeclarationSelection,
) -> TypeOccurrences {
    type_occurrences_with(program, selection, false)
}

fn type_occurrences_with(
    program: &TypedTrees,
    selection: &DeclarationSelection,
    skip_published_data_layouts: bool,
) -> TypeOccurrences {
    let mut occurrences = TypeOccurrences {
        selection: selection.clone(),
        skip_published_data_layouts,
        ..TypeOccurrences::default()
    };
    visit_program(program, &mut occurrences);
    // These source-nominated arguments may be retained separately from a
    // machine body. Their types still belong to the exact selecting owner.
    for argument in program.designated_static_type_arguments() {
        if selection.contains(argument.owner) {
            let previous = occurrences.owner;
            occurrences.owner = argument.owner;
            visit_type_reference(program, &mut occurrences, argument.reference);
            occurrences.owner = previous;
        }
    }
    occurrences
}

pub fn collect_program_conformance_occurrences(
    program: &TypedTrees,
) -> Vec<StaticMachineApplicationHandle> {
    let mut occurrences = TypeOccurrences::default();
    visit_program(program, &mut occurrences);
    occurrences.conformance_applications(program)
}

pub struct ProgramApplicationOccurrences {
    pub(crate) requirement_applications: Vec<TypeOccurrence>,
    pub(crate) conformance_applications: Vec<StaticMachineApplicationHandle>,
    /// Every static application written in its own lexical owner, including
    /// ordinary generic calls that bind evidence without a direct selection.
    pub invocation_applications: Vec<StaticMachineApplicationHandle>,
}

pub fn collect_program_application_occurrences(
    program: &TypedTrees,
) -> ProgramApplicationOccurrences {
    let workers = worker_budget::current_workers();
    if workers > 1 {
        let sidecars = MachineSidecarIndex::default();
        let mut counter = ApplicationOccurrences {
            unit_range: Some(0..0),
            ..ApplicationOccurrences::default()
        };
        visit_program_with_sidecars(program, &mut counter, &sidecars);
        let units = counter.next_unit;
        if units >= 32 {
            use worker_budget::prelude::*;
            let runs = workers.min(units / 16).max(1);
            if runs > 1 {
                let walked: Vec<_> = (0..runs)
                    .into_par_iter()
                    .with_max_len(1)
                    .map(|run| {
                        let start = units * run / runs;
                        let end = units * (run + 1) / runs;
                        let mut occurrences = ApplicationOccurrences {
                            unit_range: Some(start..end),
                            ..ApplicationOccurrences::default()
                        };
                        visit_program_with_sidecars(program, &mut occurrences, &sidecars);
                        (
                            occurrences.requirement_applications,
                            occurrences.applications,
                        )
                    })
                    .collect();
                let mut requirement_applications = Vec::new();
                let mut seen_requirements = std::collections::HashSet::<
                    (SymbolHandle, TypeReferenceHandle),
                    arena::BuildIndexHasher,
                >::default();
                let mut applications = crate::storage::HandleSet::new();
                for (reqs, apps) in walked {
                    for occurrence in reqs {
                        if seen_requirements
                            .insert((occurrence.lexical_owner, occurrence.reference))
                        {
                            requirement_applications.push(occurrence);
                        }
                    }
                    for handle in apps {
                        applications.insert(handle);
                    }
                }
                let (conformance_applications, invocation_applications) =
                    partition_application_handles(program, &applications);
                return ProgramApplicationOccurrences {
                    requirement_applications,
                    conformance_applications,
                    invocation_applications,
                };
            }
        }
    }
    collect_program_application_occurrences_sequential(program)
}

fn collect_program_application_occurrences_sequential(
    program: &TypedTrees,
) -> ProgramApplicationOccurrences {
    let mut occurrences = ApplicationOccurrences::default();
    visit_program(program, &mut occurrences);
    let (conformance_applications, invocation_applications) =
        partition_application_handles(program, &occurrences.applications);
    ProgramApplicationOccurrences {
        requirement_applications: occurrences.requirement_applications,
        conformance_applications,
        invocation_applications,
    }
}

fn partition_application_handles(
    program: &TypedTrees,
    applications: &crate::storage::HandleSet<
        crate::source_state::static_applications::StaticMachineApplication,
    >,
) -> (
    Vec<StaticMachineApplicationHandle>,
    Vec<StaticMachineApplicationHandle>,
) {
    if applications.is_empty() {
        return (Vec::new(), Vec::new());
    }
    let mut conformance_applications = Vec::new();
    let mut invocation_applications = Vec::new();
    for (handle, source) in program.expression_table.static_machine_applications() {
        if applications.contains(&handle) {
            if source.conformance_selection.is_some() {
                conformance_applications.push(handle);
            }
            invocation_applications.push(handle);
        }
    }
    (conformance_applications, invocation_applications)
}

struct EpochIndexSet {
    epochs: Vec<u16>,
    epoch: u16,
}

impl Default for EpochIndexSet {
    fn default() -> Self {
        Self {
            epochs: Vec::new(),
            epoch: 1,
        }
    }
}

impl EpochIndexSet {
    #[inline]
    fn clear(&mut self) {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.epochs.fill(0);
            self.epoch = 1;
        }
    }

    #[inline]
    fn insert(&mut self, index: u32) -> bool {
        let slot = index as usize;
        if slot >= self.epochs.len() {
            self.epochs.resize(slot + 1, 0);
        }
        let current = &mut self.epochs[slot];
        if *current == self.epoch {
            return false;
        }
        *current = self.epoch;
        true
    }
}

#[derive(Default)]
struct ApplicationOccurrences {
    owner: SymbolHandle,
    outer_owners: Vec<SymbolHandle>,
    requirement_applications: Vec<TypeOccurrence>,
    seen_requirement_applications:
        std::collections::HashSet<(SymbolHandle, TypeReferenceHandle), arena::BuildIndexHasher>,
    applications: crate::storage::HandleSet<
        crate::source_state::static_applications::StaticMachineApplication,
    >,
    unit_range: Option<std::ops::Range<usize>>,
    next_unit: usize,
    seen_types: EpochIndexSet,
    seen_expressions: EpochIndexSet,
    seen_mathematical_types: EpochIndexSet,
    nested_seen_types:
        std::collections::HashSet<(SymbolHandle, TypeReferenceHandle), arena::BuildIndexHasher>,
    nested_seen_expressions:
        std::collections::HashSet<(SymbolHandle, ExpressionHandle), arena::BuildIndexHasher>,
    nested_seen_mathematical_types:
        std::collections::HashSet<(SymbolHandle, MathematicalTypeHandle), arena::BuildIndexHasher>,
}

impl Extend<SymbolHandle> for ApplicationOccurrences {
    fn extend<Symbols: IntoIterator<Item = SymbolHandle>>(&mut self, _: Symbols) {}
}

impl TypedReferences for ApplicationOccurrences {
    fn collects_symbols(&self) -> bool {
        false
    }

    fn static_parameter_type(&mut self, program: &TypedTrees, reference: TypeReferenceHandle) {
        if program
            .static_record_schema(reference, self.owner)
            .is_some()
            && self
                .seen_requirement_applications
                .insert((self.owner, reference))
        {
            self.requirement_applications.push(TypeOccurrence {
                lexical_owner: self.owner,
                reference,
            });
        }
    }

    fn call_arguments(&mut self, program: &TypedTrees, call: StaticArgumentCall<'_>) -> bool {
        if let StaticArgumentCall::Expression(_, call) = call {
            let readiness = match program
                .expression_table
                .build_selection_request(call.build_selection)
            {
                Some(BuildSelectionRequest::ProviderReadiness(request)) => request.requirement,
                Some(BuildSelectionRequest::Service { requirement, .. }) => *requirement,
                _ => Default::default(),
            };
            for reference in [call.requirement_application, readiness] {
                if !reference.is_valid() {
                    continue;
                }
                if self
                    .seen_requirement_applications
                    .insert((self.owner, reference))
                {
                    self.requirement_applications.push(TypeOccurrence {
                        lexical_owner: self.owner,
                        reference,
                    });
                }
            }
        }
        for handle in call.applications() {
            let source = program.static_machine_application(handle);
            if source.lexical_owner == self.owner {
                self.applications.insert(handle);
            }
        }
        true
    }

    fn declaration(&mut self, symbol: SymbolHandle) -> bool {
        if let Some(range) = &self.unit_range {
            let unit = self.next_unit;
            self.next_unit += 1;
            if !range.contains(&unit) {
                return false;
            }
        }
        if self.owner != symbol && self.outer_owners.is_empty() {
            // Each top-level declaration gets a fresh O(1) epoch bump instead
            // of hashing or allocating linked-list row tables.
            self.seen_types.clear();
            self.seen_expressions.clear();
            self.seen_mathematical_types.clear();
            if !self.nested_seen_types.is_empty() {
                self.nested_seen_types.clear();
            }
            if !self.nested_seen_expressions.is_empty() {
                self.nested_seen_expressions.clear();
            }
            if !self.nested_seen_mathematical_types.is_empty() {
                self.nested_seen_mathematical_types.clear();
            }
        }
        self.owner = symbol;
        true
    }

    fn enter_lexical_scope(&mut self, owner: SymbolHandle) {
        self.outer_owners.push(self.owner);
        if owner.is_valid() {
            self.owner = owner;
        }
    }

    fn leave_lexical_scope(&mut self) {
        if let Some(owner) = self.outer_owners.pop() {
            self.owner = owner;
        }
    }

    fn type_reference(&mut self, reference: TypeReferenceHandle) -> bool {
        if self.outer_owners.is_empty() {
            self.seen_types.insert(reference.arena_index())
        } else {
            self.nested_seen_types.insert((self.owner, reference))
        }
    }

    fn expression(&mut self, expression: ExpressionHandle) -> bool {
        if self.outer_owners.is_empty() {
            self.seen_expressions.insert(expression.arena_index())
        } else {
            self.nested_seen_expressions
                .insert((self.owner, expression))
        }
    }

    fn mathematical_type(&mut self, reference: MathematicalTypeHandle) -> bool {
        if self.outer_owners.is_empty() {
            self.seen_mathematical_types.insert(reference.arena_index())
        } else {
            self.nested_seen_mathematical_types
                .insert((self.owner, reference))
        }
    }
}

#[derive(Default)]
pub(super) struct TypeOccurrences {
    pub(super) selection: DeclarationSelection,
    pub(super) skip_proof_operands: bool,
    /// A layout inventory reads what the program writes. A plan already
    /// installed on a data declaration is a result of that inventory, not a
    /// storage type the declaration writes.
    pub(super) skip_published_data_layouts: bool,
    pub(super) owner: SymbolHandle,
    pub(super) outer_owners: Vec<SymbolHandle>,
    pub(super) types: Vec<TypeOccurrence>,
    pub(super) requirement_applications: Vec<TypeOccurrence>,
    pub(super) seen_requirement_applications: ScopedOccurrences<TypeReferenceNode>,
    pub(super) applications: crate::storage::HandleSet<
        crate::source_state::static_applications::StaticMachineApplication,
    >,
    // Set for owner queries, which read only the seen tables below.
    pub(super) operand_owners_only: bool,
    // A parallel owner walk visits only these selected declarations, counted
    // in `visit_program` order by `next_unit`.
    pub(super) unit_range: Option<std::ops::Range<usize>>,
    pub(super) next_unit: usize,
    pub(super) seen_types: ScopedOccurrences<TypeReferenceNode>,
    pub(super) seen_expressions: ScopedOccurrences<ExpressionNode>,
    pub(super) seen_mathematical_types:
        ScopedOccurrences<crate::source_state::mathematical::MathematicalType>,
}

impl TypeOccurrences {
    pub(super) fn conformance_applications(
        &self,
        program: &TypedTrees,
    ) -> Vec<StaticMachineApplicationHandle> {
        if self.applications.is_empty() {
            return Vec::new();
        }
        program
            .expression_table
            .static_machine_applications()
            .filter_map(|(handle, source)| {
                (source.conformance_selection.is_some() && self.applications.contains(&handle))
                    .then_some(handle)
            })
            .collect()
    }
}

impl Extend<SymbolHandle> for TypeOccurrences {
    fn extend<Symbols: IntoIterator<Item = SymbolHandle>>(&mut self, _: Symbols) {}
}

impl TypedReferences for TypeOccurrences {
    fn published_data_layouts(&self) -> bool {
        !self.skip_published_data_layouts && self.derived_declaration_references()
    }

    fn applied_data_members(&mut self, program: &TypedTrees, reference: TypeReferenceHandle) {
        if self.operand_owners_only {
            visit_applied_data_members(program, self, reference);
        }
    }

    // Occurrences and owners are types, expressions and applications;
    // `extend` drops every symbol.
    fn collects_symbols(&self) -> bool {
        false
    }

    fn static_parameter_type(&mut self, program: &TypedTrees, reference: TypeReferenceHandle) {
        if self.operand_owners_only {
            return;
        }
        if program
            .static_record_schema(reference, self.owner)
            .is_some()
            && self
                .seen_requirement_applications
                .insert(self.owner, reference)
        {
            self.requirement_applications.push(TypeOccurrence {
                lexical_owner: self.owner,
                reference,
            });
        }
    }

    fn call_arguments(&mut self, program: &TypedTrees, call: StaticArgumentCall<'_>) -> bool {
        if self.operand_owners_only {
            return true;
        }
        if let StaticArgumentCall::Expression(_, call) = call {
            let readiness = match program
                .expression_table
                .build_selection_request(call.build_selection)
            {
                Some(BuildSelectionRequest::ProviderReadiness(request)) => request.requirement,
                Some(BuildSelectionRequest::Service { requirement, .. }) => *requirement,
                _ => Default::default(),
            };
            for reference in [call.requirement_application, readiness] {
                if !reference.is_valid() {
                    continue;
                }
                if self
                    .seen_requirement_applications
                    .insert(self.owner, reference)
                {
                    self.requirement_applications.push(TypeOccurrence {
                        lexical_owner: self.owner,
                        reference,
                    });
                }
            }
        }
        for handle in call.applications() {
            let source = program.static_machine_application(handle);
            if source.lexical_owner == self.owner {
                self.applications.insert(handle);
            }
        }
        true
    }

    fn declaration(&mut self, symbol: SymbolHandle) -> bool {
        if !self.selection.contains(symbol) {
            return false;
        }
        if let Some(range) = &self.unit_range {
            let unit = self.next_unit;
            self.next_unit += 1;
            if !range.contains(&unit) {
                return false;
            }
        }
        self.owner = symbol;
        true
    }

    fn enter_lexical_scope(&mut self, owner: SymbolHandle) {
        self.outer_owners.push(self.owner);
        if owner.is_valid() {
            self.owner = owner;
        }
    }

    fn leave_lexical_scope(&mut self) {
        if let Some(owner) = self.outer_owners.pop() {
            self.owner = owner;
        }
    }

    fn visit_proof_operands(&self) -> bool {
        !self.skip_proof_operands
    }

    fn type_reference(&mut self, reference: TypeReferenceHandle) -> bool {
        let occurrence = TypeOccurrence {
            lexical_owner: self.owner,
            reference,
        };
        if !self.seen_types.insert(self.owner, reference) {
            return false;
        }
        if !self.operand_owners_only {
            self.types.push(occurrence);
        }
        true
    }

    fn expression(&mut self, expression: ExpressionHandle) -> bool {
        self.seen_expressions.insert(self.owner, expression)
    }

    fn mathematical_type(&mut self, reference: MathematicalTypeHandle) -> bool {
        self.seen_mathematical_types.insert(self.owner, reference)
    }
}

pub fn collect_program_declarations(program: &TypedTrees) -> Vec<SymbolHandle> {
    struct Declarations(Vec<SymbolHandle>);
    impl Extend<SymbolHandle> for Declarations {
        fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, _: T) {}
    }
    impl TypedReferences for Declarations {
        fn declaration(&mut self, symbol: SymbolHandle) -> bool {
            self.0.push(symbol);
            false
        }
    }
    let mut declarations = Declarations(Vec::new());
    visit_program(program, &mut declarations);
    declarations.0
}

/// Prepare one expression's actual referenced family through the same source
/// owner used for machine and program references.
pub fn collect_expression_references(
    program: &TypedTrees,
    expression: ExpressionHandle,
) -> ProgramReferences {
    let mut references = ReferenceCollector::default();
    visit_expression(program, &mut references, expression);
    finish_references(references)
}

pub fn collect_program_references_with_roles(
    program: &TypedTrees,
    selection: &DeclarationSelection,
    classify_static_arguments: Option<StaticArgumentClassifier>,
) -> ProgramReferences {
    collect_program_references_from(
        program,
        ReferenceCollector {
            selection: selection.clone(),
            classify_static_arguments,
            ..ReferenceCollector::default()
        },
    )
}

pub(super) fn collect_program_references_from(
    program: &TypedTrees,
    mut roots: ReferenceCollector,
) -> ProgramReferences {
    visit_program(program, &mut roots);
    for argument in program.designated_static_type_arguments() {
        if roots.selection.contains(argument.owner) {
            visit_type_reference(program, &mut roots, argument.reference);
        }
    }
    finish_references(roots)
}

pub(super) fn finish_references(mut roots: ReferenceCollector) -> ProgramReferences {
    let mut type_references = roots
        .types
        .into_iter()
        .chain(roots.alias_argument_types)
        .collect::<Vec<_>>();
    if type_references.len() > 1 {
        type_references.sort_unstable_by_key(|handle| (handle.arena_index(), handle.generation()));
        type_references.dedup();
    }
    let mut proof_facts = roots.facts.into_iter().collect::<Vec<_>>();
    if proof_facts.len() > 1 {
        proof_facts.sort_unstable_by_key(|handle| (handle.arena_index(), handle.generation()));
    }
    if roots.authored_selection_occurrences.len() > 1 {
        roots.authored_selection_occurrences.sort_unstable();
        roots.authored_selection_occurrences.dedup();
    }
    roots.expressions.extend(roots.alias_argument_expressions);
    ProgramReferences {
        callable_uses: roots.callable_uses,
        declarations: roots.declarations,
        symbols: roots.symbols,
        descriptor_symbols: roots.descriptor_symbols,
        expressions: roots.expressions,
        statements: roots.statements,
        type_references,
        proof_facts,
        authored_selection_occurrences: roots.authored_selection_occurrences,
    }
}
