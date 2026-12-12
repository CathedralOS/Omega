/*
    Operand-owner tables and cohort-scoped guards for Stage 03 (`close_typed_cohort`).

    A cohort builds its operand-owner table at most once, on the first pass that
    queries an owner, and keeps it current across preparation passes by
    propagating newly attached expression, type, statement, proof-fact and
    application edges through the shared `TypedReferences` traversal. A fresh
    cohort initializes the table with the parallel `collect_program_operand_owners`
    walk; incremental cohorts (`lower_seeded_extension` and
    `lower_body_completion`) walk only the declarations the cohort added or
    completed, so already-closed declarations are not re-traversed.
*/

use crate::lowerer::TypingCohort;
use crate::source_state::TypedTrees;
use crate::source_state::domain::ProofFact;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
use crate::source_state::references::{
    DeclarationSelection, ProgramOperandOwners, ScopedOccurrences, TypedReferences,
    collect_program_operand_owners, collect_selected_program_operand_owners, visit_program,
};
use crate::source_state::statement::StatementNode;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use symbols::{SymbolHandle, SymbolKind};

/// Maintained operand owners for one typing cohort.
pub(crate) struct CohortOperandOwners {
    owners: Option<ProgramOperandOwners>,
    selection: Option<DeclarationSelection>,
    propagated_data_definitions: usize,
    propagated_domain_applications: usize,
}

impl CohortOperandOwners {
    /// Start an unbuilt table that will walk the cohort on its first query.
    pub(crate) fn deferred() -> Self {
        Self {
            owners: None,
            selection: None,
            propagated_data_definitions: 0,
            propagated_domain_applications: 0,
        }
    }

    pub(crate) fn full(program: &TypedTrees) -> Self {
        Self {
            owners: Some(collect_program_operand_owners(program)),
            selection: Some(DeclarationSelection::all()),
            propagated_data_definitions: program.tables.data_definitions.len(),
            propagated_domain_applications: program.applied_domain_applications.iter().len(),
        }
    }

    pub(crate) fn collect(program: &TypedTrees, cohort: &TypingCohort<'_>) -> Self {
        if cohort.is_fresh() {
            return Self::full(program);
        }
        let selection = cohort.declarations(program);
        let owners = collect_selected_program_operand_owners(program, selection.clone());
        Self {
            owners: Some(owners),
            selection: Some(selection),
            propagated_data_definitions: program.tables.data_definitions.len(),
            propagated_domain_applications: program.applied_domain_applications.iter().len(),
        }
    }

    /// Build the table if it has not been queried yet, or sync any newly
    /// retained data and domain applications into the existing table.
    pub(crate) fn ensure(&mut self, program: &TypedTrees, cohort: &TypingCohort<'_>) {
        if self.owners.is_none() {
            *self = Self::collect(program, cohort);
        } else {
            self.sync_applications(program);
        }
    }

    #[cfg(test)]
    pub(crate) fn is_built(&self) -> bool {
        self.owners.is_some()
    }

    pub(crate) fn expression_owners(
        &self,
        expression: ExpressionHandle,
    ) -> impl Iterator<Item = SymbolHandle> + '_ {
        self.owners
            .as_ref()
            .expect("cohort operand owners must be built before querying expression owners")
            .expression_owners(expression)
    }

    pub(crate) fn type_owners(
        &self,
        reference: TypeReferenceHandle,
    ) -> impl Iterator<Item = SymbolHandle> + '_ {
        self.owners
            .as_ref()
            .expect("cohort operand owners must be built before querying type owners")
            .type_owners(reference)
    }

    pub(crate) fn propagate_expression(
        &mut self,
        program: &TypedTrees,
        expression: ExpressionHandle,
    ) {
        if let Some(owners) = &mut self.owners {
            owners.propagate_expression(program, expression);
        }
    }

    pub(crate) fn propagate_expressions(
        &mut self,
        program: &TypedTrees,
        expressions: impl IntoIterator<Item = ExpressionHandle>,
    ) {
        if let Some(owners) = &mut self.owners {
            owners.propagate_expressions(program, expressions);
        }
    }

    pub(crate) fn propagate_type_under(
        &mut self,
        program: &TypedTrees,
        owner: SymbolHandle,
        reference: TypeReferenceHandle,
    ) {
        if let (Some(owners), Some(selection)) = (&mut self.owners, &self.selection)
            && selection.contains(owner)
        {
            owners.propagate_type_under(program, owner, reference);
        }
    }

    pub(crate) fn propagate_statement_under(
        &mut self,
        program: &TypedTrees,
        owner: SymbolHandle,
        statement: &StatementNode,
    ) {
        if let (Some(owners), Some(selection)) = (&mut self.owners, &self.selection)
            && selection.contains(owner)
        {
            owners.propagate_statement_under(program, owner, statement);
        }
    }

    pub(crate) fn propagate_proof_fact_for_value(
        &mut self,
        program: &TypedTrees,
        value: ExpressionHandle,
        fact: &ProofFact,
    ) {
        if let Some(owners) = &mut self.owners {
            let holders = owners.expression_owners(value).collect::<Vec<_>>();
            owners.propagate_proof_fact_under(program, holders, fact);
        }
    }

    pub(crate) fn sync_applications(&mut self, program: &TypedTrees) {
        if let (Some(owners), Some(selection)) = (&mut self.owners, &self.selection) {
            let data_end = program.tables.data_definitions.len();
            let domain_end = program.applied_domain_applications.iter().len();
            if data_end > self.propagated_data_definitions
                || domain_end > self.propagated_domain_applications
            {
                owners.propagate_new_applications(
                    program,
                    selection,
                    self.propagated_data_definitions,
                    self.propagated_domain_applications,
                );
                self.propagated_data_definitions = data_end;
                self.propagated_domain_applications = domain_end;
            }
        }
    }

    #[cfg(test)]
    pub(crate) fn assert_covers_fresh(
        &self,
        program: &TypedTrees,
        cohort: &TypingCohort<'_>,
        checkpoint: &str,
    ) {
        if self.owners.is_none() {
            return;
        }
        let fresh = Self::collect(program, cohort);
        for (expression, node) in program.expression_table.expression_entries() {
            for owner in fresh.expression_owners(expression) {
                assert!(
                    self.expression_owners(expression)
                        .any(|retained| retained == owner),
                    "{checkpoint}: maintained operand owners missed expression {expression:?} ({node:?}) for owner {:?} (`{}`)",
                    owner,
                    program.symbols.display_path(owner, "::"),
                );
            }
        }
        for (reference, node) in program.type_reference_table.type_reference_rows_from(0) {
            for owner in fresh.type_owners(reference) {
                assert!(
                    self.type_owners(reference)
                        .any(|retained| retained == owner),
                    "{checkpoint}: maintained operand owners missed type {reference:?} ({node:?}) for owner {:?} (`{}`)",
                    owner,
                    program.symbols.display_path(owner, "::"),
                );
            }
        }
    }
}

/// Retain static argument contexts for the expression and statement calls
/// `cohort` added.
///
/// A continuing cohort gives each new expression call its context through
/// `retain_call_static_argument_context` and each new statement call through
/// `retain_statement_call_static_argument_context`, walking only the cohort's
/// declarations instead of the whole program. Returns whether the program-wide
/// pass ran, since it may rewrite retained declarations.
pub(crate) fn retain_cohort_static_argument_contexts(
    program: &mut TypedTrees,
    cohort: &TypingCohort<'_>,
) -> Result<bool, &'static str> {
    if cohort.is_fresh() {
        return program.retain_static_argument_contexts().map(|()| true);
    }
    let statement_calls = program
        .machines()
        .iter()
        .enumerate()
        .filter(|(ordinal, machine)| cohort.owns_machine(*ordinal, machine.symbol))
        .flat_map(|(_, machine)| {
            program.machine_states(machine).iter().flat_map(|state| {
                program
                    .body_statement_handles(state.statement_nodes)
                    .filter_map(|handle| {
                        program
                            .statement_call_needs_static_argument_context(handle)
                            .then_some((handle, machine.symbol))
                    })
            })
        })
        .collect::<Vec<_>>();
    let new_calls = if program.expression_table.expression_count() > cohort.typed_expressions {
        program
            .expression_table
            .iter_expressions_from(cohort.typed_expressions + 1)
            .filter(|(_, node)| matches!(node, ExpressionNode::Call(_)))
            .count()
    } else {
        0
    };
    let expression_calls = if new_calls > 0 {
        struct CohortCalls<'a> {
            program: &'a TypedTrees,
            selected: DeclarationSelection,
            expression_frontier: usize,
            owner: SymbolHandle,
            outer: Vec<SymbolHandle>,
            seen: ScopedOccurrences<ExpressionNode>,
            calls: Vec<(ExpressionHandle, SymbolHandle)>,
        }
        impl Extend<SymbolHandle> for CohortCalls<'_> {
            fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, _: T) {}
        }
        impl TypedReferences for CohortCalls<'_> {
            fn derived_declaration_references(&self) -> bool {
                false
            }
            fn collects_symbols(&self) -> bool {
                false
            }
            fn declaration(&mut self, owner: SymbolHandle) -> bool {
                if !self.selected.contains(owner) {
                    return false;
                }
                self.owner = owner;
                self.outer.clear();
                true
            }
            fn enter_lexical_scope(&mut self, owner: SymbolHandle) {
                self.outer.push(self.owner);
                if owner.is_valid() {
                    self.owner = owner;
                }
            }
            fn leave_lexical_scope(&mut self) {
                if let Some(owner) = self.outer.pop() {
                    self.owner = owner;
                }
            }
            fn expression(&mut self, expression: ExpressionHandle) -> bool {
                if !self.seen.insert(self.owner, expression) {
                    return false;
                }
                if expression.arena_index() as usize > self.expression_frontier
                    && self
                        .program
                        .expression_table
                        .call_node(expression)
                        .is_some()
                {
                    self.calls.push((expression, self.owner));
                }
                true
            }
        }

        let mut collector = CohortCalls {
            program,
            selected: cohort.declarations(program),
            expression_frontier: cohort.typed_expressions,
            owner: SymbolHandle::invalid(),
            outer: Vec::new(),
            seen: ScopedOccurrences::default(),
            calls: Vec::new(),
        };
        visit_program(program, &mut collector);
        // A new call that the cohort's declarations do not reach belongs to a
        // retained declaration; only the program-wide pass gives it its context.
        let unique_reached_calls = if collector
            .calls
            .windows(2)
            .all(|pair| pair[0].0.arena_index() < pair[1].0.arena_index())
        {
            collector.calls.len()
        } else {
            let mut reached_calls = collector
                .calls
                .iter()
                .map(|(expression, _)| expression.arena_index())
                .collect::<Vec<_>>();
            if !reached_calls.is_sorted() {
                reached_calls.sort_unstable();
            }
            reached_calls.dedup();
            reached_calls.len()
        };
        if unique_reached_calls != new_calls {
            return program.retain_static_argument_contexts().map(|()| true);
        }
        collector.calls
    } else {
        Vec::new()
    };
    for (expression, owner) in expression_calls {
        program.retain_call_static_argument_context(expression, owner)?;
    }
    for (handle, owner) in statement_calls {
        program.retain_statement_call_static_argument_context(handle, owner)?;
    }
    Ok(false)
}

/// Returns `true` when an incremental cohort introduced declarations, trait scopes, or invocation
/// sites that could require `prepare_applied_callable_signatures`.
///
/// That operation always walks the whole program: a new conformance or trait
/// can give an already-typed application new requirement signatures, and typed
/// trees offers a narrower form only for one known application. This guard is
/// therefore the only cohort scoping the pass gets.
pub(crate) fn cohort_may_need_applied_callable_signatures(
    program: &TypedTrees,
    cohort: &TypingCohort<'_>,
) -> bool {
    if cohort.is_fresh() {
        return true;
    }
    if program.conformances().len() > cohort.conformances
        || program.traits().len() > cohort.traits
        || program.service_reaches.all_definitions().count() > cohort.typed_service_reaches
        || program.product_operand_applications.len() > cohort.typed_product_operand_applications
    {
        return true;
    }
    if program
        .machines()
        .iter()
        .skip(cohort.typed_machines)
        .any(|machine| !machine.satisfies.is_empty() || !machine.conformance_bounds.is_empty())
    {
        return true;
    }
    if program
        .expression_table
        .static_machine_applications()
        .skip(cohort.typed_static_machine_applications)
        .any(|(_, source)| {
            source.conformance_selection.is_some()
                || program
                    .machine_by_symbol(source.binding_declaration)
                    .is_some_and(|machine| {
                        machine.conformance_bounds.iter().any(|bound| {
                            program
                                .trait_definition_by_symbol(bound.trait_symbol)
                                .is_some_and(|trait_def| !trait_def.refinement_clauses.is_empty())
                        })
                    })
        })
    {
        return true;
    }
    program
        .type_reference_table
        .type_reference_rows_from(cohort.typed_type_references)
        .any(|(_, node)| match node {
            TypeReferenceNode::Named { symbol, .. }
            | TypeReferenceNode::Generic {
                base_symbol: symbol,
                ..
            } => {
                symbol.is_valid()
                    && program.symbols.symbols().nodes().is_valid(*symbol)
                    && matches!(
                        program.symbols.get(*symbol).kind,
                        SymbolKind::Trait | SymbolKind::Conformance
                    )
            }
            _ => false,
        })
}

#[cfg(test)]
mod tests {
    use crate::source_state::deferred_refusals::DeferredRequest;

    #[test]
    fn maintained_operand_owners_attribute_deferrals_across_preparation_passes() {
        let source = r#"
            domain u32::NonZero;
            data Boxed<T> { item: T; bytes: [u8; 2]; }
            const INITIAL = 4u32;
            machine bystander(x: u32) -> Boxed<u32> {
                let tagged: u32 in NonZero = x as +NonZero;
                let value: u32 = tagged as -NonZero;
                Boxed { item: value + INITIAL, bytes: "ok" }
            }
            machine holder(x: u32) -> Boxed<u32> {
                let missing: u32 = no_such_machine(x);
                Boxed { item: missing, bytes: "hi" }
            }
        "#;
        let program = crate::qualified_operator_home_tests::checked(&[("main.omg", source)])
            .expect("unresolved call in holder stays deferred on holder");
        let holder = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "holder")
            .unwrap()
            .symbol;
        let bystander = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "bystander")
            .unwrap()
            .symbol;
        assert_eq!(
            program.deferred_refusal(holder).map(|row| row.request),
            Some(DeferredRequest::UndeclaredCallName),
        );
        assert!(program.deferred_refusal(bystander).is_none());
    }

    #[test]
    fn incremental_statement_call_retains_static_context_without_whole_program_walk() {
        let source = r#"
            machine sink<T>(value: T) {}
            machine caller(x: u32) {
                sink::<u32>(x);
            }
        "#;
        let mut program = crate::qualified_operator_home_tests::checked(&[("main.omg", source)])
            .expect("program types cleanly");
        let caller = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "caller")
            .unwrap()
            .symbol;
        let statement_handle = program
            .machine_states(program.machine_by_symbol(caller).unwrap())
            .iter()
            .flat_map(|state| program.body_statement_handles(state.statement_nodes))
            .find(|&handle| program.statement_call_needs_static_argument_context(handle))
            .expect("caller contains a statement call needing static argument context");
        let original_application = program
            .statement_table
            .statement(statement_handle)
            .as_call()
            .unwrap()
            .authored_machine_application;
        assert!(original_application.is_valid());

        // Clear the retained application to confirm the cohort-scoped pass re-establishes it.
        program
            .statement_table
            .call_mut(statement_handle)
            .unwrap()
            .authored_machine_application =
            crate::source_state::static_applications::StaticMachineApplicationHandle::invalid();

        let completed = [caller];
        let mut cohort =
            crate::lowerer::TypingCohort::for_machines(program.machines().len(), &completed);
        cohort.typed_expressions = program.expression_table.expression_count();

        let walked_whole_program =
            super::retain_cohort_static_argument_contexts(&mut program, &cohort)
                .expect("cohort-scoped statement call retention succeeds");
        assert!(
            !walked_whole_program,
            "statement calls inside the cohort must not trigger a whole-program static-context walk"
        );
        let retained_application = program
            .statement_table
            .statement(statement_handle)
            .as_call()
            .unwrap()
            .authored_machine_application;
        assert!(retained_application.is_valid());
    }
}
