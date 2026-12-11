//! Lexical owner tracking and parallel operand-owner propagation.

use super::*;

pub struct ProgramOperandOwners {
    pub(super) types: ScopedOccurrences<TypeReferenceNode>,
    pub(super) expressions: ScopedOccurrences<ExpressionNode>,
}

impl ProgramOperandOwners {
    pub fn type_owners(
        &self,
        reference: TypeReferenceHandle,
    ) -> impl Iterator<Item = SymbolHandle> + '_ {
        self.types.owners(reference)
    }

    pub fn expression_owners(
        &self,
        expression: ExpressionHandle,
    ) -> impl Iterator<Item = SymbolHandle> + '_ {
        self.expressions.owners(expression)
    }

    /// Every visited expression and lexical owner, once per pair.
    pub fn expression_occurrences(
        &self,
    ) -> impl Iterator<Item = (ExpressionHandle, SymbolHandle)> + '_ {
        self.expressions
            .rows
            .iter()
            .map(|row| (row.reference, row.owner))
    }

    /// Re-walk the outgoing edges of `expression` under every owner that
    /// already reaches it, recording newly attached types and subexpressions.
    pub fn propagate_expression(&mut self, program: &TypedTrees, expression: ExpressionHandle) {
        self.propagate_expressions(program, [expression]);
    }

    /// Re-walk the outgoing edges of each expression in `expressions` under
    /// every owner that already reaches it, reusing one scratch buffer.
    pub fn propagate_expressions(
        &mut self,
        program: &TypedTrees,
        expressions: impl IntoIterator<Item = ExpressionHandle>,
    ) {
        let mut owners = Vec::new();
        let mut propagator = OperandOwnerPropagator::new(self);
        for expression in expressions {
            if !expression.is_valid() || !program.expression_table.expression_is_valid(expression) {
                continue;
            }
            let mut iter = propagator.owners.expressions.owners(expression);
            let Some(first) = iter.next() else {
                continue;
            };
            if let Some(second) = iter.next() {
                owners.clear();
                owners.push(first);
                owners.push(second);
                owners.extend(iter);
                for &owner in &owners {
                    propagator.reset(owner);
                    visit_expression_children(program, &mut propagator, expression);
                }
            } else {
                drop(iter);
                propagator.reset(first);
                visit_expression_children(program, &mut propagator, expression);
            }
        }
    }

    /// Re-walk the outgoing edges of `reference` (including any newly retained
    /// applied data view) under every owner that already reaches it.
    pub fn propagate_type_reference(
        &mut self,
        program: &TypedTrees,
        reference: TypeReferenceHandle,
    ) {
        if !reference.is_valid()
            || !program
                .type_reference_table
                .contains_type_reference(reference)
        {
            return;
        }
        let mut iter = self.types.owners(reference);
        let Some(first) = iter.next() else {
            return;
        };
        if let Some(second) = iter.next() {
            let mut owners = Vec::with_capacity(4);
            owners.push(first);
            owners.push(second);
            owners.extend(iter);
            let mut propagator = OperandOwnerPropagator::new(self);
            for owner in owners {
                propagator.reset(owner);
                visit_type_reference_children(program, &mut propagator, reference, None);
            }
        } else {
            drop(iter);
            let mut propagator = OperandOwnerPropagator::new(self);
            propagator.reset(first);
            visit_type_reference_children(program, &mut propagator, reference, None);
        }
    }

    /// Visit a newly attached type reference under `owner`.
    pub fn propagate_type_under(
        &mut self,
        program: &TypedTrees,
        owner: SymbolHandle,
        reference: TypeReferenceHandle,
    ) {
        if !owner.is_valid() || !reference.is_valid() {
            return;
        }
        let mut propagator = OperandOwnerPropagator::new(self);
        propagator.reset(owner);
        visit_type_reference(program, &mut propagator, reference);
    }

    /// Visit a newly created or updated statement under `owner`.
    pub fn propagate_statement_under(
        &mut self,
        program: &TypedTrees,
        owner: SymbolHandle,
        statement: &StatementNode,
    ) {
        if !owner.is_valid() {
            return;
        }
        let mut propagator = OperandOwnerPropagator::new(self);
        propagator.reset(owner);
        visit_statement(program, &mut propagator, statement);
    }

    /// Visit an updated proof fact under each declaration that owns it.
    pub fn propagate_proof_fact_under(
        &mut self,
        program: &TypedTrees,
        owners: impl IntoIterator<Item = SymbolHandle>,
        fact: &ProofFact,
    ) {
        let mut propagator = OperandOwnerPropagator::new(self);
        for owner in owners {
            if !owner.is_valid() {
                continue;
            }
            propagator.reset(owner);
            visit_proof_fact(program, &mut propagator, fact);
        }
    }

    /// Propagate applied data views and applied domain applications appended
    /// since `first_data_definition` and `first_domain_application`.
    pub fn propagate_new_applications(
        &mut self,
        program: &TypedTrees,
        selection: &DeclarationSelection,
        first_data_definition: usize,
        first_domain_application: usize,
    ) {
        let mut owners = Vec::new();
        let mut propagator = OperandOwnerPropagator::new(self);
        for (_, definition) in program
            .tables
            .data_definitions
            .iter_from(first_data_definition)
        {
            let Some(reference) = definition.generic_instance else {
                continue;
            };
            if !reference.is_valid()
                || !program
                    .type_reference_table
                    .contains_type_reference(reference)
            {
                continue;
            }
            let mut iter = propagator.owners.types.owners(reference);
            let Some(first) = iter.next() else {
                continue;
            };
            if let Some(second) = iter.next() {
                owners.clear();
                owners.push(first);
                owners.push(second);
                owners.extend(iter);
                for &owner in &owners {
                    propagator.reset(owner);
                    visit_type_reference_children(program, &mut propagator, reference, None);
                }
            } else {
                drop(iter);
                propagator.reset(first);
                visit_type_reference_children(program, &mut propagator, reference, None);
            }
        }
        let mut position = first_domain_application;
        while let Some(application) = program.applied_domain_applications.get(position) {
            position += 1;
            if selection.contains(application.declaration) {
                propagator.reset(application.declaration);
                visit_applied_domain_application(program, &mut propagator, application);
            }
        }
    }
}

/*
    Incremental counterpart to `TypeOccurrences { operand_owners_only: true }`.
    Both walks share the same `TypedReferences` traversal and applied-data hook,
    writing directly into one `ProgramOperandOwners` table.
*/
pub(super) struct OperandOwnerPropagator<'owners> {
    pub(super) owners: &'owners mut ProgramOperandOwners,
    pub(super) owner: SymbolHandle,
    pub(super) outer_owners: Vec<SymbolHandle>,
    pub(super) seen_mathematical_types:
        ScopedOccurrences<crate::source_state::mathematical::MathematicalType>,
}

impl<'owners> OperandOwnerPropagator<'owners> {
    pub(super) fn new(owners: &'owners mut ProgramOperandOwners) -> Self {
        Self {
            owners,
            owner: SymbolHandle::invalid(),
            outer_owners: Vec::new(),
            seen_mathematical_types: ScopedOccurrences::default(),
        }
    }

    pub(super) fn reset(&mut self, owner: SymbolHandle) {
        self.owner = owner;
        self.outer_owners.clear();
    }
}

impl Extend<SymbolHandle> for OperandOwnerPropagator<'_> {
    fn extend<Symbols: IntoIterator<Item = SymbolHandle>>(&mut self, _: Symbols) {}
}

impl TypedReferences for OperandOwnerPropagator<'_> {
    fn applied_data_members(&mut self, program: &TypedTrees, reference: TypeReferenceHandle) {
        visit_applied_data_members(program, self, reference);
    }

    fn collects_symbols(&self) -> bool {
        false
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
        self.owners.types.insert(self.owner, reference)
    }

    fn expression(&mut self, expression: ExpressionHandle) -> bool {
        self.owners.expressions.insert(self.owner, expression)
    }

    fn mathematical_type(&mut self, reference: MathematicalTypeHandle) -> bool {
        self.seen_mathematical_types.insert(self.owner, reference)
    }
}

pub(super) fn visit_applied_data_members(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    reference: TypeReferenceHandle,
) {
    if let Some(data) = program.data_application_definition(reference) {
        for field in program.data_member_fields(program.data_members(data)) {
            visit_type_reference(program, retained, field.type_reference);
        }
    }
}

/// Each lexical owner that visited an exact arena handle, in first-visit order.
/// Most slots have one owner. A flat table chains additional owners and
/// generations at the same slot without allocating a vector per slot.
pub struct ScopedOccurrences<Element> {
    // Per arena slot: one plus the index of the slot's first row; 0 is empty.
    pub(super) heads: Vec<u32>,
    pub(super) rows: Vec<ScopedOccurrenceRow<Element>>,
}

pub(super) struct ScopedOccurrenceRow<Element> {
    pub(super) owner: SymbolHandle,
    pub(super) reference: arena::Handle<Element>,
    // One plus the index of the slot's next row; 0 ends the chain.
    pub(super) next: u32,
}

impl<Element> Default for ScopedOccurrences<Element> {
    fn default() -> Self {
        Self {
            heads: Vec::new(),
            rows: Vec::new(),
        }
    }
}

impl<Element> ScopedOccurrences<Element> {
    /*
        Size the tables for a walk over `slots` arena slots. Most slots get
        one owner, so this avoids regrowing (and copying) both tables while a
        whole-program walk runs. It is only a capacity hint.
    */
    pub(super) fn with_slot_capacity(slots: usize) -> Self {
        Self {
            heads: vec![0; slots + 1],
            rows: Vec::with_capacity(slots),
        }
    }

    pub(super) fn from_heads(heads: Vec<u32>) -> Self {
        Self {
            heads,
            rows: Vec::new(),
        }
    }

    /// Clear only the `heads` slots touched by `self.rows` and return both the
    /// collected rows and the reusable zeroed `heads` buffer.
    pub(super) fn take_rows_and_clear_heads(
        mut self,
    ) -> (Vec<ScopedOccurrenceRow<Element>>, Vec<u32>) {
        for row in &self.rows {
            self.heads[row.reference.arena_index() as usize] = 0;
        }
        (self.rows, self.heads)
    }

    /// Insert each run's rows in run order, dropping repeated pairs.
    pub(super) fn replay<'rows>(
        slots: usize,
        runs: impl Iterator<Item = &'rows Vec<ScopedOccurrenceRow<Element>>>,
    ) -> Self
    where
        Element: 'rows,
    {
        let mut table = Self {
            heads: vec![0; slots + 1],
            rows: Vec::with_capacity(slots),
        };
        for rows in runs {
            for row in rows {
                table.insert(row.owner, row.reference);
            }
        }
        table
    }

    /// Record `owner` for `reference`; false when that pair was already seen.
    pub fn insert(&mut self, owner: SymbolHandle, reference: arena::Handle<Element>) -> bool {
        let slot = reference.arena_index() as usize;
        if self.heads.len() <= slot {
            self.heads.resize(slot + 1, 0);
        }
        let mut last = None;
        let mut link = self.heads[slot];
        while let Some(row) = link.checked_sub(1) {
            let row = row as usize;
            let retained = &self.rows[row];
            if retained.owner == owner && retained.reference == reference {
                return false;
            }
            last = Some(row);
            link = retained.next;
        }
        self.rows.push(ScopedOccurrenceRow {
            owner,
            reference,
            next: 0,
        });
        let appended = u32::try_from(self.rows.len()).expect("occurrence row index fits in u32");
        match last {
            Some(row) => self.rows[row].next = appended,
            None => self.heads[slot] = appended,
        }
        true
    }

    pub(super) fn owners(
        &self,
        reference: arena::Handle<Element>,
    ) -> impl Iterator<Item = SymbolHandle> + '_ {
        let mut link = self
            .heads
            .get(reference.arena_index() as usize)
            .copied()
            .unwrap_or(0);
        std::iter::from_fn(move || {
            while let Some(row) = link.checked_sub(1) {
                let retained = &self.rows[row as usize];
                link = retained.next;
                if retained.reference == reference {
                    return Some(retained.owner);
                }
            }
            None
        })
    }
}

pub fn collect_program_operand_owners(program: &TypedTrees) -> ProgramOperandOwners {
    collect_operand_owners(program, TypeOccurrences::default())
}

/// Find owners within the selected declarations of this program snapshot.
pub fn collect_selected_program_operand_owners(
    program: &TypedTrees,
    selection: DeclarationSelection,
) -> ProgramOperandOwners {
    collect_operand_owners(
        program,
        TypeOccurrences {
            selection,
            ..Default::default()
        },
    )
}

/// Collects the operands that could request source evaluation. The proof
/// calculus reads universe levels and the formula under Box or Squash. An
/// ordinary occurrence of the same handle still requires source evaluation.
pub fn collect_source_evaluation_references(program: &TypedTrees) -> ProgramReferences {
    collect_program_references_from(
        program,
        ReferenceCollector {
            skip_proof_operands: true,
            ..ReferenceCollector::default()
        },
    )
}

/// Finds owners for source-evaluation operands along the same occurrence
/// edges as `collect_source_evaluation_references`.
pub fn collect_source_evaluation_operand_owners(program: &TypedTrees) -> ProgramOperandOwners {
    collect_operand_owners(
        program,
        TypeOccurrences {
            skip_proof_operands: true,
            ..TypeOccurrences::default()
        },
    )
}

/*
    An owner query reads only the seen tables. The walk skips the occurrence
    lists and applications it would otherwise build; those hooks never change
    which operands the shared walk visits.
*/
pub(super) fn collect_operand_owners(
    program: &TypedTrees,
    mut occurrences: TypeOccurrences,
) -> ProgramOperandOwners {
    occurrences.operand_owners_only = true;
    // A continuation can select a single declaration in a large retained
    // program. Grow its tables from the operands it actually visits.
    if occurrences.selection.explicit_symbols().is_none() {
        let workers = worker_budget::current_workers();
        if workers > 1 {
            return collect_operand_owners_in_parallel(program, occurrences, workers);
        }
        occurrences.seen_types = ScopedOccurrences::with_slot_capacity(
            program.type_reference_table.type_reference_count(),
        );
        occurrences.seen_expressions =
            ScopedOccurrences::with_slot_capacity(program.expression_table.expression_count());
    }
    visit_program(program, &mut occurrences);
    ProgramOperandOwners {
        types: occurrences.seen_types,
        expressions: occurrences.seen_expressions,
    }
}

/*
    Stage 03 asks for operand owners several times per typing cohort, and each
    sequential walk covered the whole program on one core. The walk instead
    splits the program's declarations (every selected `declaration` call of
    `visit_program`, in order) into contiguous runs, walks each run on its own
    worker with fresh seen tables, and replays the runs' first-visit rows in
    run order into one table.

    The replay gives the sequential tables exactly. Each declaration sets the
    owner, and the walk below an operand depends only on that operand and the
    current owner; `seen` pruning is the only state that changes what it
    visits. A run's walk differs from the sequential one only where an earlier
    run already saw an (owner, operand) pair. The sequential walk pruned
    there, and the run walks it again, but everything under that pair was
    already recorded by the earlier run, so the replay drops it as a repeat.
    Rows the sequential walk would add keep their relative order inside a run.
*/
pub(super) fn collect_operand_owners_in_parallel(
    program: &TypedTrees,
    occurrences: TypeOccurrences,
    workers: usize,
) -> ProgramOperandOwners {
    use worker_budget::prelude::*;

    let mut counter = TypeOccurrences {
        selection: occurrences.selection.clone(),
        skip_proof_operands: occurrences.skip_proof_operands,
        operand_owners_only: true,
        unit_range: Some(0..0),
        ..TypeOccurrences::default()
    };
    let sidecars = MachineSidecarIndex::default();
    visit_program_with_sidecars(program, &mut counter, &sidecars);
    let units = counter.next_unit;
    let type_slots = program.type_reference_table.type_reference_count();
    let expression_slots = program.expression_table.expression_count();
    if units <= 1 {
        let mut walk = occurrences;
        walk.seen_types = ScopedOccurrences::with_slot_capacity(type_slots);
        walk.seen_expressions = ScopedOccurrences::with_slot_capacity(expression_slots);
        visit_program_with_sidecars(program, &mut walk, &sidecars);
        return ProgramOperandOwners {
            types: walk.seen_types,
            expressions: walk.seen_expressions,
        };
    }
    // Two runs per worker let a few heavy machines share workers. Each worker
    // thread allocates one pair of zeroed head tables via `map_init` and clears
    // only the slots touched by each run before reusing them.
    let runs = (workers * 2).min(32).min(units).max(1);
    let walked: Vec<_> = (0..runs)
        .into_par_iter()
        .with_max_len(1)
        .map_init(
            || (vec![0u32; type_slots + 1], vec![0u32; expression_slots + 1]),
            |(type_heads, expression_heads), run| {
                let start = units * run / runs;
                let end = units * (run + 1) / runs;
                let mut walk = TypeOccurrences {
                    selection: occurrences.selection.clone(),
                    skip_proof_operands: occurrences.skip_proof_operands,
                    operand_owners_only: true,
                    unit_range: Some(start..end),
                    seen_types: ScopedOccurrences::from_heads(std::mem::take(type_heads)),
                    seen_expressions: ScopedOccurrences::from_heads(std::mem::take(
                        expression_heads,
                    )),
                    ..TypeOccurrences::default()
                };
                visit_program_with_sidecars(program, &mut walk, &sidecars);
                let (type_rows, cleared_types) = walk.seen_types.take_rows_and_clear_heads();
                let (expression_rows, cleared_expressions) =
                    walk.seen_expressions.take_rows_and_clear_heads();
                *type_heads = cleared_types;
                *expression_heads = cleared_expressions;
                (type_rows, expression_rows)
            },
        )
        .collect();
    let (types, expressions) = worker_budget::join(
        || ScopedOccurrences::replay(type_slots, walked.iter().map(|(types, _)| types)),
        || ScopedOccurrences::replay(expression_slots, walked.iter().map(|(_, rows)| rows)),
    );
    ProgramOperandOwners { types, expressions }
}
