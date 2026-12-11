/*
We narrow a typed program to the declarations of its selected sources
(`project_source_declarations`).
*/

/*
A compilation types the toolchain's bundled sources once and then compiles many
programs against them. Each program keeps the declarations written in its own
selected sources, plus the declarations the compiler derived for them (generic
instances, specializations, generated declarations). A declaration of another
source leaves the program instead of travelling on unjudged. The projection
reads references only: it decides nothing about whether a kept declaration is
correct, and it removes every side table row whose owner left.
*/

use crate::source_state::references::{
    DeclarationSelection, collect_program_references, collect_selected_program_references,
};
use crate::source_state::{AuthoredDeclarationSelectionOccurrenceId, TypedTrees};
use symbols::SymbolHandle;

/// Symbols of one symbol table, stored by table slot. A slot remembers the
/// handle generation it was entered with, so a handle of another generation is
/// never mistaken for a member.
#[derive(Default)]
struct SymbolMembership {
    // `generation + 1` of the member in each slot; zero is an empty slot.
    generations: Vec<u32>,
    count: usize,
}

impl SymbolMembership {
    fn with_capacity(slots: usize) -> Self {
        Self {
            generations: vec![0; slots],
            count: 0,
        }
    }

    fn from_symbols(symbols: impl IntoIterator<Item = SymbolHandle>) -> Self {
        let mut membership = Self::default();
        for symbol in symbols {
            membership.insert(symbol);
        }
        membership
    }

    fn contains(&self, symbol: SymbolHandle) -> bool {
        symbol.is_valid()
            && self
                .generations
                .get(symbol.arena_index() as usize)
                .is_some_and(|generation| *generation == symbol.generation().wrapping_add(1))
    }

    fn insert(&mut self, symbol: SymbolHandle) {
        if !symbol.is_valid() {
            return;
        }
        let slot = symbol.arena_index() as usize;
        let encoded = symbol.generation().wrapping_add(1);
        if self.generations.len() <= slot {
            self.generations.resize(slot + 1, 0);
        }
        let existing = self.generations[slot];
        if existing == encoded {
            return;
        }
        if existing == 0 {
            self.count += 1;
        }
        self.generations[slot] = encoded;
    }

    fn len(&self) -> usize {
        self.count
    }

    fn is_empty(&self) -> bool {
        self.count == 0
    }

    fn clear(&mut self) {
        if self.count != 0 {
            self.generations.fill(0);
            self.count = 0;
        }
    }
}

/// Keep the declarations written in `sources`' selected files.
///
/// A declaration the compiler derived (a generic instance, a specialization or
/// a generated declaration) has no source of its own to be selected by, so it
/// stays only when a kept declaration refers to it. The methods generated for
/// an instantiated data type stay with that type. An authored declaration of
/// an unselected source leaves even when a kept declaration refers to it; the
/// caller decides what a program that still names one means (source
/// activation rejects that selection).
///
/// The projection consumes `program` and narrows it in place. A caller that
/// owns the only copy (a selected-source continuation after its bodies were
/// typed) therefore pays for no second copy of the typed storage; a caller
/// that must keep the unnarrowed program clones it first.
pub fn project_source_declarations(
    program: TypedTrees,
    sources: &crate::source_inputs::SourceMap,
) -> TypedTrees {
    let symbol_slots = program.symbols.symbols().nodes().len() + 1;
    let mut instances = SymbolMembership::with_capacity(symbol_slots);
    for data in program.data_definitions() {
        if data.generic_instance.is_some() {
            instances.insert(data.symbol);
        }
    }
    let mut generated_methods = Vec::new();
    for machine in program.machines() {
        if machine.generic_data_template.is_valid() {
            instances.insert(machine.symbol);
            generated_methods.push((machine.attached_data_symbol, machine.symbol));
        }
    }
    for specialization in &program.machine_specializations {
        instances.insert(specialization.instance);
    }
    let derived = |mut symbol: SymbolHandle| {
        while symbol.is_valid() {
            let declaration = program.symbols.get(symbol);
            if instances.contains(symbol) || declaration.generated_from.is_valid() {
                return true;
            }
            symbol = declaration.parent;
        }
        false
    };
    // The projection never changes the symbol table, so whether a symbol is a
    // selected root or an admitted reference is decided once, before the
    // program is narrowed in place.
    let mut selected_roots = SymbolMembership::with_capacity(symbol_slots);
    let mut admitted_references = SymbolMembership::with_capacity(symbol_slots);
    for (symbol, _) in program.symbols.symbols().nodes().iter() {
        let span = program.symbols.symbol_provenance_source_span(symbol);
        let is_derived = derived(symbol);
        if !is_derived && span.is_none_or(|span| sources.source_is_selected(span.source_id)) {
            selected_roots.insert(symbol);
        }
        if is_derived || span.is_none() {
            admitted_references.insert(symbol);
        }
    }
    // An authored selection written in a source that left, and that no kept
    // declaration reaches, is not this program's to check.
    let departed_selections = program
        .authored_declaration_selections()
        .iter()
        .filter_map(|selection| {
            let span = selection.source_span();
            (span.span.start != span.span.end && !sources.source_is_selected(span.source_id))
                .then_some(selection.occurrence_id())
        })
        .collect::<Vec<_>>();
    // An invalid handle has no provenance, so it counts as both a selected root
    // and an admitted reference.
    let mut program = project_declarations(
        program,
        |symbol| !symbol.is_valid() || selected_roots.contains(symbol),
        |symbol| !symbol.is_valid() || admitted_references.contains(symbol),
        &generated_methods,
    );
    let references = collect_program_references(&program);
    let mut excluded =
        std::mem::take(&mut program.excluded_authored_selection_occurrences).into_occurrences();
    excluded.extend(departed_selections.into_iter().filter(|occurrence| {
        !references
            .authored_selection_occurrences
            .contains(occurrence)
    }));
    excluded.sort_unstable();
    excluded.dedup();
    let is_excluded = |occurrence: &AuthoredDeclarationSelectionOccurrenceId| {
        excluded.binary_search(occurrence).is_ok()
    };
    program
        .expression_table
        .retain_expression_roots(|expressions, handle| {
            references.expressions.contains(&handle)
                || expressions
                    .authored_selection_occurrences(handle)
                    .any(|occurrence| !is_excluded(&occurrence))
        });
    program.excluded_authored_selection_occurrences = excluded.into();
    program
}

/// Keep the declarations `selected_root` names and whatever they refer to.
///
/// A referenced declaration joins only when `retain_reference` admits it, and
/// then its enclosing declarations join with it. Each `(owner, declaration)`
/// pair in `declaration_children` keeps the declaration once its owner is
/// kept. A constant whose evaluation entry is kept stays with that entry.
/// Side tables lose the rows owned by a removed declaration.
///
/// The declaration tables only grow while the kept set is found: projected
/// roots are appended as new rows and the original roots keep naming the
/// original rows. Restoring the original roots therefore shows the program as
/// it was before projection until the side tables are narrowed, which happens
/// only once the kept set is final.
fn project_declarations(
    mut program: TypedTrees,
    selected_root: impl Fn(SymbolHandle) -> bool,
    retain_reference: impl Fn(SymbolHandle) -> bool,
    declaration_children: &[(SymbolHandle, SymbolHandle)],
) -> TypedTrees {
    program.identity = Default::default();
    let original_roots = program.roots.clone();
    let mut projected_roots = original_roots.clone();

    let symbol_slots = program.symbols.symbols().nodes().len() + 1;
    let mut synthesized = SymbolMembership::with_capacity(symbol_slots);
    let mut removed_declarations = SymbolMembership::with_capacity(symbol_slots);
    loop {
        let selected = |symbol| selected_root(symbol) || synthesized.contains(symbol);
        removed_declarations.clear();
        macro_rules! project_roots {
            ($field:ident, $table:ident) => {{
                let declarations = program.tables.$table.span_or_empty(original_roots.$field);
                for declaration in declarations {
                    if !selected(declaration.symbol) {
                        removed_declarations.insert(declaration.symbol);
                    }
                }
                projected_roots.$field = program
                    .tables
                    .$table
                    .project(original_roots.$field, |declaration| {
                        selected(declaration.symbol)
                    });
            }};
        }
        project_roots!(const_declarations, const_declarations);
        project_roots!(data_definitions, data_definitions);
        project_roots!(type_aliases, type_aliases);
        project_roots!(domain_definitions, domain_definitions);
        project_roots!(measures, measures);
        project_roots!(operators, operators);
        project_roots!(machine_token_bindings, operators);
        project_roots!(propositions, propositions);
        project_roots!(mathematical_definitions, mathematical_definitions);
        project_roots!(traits, traits);
        project_roots!(conformances, conformances);
        project_roots!(wire_schemas, wire_schemas);
        projected_roots.machines = program
            .tables
            .machines
            .project(original_roots.machines, |machine| selected(machine.symbol));

        let original = std::mem::replace(&mut program.roots, projected_roots.clone());
        let selection = DeclarationSelection::from_program(&program);
        program.roots = original;
        let references = collect_selected_program_references(&program, &selection);
        let before = synthesized.len();
        for mut symbol in references.symbols {
            while symbol.is_valid() && retain_reference(symbol) {
                synthesized.insert(symbol);
                symbol = program.symbols.get(symbol).parent;
            }
        }
        for symbol in references.descriptor_symbols {
            if symbol.is_valid()
                && program.symbols.get(symbol).kind == symbols::SymbolKind::TypeAlias
            {
                synthesized.insert(symbol);
            }
        }
        for &(owner, child) in declaration_children {
            if selected_root(owner) || synthesized.contains(owner) {
                synthesized.insert(child);
            }
        }
        for declaration in program.const_declarations() {
            if !program
                .tables
                .machines
                .is_valid(declaration.evaluation_entry)
            {
                continue;
            }
            let entry = program
                .tables
                .machines
                .get(declaration.evaluation_entry)
                .symbol;
            if selected_root(entry) || synthesized.contains(entry) {
                synthesized.insert(declaration.symbol);
            }
        }
        if synthesized.len() == before {
            break;
        }
    }
    // Read the unnarrowed program before its side tables lose any row.
    let original_references = collect_program_references(&program);
    let original_machines = program
        .machines()
        .iter()
        .map(|machine| machine.symbol)
        .collect::<Vec<_>>();
    program.roots = projected_roots;

    let retained =
        SymbolMembership::from_symbols(program.machines().iter().map(|machine| machine.symbol));
    let removed = SymbolMembership::from_symbols(
        original_machines
            .iter()
            .copied()
            .filter(|symbol| !retained.contains(*symbol)),
    );
    for &machine in &original_machines {
        if removed.contains(machine) {
            removed_declarations.insert(machine);
        }
    }
    remove_machine_rows(&mut program, &removed);
    remove_declaration_rows(&mut program, &removed_declarations);

    let selected_references = collect_program_references(&program);
    let mut excluded =
        std::mem::take(&mut program.excluded_authored_selection_occurrences).into_occurrences();
    let selected_occurrences = &selected_references.authored_selection_occurrences;
    excluded.retain(|occurrence| selected_occurrences.binary_search(occurrence).is_err());
    excluded.extend(
        original_references
            .authored_selection_occurrences
            .iter()
            .copied()
            .filter(|occurrence| selected_occurrences.binary_search(occurrence).is_err()),
    );
    excluded.sort_unstable();
    excluded.dedup();
    let is_excluded = |occurrence: &AuthoredDeclarationSelectionOccurrenceId| {
        excluded.binary_search(occurrence).is_ok()
    };
    // An expression no declaration owns can still carry an authored selection
    // that must be checked; it stays unless that selection was excluded.
    program
        .expression_table
        .retain_expression_roots(|expressions, handle| {
            selected_references.expressions.contains(&handle)
                || (!original_references.expressions.contains(&handle)
                    && expressions
                        .authored_selection_occurrences(handle)
                        .any(|occurrence| !is_excluded(&occurrence)))
        });
    program.excluded_authored_selection_occurrences = excluded.into();
    program
}

/// Drop the rows that describe a removed machine.
fn remove_machine_rows(program: &mut TypedTrees, removed: &SymbolMembership) {
    if removed.is_empty() {
        return;
    }
    program
        .machine_specializations
        .retain(|row| !removed.contains(row.instance));
    if program
        .tables
        .designated_static_type_arguments
        .iter()
        .any(|(_, row)| removed.contains(row.owner))
    {
        let designated = program
            .tables
            .designated_static_type_arguments
            .iter()
            .filter(|(_, row)| !removed.contains(row.owner))
            .map(|(_, row)| row.clone())
            .collect::<Vec<_>>();
        let mut arguments = arena::Arena::default();
        arguments.insert_many(designated);
        program.tables.designated_static_type_arguments = arguments.into();
    }
    if program
        .captured_machine_applications
        .iter()
        .any(|(_, row)| {
            row.declarations
                .iter()
                .any(|body| removed.contains(body.instance))
        })
    {
        let captures = program
            .captured_machine_applications
            .iter()
            .filter_map(|(_, row)| {
                let mut row = row.clone();
                row.declarations
                    .retain(|body| !removed.contains(body.instance));
                (!row.declarations.is_empty()).then_some(row)
            })
            .collect::<Vec<_>>();
        let mut applications = arena::Arena::default();
        applications.insert_many(captures);
        program.captured_machine_applications = applications.into();
    }
    program
        .authored_service_reach_rows
        .retain(|row| !removed.contains(row.owner));
    program
        .evidence_forwardings
        .retain(|row| !removed.contains(row.machine_symbol));
    program
        .proof_output_calls
        .retain(|row| !removed.contains(row.machine_symbol));
    program
        .ranking_expression_custody
        .retain(|row| !removed.contains(row.machine));
}

/// Drop the rows owned by a removed declaration or by anything declared
/// inside one.
fn remove_declaration_rows(program: &mut TypedTrees, removed: &SymbolMembership) {
    let symbols = &program.symbols;
    let owner_removed = |mut symbol: SymbolHandle| {
        if removed.is_empty() {
            return false;
        }
        while symbol.is_valid() {
            if removed.contains(symbol) {
                return true;
            }
            symbol = symbols.get(symbol).parent;
        }
        false
    };
    if !removed.is_empty() {
        program
            .deferred_refusals
            .retain(|row| !owner_removed(row.declaration));
        program
            .plan_laid_layouts
            .retain(|row| !owner_removed(row.data_symbol));
        program
            .access_view_plans
            .retain(|row| !owner_removed(row.data_symbol));
    }
    let keep_lifecycle_plan = |row: &crate::source_state::AccessLifecyclePlan| match row {
        crate::source_state::AccessLifecyclePlan::Absent => false,
        crate::source_state::AccessLifecyclePlan::Evaluated { callable, .. } => {
            !owner_removed(*callable)
                && !program
                    .closed_requirement_application(*callable)
                    .is_some_and(|application| {
                        owner_removed(application.declaring_trait)
                            || owner_removed(application.template)
                    })
                && !program
                    .machine_specialization(*callable)
                    .is_some_and(|application| owner_removed(application.template))
        }
    };
    if program
        .access_lifecycle_plans
        .iter()
        .any(|(_, row)| !keep_lifecycle_plan(row))
    {
        let lifecycle_plans = program
            .access_lifecycle_plans
            .iter()
            .filter(|(_, row)| keep_lifecycle_plan(row))
            .map(|(_, row)| row.clone())
            .collect::<Vec<_>>();
        let mut lifecycle_catalog = arena::Arena::default();
        lifecycle_catalog.insert_many(lifecycle_plans);
        program.access_lifecycle_plans = lifecycle_catalog.into();
    }
    if !removed.is_empty() {
        program
            .authored_service_reach_rows
            .retain(|row| !owner_removed(row.owner));
        // A retained Product selection leaves only when its owner, the machine
        // application that supplied it and the declaration it names were all
        // removed; otherwise it must still be checked.
        let keep_product =
            |handle: arena::Handle<crate::source_state::ProductOperandApplication>| {
                if !program.product_operand_applications.is_valid(handle) {
                    return true;
                }
                let application = program.product_operand_applications.get(handle);
                let source_owner = if application.supplying_application.is_valid() {
                    program
                        .expression_table
                        .static_machine_application(application.supplying_application)
                        .lexical_owner
                } else {
                    SymbolHandle::invalid()
                };
                !(owner_removed(application.owner)
                    && owner_removed(source_owner)
                    && owner_removed(symbols.authored_origin(application.declaration)))
            };
        let retained_products = program
            .retained_product_application_handles
            .span_or_empty(program.roots.retained_product_applications);
        if retained_products
            .iter()
            .any(|&handle| !keep_product(handle))
        {
            let products = retained_products
                .iter()
                .copied()
                .filter(|&handle| keep_product(handle))
                .collect::<Vec<_>>();
            program.roots.retained_product_applications = program
                .tables
                .retained_product_application_handles
                .insert_many(products);
        }
        program.remove_trait_declaration_applications(|declaration| removed.contains(declaration));
        program.retain_live_trait_implementation_applications(|symbol| removed.contains(symbol));
    }
    program.retain_live_trait_callable_applications();
}
