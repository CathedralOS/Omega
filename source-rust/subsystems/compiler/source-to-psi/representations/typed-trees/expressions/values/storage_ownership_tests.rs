use super::retains_input_rows;
use crate::source_state::expression::{ExpressionNode, ExpressionTable};
use crate::source_state::statement::{StatementNode, StatementTable};
use crate::source_state::types::TypeReferenceHandle;
use language_core::PatternComponent;
use source_text::{SourceId, SourceSpan, Span};

#[test]
fn trait_conformance_forks_share_rows_and_only_detach_the_changed_record() {
    use crate::source_state::machine::TraitConformance;
    let mut original = crate::source_state::TypedTrees::default();
    let rows = original.machine_trait_conformances.insert_many([
        TraitConformance {
            trait_lifetime_arguments: vec![1, 2],
            ..Default::default()
        },
        TraitConformance {
            trait_lifetime_arguments: vec![3],
            ..Default::default()
        },
    ]);
    let machine = crate::source_state::machine::Machine {
        satisfies: rows,
        ..Default::default()
    };
    let mut child = original.clone();
    for ordinal in 0..2 {
        assert!(std::ptr::eq(
            original.machine_trait_conformances(&machine).at(ordinal),
            child.machine_trait_conformances(&machine).at(ordinal)
        ));
    }
    let appended = child
        .machine_trait_conformances
        .append(TraitConformance::default());
    assert!(!original.machine_trait_conformances.is_valid(appended));
    assert!(std::ptr::eq(
        original.machine_trait_conformances(&machine).at(0),
        child.machine_trait_conformances(&machine).at(0)
    ));
    child
        .machine_trait_conformances
        .get_mut(rows.start())
        .trait_lifetime_arguments
        .push(7);
    assert_eq!(
        original.machine_trait_conformances(&machine)[0].trait_lifetime_arguments,
        [1, 2]
    );
    assert!(std::ptr::eq(
        original.machine_trait_conformances(&machine).at(1),
        child.machine_trait_conformances(&machine).at(1)
    ));
    let limits = record_storage::RecordLimits::default();
    let bytes = record_storage::encode(&child, limits).unwrap();
    let decoded: crate::source_state::TypedTrees = record_storage::decode(&bytes, limits).unwrap();
    assert_eq!(decoded, child);
    let stale =
        arena::Handle::from_parts(rows.start().arena_index(), rows.start().generation() + 1);
    assert!(!decoded.machine_trait_conformances.is_valid(stale));
}

#[test]
fn input_row_merge_keeps_active_slots_generations_and_value_comparisons() {
    let mut original = arena::RetainedArena::new();
    let first = original.append(1u32);
    let second = original.append(2);
    let mut source = original.clone();
    source.free(first);
    assert!(retains_input_rows(&original, &source, |_, a, b| a == b));
    let mut missing = original.clone();
    missing.free(second);
    assert!(!retains_input_rows(&missing, &source, |_, a, b| a == b));

    // An empty directory has no element encoding. Use a normal Arena
    // record to vary its generation without adding a production constructor.
    #[derive(record_storage::Record)]
    struct AppendedRows {
        pages: Vec<u8>,
        appended: std::sync::Arc<arena::Arena<u32>>,
        start: usize,
    }
    let mut other = arena::Arena::with_generation(9);
    other.insert_many([1u32, 2]);
    let limits = record_storage::RecordLimits::default();
    let bytes = record_storage::encode(
        &AppendedRows {
            pages: Vec::new(),
            appended: std::sync::Arc::new(other),
            start: 0,
        },
        limits,
    )
    .unwrap();
    let other: arena::RetainedArena<u32> = record_storage::decode(&bytes, limits).unwrap();
    assert!(!retains_input_rows(&other, &original, |_, a, b| a == b));

    let mut non_reflexive = arena::RetainedArena::new();
    non_reflexive.append(f64::NAN);
    assert!(!retains_input_rows(
        &non_reflexive,
        &non_reflexive,
        |_, a, b| a == b
    ));
}

/*
    A callable application copies a template expression and then reads only
    the copy's rows. Reading from the copy's first slot must name exactly
    the rows a filter over the whole table would, in the same order, even
    after unowned roots were dropped below that slot.
*/
#[test]
fn rows_from_a_copys_first_slot_match_a_whole_table_filter() {
    use crate::source_state::expression::{BinaryOperator, TableBinaryExpression};
    let mut table = ExpressionTable::default();
    let mut leaves = Vec::new();
    for value in 0..12 {
        leaves.push(table.insert(ExpressionNode::Boolean(value % 2 == 0)));
    }
    let template = table.insert(ExpressionNode::Binary(TableBinaryExpression {
        left: leaves[3],
        operator: BinaryOperator::Equal,
        right: leaves[8],
        policy: numerics::arithmetic::ArithmeticDomain::Exact,
        policy_operands: None,
        negation: false,
    }));
    let dropped = leaves[5];
    table.retain_expression_roots(|_, handle| handle != dropped);
    let first = table.expression_count() + 1;
    let copied = table.insert_copy(template);
    let scanned = table
        .iter_expressions()
        .filter(|(handle, _)| handle.arena_index() as usize >= first)
        .map(|(handle, _)| handle)
        .collect::<Vec<_>>();
    let from_first = table
        .iter_expressions_from(first)
        .map(|(handle, _)| handle)
        .collect::<Vec<_>>();
    assert_eq!(from_first, scanned);
    assert!(from_first.contains(&copied));
    assert!(from_first.len() >= 3, "the copy has its own operand rows");
    assert!(
        from_first
            .iter()
            .all(|handle| !leaves.contains(handle) && *handle != template)
    );
}

#[test]
fn declaration_output_keeps_untouched_body_pages_shared() {
    let mut source = crate::source_state::TypedTreeTables::default();
    source.begin_declaration_output();
    let first = source
        .expression_table
        .insert(ExpressionNode::Boolean(true));
    let first_statement = source
        .statement_table
        .insert(StatementNode::Expression(first));
    let revision = source.statement_table.declaration_revision();
    source.begin_declaration_output();
    assert_eq!(source.statement_table.declaration_revision(), revision);
    let second = source
        .expression_table
        .insert(ExpressionNode::Boolean(false));
    let second_statement = source
        .statement_table
        .insert(StatementNode::Expression(second));
    let mut selected = source.clone();
    *selected.expression_table.expression_mut(first) = ExpressionNode::Boolean(false);
    *selected.statement_table.statement_mut(first_statement) = StatementNode::Expression(second);
    assert_eq!(
        source.expression_table.expression(first),
        &ExpressionNode::Boolean(true)
    );
    assert!(std::ptr::eq(
        source.expression_table.expression(second),
        selected.expression_table.expression(second)
    ));
    assert!(std::ptr::eq(
        source.statement_table.statement(second_statement),
        selected.statement_table.statement(second_statement)
    ));
    assert_eq!(
        selected
            .expression_table
            .iter_expressions_from(second.arena_index() as usize)
            .map(|(handle, _)| handle)
            .collect::<Vec<_>>(),
        [second]
    );
    let limits = record_storage::RecordLimits::default();
    let bytes = record_storage::encode(&selected, limits).unwrap();
    let decoded: crate::source_state::TypedTreeTables =
        record_storage::decode(&bytes, limits).unwrap();
    assert_eq!(selected, decoded);
}

#[test]
fn body_tables_share_retained_rows_and_keep_metadata_with_their_handles() {
    let mut source = ExpressionTable::new();
    let old = source.insert(ExpressionNode::default());
    let span = SourceSpan::new(SourceId(7), Span::new(1, 2));
    source.set_source_span(old, span);
    source.set_pattern_component(old, PatternComponent::Case);
    let mut selected = source.clone();
    let added = selected.insert(ExpressionNode::default());
    assert_eq!(added.arena_index(), old.arena_index() + 1);
    assert!(std::ptr::eq(
        source.expression(old),
        selected.expression(old)
    ));
    assert_eq!(selected.source_span(old), span);
    assert_eq!(
        selected.direct_pattern_component(old),
        Some(PatternComponent::Case)
    );
    selected.set_pattern_component(old, PatternComponent::Fields);
    assert_eq!(
        source.direct_pattern_component(old),
        Some(PatternComponent::Case)
    );
    let limits = record_storage::RecordLimits::default();
    let bytes = record_storage::encode(&selected, limits).unwrap();
    let decoded: ExpressionTable = record_storage::decode(&bytes, limits).unwrap();
    assert_eq!(decoded, selected);

    let mut statements = StatementTable::new();
    let old = statements.insert(StatementNode::default());
    let original_revision = statements.declaration_revision();
    let mut selected = statements.clone();
    let added = selected.insert(StatementNode::default());
    assert_eq!(added.arena_index(), old.arena_index() + 1);
    assert!(std::ptr::eq(
        statements.statement(old),
        selected.statement(old)
    ));
    assert_eq!(statements.declaration_revision(), original_revision);
    assert_eq!(statements.statement_count(), 1);
}

#[test]
fn source_storage_guard_preserves_initialized_type_attachment_prefixes() {
    let mut source = ExpressionTable::new();
    let first = source.insert(ExpressionNode::default());
    let second = source.insert(ExpressionNode::default());
    let original_type = TypeReferenceHandle::from_arena_index(7);
    let other_type = TypeReferenceHandle::from_arena_index(8);
    let mut selected = source.clone();
    selected.set_constructed_value_type_reference(first, original_type);
    selected.set_construction_required_type_reference(first, original_type);
    assert!(selected.retains_input_storage(&source));

    source.set_constructed_value_type_reference(second, original_type);
    source.set_construction_required_type_reference(second, original_type);
    let mut selected = source.clone();
    selected.set_constructed_value_type_reference(first, original_type);
    assert!(!selected.retains_input_storage(&source));
    let mut selected = source.clone();
    selected.set_construction_required_type_reference(first, original_type);
    assert!(!selected.retains_input_storage(&source));
    let mut selected = source.clone();
    selected.set_constructed_value_type_reference(second, other_type);
    assert!(!selected.retains_input_storage(&source));
    let mut selected = source.clone();
    *selected.expression_mut(first) = ExpressionNode::Boolean(true);
    assert!(!selected.retains_input_storage(&source));

    let mut selected = source.clone();
    selected.set_source_span(first, SourceSpan::new(SourceId(2), Span::new(3, 4)));
    assert!(!selected.retains_input_storage(&source));
}

#[test]
fn clearing_expression_storage_drops_metadata_from_reused_slots() {
    let mut table = ExpressionTable::new();
    let old = table.insert(ExpressionNode::default());
    table.set_pattern_component(old, PatternComponent::Case);
    table.clear();
    let new = table.insert(ExpressionNode::default());
    assert_eq!(new.arena_index(), old.arena_index());
    assert_eq!(
        table.direct_pattern_component(new),
        Some(PatternComponent::Fields)
    );
}
