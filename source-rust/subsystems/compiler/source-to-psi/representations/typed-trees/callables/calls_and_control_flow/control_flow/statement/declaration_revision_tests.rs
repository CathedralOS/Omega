use super::{StatementNode, StatementTable};

#[test]
fn declaration_revision_tracks_records_not_operand_lists() {
    let mut table = StatementTable::new();
    let statement = table.insert(StatementNode::default());
    let original = table.declaration_revision();
    table.insert_expression_handles([Default::default()]);
    assert_eq!(table.declaration_revision(), original);
    let copy = table.clone();
    *table.statement_mut(statement) = StatementNode::default();
    assert_ne!(table.declaration_revision(), original);
    assert_eq!(copy.declaration_revision(), original);
}
