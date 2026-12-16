use super::*;

#[test]
fn member_selection_keeps_its_role_through_copy_remap_and_records() {
    let old = SymbolHandle::from_arena_index(7);
    let new = SymbolHandle::from_arena_index(9);
    for (selected, rebound) in [
        (MemberSelection::Field(old), MemberSelection::Field(new)),
        (
            MemberSelection::CollectionMeasure(CollectionMeasure::Length),
            MemberSelection::CollectionMeasure(CollectionMeasure::Length),
        ),
        (MemberSelection::Unresolved, MemberSelection::Unresolved),
    ] {
        let bytes = record_storage::encode(&selected, Default::default()).unwrap();
        let decoded: MemberSelection = record_storage::decode(&bytes, Default::default()).unwrap();
        assert_eq!(decoded, selected);
        let mut source = ExpressionTable::default();
        let receiver = source.insert(ExpressionNode::Boolean(false));
        let member = source.insert(ExpressionNode::Member(TableMemberExpression {
            receiver,
            selection: decoded,
            member: Identifier::generated(CollectionMeasure::Length.authored_spelling()),
            case_variant: None,
        }));
        let own_copy = source.insert_copy(member);
        assert_eq!(source.member_node(own_copy).unwrap().selection, selected);
        let mut target = ExpressionTable::default();
        let copied = target.copy_from(&source, member);
        target.remap_symbols_in(copied, &vec![(old, new)]);
        assert_eq!(target.member_node(copied).unwrap().selection, rebound);
    }
}
