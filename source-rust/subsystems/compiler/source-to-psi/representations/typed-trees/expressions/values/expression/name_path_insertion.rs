use crate::source_state::values::expression::{
    ExpressionHandle, ExpressionNode, ExpressionTable, NamePath, TableNamePath,
};
use arena::HandleSpan;

impl ExpressionTable {
    /// Stores `path` as a name node, keeping its resolved symbols and
    /// the reserved `result` owner it denotes.
    pub fn insert_name_path(&mut self, path: &NamePath) -> ExpressionHandle {
        let mut members = HandleSpan::empty();
        for member in path.members() {
            self.name_path_members
                .append_to_span(&mut members, member.clone());
        }
        let mut member_symbols = HandleSpan::empty();
        for member_symbol in path.member_symbols() {
            self.name_path_member_symbols
                .append_to_span(&mut member_symbols, *member_symbol);
        }
        self.insert(ExpressionNode::Name(TableNamePath {
            members,
            member_symbols,
            head_symbol: path.head_symbol(),
            symbol: path.symbol(),
            static_application: arena::Handle::invalid(),
            reserved_result_of: path.reserved_result_of(),
        }))
    }
}
