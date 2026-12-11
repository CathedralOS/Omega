use crate::source_state::values::expression::{
    ExpressionHandle, ExpressionNode, ExpressionTable, NamePath, TableNamePath,
};
use arena::HandleSpan;

impl ExpressionTable {
    /// Stores `path` as a name node, keeping its resolved symbols and
    /// the reserved `result` owner it denotes.
    pub fn insert_name_path(&mut self, path: &NamePath) -> ExpressionHandle {
        let members = if path.members().is_empty() {
            HandleSpan::empty()
        } else {
            self.name_path_members
                .insert_many(path.members().iter().cloned())
        };
        let member_symbols = if path.member_symbols().is_empty() {
            HandleSpan::empty()
        } else {
            self.name_path_member_symbols
                .insert_many(path.member_symbols().iter().copied())
        };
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
