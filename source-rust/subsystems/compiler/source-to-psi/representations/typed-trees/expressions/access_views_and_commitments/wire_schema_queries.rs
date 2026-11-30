use crate::source_state::TypedTrees;
use crate::source_state::wire;
use arena::HandleSpan;

impl TypedTrees {
    crate::source_state::typed_tree_table! {
        wire_schemas => wire_schemas(wire::WireSchema) [push_wire_schema];
    }

    pub fn append_wire_members(
        &mut self,
        members: Vec<wire::WireMember>,
    ) -> HandleSpan<wire::WireMember> {
        self.tables.wire_members.insert_many(members)
    }

    pub fn wire_members(
        &self,
        span: HandleSpan<wire::WireMember>,
    ) -> arena::RootRows<'_, wire::WireMember> {
        self.tables.wire_members.span_or_empty(span)
    }
}
