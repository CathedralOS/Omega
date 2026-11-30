impl crate::source_state::TypedTrees {
    pub fn saved_value_source(
        &self,
        saved: &crate::source_state::expression::TableSavedSubject,
    ) -> Option<crate::source_state::expression::ExpressionHandle> {
        use crate::source_state::expression::ValueCaptureOwner;
        let table = &self.expression_table;
        if !table.contains_value_capture(saved.capture) {
            return None;
        }
        let capture = table.value_capture(saved.capture);
        let source = match capture.owner {
            ValueCaptureOwner::Match => return table.saved_subject_source(saved),
            ValueCaptureOwner::ExpressionArgument { call, position } => {
                if !table.expression_is_valid(call) {
                    return None;
                }
                let call = table.call_node(call)?;
                *table
                    .expression_handles(call.arguments)
                    .get(position as usize)?
            }
            ValueCaptureOwner::StatementArgument { call, position } => {
                if !self.statement_table.statement_is_valid(call) {
                    return None;
                }
                let call = self.statement_table.statement(call).as_call()?;
                *self
                    .statement_table
                    .expression_handles(call.arguments)
                    .get(position as usize)?
            }
        };
        (!saved.pattern_head.is_valid()
            && source == capture.subject
            && table.expression_is_valid(source))
        .then_some(source)
    }
}
