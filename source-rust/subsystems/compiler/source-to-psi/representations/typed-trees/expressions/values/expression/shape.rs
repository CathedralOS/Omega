use crate::source_state::expression::TableCallExpression;

impl TableCallExpression {
    pub fn selects_only_nominal_route(&self) -> bool {
        self.runtime_call.is_none()
            && self.static_requirement_dispatch.is_none()
            && self.quotient_operation.is_none()
            && self.private_layout_operation.is_none()
            && self.installed_interrupt_operation.is_none()
            && self.layout_query.is_none()
            && self.native_code_layout.is_none()
    }

    pub fn carries_only_positional_arguments(&self) -> bool {
        self.machine_arguments.is_empty() && self.evidence_arguments.is_empty()
    }

    pub fn is_ordinary_positional_call(&self) -> bool {
        !self.receiver.is_valid()
            && !self.static_machine_parameter.is_valid()
            && self.selects_only_nominal_route()
            && self.carries_only_positional_arguments()
    }
}
