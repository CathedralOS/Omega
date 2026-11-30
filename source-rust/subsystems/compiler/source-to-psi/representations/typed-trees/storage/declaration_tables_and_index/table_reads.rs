use crate::source_state::expression::StaticMachineArgument;
use crate::source_state::static_applications::{
    StaticMachineApplication, StaticMachineApplicationHandle, StaticMachineBinding,
    StaticMachineLifetimeBinding,
};
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use arena::HandleSpan;

impl crate::source_state::TypedTreeTables {
    pub(crate) fn type_reference_handles(
        &self,
        span: HandleSpan<TypeReferenceHandle>,
    ) -> &[TypeReferenceHandle] {
        self.type_reference_table.type_reference_handles(span)
    }

    pub(crate) fn type_reference_node(&self, handle: TypeReferenceHandle) -> &TypeReferenceNode {
        self.type_reference_table.type_reference(handle)
    }

    pub fn contains_type_reference(&self, handle: TypeReferenceHandle) -> bool {
        self.type_reference_table.contains_type_reference(handle)
    }

    pub(crate) fn static_machine_application(
        &self,
        application: StaticMachineApplicationHandle,
    ) -> &StaticMachineApplication {
        self.expression_table
            .static_machine_application(application)
    }

    pub(crate) fn static_machine_application_arguments(
        &self,
        application: StaticMachineApplicationHandle,
    ) -> &[StaticMachineArgument] {
        self.expression_table
            .static_machine_application_arguments(application)
    }

    pub(crate) fn static_machine_application_bindings(
        &self,
        application: StaticMachineApplicationHandle,
    ) -> &[StaticMachineBinding] {
        self.expression_table
            .static_machine_application_bindings(application)
    }

    pub(crate) fn static_machine_application_lifetimes(
        &self,
        application: StaticMachineApplicationHandle,
    ) -> &[StaticMachineLifetimeBinding] {
        self.expression_table
            .static_machine_application_lifetimes(application)
    }
}
