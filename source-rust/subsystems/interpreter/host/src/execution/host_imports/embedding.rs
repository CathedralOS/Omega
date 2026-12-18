// Exposes `HostContext` binding, component preparation, and output capture
// helpers for embedders driving an explicitly instantiated Psi program.
use super::{
    BoundaryMachineId, HostContext, TerminalRuntimeError, TerminalRuntimeHostProvisions, bind,
};
impl<'host> HostContext<'host> {
    pub fn bind_instance(
        &self,
        instance: &mut terminal_interpreter::TerminalInstance<'host, '_>,
        provisions: Option<&TerminalRuntimeHostProvisions>,
        imports: &[BoundaryMachineId],
    ) -> Result<(), TerminalRuntimeError> {
        let program = instance.program().clone();
        bind(&program, instance, provisions, imports, self).map(|_| ())
    }

    pub fn prepare_component<'artifact>(
        &self,
        component: &'artifact published_runtime_input::RuntimeComponent,
        provisions: &'artifact published_runtime_input::RuntimeExecutionProvisions,
        x86_flags: Option<terminal_interpreter::TerminalX86FlagsEnvironment>,
        cpu_features: Option<target::CpuFeatureSet>,
        memory_ordering: Option<terminal_interpreter::TerminalMemoryOrderingEnvironment>,
    ) -> Result<
        terminal_interpreter::TerminalComponentBinding<'host, 'artifact>,
        TerminalRuntimeError,
    > {
        crate::execution::components::prepare(
            component,
            provisions,
            self,
            x86_flags,
            cpu_features,
            memory_ordering,
        )
    }

    pub fn output(&self) -> Result<(Vec<u8>, Vec<u8>), TerminalRuntimeError> {
        self.output.snapshot()
    }

    pub(crate) fn take_output(&self) -> Result<(Vec<u8>, Vec<u8>), TerminalRuntimeError> {
        self.output.take()
    }
}
