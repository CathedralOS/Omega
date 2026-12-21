//! One worker's machine context for a single pass over a fixed program.
//! Register banks depend on the environment, and deployment policy on the
//! program. Refresh the CFG proofs even when consecutive ABIs and entries agree.

use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instruction_analyses::FunctionMachineContext;
use selected_instructions::{SelectedFunction, SelectedProgramContracts};
use target::X86FeatureSet;

pub(super) struct MachineContexts<'program> {
    contracts: &'program SelectedProgramContracts,
    environment: &'program ValidatedTargetRegisterEnvironment,
    current: Option<(X86FeatureSet, FunctionMachineContext)>,
}

impl<'program> MachineContexts<'program> {
    pub(super) fn new(
        contracts: &'program SelectedProgramContracts,
        environment: &'program ValidatedTargetRegisterEnvironment,
    ) -> Self {
        Self {
            contracts,
            environment,
            current: None,
        }
    }

    pub(super) fn for_function(
        &mut self,
        function: &SelectedFunction,
        entry: X86FeatureSet,
    ) -> Option<&mut FunctionMachineContext> {
        let policy = self
            .contracts
            .function_abi(function.machine)?
            .call_plan
            .policy;
        if let Some((previous, machine)) = &mut self.current
            && *previous == entry
            && machine.calling_policy() == policy
        {
            machine.refresh(function);
        } else {
            let machine = FunctionMachineContext::with_entry(
                function,
                self.contracts,
                self.environment,
                entry,
            )?;
            self.current = Some((entry, machine));
        }
        self.current.as_mut().map(|(_, machine)| machine)
    }
}
