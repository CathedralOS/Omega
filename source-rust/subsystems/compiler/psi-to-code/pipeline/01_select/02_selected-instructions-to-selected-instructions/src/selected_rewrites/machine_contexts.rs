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

    /// A late x86 rewrite needs a block proof of its required feature.
    /// The deployment is constant across this program. Without that feature
    /// at entry or any local probe, no successor can establish it. Leave
    /// the previous context untouched on a miss, and refresh on every hit.
    pub(super) fn for_feature(
        &mut self,
        function: &SelectedFunction,
        entry: X86FeatureSet,
        required: target::X86TargetFeature,
    ) -> Option<&mut FunctionMachineContext> {
        if let Some((_, previous)) = &self.current
            && !previous
                .deployment_x86_features()
                .union(entry)
                .with_implied()
                .contains(required)
            && !function.instructions().any(|instruction| {
                matches!(
                    instruction.kind,
                    selected_instructions::SelectedInstructionKind::RegisterAccess {
                        operation: selected_instructions::RegisterOperation::CpuFeatureProbe(_),
                    }
                )
            })
        {
            return None;
        }
        self.for_function(function, entry)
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
