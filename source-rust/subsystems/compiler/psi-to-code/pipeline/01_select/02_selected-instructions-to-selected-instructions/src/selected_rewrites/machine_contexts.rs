//! One worker's machine context for a single pass over a fixed program.
//! Register banks depend on the environment, and deployment policy on the
//! program. Refresh the CFG proofs even when consecutive ABIs and entries agree.

use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instruction_analyses::FunctionMachineContext;
use selected_instructions::{SelectedFunction, SelectedProgramContracts};
use target::X86FeatureSet;

pub(crate) fn has_feature_probe(function: &SelectedFunction) -> bool {
    function.instructions().any(|instruction| {
        matches!(
            instruction.kind,
            selected_instructions::SelectedInstructionKind::RegisterAccess {
                operation: selected_instructions::RegisterOperation::CpuFeatureProbe(_),
            }
        )
    })
}

pub(crate) struct MachineContexts<'program> {
    contracts: &'program SelectedProgramContracts,
    environment: &'program ValidatedTargetRegisterEnvironment,
    policies: Option<target::TargetCpuFeaturePolicies>,
    current: Option<FunctionMachineContext>,
}

impl<'program> MachineContexts<'program> {
    pub(crate) fn new(
        contracts: &'program SelectedProgramContracts,
        environment: &'program ValidatedTargetRegisterEnvironment,
    ) -> Self {
        let policies = contracts.profile().and_then(|profile| {
            if profile.native_target() != environment.target() {
                return None;
            }
            target::target_cpu_feature_policies(
                profile,
                contracts.x86_deployment_features().with_implied(),
                &[],
            )
            .ok()
            .flatten()
        });
        Self {
            contracts,
            environment,
            policies,
            current: None,
        }
    }

    pub(super) fn contracts(&self) -> &'program SelectedProgramContracts {
        self.contracts
    }

    pub(super) fn environment(&self) -> &'program ValidatedTargetRegisterEnvironment {
        self.environment
    }

    /// A late x86 rewrite needs a block proof of its required feature.
    /// The deployment is constant across this program. Without that feature
    /// at entry or any local probe, no successor can establish it. Leave
    /// the previous context untouched on a miss, and refresh on every hit.
    pub(crate) fn for_feature(
        &mut self,
        function: &SelectedFunction,
        entry: X86FeatureSet,
        required: target::X86TargetFeature,
    ) -> Option<&mut FunctionMachineContext> {
        let target::TargetCpuFeaturePolicies::X86_64 { guaranteed, .. } = self.policies? else {
            return None;
        };
        if !guaranteed.union(entry).with_implied().contains(required)
            && !has_feature_probe(function)
        {
            return None;
        }
        self.for_function(function, entry)
    }

    pub(crate) fn calling_policy(
        &self,
        function: &SelectedFunction,
    ) -> Option<calling_conventions::CallingPolicy> {
        self.policies?;
        Some(
            self.contracts
                .function_abi(function.machine)?
                .call_plan
                .policy,
        )
    }

    pub(crate) fn for_function(
        &mut self,
        function: &SelectedFunction,
        entry: X86FeatureSet,
    ) -> Option<&mut FunctionMachineContext> {
        let policy = self.calling_policy(function)?;
        if let Some(machine) = &mut self.current {
            machine.refresh_for_function(function, policy, entry);
        } else {
            self.current = Some(FunctionMachineContext::from_policies(
                function,
                self.environment,
                policy,
                self.policies?,
                entry,
            ));
        }
        self.current.as_mut()
    }
}
