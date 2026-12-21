//! Target lowering for stack machines. Resolve run contracts once per settlement.
use abstract_operations::AbstractOperationPlan;
use language_core::sealed_intrinsics::{ByteRunOperation, RunPartitionOperation};

use semantic_vocabulary::{BoundaryMachineId, StructuralFieldId, StructuralTypeId};
use target_vocabulary::CompilerBuiltinExecution;
use terminal_semantics::RunDescriptorFields;
use verified_optimization_input::{VerifiedPsiOptimizationInput, stack_abi::StackAbi};

#[derive(Clone, Copy)]
pub enum RunAction {
    Initialize(Option<StructuralTypeId>),
    Retire,
    Split(StructuralFieldId, StructuralFieldId),
    Merge,
    Slice(terminal_psi::StructuralAccess),
    Release(terminal_psi::TerminalIdentityIndex),
}
pub struct RunPlan<'a> {
    pub action: RunAction,
    pub run: Option<RunDescriptorFields>,
    pub result: &'a terminal_psi::BoundaryStructuralResultDeclaration,
}

pub struct StackBodyPlan<'a> {
    plan: &'a AbstractOperationPlan,
    abi: &'a StackAbi,
    runs: Vec<(BoundaryMachineId, RunPlan<'a>)>,
}
impl std::ops::Deref for StackBodyPlan<'_> {
    type Target = AbstractOperationPlan;
    fn deref(&self) -> &Self::Target {
        self.plan
    }
}
impl<'a> StackBodyPlan<'a> {
    pub fn abi(&self) -> &StackAbi {
        self.abi
    }
    pub fn run(&self, boundary: BoundaryMachineId) -> Option<&RunPlan<'a>> {
        self.runs
            .binary_search_by_key(&boundary, |row| row.0)
            .ok()
            .map(|index| &self.runs[index].1)
    }

    pub fn lower(input: &'a VerifiedPsiOptimizationInput) -> Result<Self, &'static str> {
        let plan = input.plan();
        let abi = input.stack_abi().ok_or("missing admitted stack ABI")?;
        let mut runs = Vec::new();
        let types = plan.structural_types.as_slice();
        for &(boundary, execution) in abi.builtins() {
            let declaration = plan
                .boundary_machine(boundary)
                .ok_or("missing stack builtin declaration")?;
            let (action, run, result) = if let CompilerBuiltinExecution::ByteRun(operation) =
                execution
            {
                match operation {
                    ByteRunOperation::InitializeZeroedBytes => {
                        let contract =
                            terminal_semantics::byte_run_initialize_contract(types, declaration)?;
                        (
                            RunAction::Initialize(None),
                            Some(contract.run),
                            contract.result,
                        )
                    }
                    ByteRunOperation::RetireByteRun | ByteRunOperation::RetirePlainRun => {
                        let contract =
                            terminal_semantics::byte_run_retire_contract(types, declaration)?;
                        (RunAction::Retire, Some(contract.run), contract.result)
                    }
                }
            } else if let CompilerBuiltinExecution::ZeroedRun = execution {
                let contract =
                    terminal_semantics::zeroed_run_initialize_contract(types, declaration)?;
                (
                    RunAction::Initialize(Some(contract.element)),
                    Some(contract.run),
                    contract.result,
                )
            } else if let CompilerBuiltinExecution::RunPartition(operation) = execution {
                match operation {
                    RunPartitionOperation::Split => {
                        let contract = terminal_semantics::run_split_contract(types, declaration)?;
                        (
                            RunAction::Split(contract.left_field, contract.right_field),
                            Some(contract.run),
                            contract.result,
                        )
                    }
                    RunPartitionOperation::Merge => {
                        let contract = terminal_semantics::run_merge_contract(types, declaration)?;
                        (RunAction::Merge, Some(contract.run), contract.result)
                    }
                }
            } else if let CompilerBuiltinExecution::RunSlice(_) = execution {
                let contract = terminal_semantics::run_slice_contract(types, declaration)?;
                (
                    RunAction::Slice(contract.access),
                    Some(contract.run),
                    contract.result,
                )
            } else if let CompilerBuiltinExecution::EmptyRunRelease = execution {
                let contract = terminal_semantics::empty_run_release_contract(types, declaration)?;
                (RunAction::Release(contract.storage), None, contract.result)
            } else {
                continue;
            };
            runs.push((
                boundary,
                RunPlan {
                    action,
                    run,
                    result,
                },
            ));
        }
        runs.sort_unstable_by_key(|row| row.0);
        Ok(Self { plan, abi, runs })
    }
}
