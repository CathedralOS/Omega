//! Target lowering for stack machines.
use abstract_operations::AbstractOperationPlan;
use verified_optimization_input::{VerifiedPsiOptimizationInput, stack_abi::StackAbi};

pub struct StackBodyPlan<'a> {
    plan: &'a AbstractOperationPlan,
    abi: &'a StackAbi,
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

    pub fn lower(input: &'a VerifiedPsiOptimizationInput) -> Result<Self, &'static str> {
        let plan = input.plan();
        let abi = input.stack_abi().ok_or("missing admitted stack ABI")?;
        Ok(Self { plan, abi })
    }
}
