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
        if plan
            .functions
            .iter()
            .any(abstract_operations::AbstractFunction::has_secret_values)
            || plan.operations().any(|operation| {
                matches!(
                    operation,
                    abstract_operations::AbstractOperation::ScalarSelect { .. }
                        | abstract_operations::AbstractOperation::ScalarClassify { .. }
                        | abstract_operations::AbstractOperation::ScalarDeclassify { .. }
                )
            })
        {
            return Err(
                "WebAssembly target lacks an admitted data-independent timing (DIT/DOIT) hardware model for secret data",
            );
        }
        let abi = input.stack_abi().ok_or("missing admitted stack ABI")?;
        Ok(Self { plan, abi })
    }
}
