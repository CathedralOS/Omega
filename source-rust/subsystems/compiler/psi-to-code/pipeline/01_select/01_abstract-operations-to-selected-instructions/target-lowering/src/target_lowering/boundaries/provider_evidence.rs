// Binds admitted boundary settlements (native bindings, provider executions, or compiler builtins) to declared boundary machines in the abstract plan.

use crate::target_lowering::AdmittedBoundaryExecution;
use crate::target_lowering::{AdmittedBoundarySettlement, LoweringError};
use abstract_operations::AbstractOperationPlan;
use target_operations::BoundarySettlementBinding;

pub(super) fn bind_provider_executions(
    plan: &AbstractOperationPlan,
    settlements: &[AdmittedBoundarySettlement<'_>],
) -> Result<Vec<BoundarySettlementBinding>, LoweringError> {
    settlements
        .iter()
        .map(|settlement| {
            terminal_psi::find_boundary_machine(&plan.boundary_machines, settlement.boundary)
                .ok_or(LoweringError::UnknownBoundarySettlement(
                    settlement.boundary,
                ))?;
            let execution = match settlement.execution {
                AdmittedBoundaryExecution::NativeBinding { execution, .. } => {
                    target_operations::BoundaryExecutionBinding::NativeBinding(execution)
                }
                AdmittedBoundaryExecution::Provider(provider_execution) => {
                    let provider_plan = target_operations::ProviderPlanReportIdentity::new(
                        provider_execution.provider_plan_report_identity(),
                    )
                    .ok_or_else(|| {
                        LoweringError::ProviderExecutionBinding("zero provider plan".into())
                    })?;
                    target_operations::ProviderExecutionBinding::from_execution_record(
                        provider_plan,
                        provider_execution.provider_execution_report_identity(),
                        provider_execution.provider_execution_report_fingerprint(),
                        provider_execution.normalized_root_report_identity(),
                        provider_execution.boundary_contract_report_fingerprint(),
                    )
                    .ok_or_else(|| {
                        LoweringError::ProviderExecutionBinding(
                            "admitted provider execution contains a zero identity".into(),
                        )
                    })?
                    .into()
                }
                AdmittedBoundaryExecution::CompilerBuiltin(settled) => {
                    target_operations::BoundaryExecutionBinding::CompilerBuiltin(
                        settled.execution(),
                    )
                }
            };
            Ok(BoundarySettlementBinding {
                boundary: settlement.boundary,
                execution,
                realization: settlement.realization.clone(),
            })
        })
        .collect()
}
