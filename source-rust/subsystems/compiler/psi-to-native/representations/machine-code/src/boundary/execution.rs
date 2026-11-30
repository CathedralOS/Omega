use super::*;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompletionProviderCustodyBinding {
    pub source: CompletionClaimSource,
    pub receipt: CompletionReceipt,
    pub provider_execution: ProviderExecutionRecord,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BoundaryExecutionRecord {
    AdmittedProvider(ProviderExecutionRecord),
    NativeBinding(NativeBindingExecution),
    CompilerBuiltin(CompilerBuiltinExecution),
}

impl From<BoundaryExecutionBinding> for BoundaryExecutionRecord {
    fn from(binding: BoundaryExecutionBinding) -> Self {
        match binding {
            BoundaryExecutionBinding::AdmittedProvider(execution) => {
                Self::AdmittedProvider(execution.into())
            }
            BoundaryExecutionBinding::CompilerBuiltin(execution) => {
                Self::CompilerBuiltin(execution)
            }
            BoundaryExecutionBinding::NativeBinding(execution) => Self::NativeBinding(execution),
        }
    }
}

pub fn derive_completion_provider_custody(
    execution: BoundaryExecutionRecord,
    sources: &[CompletionClaimSource],
    receipts: &[CompletionReceipt],
) -> Option<Vec<CompletionProviderCustodyBinding>> {
    let BoundaryExecutionRecord::AdmittedProvider(provider_execution) = execution else {
        return (sources.is_empty() && receipts.is_empty()).then(Vec::new);
    };
    receipts
        .iter()
        .map(|receipt| {
            let source = sources
                .iter()
                .find(|source| source.claim() == receipt.claim)?;
            Some(CompletionProviderCustodyBinding {
                source: source.clone(),
                receipt: receipt.clone(),
                provider_execution,
            })
        })
        .collect()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProviderExecutionRecord {
    pub provider_plan_report_identity: u64,
    pub provider_execution_report_identity: u64,
    pub provider_execution_report_fingerprint: u64,
    pub normalized_root_report_identity: u64,
    pub boundary_contract_report_fingerprint: u64,
}

impl ProviderExecutionRecord {
    pub fn new(
        provider_plan_report_identity: u64,
        provider_execution_report_identity: u64,
        provider_execution_report_fingerprint: u64,
        normalized_root_report_identity: u64,
        boundary_contract_report_fingerprint: u64,
    ) -> Option<Self> {
        [
            provider_plan_report_identity,
            provider_execution_report_identity,
            provider_execution_report_fingerprint,
            normalized_root_report_identity,
            boundary_contract_report_fingerprint,
        ]
        .iter()
        .all(|identity| *identity != 0)
        .then_some(Self {
            provider_plan_report_identity,
            provider_execution_report_identity,
            provider_execution_report_fingerprint,
            normalized_root_report_identity,
            boundary_contract_report_fingerprint,
        })
    }
}

impl From<ProviderExecutionBinding> for ProviderExecutionRecord {
    fn from(binding: ProviderExecutionBinding) -> Self {
        Self {
            provider_plan_report_identity: binding.provider_plan_report_identity().get(),
            provider_execution_report_identity: binding.provider_execution_report_identity(),
            provider_execution_report_fingerprint: binding.provider_execution_report_fingerprint(),
            normalized_root_report_identity: binding.normalized_root_report_identity(),
            boundary_contract_report_fingerprint: binding.boundary_contract_report_fingerprint(),
        }
    }
}

/// Native leaves retain their own commitments rather than provider report
/// coordinates. Completion receipts continue to require ProviderExecutionRecord.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExternalExecutionRecord {
    FixedActivation(target_vocabulary::FixedActivationBinding),
    CompilerImport(target_vocabulary::CompilerImport),
    Provider(ProviderExecutionRecord),
    NativeBinding(NativeBindingExecution),
}

impl From<ExternalExecutionBinding> for ExternalExecutionRecord {
    fn from(binding: ExternalExecutionBinding) -> Self {
        match binding {
            ExternalExecutionBinding::FixedActivation(call) => Self::FixedActivation(call),
            ExternalExecutionBinding::CompilerImport(import) => Self::CompilerImport(import),
            ExternalExecutionBinding::Provider(provider) => Self::Provider(provider.into()),
            ExternalExecutionBinding::NativeBinding(native) => Self::NativeBinding(native),
        }
    }
}

impl From<ProviderExecutionRecord> for ExternalExecutionRecord {
    fn from(record: ProviderExecutionRecord) -> Self {
        Self::Provider(record)
    }
}
