// Boundary execution role records and completion-receipt custody derivation.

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

// Joins each completion receipt to its first matching claim source under an admitted provider.
// Non-provider executions cannot carry completion claims or receipts and fail closed if present.
pub fn derive_completion_provider_custody(
    execution: BoundaryExecutionRecord,
    sources: &[CompletionClaimSource],
    receipts: &[CompletionReceipt],
) -> Option<Vec<CompletionProviderCustodyBinding>> {
    let BoundaryExecutionRecord::AdmittedProvider(provider_execution) = execution else {
        return (sources.is_empty() && receipts.is_empty()).then(Vec::new);
    };
    if receipts.is_empty() {
        return Some(Vec::new());
    }
    // Avoid O(receipts * sources) linear scans on larger tables while preserving
    // first-match semantics for duplicate claim IDs via `partition_point` + index tie-break.
    if receipts.len() > 1 && sources.len() > 8 {
        if sources.is_sorted_by_key(|source| source.claim()) {
            let mut bindings = Vec::with_capacity(receipts.len());
            for receipt in receipts {
                let claim_lookup_index =
                    sources.partition_point(|source| source.claim() < receipt.claim);
                let source = sources.get(claim_lookup_index)?;
                if source.claim() != receipt.claim {
                    return None;
                }
                bindings.push(CompletionProviderCustodyBinding {
                    source: source.clone(),
                    receipt: receipt.clone(),
                    provider_execution,
                });
            }
            return Some(bindings);
        }
        let mut by_claim: Vec<(semantic_vocabulary::ClaimId, usize)> = sources
            .iter()
            .enumerate()
            .map(|(source_index, source)| (source.claim(), source_index))
            .collect();
        by_claim.sort_unstable_by_key(|&(claim, source_index)| (claim, source_index));
        let mut bindings = Vec::with_capacity(receipts.len());
        for receipt in receipts {
            let claim_lookup_index = by_claim.partition_point(|&(claim, _)| claim < receipt.claim);
            let &(claim, source_index) = by_claim.get(claim_lookup_index)?;
            if claim != receipt.claim {
                return None;
            }
            bindings.push(CompletionProviderCustodyBinding {
                source: sources[source_index].clone(),
                receipt: receipt.clone(),
                provider_execution,
            });
        }
        return Some(bindings);
    }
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
    // All five report identities and fingerprints are non-zero when built via `new`.
    pub provider_plan_report_identity: u64,
    pub provider_execution_report_identity: u64,
    pub provider_execution_report_fingerprint: u64,
    pub normalized_root_report_identity: u64,
    pub boundary_contract_report_fingerprint: u64,
}

impl ProviderExecutionRecord {
    pub const fn new(
        provider_plan_report_identity: u64,
        provider_execution_report_identity: u64,
        provider_execution_report_fingerprint: u64,
        normalized_root_report_identity: u64,
        boundary_contract_report_fingerprint: u64,
    ) -> Option<Self> {
        if provider_plan_report_identity != 0
            && provider_execution_report_identity != 0
            && provider_execution_report_fingerprint != 0
            && normalized_root_report_identity != 0
            && boundary_contract_report_fingerprint != 0
        {
            Some(Self {
                provider_plan_report_identity,
                provider_execution_report_identity,
                provider_execution_report_fingerprint,
                normalized_root_report_identity,
                boundary_contract_report_fingerprint,
            })
        } else {
            None
        }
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

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{ClaimId, PlaceId};

    fn claim_source(claim: u64, input: u64) -> CompletionClaimSource {
        CompletionClaimSource {
            claim: ClaimId::new(claim).unwrap(),
            entry: Some(terminal_psi::EntryClaim {
                claim: ClaimId::new(claim).unwrap(),
                input: PlaceId::new(input).unwrap(),
                path: Vec::new().into(),
            }),
            content: None,
        }
    }

    fn receipt(claim: u64, argument: u32) -> CompletionReceipt {
        CompletionReceipt {
            claim: ClaimId::new(claim).unwrap(),
            argument_index: argument,
            path: Vec::new().into(),
        }
    }

    #[test]
    fn provider_execution_and_completion_custody_cover_linear_and_sorted_paths() {
        let pe = ProviderExecutionRecord::new(1, 2, 3, 4, 5).expect("valid");
        assert!(ProviderExecutionRecord::new(1, 0, 3, 4, 5).is_none());

        // Large (>8) unsorted source set with duplicate claim ID: sorted binary search must
        // preserve first-match semantics (input = 100, not 999).
        let mut sources: Vec<CompletionClaimSource> = (1u64..=10)
            .rev()
            .map(|id| claim_source(id, id * 10))
            .collect();
        sources.insert(0, claim_source(5, 100));
        sources.push(claim_source(5, 999));

        let receipts = vec![receipt(5, 0), receipt(10, 1), receipt(1, 2)];
        let bindings = derive_completion_provider_custody(
            BoundaryExecutionRecord::AdmittedProvider(pe),
            &sources,
            &receipts,
        )
        .expect("resolved");
        assert_eq!(bindings.len(), 3);
        assert_eq!(bindings[0].source.input(), PlaceId::new(100).unwrap());
        assert_eq!(bindings[1].source.input(), PlaceId::new(100).unwrap());
        assert_eq!(bindings[2].source.input(), PlaceId::new(10).unwrap());

        // Missing claim must fail closed.
        let missing = vec![receipt(5, 0), receipt(99, 1)];
        assert!(
            derive_completion_provider_custody(
                BoundaryExecutionRecord::AdmittedProvider(pe),
                &sources,
                &missing,
            )
            .is_none()
        );
    }
}
