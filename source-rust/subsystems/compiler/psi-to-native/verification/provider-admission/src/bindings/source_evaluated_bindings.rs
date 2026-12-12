// Source-evaluated import and syscall binding execution preparation for native
// admission.
//
// Direct and retained compilation share `prepare_source_evaluated_bindings`:
// join Terminal demand to exact selected import and syscall plans, then derive
// execution records or rejoin a complete supplied roster. Compact report
// coordinates remain diagnostics rather than authority; the independent
// settlement checker joins the strong plan commitment, retained locator,
// calling contract, target, and same-stack contribution before any native
// realization consumes them.
//
// Imported user-space callees run on the program's private receiver stack (a
// `.bss` region with no guard page whose size is the admitted peak), so
// unmeasured foreign entries receive the 256 KiB `SAME_STACK_BYTES` reserve
// unless a bodyless `via` leaf authored `stack N bytes`. Direct kernel entries
// have no user-space callee and mint no same-stack reserve.

use crate::ProviderExecutionEvidence;
use crate::{NativeBoundaryRealization, NativeProviderSettlement};
use build_providers::plans::{ProviderBinding, ProviderPlan};
use diagnostics::Diagnostic;
use provider_stack_contribution::{
    AdmittedSameStackContribution, SameStackContributionAdmissionCandidate,
    SameStackContributionAdmissionReceiptId, SameStackProviderPlanCommitment,
    admit_same_stack_contribution,
};
use std::borrow::Cow;

fn demanded_contains(demanded: &[String], demanded_is_sorted: bool, requirement: &str) -> bool {
    if demanded_is_sorted {
        demanded
            .binary_search_by(|entry| entry.as_str().cmp(requirement))
            .is_ok()
    } else {
        demanded.iter().any(|entry| entry == requirement)
    }
}

#[derive(Debug, Clone, Copy)]
pub struct SourceEvaluatedImportSettlement<'evidence> {
    provider_execution: &'evidence dyn ProviderExecutionEvidence,
    same_stack: &'evidence AdmittedSameStackContribution,
}

impl<'evidence> SourceEvaluatedImportSettlement<'evidence> {
    pub const fn new(
        provider_execution: &'evidence dyn ProviderExecutionEvidence,
        same_stack: &'evidence AdmittedSameStackContribution,
    ) -> Self {
        Self {
            provider_execution,
            same_stack,
        }
    }

    pub const fn provider_execution(self) -> &'evidence dyn ProviderExecutionEvidence {
        self.provider_execution
    }

    pub const fn same_stack(self) -> &'evidence AdmittedSameStackContribution {
        self.same_stack
    }
}

#[derive(Debug)]
pub struct PreparedSourceEvaluatedBindings<'input> {
    evidence: SourceImportEvidence<'input>,
    syscalls: Vec<PreparedSystemCall<'input>>,
}

#[derive(Debug)]
enum SourceImportEvidence<'input> {
    Derived(Vec<MintedSourceEvaluatedImport<'input>>),
    Supplied(Vec<NativeProviderSettlement<'input>>),
}

#[derive(Debug)]
struct PreparedSystemCall<'plan> {
    plan: &'plan ProviderPlan,
    execution: SourceEvaluatedBindingExecution,
}

pub fn prepare_source_evaluated_bindings<'input>(
    plans: &'input [ProviderPlan],
    demanded: &[String],
    supplied: &[SourceEvaluatedImportSettlement<'input>],
    identities: &terminal_psi::TerminalIdentityTable,
) -> Result<PreparedSourceEvaluatedBindings<'input>, Vec<Diagnostic>> {
    let demanded_is_sorted = demanded.len() > 8 && demanded.is_sorted();
    let imports = demanded_imports(plans, demanded, demanded_is_sorted)?;
    let evidence = if imports.is_empty() && supplied.is_empty() {
        SourceImportEvidence::Derived(Vec::new())
    } else {
        let mut exact_plans: Vec<_> = imports
            .iter()
            .map(|import| (import.requirement, import.plan))
            .collect();
        if exact_plans.len() > 1 {
            if !exact_plans.is_sorted_by_key(|(name, _)| *name) {
                exact_plans.sort_unstable_by_key(|(name, _)| *name);
            }
            if let Some(repeated) = exact_plans
                .chunk_by(|a, b| a.0 == b.0)
                .find(|group| group.len() > 1)
            {
                return Err(diagnostics::error_in_context(
                    "Terminal native proposal",
                    format!(
                        "demanded source-evaluated import `{}` resolves to {} selected import plans",
                        repeated[0].0,
                        repeated.len()
                    ),
                ));
            }
        }
        if supplied.is_empty() {
            SourceImportEvidence::Derived(mint_source_evaluated_imports(&imports, identities)?)
        } else {
            SourceImportEvidence::Supplied(rejoin_external_import_settlements(
                &exact_plans,
                supplied,
            )?)
        }
    };
    let syscalls = prepare_system_calls(plans, demanded, demanded_is_sorted)?;
    Ok(PreparedSourceEvaluatedBindings { evidence, syscalls })
}

impl PreparedSourceEvaluatedBindings<'_> {
    pub fn settlements(&self) -> Cow<'_, [NativeProviderSettlement<'_>]> {
        match &self.evidence {
            SourceImportEvidence::Derived(imports) => {
                let mut settlements = Vec::with_capacity(imports.len() + self.syscalls.len());
                settlements.extend(imports.iter().map(|import| NativeProviderSettlement {
                    provider_execution: &import.execution,
                    provider_plan: import.plan,
                    realization: NativeBoundaryRealization::NormalizedForeignCall(
                        &import.same_stack,
                    ),
                }));
                settlements.extend(
                    self.syscalls
                        .iter()
                        .map(|syscall| NativeProviderSettlement {
                            provider_execution: &syscall.execution,
                            provider_plan: syscall.plan,
                            realization: NativeBoundaryRealization::SystemCall,
                        }),
                );
                Cow::Owned(settlements)
            }
            SourceImportEvidence::Supplied(settlements) if self.syscalls.is_empty() => {
                Cow::Borrowed(settlements)
            }
            SourceImportEvidence::Supplied(supplied) => {
                let mut settlements = Vec::with_capacity(supplied.len() + self.syscalls.len());
                settlements.extend_from_slice(supplied);
                settlements.extend(
                    self.syscalls
                        .iter()
                        .map(|syscall| NativeProviderSettlement {
                            provider_execution: &syscall.execution,
                            provider_plan: syscall.plan,
                            realization: NativeBoundaryRealization::SystemCall,
                        }),
                );
                Cow::Owned(settlements)
            }
        }
    }
}

const SAME_STACK_BYTES: u64 = 256 * 1024;
const SAME_STACK_ALIGNMENT: u64 = 16;

fn foreign_same_stack_bytes(authored: u64) -> u64 {
    if authored == 0 {
        SAME_STACK_BYTES
    } else {
        authored
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct SourceEvaluatedBindingExecution {
    requirement_identity: String,
    provider_plan_report_identity: u64,
    provider_execution_report_identity: u64,
    provider_execution_report_fingerprint: u64,
    boundary_contract_report_fingerprint: u64,
}

impl ProviderExecutionEvidence for SourceEvaluatedBindingExecution {
    fn requirement_identity(&self) -> &str {
        &self.requirement_identity
    }

    fn provider_plan_report_identity(&self) -> u64 {
        self.provider_plan_report_identity
    }

    fn provider_execution_report_identity(&self) -> u64 {
        self.provider_execution_report_identity
    }

    fn provider_execution_report_fingerprint(&self) -> u64 {
        self.provider_execution_report_fingerprint
    }

    fn normalized_root_report_identity(&self) -> u64 {
        self.provider_plan_report_identity
    }

    fn boundary_contract_report_fingerprint(&self) -> u64 {
        self.boundary_contract_report_fingerprint
    }
}

#[derive(Debug)]
struct MintedSourceEvaluatedImport<'plan> {
    plan: &'plan ProviderPlan,
    execution: SourceEvaluatedBindingExecution,
    same_stack: AdmittedSameStackContribution,
}

struct DemandedImport<'plan> {
    plan: &'plan ProviderPlan,
    requirement: &'plan str,
    locator: Option<&'plan target::NormalizedForeignLocator>,
    stack_bytes: u64,
}

fn demanded_imports<'plan>(
    plans: &'plan [ProviderPlan],
    demanded: &[String],
    demanded_is_sorted: bool,
) -> Result<Vec<DemandedImport<'plan>>, Vec<Diagnostic>> {
    if demanded.is_empty() || plans.is_empty() {
        return Ok(Vec::new());
    }
    let mut imports = Vec::new();
    for plan in plans {
        for row in &plan.rows {
            let requirement = plan.identities.text(row.requirement_identity);
            if !demanded_contains(demanded, demanded_is_sorted, requirement) {
                continue;
            }
            let locator = match &row.binding {
                ProviderBinding::Import { evaluated } => Some(evaluated.locator()),
                ProviderBinding::VtableField { .. }
                | ProviderBinding::TableFunction { .. }
                | ProviderBinding::VtableSlot { .. } => {
                    return Err(diagnostics::error_in_context(
                        "Terminal native proposal",
                        format!(
                            "legacy table binding for `{requirement}` is retired; use Build-owned FunctionFieldBinding"
                        ),
                    ));
                }
                _ => continue,
            };
            imports.push(DemandedImport {
                plan,
                requirement,
                locator,
                stack_bytes: row.admitted_same_stack_bytes,
            });
        }
    }
    Ok(imports)
}

fn mint_source_evaluated_imports<'plan>(
    imports: &[DemandedImport<'plan>],
    identities: &terminal_psi::TerminalIdentityTable,
) -> Result<Vec<MintedSourceEvaluatedImport<'plan>>, Vec<Diagnostic>> {
    let mut minted = Vec::with_capacity(imports.len());
    let mut diagnostics = Vec::new();
    for import in imports {
        let DemandedImport {
            plan,
            requirement,
            locator,
            ..
        } = *import;
        let plan_report_identity = plan.report_fingerprint();
        let plan_commitment =
            SameStackProviderPlanCommitment::from_digest(*plan.identity_digest().as_bytes());
        let locator_digest = locator.map_or_else(
            || plan_commitment.as_bytes(),
            |locator| locator.identity_digest().as_bytes(),
        );
        let execution = SourceEvaluatedBindingExecution {
            requirement_identity: requirement.to_owned(),
            provider_plan_report_identity: plan_report_identity,
            provider_execution_report_identity: nonzero(fnv1a(&[
                b"source-evaluated-import-execution",
                requirement.as_bytes(),
                &plan_report_identity.to_le_bytes(),
            ])),
            provider_execution_report_fingerprint: nonzero(fnv1a(&[
                b"source-evaluated-import-fingerprint",
                requirement.as_bytes(),
                &locator_digest,
            ])),
            boundary_contract_report_fingerprint: nonzero(fnv1a(&[
                b"source-evaluated-import-contract",
                &locator_digest,
            ])),
        };
        let receipt =
            SameStackContributionAdmissionReceiptId::from_normalized_identity(nonzero(fnv1a(&[
                b"source-evaluated-import-receipt",
                requirement.as_bytes(),
                &plan_report_identity.to_le_bytes(),
            ])));
        let receipt = match receipt {
            Ok(receipt) => receipt,
            Err(error) => {
                diagnostics.push(Diagnostic::error(format!(
                    "source-evaluated import `{requirement}` cannot mint its same-stack admission receipt: {error}"
                )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid));
                continue;
            }
        };
        let Some(requirement_index) = identities.index_of(requirement) else {
            diagnostics.push(Diagnostic::error(format!(
                "source-evaluated import `{requirement}` is absent from the selection identity table"
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid));
            continue;
        };
        match admit_same_stack_contribution(
            SameStackContributionAdmissionCandidate {
                provider_plan_report_identity: plan_report_identity,
                provider_plan_commitment: plan_commitment,
                requirement_identity: requirement_index,
                receipt,
                bytes: foreign_same_stack_bytes(import.stack_bytes),
                alignment: SAME_STACK_ALIGNMENT,
            },
            plan_report_identity,
            plan_commitment,
            requirement_index,
        ) {
            Ok(same_stack) => minted.push(MintedSourceEvaluatedImport {
                plan,
                execution,
                same_stack,
            }),
            Err(error) => diagnostics.push(Diagnostic::error(format!(
                "source-evaluated import `{requirement}` has no admitted same-stack contribution: {error}"
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)),
        }
    }
    if diagnostics.is_empty() {
        Ok(minted)
    } else {
        Err(diagnostics)
    }
}

fn prepare_system_calls<'plan>(
    plans: &'plan [ProviderPlan],
    demanded: &[String],
    demanded_is_sorted: bool,
) -> Result<Vec<PreparedSystemCall<'plan>>, Vec<Diagnostic>> {
    if demanded.is_empty() || plans.is_empty() {
        return Ok(Vec::new());
    }
    let mut prepared = Vec::new();
    for plan in plans {
        for row in &plan.rows {
            let ProviderBinding::Syscall { number } = row.binding else {
                continue;
            };
            let requirement = plan.identities.text(row.requirement_identity);
            if !demanded_contains(demanded, demanded_is_sorted, requirement) {
                continue;
            }
            let count = plans
                .iter()
                .flat_map(|plan| {
                    plan.rows.iter().filter(move |row| {
                        plan.identities.text(row.requirement_identity) == requirement
                    })
                })
                .count();
            if count != 1 {
                return Err(diagnostics::error_in_context(
                    "source-evaluated syscall",
                    format!(
                        "demanded requirement `{requirement}` resolves to {count} selected rows"
                    ),
                ));
            }
            let plan_report_identity = plan.report_fingerprint();
            let commitment = plan.identity_digest();
            let execution = SourceEvaluatedBindingExecution {
                requirement_identity: requirement.to_owned(),
                provider_plan_report_identity: plan_report_identity,
                provider_execution_report_identity: nonzero(fnv1a(&[
                    b"source-evaluated-syscall-execution",
                    requirement.as_bytes(),
                    commitment.as_bytes(),
                ])),
                provider_execution_report_fingerprint: nonzero(fnv1a(&[
                    b"source-evaluated-syscall-fingerprint",
                    requirement.as_bytes(),
                    commitment.as_bytes(),
                    &number.to_le_bytes(),
                ])),
                boundary_contract_report_fingerprint: nonzero(fnv1a(&[
                    b"source-evaluated-syscall-contract",
                    commitment.as_bytes(),
                    &number.to_le_bytes(),
                ])),
            };
            prepared.push(PreparedSystemCall { plan, execution });
        }
    }
    Ok(prepared)
}

fn fnv1a(parts: &[&[u8]]) -> u64 {
    let mut fingerprint = wire::fnv1a::Fnv1a::new();
    for part in parts {
        fingerprint.bytes(part);
        fingerprint.byte(0xff);
    }
    fingerprint.finish()
}

fn nonzero(value: u64) -> u64 {
    if value == 0 { 1 } else { value }
}

fn rejoin_external_import_settlements<'proposal, 'evidence>(
    exact_plans: &[(&str, &'proposal ProviderPlan)],
    imports: &[SourceEvaluatedImportSettlement<'evidence>],
) -> Result<Vec<NativeProviderSettlement<'proposal>>, Vec<Diagnostic>>
where
    'evidence: 'proposal,
{
    let mut seen = vec![false; exact_plans.len()];
    let mut remaining = exact_plans.len();
    let mut settlements = Vec::with_capacity(imports.len());
    for import in imports {
        let requirement = import.provider_execution.requirement_identity();
        let index = exact_plans
            .binary_search_by_key(&requirement, |(name, _)| *name)
            .map_err(|_| {
                diagnostics::error_in_context(
                    "source-evaluated import settlement",
                    format!("requirement `{requirement}` is not a demanded selected import"),
                )
            })?;
        if seen[index] {
            return Err(diagnostics::error_in_context(
                "source-evaluated import settlement",
                format!("requirement `{requirement}` was supplied more than once"),
            ));
        }
        seen[index] = true;
        remaining -= 1;
        let provider_plan = exact_plans[index].1;
        if provider_plan.report_fingerprint()
            != import.provider_execution.provider_plan_report_identity()
        {
            return Err(diagnostics::error_in_context(
                "source-evaluated import settlement",
                format!(
                    "execution evidence for `{requirement}` names a different provider-plan report coordinate"
                ),
            ));
        }
        settlements.push(NativeProviderSettlement {
            provider_execution: import.provider_execution,
            provider_plan,
            realization: NativeBoundaryRealization::NormalizedForeignCall(import.same_stack),
        });
    }
    if remaining > 0
        && let Some((missing, _)) = exact_plans
            .iter()
            .zip(&seen)
            .find(|(_, present)| !**present)
            .map(|(plan, _)| *plan)
    {
        return Err(diagnostics::error_in_context(
            "source-evaluated import settlement",
            format!("demanded import `{missing}` has no supplied execution and stack custody"),
        ));
    }
    Ok(settlements)
}

#[cfg(test)]
mod tests;
