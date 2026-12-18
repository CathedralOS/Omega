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

enum DemandedLookup<'a> {
    Linear(&'a [String]),
    DirectSorted(&'a [String]),
    SortedRefs(Vec<&'a str>),
}

impl<'a> DemandedLookup<'a> {
    fn new(demanded: &'a [String]) -> Self {
        if demanded.len() <= 8 {
            Self::Linear(demanded)
        } else if demanded.is_sorted() {
            Self::DirectSorted(demanded)
        } else {
            let mut refs: Vec<&'a str> = demanded.iter().map(String::as_str).collect();
            refs.sort_unstable();
            Self::SortedRefs(refs)
        }
    }

    fn contains(&self, requirement: &str) -> bool {
        match self {
            Self::Linear(slice) => slice.iter().any(|entry| entry == requirement),
            Self::DirectSorted(slice) => slice
                .binary_search_by(|entry| entry.as_str().cmp(requirement))
                .is_ok(),
            Self::SortedRefs(refs) => refs.binary_search(&requirement).is_ok(),
        }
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
    let demanded_lookup = DemandedLookup::new(demanded);
    let collected = collect_demanded_bindings(plans, demanded, &demanded_lookup);
    let evidence = if collected.imports.is_empty() && supplied.is_empty() {
        SourceImportEvidence::Derived(Vec::new())
    } else if supplied.is_empty() {
        ensure_unique_demanded_imports(&collected.imports)?;
        SourceImportEvidence::Derived(mint_source_evaluated_imports(
            &collected.imports,
            identities,
        )?)
    } else {
        let mut exact_plans: Vec<_> = collected
            .imports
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
        SourceImportEvidence::Supplied(rejoin_external_import_settlements(&exact_plans, supplied)?)
    };
    let syscalls = prepare_system_calls(collected.syscalls, collected.demanded_row_requirements)?;
    Ok(PreparedSourceEvaluatedBindings { evidence, syscalls })
}

impl PreparedSourceEvaluatedBindings<'_> {
    pub fn settlements(&self) -> Cow<'_, [NativeProviderSettlement<'_>]> {
        match &self.evidence {
            SourceImportEvidence::Derived(imports)
                if imports.is_empty() && self.syscalls.is_empty() =>
            {
                Cow::Borrowed(&[])
            }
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

struct DemandedSyscall<'plan> {
    plan: &'plan ProviderPlan,
    requirement: &'plan str,
    number: i64,
}

struct CollectedDemandedBindings<'plan> {
    imports: Vec<DemandedImport<'plan>>,
    syscalls: Vec<DemandedSyscall<'plan>>,
    demanded_row_requirements: Vec<&'plan str>,
}

fn collect_demanded_bindings<'plan>(
    plans: &'plan [ProviderPlan],
    demanded: &[String],
    demanded_lookup: &DemandedLookup<'_>,
) -> CollectedDemandedBindings<'plan> {
    if demanded.is_empty() || plans.is_empty() {
        return CollectedDemandedBindings {
            imports: Vec::new(),
            syscalls: Vec::new(),
            demanded_row_requirements: Vec::new(),
        };
    }
    let mut imports = Vec::new();
    let mut syscalls = Vec::new();
    let mut demanded_row_requirements = Vec::new();
    for plan in plans {
        for row in &plan.rows {
            let requirement = plan.identities.text(row.requirement_identity);
            if !demanded_lookup.contains(requirement) {
                continue;
            }
            demanded_row_requirements.push(requirement);
            match &row.binding {
                ProviderBinding::Import { evaluated } => {
                    imports.push(DemandedImport {
                        plan,
                        requirement,
                        locator: Some(evaluated.locator()),
                        stack_bytes: row.admitted_same_stack_bytes,
                    });
                }
                ProviderBinding::Syscall { number } => {
                    syscalls.push(DemandedSyscall {
                        plan,
                        requirement,
                        number: *number,
                    });
                }
                _ => {}
            }
        }
    }
    CollectedDemandedBindings {
        imports,
        syscalls,
        demanded_row_requirements,
    }
}

fn ensure_unique_demanded_imports(imports: &[DemandedImport<'_>]) -> Result<(), Vec<Diagnostic>> {
    if imports.len() <= 1
        || imports
            .windows(2)
            .all(|pair| pair[0].requirement < pair[1].requirement)
    {
        return Ok(());
    }
    let mut names: Vec<&str> = imports.iter().map(|import| import.requirement).collect();
    if !names.is_sorted() {
        names.sort_unstable();
    }
    if let Some(repeated) = names.chunk_by(|a, b| a == b).find(|group| group.len() > 1) {
        return Err(diagnostics::error_in_context(
            "Terminal native proposal",
            format!(
                "demanded source-evaluated import `{}` resolves to {} selected import plans",
                repeated[0],
                repeated.len()
            ),
        ));
    }
    Ok(())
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
    syscalls: Vec<DemandedSyscall<'plan>>,
    mut demanded_row_requirements: Vec<&'plan str>,
) -> Result<Vec<PreparedSystemCall<'plan>>, Vec<Diagnostic>> {
    if syscalls.is_empty() {
        return Ok(Vec::new());
    }
    let use_sorted = demanded_row_requirements.len() > 8;
    if use_sorted && !demanded_row_requirements.is_sorted() {
        demanded_row_requirements.sort_unstable();
    }
    let mut prepared = Vec::with_capacity(syscalls.len());
    for DemandedSyscall {
        plan,
        requirement,
        number,
    } in syscalls
    {
        let count = if use_sorted {
            let start = demanded_row_requirements.partition_point(|entry| *entry < requirement);
            demanded_row_requirements[start..]
                .iter()
                .take_while(|entry| **entry == requirement)
                .count()
        } else {
            demanded_row_requirements
                .iter()
                .filter(|entry| **entry == requirement)
                .count()
        };
        if count != 1 {
            return Err(diagnostics::error_in_context(
                "source-evaluated syscall",
                format!("demanded requirement `{requirement}` resolves to {count} selected rows"),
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

enum SeenSettlements {
    Inline(u64),
    Heap(Vec<bool>),
}

impl SeenSettlements {
    fn new(len: usize) -> Self {
        if len <= 64 {
            Self::Inline(0)
        } else {
            Self::Heap(vec![false; len])
        }
    }

    fn mark(&mut self, index: usize) -> bool {
        match self {
            Self::Inline(mask) => {
                let bit = 1u64 << index;
                let was_seen = (*mask & bit) != 0;
                *mask |= bit;
                was_seen
            }
            Self::Heap(seen) => std::mem::replace(&mut seen[index], true),
        }
    }

    fn first_unseen(&self, len: usize) -> Option<usize> {
        match self {
            Self::Inline(mask) => {
                let valid = if len == 64 {
                    u64::MAX
                } else {
                    (1u64 << len) - 1
                };
                let missing = valid & !*mask;
                (missing != 0).then(|| missing.trailing_zeros() as usize)
            }
            Self::Heap(seen) => seen.iter().position(|present| !*present),
        }
    }
}

fn rejoin_external_import_settlements<'proposal, 'evidence>(
    exact_plans: &[(&str, &'proposal ProviderPlan)],
    imports: &[SourceEvaluatedImportSettlement<'evidence>],
) -> Result<Vec<NativeProviderSettlement<'proposal>>, Vec<Diagnostic>>
where
    'evidence: 'proposal,
{
    let mut seen = SeenSettlements::new(exact_plans.len());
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
        if seen.mark(index) {
            return Err(diagnostics::error_in_context(
                "source-evaluated import settlement",
                format!("requirement `{requirement}` was supplied more than once"),
            ));
        }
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
        && let Some(missing_index) = seen.first_unseen(exact_plans.len())
    {
        let missing = exact_plans[missing_index].0;
        return Err(diagnostics::error_in_context(
            "source-evaluated import settlement",
            format!("demanded import `{missing}` has no supplied execution and stack custody"),
        ));
    }
    Ok(settlements)
}

#[cfg(test)]
mod tests;
