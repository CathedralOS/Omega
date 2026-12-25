// Support module preparing source-evaluated import and syscall execution
// evidence and same-stack reserves for direct and retained native admission.

use crate::ProviderExecutionEvidence;
use crate::{NativeBoundaryRealization, NativeProviderSettlement};
use build_providers::plans::{ProviderBinding, ProviderPlan};
use build_providers::selections::SelectedProviderPlanFacts;
use diagnostics::Diagnostic;
use provider_stack_contribution::{
    AdmittedSameStackContribution, SameStackContributionAdmissionCandidate,
    SameStackContributionAdmissionReceiptId, SameStackProviderPlanCommitment,
    admit_same_stack_contribution,
};

enum DemandedLookup<'a, S> {
    Linear(&'a [S]),
    DirectSorted(&'a [S]),
    SortedRefs(Vec<&'a str>),
}

impl<'a, S: AsRef<str>> DemandedLookup<'a, S> {
    fn new(demanded: &'a [S]) -> Self {
        if demanded.len() <= 8 {
            Self::Linear(demanded)
        } else if demanded.is_sorted_by_key(|entry| entry.as_ref()) {
            Self::DirectSorted(demanded)
        } else {
            let mut refs: Vec<&'a str> = demanded.iter().map(AsRef::as_ref).collect();
            refs.sort_unstable();
            Self::SortedRefs(refs)
        }
    }

    fn contains(&self, requirement: &str) -> bool {
        match self {
            Self::Linear(slice) => slice.iter().any(|entry| entry.as_ref() == requirement),
            Self::DirectSorted(slice) => slice
                .binary_search_by(|entry| entry.as_ref().cmp(requirement))
                .is_ok(),
            Self::SortedRefs(refs) => refs.binary_search(&requirement).is_ok(),
        }
    }
}

#[derive(Debug)]
pub struct PreparedSourceEvaluatedBindings<'input> {
    imports: Vec<MintedSourceEvaluatedImport<'input>>,
    syscalls: Vec<PreparedSystemCall<'input>>,
}

#[derive(Debug)]
struct PreparedSystemCall<'plan> {
    plan: &'plan ProviderPlan,
    execution: SourceEvaluatedBindingExecution,
}

pub fn prepare_source_evaluated_bindings<'input, S: AsRef<str>>(
    selected: &'input SelectedProviderPlanFacts,
    demanded: &[S],
) -> Result<PreparedSourceEvaluatedBindings<'input>, Vec<Diagnostic>> {
    let collected = collect_demanded_bindings(selected, demanded);
    ensure_unique_demanded_imports(&collected.imports)?;
    let imports = mint_source_evaluated_imports(&collected.imports, selected.identities())?;
    let syscalls = prepare_system_calls(collected.syscalls, collected.demanded_row_requirements)?;
    Ok(PreparedSourceEvaluatedBindings { imports, syscalls })
}

impl PreparedSourceEvaluatedBindings<'_> {
    pub fn settlements(&self) -> Vec<NativeProviderSettlement<'_>> {
        let mut settlements = Vec::with_capacity(self.imports.len() + self.syscalls.len());
        settlements.extend(self.imports.iter().map(|import| NativeProviderSettlement {
            provider_execution: &import.execution,
            provider_plan: import.plan,
            realization: NativeBoundaryRealization::NormalizedForeignCall(&import.same_stack),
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
        settlements
    }
}

// Imported user-space callees run on the program's private receiver stack — a
// `.bss` region with no guard page whose size is the admitted peak — so
// unmeasured foreign entries default to this 256 KiB reserve unless a bodyless
// `via` leaf authored `stack N bytes`. Direct syscalls have no user-space
// callee and mint no same-stack reserve.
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
    requirement_identity: std::sync::Arc<str>,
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

#[derive(Clone, Copy)]
struct SelectedPlan<'plan> {
    plan: &'plan ProviderPlan,
    report: u64,
    digest: &'plan [u8; 32],
}

struct DemandedImport<'plan> {
    selected: SelectedPlan<'plan>,
    requirement: &'plan str,
    locator: &'plan target::NormalizedForeignLocator,
    stack_bytes: u64,
}

struct DemandedSyscall<'plan> {
    selected: SelectedPlan<'plan>,
    requirement: &'plan str,
    number: i64,
}

struct CollectedDemandedBindings<'plan> {
    imports: Vec<DemandedImport<'plan>>,
    syscalls: Vec<DemandedSyscall<'plan>>,
    demanded_row_requirements: Vec<&'plan str>,
}

fn collect_demanded_bindings<'plan, S: AsRef<str>>(
    selected: &'plan SelectedProviderPlanFacts,
    demanded: &[S],
) -> CollectedDemandedBindings<'plan> {
    if demanded.is_empty() || selected.plans().is_empty() {
        return CollectedDemandedBindings {
            imports: Vec::new(),
            syscalls: Vec::new(),
            demanded_row_requirements: Vec::new(),
        };
    }
    let mut imports = Vec::new();
    let mut syscalls = Vec::new();
    let mut demanded_row_requirements = Vec::new();
    let demanded_lookup = DemandedLookup::new(demanded);
    // Both views have the selection's canonical plan order. Reuse the
    // admitted digest for every row, including repeated demands on one plan.
    for ((plan, report), digest) in selected
        .plans_with_report_fingerprints()
        .zip(selected.plan_digests())
    {
        let selected = SelectedPlan {
            plan,
            report,
            digest: digest.as_bytes(),
        };
        for row in &plan.rows {
            let requirement = plan.identities.text(row.requirement_identity);
            if !demanded_lookup.contains(requirement) {
                continue;
            }
            demanded_row_requirements.push(requirement);
            match &row.binding {
                ProviderBinding::Import { evaluated } => {
                    imports.push(DemandedImport {
                        selected,
                        requirement,
                        locator: evaluated.locator(),
                        stack_bytes: row.admitted_same_stack_bytes,
                    });
                }
                ProviderBinding::Syscall { number } => {
                    syscalls.push(DemandedSyscall {
                        selected,
                        requirement,
                        number: *number,
                    });
                }
                ProviderBinding::FunctionField { .. }
                | ProviderBinding::CompilerIntrinsic { .. }
                | ProviderBinding::CheckedAdapter { .. } => {}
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
    if let Some(repeated) = names
        .chunk_by(|left, right| left == right)
        .find(|group| group.len() > 1)
    {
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
            selected,
            requirement,
            locator,
            ..
        } = *import;
        let SelectedPlan {
            plan,
            report: plan_report_identity,
            digest,
        } = selected;
        let plan_commitment = SameStackProviderPlanCommitment::from_digest(*digest);
        let locator_digest = locator.identity_digest().as_bytes();
        let execution = SourceEvaluatedBindingExecution {
            requirement_identity: std::sync::Arc::from(requirement),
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
        selected,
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
        let SelectedPlan {
            plan,
            report: plan_report_identity,
            digest,
        } = selected;
        let execution = SourceEvaluatedBindingExecution {
            requirement_identity: std::sync::Arc::from(requirement),
            provider_plan_report_identity: plan_report_identity,
            provider_execution_report_identity: nonzero(fnv1a(&[
                b"source-evaluated-syscall-execution",
                requirement.as_bytes(),
                digest,
            ])),
            provider_execution_report_fingerprint: nonzero(fnv1a(&[
                b"source-evaluated-syscall-fingerprint",
                requirement.as_bytes(),
                digest,
                &number.to_le_bytes(),
            ])),
            boundary_contract_report_fingerprint: nonzero(fnv1a(&[
                b"source-evaluated-syscall-contract",
                digest,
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

#[cfg(test)]
mod tests;
