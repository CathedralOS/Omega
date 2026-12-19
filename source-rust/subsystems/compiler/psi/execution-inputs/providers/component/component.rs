// We match a checked receiving boundary in one execution artifact against a
// selected provider in a separately published artifact, retaining both the
// artifact-local domain membership maps (`memberships`) and the supplier's
// synchronization/progress summary (`ImportProgress`).
//
// `admit_component_provider` verifies requirement name, nominal owner, checked
// callable contract, completion/termination flags, scalar parameters, boundary
// memberships, and result lifetimes before admitting the provider selection inside
// the supplying artifact. It then classifies the supplier body's progress contract
// (`Closed`, `Waiting`, `Effects`, `LockOrder`, or `Unresolved`) so
// `invocation_progress_failure` can check caller-side wait freedom without
// inspecting the supplier's module again.
//
// Scope boundary: this module admits cross-artifact component boundaries and
// projects their synchronization summaries; it does not resolve intra-artifact
// provider closure (`logical_reach`) or package dependency ceilings
// (`dependency_reach`).

mod memberships;

use semantic_vocabulary::{BoundaryMachineId, MachineId};
use terminal_codec::{TerminalArtifactView, TerminalExecutionIdentity, TerminalExecutionView};
use terminal_psi::TerminalPsiIdentity;
use terminal_semantics::synchronization::{
    LockOrderSummary, NormalEffects, PrivateWaitFailure, ProgressScope, SelectedCall, SpinWait,
    component_lock_order, component_normal_effects, component_spin_wait, private_wait_failure,
};

use crate::{
    AdmittedProviderSelections, ProviderInstallationSelection, admit_provider_installation,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedComponentProvider {
    receiver: TerminalExecutionIdentity,
    receiving_boundary: BoundaryMachineId,
    provider: TerminalPsiIdentity,
    provider_boundary: BoundaryMachineId,
    candidate: MachineId,
    selection: AdmittedProviderSelections,
    progress: ImportProgress, // Cached synchronization/progress classification of `candidate` in `provider`.
    input_memberships: memberships::InputMemberships, // Per-parameter `(receiver_domain, provider_domain)` maps.
    result_memberships: memberships::Memberships, // `(provider_domain, receiver_domain)` map for structural results.
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ImportProgress {
    Closed,
    Waiting(SpinWait),
    Effects(
        std::sync::Arc<NormalEffects>,
        Option<std::sync::Arc<LockOrderSummary>>,
    ),
    LockOrder(std::sync::Arc<LockOrderSummary>),
    Unresolved,
}

impl AdmittedComponentProvider {
    pub const fn receiver(&self) -> &TerminalExecutionIdentity {
        &self.receiver
    }
    pub const fn receiving_boundary(&self) -> BoundaryMachineId {
        self.receiving_boundary
    }
    pub const fn provider(&self) -> TerminalPsiIdentity {
        self.provider
    }
    pub const fn provider_boundary(&self) -> BoundaryMachineId {
        self.provider_boundary
    }
    pub const fn candidate(&self) -> MachineId {
        self.candidate
    }
    pub const fn selection(&self) -> &AdmittedProviderSelections {
        &self.selection
    }

    /// A nested invocation may rely on its caller only when the receiving
    /// judgment checked the exact projected input obligation.
    pub fn invocation_scope(&self) -> ProgressScope {
        match self.progress {
            ImportProgress::Waiting(_) => ProgressScope::OpenInterface,
            ImportProgress::Effects(ref effects, ref lock_order) => {
                if effects.requires_progress()
                    || lock_order
                        .as_ref()
                        .is_some_and(|s| s.has_progress_obligation())
                {
                    ProgressScope::OpenInterface
                } else {
                    ProgressScope::Executable
                }
            }
            ImportProgress::LockOrder(ref summary) => {
                if summary.has_progress_obligation() {
                    ProgressScope::OpenInterface
                } else {
                    ProgressScope::Executable
                }
            }
            ImportProgress::Closed | ImportProgress::Unresolved => ProgressScope::Executable,
        }
    }

    pub fn input_membership(
        &self,
        input: usize,
        domain: semantic_vocabulary::StructuralDomainId,
    ) -> Option<semantic_vocabulary::StructuralDomainId> {
        self.input_memberships
            .get(input)?
            .iter()
            .find(|(source, _)| *source == domain)
            .map(|(_, target)| *target)
    }
    pub fn result_membership(
        &self,
        domain: semantic_vocabulary::StructuralDomainId,
    ) -> Option<semantic_vocabulary::StructuralDomainId> {
        self.result_memberships
            .iter()
            .find(|(source, _)| *source == domain)
            .map(|(_, target)| *target)
    }
}

pub fn admit_component_provider<'receiver>(
    receiver: impl Into<TerminalExecutionView<'receiver>>,
    receiving_boundary: BoundaryMachineId,
    provider: TerminalArtifactView<'_>,
    selected: &ProviderInstallationSelection,
) -> Result<AdmittedComponentProvider, String> {
    let receiver = receiver.into();
    let receiving = receiver
        .module()
        .boundary_machine(receiving_boundary)
        .ok_or("component import names no receiving boundary")?;
    let supplying = provider
        .module()
        .boundary_machine(selected.boundary)
        .ok_or("component export names no producing boundary")?;
    let left = &receiver.module().identities;
    let right = &provider.module().identities;
    if !left
        .text(receiving.identity)
        .zip(right.text(supplying.identity))
        .is_some_and(|(left, right)| !left.is_empty() && left == right)
        || !receiving
            .owner
            .same_identity_as(left, &supplying.owner, right)
    {
        return Err("component import/export name different requirement declarations".into());
    }
    let (Some(receiving_contract), Some(supplying_contract)) =
        (&receiving.declaration, &supplying.declaration)
    else {
        return Err("component import/export lacks a checked callable contract".into());
    };
    if !receiving_contract.same_identity_as(
        receiver.module(),
        supplying_contract,
        provider.module(),
    ) || receiving.completion != supplying.completion
        || receiving.unconditional_termination != supplying.unconditional_termination
        || receiving.parameter_order != supplying.parameter_order
        || receiving.scalar_parameters != supplying.scalar_parameters
    {
        return Err("component import/export checked callable contracts differ".into());
    }
    if !terminal_semantics::same_boundary_memberships(
        receiver.module(),
        receiving,
        provider.module(),
        supplying,
    )? {
        return Err("component import/export input or normal-result memberships differ".into());
    }
    if !terminal_semantics::boundary_result_lifetimes_match(
        receiver.module(),
        receiving,
        provider.module(),
        supplying,
    )
    .map_err(str::to_owned)?
    {
        return Err("component import/export declared result lifetimes differ".into());
    }
    let selection = admit_provider_installation(provider, std::slice::from_ref(selected))
        .map_err(|error| format!("component export provider admission: {error:?}"))?;
    let input_memberships = memberships::admit_input_memberships(
        receiver.module(),
        receiving,
        provider.module(),
        supplying,
    )?;
    let result_memberships = memberships::admit_result_memberships(
        receiver.module(),
        receiving,
        provider.module(),
        supplying,
    )?;
    Ok(AdmittedComponentProvider {
        receiver: receiver.custody_identity(),
        receiving_boundary,
        provider: provider.identity(),
        provider_boundary: selected.boundary,
        candidate: selected.candidate,
        selection,
        progress: if let Some(wait) = component_spin_wait(
            receiver.module(),
            receiving,
            provider.module(),
            selected.candidate,
        ) {
            ImportProgress::Waiting(wait)
        } else if let Some(effects) = component_normal_effects(
            receiver.module(),
            receiving,
            provider.module(),
            selected.candidate,
        ) {
            let lock_order = component_lock_order(
                receiver.module(),
                receiving,
                provider.module(),
                selected.candidate,
            )
            .map(std::sync::Arc::new);
            if lock_order.is_none()
                && terminal_semantics::synchronization::lock_order_summary(
                    provider.module(),
                    selected.candidate,
                    |_| None,
                )
                .is_none_or(|summary| summary.has_nontrivial_summary())
            {
                ImportProgress::Unresolved
            } else {
                ImportProgress::Effects(std::sync::Arc::new(effects), lock_order)
            }
        } else if let Some(summary) = component_lock_order(
            receiver.module(),
            receiving,
            provider.module(),
            selected.candidate,
        ) {
            // A summary without a caller-side progress obligation still relies
            // on the supplier body itself having no unproved local waits.
            if !summary.has_progress_obligation()
                && private_wait_failure(
                    provider.module(),
                    selected.candidate,
                    ProgressScope::Executable,
                    |_| None,
                )
                .is_some()
            {
                ImportProgress::Unresolved
            } else {
                ImportProgress::LockOrder(std::sync::Arc::new(summary))
            }
        } else if private_wait_failure(
            provider.module(),
            selected.candidate,
            ProgressScope::Executable,
            |_| None,
        )
        .is_some()
            || terminal_semantics::synchronization::lock_order_summary(
                provider.module(),
                selected.candidate,
                |_| None,
            )
            .is_none_or(|summary| summary.has_nontrivial_summary())
        {
            ImportProgress::Unresolved
        } else {
            ImportProgress::Closed
        },
        input_memberships,
        result_memberships,
    })
}

/// Check calls from the supplied starting point with the installed provider bodies.
/// A readiness starting point describes a conditional suffix. Only the receiving
/// interpreter can attest that its own activation actually reached those sites.
/// Only a selection admitted for this receiver can describe one of its calls.
/// Missing, opaque and unrecognized suppliers leave that call unknown.
pub fn invocation_progress_failure<'a, 'receiver, 'start>(
    receiver: impl Into<TerminalExecutionView<'receiver>>,
    start: impl Into<terminal_semantics::synchronization::ProgressStart<'start>>,
    scope: ProgressScope,
    installed: impl IntoIterator<Item = &'a AdmittedComponentProvider>,
    local: impl Fn(BoundaryMachineId) -> Option<MachineId>,
) -> Option<PrivateWaitFailure> {
    let receiver = receiver.into();
    let identity = receiver.custody_identity();
    let mut imports: Vec<_> = installed
        .into_iter()
        .filter(|supplier| supplier.receiver() == &identity)
        .collect();
    if imports.len() > 1 && !imports.is_sorted_by_key(|supplier| supplier.receiving_boundary) {
        imports.sort_unstable_by_key(|supplier| supplier.receiving_boundary);
    }
    private_wait_failure(receiver.module(), start, scope, |slot| {
        if imports.is_empty()
            || slot < imports[0].receiving_boundary
            || slot > imports[imports.len() - 1].receiving_boundary
        {
            return local(slot).map(SelectedCall::Local);
        }
        let first = if imports[0].receiving_boundary == slot {
            0
        } else if imports.len() == 1 {
            return local(slot).map(SelectedCall::Local);
        } else {
            1 + imports[1..].partition_point(|supplier| supplier.receiving_boundary < slot)
        };
        let Some(supplier) = imports
            .get(first)
            .filter(|supplier| supplier.receiving_boundary == slot)
        else {
            return local(slot).map(SelectedCall::Local);
        };
        if imports
            .get(first + 1)
            .is_some_and(|other| other.receiving_boundary == slot)
        {
            return Some(SelectedCall::UnresolvedImport);
        }
        match &supplier.progress {
            ImportProgress::Closed => None,
            ImportProgress::Waiting(wait) => Some(SelectedCall::ImportedWait(wait.clone())),
            ImportProgress::Effects(effects, lock_order) => Some(SelectedCall::ImportedEffects(
                effects.clone(),
                lock_order.clone(),
            )),
            ImportProgress::LockOrder(summary) => {
                Some(SelectedCall::ImportedLockOrder(summary.clone()))
            }
            ImportProgress::Unresolved => Some(SelectedCall::UnresolvedImport),
        }
    })
}
