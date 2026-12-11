/*
    We validate consumer-scoped semantic-binding policy inputs
    (`semantic_bindings_by_consumer`) and derive non-authoritative semantic
    binding proposals (`candidate_semantic_binding_inputs`) from the preliminary
    discovery review pass for the bound recompilation pass.

    Only the closure's Product root occurrence may carry terminal-authority
    permission proposals (for `ProcessExit` / `Console` exit-binding leaves or
    settled `FilesystemHost` / `TimeHost` cohort permission tables) into root
    policy, because permissions are the consuming project's decision and every
    package's open permissions propagate into one root policy where duplicate
    rows would be rejected. Non-root or Build occurrences have their proposed
    terminal-authority permissions cleared before recompilation.
*/

use super::{CompileResolvedPackageReviewsError, CompilerIssuedPackageReviewSet};
use crate::declarations::{DependencyPurpose, PackageKey};
use crate::lock::{PackageCheckedContext, PackageOccurrenceRoster};
use crate::resolution::graph::ExactTargetPackageSourceClosure;
use build_providers::acceptance::{AcceptedSemanticBinding, AcceptedSemanticBindingRole};
use provider_admission::{filesystem_host_permission_rows, time_host_permission_rows};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ConsumerScopedSemanticBindingReviewInput {
    consumer: PackageKey,
    checked_context: PackageCheckedContext,
    binding: AcceptedSemanticBinding,
}

impl ConsumerScopedSemanticBindingReviewInput {
    pub fn new(
        consumer: PackageKey,
        checked_context: PackageCheckedContext,
        binding: AcceptedSemanticBinding,
    ) -> Self {
        Self {
            consumer,
            checked_context,
            binding,
        }
    }

    pub fn consumer(&self) -> &PackageKey {
        &self.consumer
    }

    pub const fn checked_context(&self) -> PackageCheckedContext {
        self.checked_context
    }

    pub fn binding(&self) -> &AcceptedSemanticBinding {
        &self.binding
    }
}

pub(super) type ConsumerSemanticBindings = Vec<(
    (PackageKey, DependencyPurpose),
    Vec<AcceptedSemanticBinding>,
)>;

pub(super) fn semantic_bindings_by_consumer(
    target_closure: &ExactTargetPackageSourceClosure<'_>,
    execution_profile: Option<target::TargetProfile>,
    roster: &PackageOccurrenceRoster,
    inputs: &[ConsumerScopedSemanticBindingReviewInput],
) -> Result<ConsumerSemanticBindings, CompileResolvedPackageReviewsError> {
    if inputs.is_empty() {
        return Ok(Vec::new());
    }
    let mut seen_roles: Vec<(&PackageKey, DependencyPurpose, AcceptedSemanticBindingRole)> =
        Vec::with_capacity(inputs.len());
    let mut bindings_by_consumer: ConsumerSemanticBindings = Vec::new();
    let closure = target_closure.source_closure();
    for input in inputs {
        let consumer = input.consumer();
        let role = input.binding().role();
        if closure.custody(consumer).is_none() {
            return Err(CompileResolvedPackageReviewsError::new(
                crate::review::CompileResolvedPackageReviewCause::SemanticBindingConsumerAbsent {
                    consumer: consumer.clone(),
                    role,
                },
            ));
        }
        let context = input.checked_context();
        let expected_target = match context.purpose() {
            DependencyPurpose::Product => Some(target_closure.target_profile()),
            DependencyPurpose::Build => execution_profile,
        };
        if !roster.is_occurrence(consumer, context.purpose())
            || Some(context.target()) != expected_target
            || context.build_execution_profile() != execution_profile
        {
            return Err(CompileResolvedPackageReviewsError::new(
                crate::review::CompileResolvedPackageReviewCause::SemanticBindingContextMismatch {
                    consumer: consumer.clone(),
                    role,
                },
            ));
        }
        let role_key = (consumer, context.purpose(), role);
        if seen_roles.last().is_some_and(|last| *last < role_key) {
            seen_roles.push(role_key);
        } else {
            match seen_roles.binary_search(&role_key) {
                Ok(_) => {
                    return Err(CompileResolvedPackageReviewsError::new(
                        crate::review::CompileResolvedPackageReviewCause::DuplicateConsumerSemanticBindingRole {
                            consumer: consumer.clone(),
                            role,
                        },
                    ));
                }
                Err(position) => seen_roles.insert(position, role_key),
            }
        }
        let purpose = context.purpose();
        match bindings_by_consumer.last_mut() {
            Some(((last_consumer, last_purpose), last_bindings)) => {
                match (*last_consumer)
                    .cmp(consumer)
                    .then_with(|| (*last_purpose).cmp(&purpose))
                {
                    std::cmp::Ordering::Equal => last_bindings.push(input.binding().clone()),
                    std::cmp::Ordering::Less => bindings_by_consumer
                        .push(((consumer.clone(), purpose), vec![input.binding().clone()])),
                    std::cmp::Ordering::Greater => {
                        match bindings_by_consumer.binary_search_by(
                            |((candidate, existing_purpose), _)| {
                                candidate
                                    .cmp(consumer)
                                    .then_with(|| existing_purpose.cmp(&purpose))
                            },
                        ) {
                            Ok(position) => bindings_by_consumer[position]
                                .1
                                .push(input.binding().clone()),
                            Err(position) => bindings_by_consumer.insert(
                                position,
                                ((consumer.clone(), purpose), vec![input.binding().clone()]),
                            ),
                        }
                    }
                }
            }
            None => {
                bindings_by_consumer
                    .push(((consumer.clone(), purpose), vec![input.binding().clone()]));
            }
        }
    }
    Ok(bindings_by_consumer)
}

pub(super) fn candidate_semantic_binding_inputs(
    preliminary: &CompilerIssuedPackageReviewSet,
    root: &PackageKey,
) -> Result<Vec<ConsumerScopedSemanticBindingReviewInput>, CompileResolvedPackageReviewsError> {
    let mut inputs = Vec::new();
    let mut empty_identities: Option<terminal_psi::TerminalIdentityTable> = None;
    for review in preliminary.reviews() {
        let is_root_product = review.key() == root
            && review.checked_context().purpose() == DependencyPurpose::Product;
        for candidate in &review.semantic_binding_candidates {
            let mut binding = candidate.binding().clone();
            let role = binding.role();
            if is_root_product {
                if matches!(
                    role,
                    AcceptedSemanticBindingRole::FilesystemHostService
                        | AcceptedSemanticBindingRole::TimeHostService
                ) {
                    let mut permission_identities =
                        terminal_psi::TerminalIdentityTableBuilder::default();
                    let settled_permission_rows = match role {
                        AcceptedSemanticBindingRole::FilesystemHostService => {
                            filesystem_host_permission_rows(
                                candidate.service_schema(),
                                &mut permission_identities,
                            )
                            .ok()
                        }
                        AcceptedSemanticBindingRole::TimeHostService => time_host_permission_rows(
                            candidate.service_schema(),
                            &mut permission_identities,
                        )
                        .ok(),
                        _ => None,
                    };
                    let permissions = settled_permission_rows.ok_or_else(|| {
                        CompileResolvedPackageReviewsError::new(crate::review::CompileResolvedPackageReviewCause::InvalidCandidateSemanticBinding {
                            consumer: review.key().clone(),
                            role,
                        })
                    })?;
                    binding = binding
                        .with_terminal_authority_permissions(
                            permissions,
                            &permission_identities.snapshot(),
                        )
                        .map_err(|_| {
                            CompileResolvedPackageReviewsError::new(crate::review::CompileResolvedPackageReviewCause::InvalidCandidateSemanticBinding {
                                consumer: review.key().clone(),
                                role,
                            })
                        })?;
                }
            } else if !binding.terminal_authority_permissions().is_empty() {
                let cleared_identities = empty_identities.get_or_insert_with(|| {
                    terminal_psi::TerminalIdentityTable::from(vec![String::new()])
                });
                binding = binding
                    .with_terminal_authority_permissions(Vec::new(), cleared_identities)
                    .map_err(|_| {
                        CompileResolvedPackageReviewsError::new(crate::review::CompileResolvedPackageReviewCause::InvalidCandidateSemanticBinding {
                            consumer: review.key().clone(),
                            role,
                        })
                    })?;
            }
            inputs.push(ConsumerScopedSemanticBindingReviewInput::new(
                review.key().clone(),
                review.checked_context(),
                binding,
            ));
        }
    }
    Ok(inputs)
}
