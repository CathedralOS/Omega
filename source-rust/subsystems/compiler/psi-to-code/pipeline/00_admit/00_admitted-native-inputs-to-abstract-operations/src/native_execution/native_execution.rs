// Establishes the target-selected execution reach and bound provider tables for
// an authorized program (`prepare_program`) or an individual exported callable
// (`prepare_callable`) before the driver evaluates scalars or lowers bodies.
//
// For a full program, we derive the `NativeExecutionScope` from the proposal's
// scope source, bind every reachable boundary requirement through
// `provider_bindings::bind`, and then verify invocation progress over the
// reachable `provider_candidates` rows. Executables are checked under
// `ProgressScope::Executable`, while components, shared libraries, and
// per-callable exports use `ProgressScope::OpenInterface` because external
// callers may invoke exported entries directly.
//
// Scope boundary: this module only derives execution scope, binds reachable
// providers, and enforces invocation-progress checks. It does not evaluate
// folded scalars, select instructions, or lower machine bodies.
use diagnostics::Diagnostic;
use native_execution_scope::derive_native_scope;
use target_bound_program::PreparedNativeExecution;
use target_bound_program::issuer::BINDER;
use target_bound_proposal::TerminalNativeRealizationProposal;

mod provider_bindings;

pub type BoundNativeCallable<'a> =
    target_bound_program::BoundNativeCallable<'a, TerminalNativeRealizationProposal>;

pub fn prepare_program(
    proposal: &TerminalNativeRealizationProposal,
    authorization: &psi_authorization::AdmittedTerminalArtifact,
) -> Result<PreparedNativeExecution, Vec<Diagnostic>> {
    let binding = proposal.scope_source().program(authorization)?;
    let scope = derive_native_scope(binding)?;
    let program = provider_bindings::bind(proposal, authorization, scope)?;
    let root = proposal.scope_source().root();
    let progress_scope = match root {
        target_bound_program::NativeRoot::Program(_) => {
            psi_provider_selections::ProgressScope::Executable
        }
        target_bound_program::NativeRoot::Component { .. }
        | target_bound_program::NativeRoot::SharedLibrary { .. } => {
            psi_provider_selections::ProgressScope::OpenInterface
        }
    };
    let artifact = authorization.artifact();
    // :ProgressCheck — Filter `provider_candidates` down to the positions
    // inside this reach, sort by boundary slot for binary search, and verify
    // that no invocation cycle or missing step blocks progress from the entry.
    let mut candidates = artifact
        .semantic_module()
        .interfaces
        .provider_candidates
        .iter()
        .enumerate()
        .filter(|(index, _)| program.scope().reach().contains_candidate_position(*index))
        .map(|(_, row)| (row.boundary, row.candidate))
        .collect::<Vec<_>>();
    if !candidates.is_sorted_by_key(|(slot, _)| *slot) {
        candidates.sort_unstable_by_key(|(slot, _)| *slot);
    }
    if let Some(failure) = psi_provider_selections::invocation_progress_failure(
        artifact.view(),
        root.semantic_entry(),
        progress_scope,
        proposal
            .component_imports()
            .iter()
            .flat_map(|import| import.calls()),
        |slot| {
            candidates
                .binary_search_by_key(&slot, |(slot, _)| *slot)
                .ok()
                .map(|index| candidates[index].1)
        },
    ) {
        return Err(vec![
            Diagnostic::error(failure.to_string())
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetBindingInvalid),
        ]);
    }
    Ok(program)
}

pub fn prepare_callable<'a>(
    proposal: &'a TerminalNativeRealizationProposal,
    execution: &'a PreparedNativeExecution,
    artifact: &'a terminal_codec::CanonicalTerminalArtifact,
    entry: terminal_psi::TargetMachineCallable,
) -> Result<BoundNativeCallable<'a>, Vec<Diagnostic>> {
    let binding =
        execution
            .checked_providers()
            .callable(artifact, proposal.scope_source(), entry)?;
    let scope = derive_native_scope(binding)?;
    let coverage =
        provider_bindings::callable_coverage(proposal, artifact, &scope, execution.selection())?;
    if let terminal_psi::TargetMachineCallable::Machine(entry_machine) = entry {
        // :ProgressCheck
        let mut candidates = artifact
            .semantic_module()
            .interfaces
            .provider_candidates
            .iter()
            .enumerate()
            .filter(|(index, _)| scope.reach().contains_candidate_position(*index))
            .map(|(_, row)| (row.boundary, row.candidate))
            .collect::<Vec<_>>();
        if !candidates.is_sorted_by_key(|(slot, _)| *slot) {
            candidates.sort_unstable_by_key(|(slot, _)| *slot);
        }
        if let Some(failure) = psi_provider_selections::invocation_progress_failure(
            artifact.view(),
            entry_machine,
            psi_provider_selections::ProgressScope::OpenInterface,
            proposal
                .component_imports()
                .iter()
                .flat_map(|import| import.calls()),
            |slot| {
                candidates
                    .binary_search_by_key(&slot, |(slot, _)| *slot)
                    .ok()
                    .map(|index| candidates[index].1)
            },
        ) {
            return Err(vec![
                Diagnostic::error(failure.to_string())
                    .with_refusal_kind(diagnostics::NativeRefusalKind::TargetBindingInvalid),
            ]);
        }
    }
    Ok(target_bound_program::BoundNativeCallable::from_binding(
        BINDER, proposal, execution, artifact, entry, scope, coverage,
    ))
}
