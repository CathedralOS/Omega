// Proof-declaration closure and hermeticity checks for build-time evaluation roots.
//
// Given a `ProofApplicationScope`, a root `ProofDeclarationId`, and the caller's
// boundary-to-machine provider selections, we resolve the provider edges, compute
// the reachable invocation closure (`ProofApplicationReachability`), and gather
// every machine, call, state symbol, and transitive declaration dependency
// needed to evaluate that root. Hermeticity enforcement over that closure
// (empty service reach, no suspension/blocking, checked termination, and
// recursive-edge coverage) lives in `requirements.rs`.

// This module operates on the proof-application scope rather than lowered
// `TerminalMachine` blocks. Crash-route exclusion for the emitted root body
// is checked separately in `evaluation_crashes`.

use terminal_psi::{ProofApplicationScope, ProofDeclarationId};

mod requirements;
pub use requirements::{declaration, evaluation_declaration};

pub struct CompilerInvocationScope {
    pub selected: Vec<(ProofDeclarationId, ProofDeclarationId)>, // `(requirement, supplied_impl)` provider bindings.
    pub closure: proof_applications::ProofApplicationReachability<ProofDeclarationId>, // Reachable machines and invocation edges from root.
    pub dependencies: Vec<ProofDeclarationId>, // All declarations and state symbols retained for this evaluation.
}

pub fn compiler_invocation_scope<'target>(
    scope: &ProofApplicationScope,
    target: impl Into<Option<&'target str>>,
    providers: impl IntoIterator<
        Item = (
            semantic_vocabulary::BoundaryMachineId,
            semantic_vocabulary::MachineId,
        ),
    >,
    root: ProofDeclarationId,
) -> Result<CompilerInvocationScope, String> {
    let _ = target.into();
    let root = scope
        .plan
        .callable(root)
        .ok_or("compiler-evaluation declaration has no body in the requested target scope")?;
    let selected = crate::scalar_conditions::proof_provider_edges(scope, providers)?;
    let closure = scope
        .applications()
        .invocation_reachability(&selected, &[root]);
    let mut dependencies = Vec::with_capacity(closure.machines.len() + closure.calls.len());
    dependencies.extend_from_slice(&closure.machines);
    dependencies.extend_from_slice(&closure.calls);
    for machine in scope.plan.machines.storage_slice() {
        if closure.machines.contains(&machine.machine) {
            dependencies.extend_from_slice(scope.plan.symbols.span_or_empty(machine.states));
        }
    }
    let retained = scope.plan.declaration_closure(&dependencies);
    dependencies.extend(retained);
    Ok(CompilerInvocationScope {
        selected,
        closure,
        dependencies,
    })
}
