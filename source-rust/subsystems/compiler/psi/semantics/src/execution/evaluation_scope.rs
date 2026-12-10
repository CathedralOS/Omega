//! Read the proof declarations an evaluation entry demands for a particular dispatch selection.
use terminal_psi::{ProofApplicationScope, ProofDeclarationId};

mod requirements;
pub use requirements::{declaration, evaluation_declaration};

pub struct CompilerInvocationScope {
    pub selected: Vec<(ProofDeclarationId, ProofDeclarationId)>,
    pub closure: proof_applications::ProofApplicationReachability<ProofDeclarationId>,
    pub dependencies: Vec<ProofDeclarationId>,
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
