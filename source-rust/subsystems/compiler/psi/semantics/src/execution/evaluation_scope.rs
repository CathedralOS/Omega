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
    let mut dependencies = closure.machines.clone();
    dependencies.extend(closure.calls.iter().copied());
    for (_, machine) in scope.plan.machines.iter() {
        if closure.machines.contains(&machine.machine) {
            dependencies.extend(
                scope
                    .plan
                    .symbols
                    .span_or_empty(machine.states)
                    .iter()
                    .copied(),
            );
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
