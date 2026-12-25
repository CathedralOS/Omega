// Enforces the build-time hermeticity floor (no services, no suspension or
// blocking, checked termination, and covered recursive cycles) across a
// `CompilerInvocationScope`.

use super::CompilerInvocationScope;
use semantic_vocabulary::compiler_evaluation::{
    CompilerEvaluationDeclaration, CompilerEvaluationEffects,
};
use terminal_psi::{ProofApplicationScope, ProofDeclarationId};

impl CompilerInvocationScope {
    pub fn require_hermetic(
        &self,
        scope: &ProofApplicationScope,
        name: &str,
        selection_violation: Option<&str>,
    ) -> Result<(), String> {
        let mut effects = CompilerEvaluationEffects::default();
        let mut closure_violation = None;
        // A requirement may occur only as a call, with its implementation in
        // the machine roster. Both parts of a selected call bear effects, but
        // a supplied requirement has no local body to terminate on its own —
        // its concrete implementation carries the `local_terminates` proof.
        let mut reached_public: Vec<_> = self
            .closure
            .invocations
            .iter()
            .filter(|edge| !edge.provider)
            .map(|edge| edge.target.machine())
            .filter(|callee| {
                self.selected
                    .iter()
                    .any(|(requirement, _)| requirement == callee)
            })
            .collect();
        reached_public.sort_unstable();
        reached_public.dedup();
        for (machine, supplied) in self
            .closure
            .machines
            .iter()
            .copied()
            .filter(|machine| reached_public.binary_search(machine).is_err())
            .map(|machine| (machine, false))
            .chain(
                reached_public
                    .iter()
                    .copied()
                    .map(|requirement| (requirement, true)),
            )
        {
            let facts = if supplied {
                declaration(scope, machine)?
            } else {
                evaluation_declaration(scope, machine)?
            };
            for service in &facts.effects.services {
                if !effects.services.contains(service) {
                    effects.services.push(service.clone());
                }
            }
            effects.may_suspend |= facts.effects.may_suspend;
            effects.may_block |= facts.effects.may_block;
            if closure_violation.is_none() {
                closure_violation = facts.linear_carrier.clone();
            }
            if !facts.local_terminates && !supplied && closure_violation.is_none() {
                closure_violation = Some(std::sync::Arc::from(format!(
                    "machine call path `{}` has no ordinary checked `Terminates` guarantee",
                    facts.name
                )));
            }
        }
        let mut pending = Vec::new();
        let mut visited = Vec::new();
        for edge in &self.closure.invocations {
            if covered_recursive_edge(scope, edge) {
                continue;
            }
            pending.clear();
            visited.clear();
            pending.push(&edge.target);
            let mut recurrent = false;
            while let Some(application) = pending.pop() {
                if *application == edge.source {
                    recurrent = true;
                    break;
                }
                if visited.contains(&application) {
                    continue;
                }
                visited.push(application);
                pending.extend(
                    self.closure
                        .invocations
                        .iter()
                        .filter(|next| next.source == *application)
                        .map(|next| &next.target),
                );
            }
            if recurrent {
                closure_violation = Some("recursive machine-call cycle has no ordinary termination proof for its exact selected application edges".into());
                break;
            }
        }
        require_compiler_evaluation_floor(
            name,
            &effects,
            closure_violation.as_deref(),
            selection_violation,
        )
    }
}

fn header(
    scope: &ProofApplicationScope,
    declaration: ProofDeclarationId,
) -> Result<&terminal_psi::ProofCallableHeader, String> {
    let mut headers = scope
        .callable_headers
        .storage_slice()
        .iter()
        .filter(|header| header.declaration == declaration);
    let header = headers
        .next()
        .ok_or("compiler-evaluation declaration has no retained checked facts")?;
    if headers.next().is_some() {
        return Err("compiler-evaluation declaration has competing checked facts".into());
    }
    Ok(header)
}

pub fn declaration(
    scope: &ProofApplicationScope,
    declaration: ProofDeclarationId,
) -> Result<&CompilerEvaluationDeclaration, String> {
    header(scope, declaration)?
        .compiler_evaluation
        .as_ref()
        .map_err(ToString::to_string)
}

// Build checks source selection after its own provider admission.
// Pure evaluation must also carry an eligible executable closure.
pub fn evaluation_declaration(
    scope: &ProofApplicationScope,
    declaration_id: ProofDeclarationId,
) -> Result<&CompilerEvaluationDeclaration, String> {
    let facts = declaration(scope, declaration_id)?;
    if let Some(reason) = &facts.invocation_refusal {
        return Err(reason.to_string());
    }
    Ok(facts)
}

fn covered_recursive_edge(
    scope: &ProofApplicationScope,
    edge: &proof_applications::ProofInvocationEdge<ProofDeclarationId>,
) -> bool {
    if edge.provider {
        return false;
    }
    let Some(ordinal) = edge
        .call_ordinal
        .and_then(|ordinal| u32::try_from(ordinal).ok())
    else {
        return false;
    };
    let source = edge.source.machine();
    let target = edge.target.machine();
    scope
        .recursive_components
        .storage_slice()
        .iter()
        .any(|component| {
            let members = scope.recursive_members.span_or_empty(component.members);
            members.contains(&source)
                && members.contains(&target)
                && scope
                    .recursive_calls
                    .span_or_empty(component.calls)
                    .iter()
                    .any(|call| {
                        call.caller == source
                            && call.callee == target
                            && call.call_ordinal == ordinal
                    })
        })
}

fn require_compiler_evaluation_floor(
    machine: &str,
    effects: &CompilerEvaluationEffects,
    closure_violation: Option<&str>,
    selection_violation: Option<&str>,
) -> Result<(), String> {
    if effects.services.is_empty()
        && !effects.may_suspend
        && !effects.may_block
        && closure_violation.is_none()
        && selection_violation.is_none()
    {
        return Ok(());
    }
    let mut violations = Vec::new();
    if !effects.services.is_empty() {
        violations.push(format!("service reach [{}]", effects.services.join(", ")));
    }
    if effects.may_suspend {
        violations.push("may suspend".to_owned());
    }
    if effects.may_block {
        violations.push("may block".to_owned());
    }
    violations.extend(closure_violation.map(str::to_owned));
    violations.extend(selection_violation.map(str::to_owned));
    if violations.is_empty() {
        return Ok(());
    }
    Err(format!(
        "machine `{machine}` is not build-time admissible: {}; build-time evaluation requires empty service reach, no possible suspension or blocking, ordinary checked termination, no unadmitted linear runtime carrier, and admitted declaration-selection authority across the complete call closure",
        violations.join("; ")
    ))
}
