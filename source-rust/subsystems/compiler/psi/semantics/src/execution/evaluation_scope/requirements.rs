//! Hermetic execution requirements shared by checked source calls and scalar applications.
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
        // A requirement may occur only as a call, with its implementation
        // in the machine roster. Both parts of a selected call bear effects.
        let reached_public: std::collections::BTreeSet<_> = self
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
        for (machine, supplied) in self
            .closure
            .machines
            .iter()
            .copied()
            .filter(|machine| !reached_public.contains(machine))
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
                closure_violation = Some(format!(
                    "machine call path `{}` has no ordinary checked `Terminates` guarantee",
                    facts.name
                ));
            }
        }
        for edge in &self.closure.invocations {
            let mut pending = vec![edge.target.clone()];
            let mut visited = Vec::new();
            let mut recurrent = false;
            while let Some(application) = pending.pop() {
                if application == edge.source {
                    recurrent = true;
                    break;
                }
                if visited.contains(&application) {
                    continue;
                }
                visited.push(application.clone());
                pending.extend(
                    self.closure
                        .invocations
                        .iter()
                        .filter(|next| next.source == application)
                        .map(|next| next.target.clone()),
                );
            }
            if recurrent && !covered_recursive_edge(scope, edge) {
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
        .iter()
        .filter_map(|(_, header)| (header.declaration == declaration).then_some(header));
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
        .map_err(Clone::clone)
}

// Build checks source selection after its own provider admission.
// Pure evaluation must also carry an eligible executable closure.
pub fn evaluation_declaration(
    scope: &ProofApplicationScope,
    declaration_id: ProofDeclarationId,
) -> Result<&CompilerEvaluationDeclaration, String> {
    let facts = declaration(scope, declaration_id)?;
    if let Some(reason) = &facts.invocation_refusal {
        return Err(reason.clone());
    }
    Ok(facts)
}

fn covered_recursive_edge(
    scope: &ProofApplicationScope,
    edge: &proof_applications::ProofInvocationEdge<ProofDeclarationId>,
) -> bool {
    let Some(ordinal) = edge
        .call_ordinal
        .and_then(|ordinal| u32::try_from(ordinal).ok())
    else {
        return false;
    };
    !edge.provider
        && scope.recursive_components.iter().any(|(_, component)| {
            let members = scope.recursive_members.span_or_empty(component.members);
            members.contains(&edge.source.machine())
                && members.contains(&edge.target.machine())
                && scope
                    .recursive_calls
                    .span_or_empty(component.calls)
                    .iter()
                    .any(|call| {
                        call.caller == edge.source.machine()
                            && call.callee == edge.target.machine()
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
