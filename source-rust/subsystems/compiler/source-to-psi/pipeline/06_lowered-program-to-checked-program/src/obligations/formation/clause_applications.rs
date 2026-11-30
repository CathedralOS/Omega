//! Form each source call before its unfolded value can supply an assumption.

use super::{Facts, Scope};
use crate::ProofSearchActivity;
use terminal_check_tables::{Checked, program::ClauseApplications};
use terminal_psi::TerminalModule;
use terminal_semantics::substitution::clauses::substitute_clause;

pub(super) fn check(
    module: &TerminalModule,
    declarations: &[ClauseApplications],
    activity: &mut ProofSearchActivity,
) -> Checked<()> {
    for declaration in declarations {
        let mut scope = Scope::for_signature(
            module,
            declaration.diagnostic,
            declaration.inputs.clone(),
            &declaration.places,
            &declaration.result,
            activity,
        );
        for call in &declaration.calls {
            scope.completion = call.at_completion;
            scope.facts = Facts::default();
            scope.clauses(&call.premises, "clause call premises")?;
            let form = |scope: &mut Scope<'_, '_>| {
                let requirement = substitute_clause(&call.requirement, scope)?;
                scope.prove_requirement(
                    &requirement,
                    "called machine in a clause has an unproved precondition",
                )
            };
            form(&mut scope).map_err(|error| {
                scope
                    .error(error, "clause application")
                    .with_source_span(call.source)
            })?;
        }
    }
    Ok(())
}
