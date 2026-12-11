/*
    Domain access policy selection.

    `access Policy` names one named implementation (`Policy satisfies
    AccessPolicy { .. }`) by ordinary namespace selection
    (`access.md`, "The `access` clause selects one ordinary named policy
    implementation"). Which trait that implementation satisfies is checked
    by whoever evaluates its plan; nothing here reads the plan.
*/

use crate::source_resolved::SymbolResolvedTrees;
use crate::source_symbols::JoinedPath;
use diagnostics::Diagnostic;
use symbols::SymbolHandle;

pub(crate) fn normalize_domain_establishment_routes(
    program: &mut SymbolResolvedTrees,
    first_domain: usize,
) -> Result<(), Diagnostic> {
    if first_domain >= program.domain_definitions.len() {
        return Ok(());
    }
    let policies = select_access_policies(program, first_domain)?;
    if policies.is_empty() {
        return Ok(());
    }

    let mut next_policy = 0;
    let mut ordinal = 0;
    program.domain_definitions.for_each_mut(|domain| {
        let current = ordinal;
        ordinal += 1;
        if current < first_domain {
            return;
        }
        if let Some(policy) = &mut domain.access_policy
            && let Some(&(owner, implementation)) = policies.get(next_policy)
            && owner == domain.symbol
        {
            policy.symbol = implementation;
            next_policy += 1;
        }
    });
    Ok(())
}

fn select_access_policies(
    program: &SymbolResolvedTrees,
    first_domain: usize,
) -> Result<Vec<(SymbolHandle, SymbolHandle)>, Diagnostic> {
    let mut selected = Vec::new();
    for domain in program.domain_definitions.iter().skip(first_domain) {
        let Some(policy) = &domain.access_policy else {
            continue;
        };
        let rendered = policy.path.joined_path();
        let use_span = policy
            .path
            .last()
            .expect("an access policy path is nonempty")
            .source_span();
        if domain.alias.is_some() {
            return Err(Diagnostic::error(format!(
                "domain alias `{}` cannot select an access policy; a policy belongs to its atomic declarations",
                domain.name
            ))
            .with_source_span(use_span)
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidDomainAccessPolicy));
        }
        let lookup = program
            .symbols
            .lookup_signature_free_top_level_from_source_matching(
                &rendered,
                &[symbols::SymbolKind::Conformance],
                use_span,
                |_| true,
            );
        match lookup {
            crate::source_symbols::SymbolLookup::Unique(implementation) => {
                selected.push((domain.symbol, implementation));
            }
            crate::source_symbols::SymbolLookup::NotFound => {
                return Err(Diagnostic::error(format!(
                    "domain `{}` access policy `{rendered}` names no implementation; write `{rendered} satisfies AccessPolicy {{ ... }}` or import the one meant",
                    domain.name
                ))
                .with_source_span(use_span)
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidDomainAccessPolicy));
            }
            crate::source_symbols::SymbolLookup::Ambiguous { .. } => {
                return Err(Diagnostic::error(format!(
                    "domain `{}` access policy `{rendered}` names more than one implementation",
                    domain.name
                ))
                .with_source_span(use_span)
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidDomainAccessPolicy));
            }
        }
    }
    Ok(selected)
}
