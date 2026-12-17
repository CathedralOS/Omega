//! A source constant sees one selected implementation of every boundary it
//! reaches. The ordinary target supply judgment decides which implementation
//! each row selects, including the implementations reached through its body.

use crate::compile_time_invocations::{
    ConstantProviderInputs, PreparedBuildMachineEntry, PreparedBuildMachineProgram,
};
use checked_program_to_psi::{
    AcceptedTerminalSource, PreparedTargetSupply, SupplyPurpose, TargetSupplyRequest,
};
use diagnostics::{Diagnostic, DriverRefusalKind};
use provider_choice_inputs::ProviderSelection;

fn collapse_last_by_boundary<T>(
    rows: &mut Vec<(semantic_vocabulary::BoundaryMachineId, usize, T)>,
) {
    if rows.len() <= 1 {
        return;
    }
    rows.sort_unstable_by_key(|&(b, order, _)| (b, order));
    let mut write = 0usize;
    for read in 0..rows.len() {
        let is_last_for_boundary = read + 1 == rows.len() || rows[read].0 != rows[read + 1].0;
        if is_last_for_boundary {
            if write != read {
                rows.swap(write, read);
            }
            write += 1;
        }
    }
    rows.truncate(write);
}

fn choices(
    constant_name: &str,
    accepted: &AcceptedTerminalSource,
    inputs: ConstantProviderInputs<'_>,
) -> Result<Vec<ProviderSelection>, Vec<Diagnostic>> {
    let mut selections = Vec::new();
    let declared = accepted
        .boundary_requirements_declared()
        .map_err(|reason| vec![reason])?;
    let root = accepted.entry().ok_or_else(|| {
        vec![
            Diagnostic::error("constant evaluation has no checked entry")
                .with_refusal_kind(DriverRefusalKind::ConstantProviderInvalid),
        ]
    })?;
    let mut targets = Vec::with_capacity(inputs.targets.len());
    let mut boundaries: Vec<(semantic_vocabulary::BoundaryMachineId, usize, String)> = Vec::new();
    let mut boundary_order = 0usize;
    for &target in inputs.targets {
        let demand = PreparedTargetSupply::prepare(TargetSupplyRequest {
            purpose: SupplyPurpose::CompilerInvocation,
            source: accepted.source(),
            module: accepted.module(),
            declared: &declared,
            boundary_symbols: None,
            roots: &[root],
            judged: &accepted.closure().elaboration().supplied,
            build: inputs.build,
            native_bindings: inputs.native_bindings,
            defaults: inputs.defaults,
            target: Some(target),
            numeric_support: None,
        })?;
        let mut selected: Vec<(semantic_vocabulary::BoundaryMachineId, usize, _)> =
            Vec::with_capacity(demand.requirements().len());
        for (req_order, requirement) in demand.requirements().iter().enumerate() {
            boundaries.push((
                requirement.reached.boundary,
                boundary_order,
                requirement.reached.name.clone(),
            ));
            boundary_order += 1;
            let Some(provider) = requirement.chosen().and_then(|supply| supply.checked()) else {
                continue;
            };
            if provider.composition_mode
                == semantic_vocabulary::source_selections::CompositionMode::Independent
            {
                return Err(vec![
                    Diagnostic::error(format!(
                        "constant `{constant_name}` requires a checked implementation; provider `{}` on `{target}` requires separate component approval",
                        provider.provider_type.authored_path,
                    ))
                    .with_refusal_kind(DriverRefusalKind::ConstantProviderInvalid),
                ]);
            }
            selected.push((
                requirement.reached.boundary,
                req_order,
                provider.provider_type.clone(),
            ));
            if !selections.contains(provider) {
                selections.push(provider.clone());
            }
        }
        collapse_last_by_boundary(&mut selected);
        targets.push((target, selected));
    }
    collapse_last_by_boundary(&mut boundaries);
    let source = accepted.source();
    for (boundary, _, requirement) in boundaries {
        let (anchor, anchor_row) = &targets[0];
        let first = anchor_row
            .binary_search_by_key(&boundary, |&(b, _, _)| b)
            .ok()
            .map(|slot| &anchor_row[slot].2);
        let first_head = first.map(|left| source.implementation_value_head(left.symbol));
        for (target, row) in &targets[1..] {
            let choice = row
                .binary_search_by_key(&boundary, |&(b, _, _)| b)
                .ok()
                .map(|slot| &row[slot].2);
            let agrees = first.zip(choice).is_some_and(|(left, right)| {
                first_head == Some(source.implementation_value_head(right.symbol))
                    && left.package == right.package
                    && left.applied == right.applied
                    && left.application_identity == right.application_identity
            }) || (first.is_none() && choice.is_none());
            if !agrees {
                return Err(vec![
                    Diagnostic::error(format!(
                        "constant `{constant_name}` requires one checked provider for `{requirement}`: `{}` selects `{}` and `{}` selects `{}`",
                        anchor,
                        first.map_or("<no unique checked provider>", |provider| provider
                            .authored_path
                            .as_str()),
                        target,
                        choice.map_or("<no unique checked provider>", |provider| provider
                            .authored_path
                            .as_str()),
                    ))
                    .with_refusal_kind(DriverRefusalKind::ConstantProviderInvalid),
                ]);
            }
        }
        if first.is_none() {
            return Err(vec![
                Diagnostic::error(format!(
                    "constant `{constant_name}` requires a checked provider for `{requirement}`; `{anchor}` has no unique checked implementation",
                ))
                .with_refusal_kind(DriverRefusalKind::ConstantProviderInvalid),
            ]);
        }
    }
    Ok(selections)
}

fn same_provider_identity(
    resolve_head: &impl Fn(symbols::SymbolHandle) -> symbols::SymbolHandle,
    left: &provider_choice_inputs::ProviderSelectionIdentity,
    right: &provider_choice_inputs::ProviderSelectionIdentity,
) -> bool {
    resolve_head(left.symbol) == resolve_head(right.symbol)
        && left.package == right.package
        && left.applied == right.applied
        && left.application_identity == right.application_identity
}

fn provider_varies_across_build(
    resolve_head: impl Fn(symbols::SymbolHandle) -> symbols::SymbolHandle,
    supplied: &[ProviderSelection],
    inputs: ConstantProviderInputs<'_>,
) -> bool {
    supplied.iter().any(|chosen| {
        if inputs.build.iter().any(|other| {
            other.subject.same_declaration_as(&chosen.subject)
                && !same_provider_identity(
                    &resolve_head,
                    &chosen.provider_type,
                    &other.provider_type,
                )
        }) {
            return true;
        }
        let has_untargeted_override = inputs.build.iter().any(|other| {
            other.target.is_none() && other.subject.same_declaration_as(&chosen.subject)
        });
        if has_untargeted_override {
            return false;
        }
        inputs.defaults.iter().any(|group| {
            let group_overridden = group.target.as_deref().is_some_and(|target| {
                inputs.build.iter().any(|other| {
                    other.subject.same_declaration_as(&chosen.subject)
                        && other
                            .target
                            .is_some_and(|selected| selected.canonical_name() == target)
                })
            });
            !group_overridden
                && group.selections.iter().any(|other| {
                    other.subject.same_declaration_as(&chosen.subject)
                        && !same_provider_identity(
                            &resolve_head,
                            &chosen.provider_type,
                            &other.provider_type,
                        )
                })
        })
    })
}

#[derive(Clone, Copy)]
pub(super) enum Dispatch<'target> {
    Independent,
    Selected {
        target: &'target str,
        varies_across_build: bool,
    },
    AwaitingTarget,
}

impl<'target> Dispatch<'target> {
    pub(super) fn target(self) -> Option<&'target str> {
        match self {
            Self::Selected { target, .. } => Some(target),
            Self::Independent | Self::AwaitingTarget => None,
        }
    }
}

/// Rejoin the reached rows as the ordinary checked caller grows to include
/// them. A newly reached provider body can call another boundary. The source
/// target's finite row roster bounds this loop.
pub(super) fn bind<'target>(
    constant_name: &str,
    program: &PreparedBuildMachineProgram,
    entry: &mut PreparedBuildMachineEntry,
    inputs: ConstantProviderInputs<'target>,
) -> Result<Dispatch<'target>, Vec<Diagnostic>> {
    if !PreparedBuildMachineEntry::needs_selected_provider(entry.accepted().module()) {
        return Ok(Dispatch::Independent);
    }
    let Some(&anchor) = inputs.targets.first() else {
        return Ok(Dispatch::AwaitingTarget);
    };
    let mut supplied = Vec::new();
    loop {
        let reached = choices(constant_name, entry.accepted(), inputs)?;
        if reached.is_empty() {
            return Ok(Dispatch::Independent);
        }
        let before = supplied.len();
        for row in reached {
            if !supplied.contains(&row) {
                supplied.push(row);
            }
        }
        if supplied.len() == before {
            let varies_across_build = provider_varies_across_build(
                |symbol| entry.accepted().source().implementation_value_head(symbol),
                &supplied,
                inputs,
            );
            return Ok(Dispatch::Selected {
                target: anchor,
                varies_across_build,
            });
        }
        program.bind_invocation_providers(entry, inputs.targets, &supplied)?;
    }
}
