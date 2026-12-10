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

fn choices(
    subject: &str,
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
    let mut targets = Vec::new();
    let mut boundaries: Vec<(semantic_vocabulary::BoundaryMachineId, String)> = Vec::new();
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
        let mut selected: Vec<(semantic_vocabulary::BoundaryMachineId, _)> = Vec::new();
        for requirement in demand.requirements() {
            match boundaries.binary_search_by_key(&requirement.reached.boundary, |&(b, _)| b) {
                Ok(slot) => boundaries[slot].1 = requirement.reached.name.clone(),
                Err(slot) => boundaries.insert(
                    slot,
                    (
                        requirement.reached.boundary,
                        requirement.reached.name.clone(),
                    ),
                ),
            }
            let Some(provider) = requirement.chosen().and_then(|supply| supply.checked()) else {
                continue;
            };
            if provider.composition_mode
                == semantic_vocabulary::source_selections::CompositionMode::Independent
            {
                return Err(vec![
                    Diagnostic::error(format!(
                        "{subject} requires a checked implementation; provider `{}` on `{target}` requires separate component approval",
                        provider.provider_type.authored_path,
                    ))
                    .with_refusal_kind(DriverRefusalKind::ConstantProviderInvalid),
                ]);
            }
            match selected.binary_search_by_key(&requirement.reached.boundary, |&(b, _)| b) {
                Ok(slot) => selected[slot].1 = provider.provider_type.clone(),
                Err(slot) => selected.insert(
                    slot,
                    (requirement.reached.boundary, provider.provider_type.clone()),
                ),
            }
            if !selections.contains(provider) {
                selections.push(provider.clone());
            }
        }
        targets.push((target, selected));
    }
    for (boundary, requirement) in boundaries {
        let (anchor, anchor_row) = &targets[0];
        let first = anchor_row
            .binary_search_by_key(&boundary, |&(b, _)| b)
            .ok()
            .map(|slot| &anchor_row[slot].1);
        for (target, row) in &targets[1..] {
            let choice = row
                .binary_search_by_key(&boundary, |&(b, _)| b)
                .ok()
                .map(|slot| &row[slot].1);
            let agrees = first.zip(choice).is_some_and(|(left, right)| {
                accepted.source().implementation_value_head(left.symbol)
                    == accepted.source().implementation_value_head(right.symbol)
                    && left.package == right.package
                    && left.applied == right.applied
                    && left.application_identity == right.application_identity
            }) || (first.is_none() && choice.is_none());
            if !agrees {
                return Err(vec![
                    Diagnostic::error(format!(
                        "{subject} requires one checked provider for `{requirement}`: `{}` selects `{}` and `{}` selects `{}`",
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
                    "{subject} requires a checked provider for `{requirement}`; `{anchor}` has no unique checked implementation",
                ))
                .with_refusal_kind(DriverRefusalKind::ConstantProviderInvalid),
            ]);
        }
    }
    Ok(selections)
}

#[derive(Clone, Copy)]
pub(super) enum Dispatch<'target> {
    Independent,
    Selected(&'target str),
    AwaitingTarget,
}

impl<'target> Dispatch<'target> {
    pub(super) fn target(self) -> Option<&'target str> {
        match self {
            Self::Selected(target) => Some(target),
            Self::Independent | Self::AwaitingTarget => None,
        }
    }
}

/// Rejoin the reached rows as the ordinary checked caller grows to include
/// them. A newly reached provider body can call another boundary. The source
/// target's finite row roster bounds this loop.
pub(super) fn bind<'target>(
    subject: &str,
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
        let reached = choices(subject, entry.accepted(), inputs)?;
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
            return Ok(Dispatch::Selected(anchor));
        }
        program.bind_invocation_providers(entry, inputs.targets, &supplied)?;
    }
}
