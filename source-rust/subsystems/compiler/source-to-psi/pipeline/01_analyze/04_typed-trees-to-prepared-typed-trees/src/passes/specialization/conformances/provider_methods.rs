//! Prepare the selected implementation of a generic boundary method for each
//! argument tuple used by that method's callers.

use super::application::specialize_application_with_mode;
use super::{GeneratedMachines, symbol_order};
use crate::source_state::TypedTrees;
use crate::source_state::trait_definition::AppliedTraitScope;
use diagnostics::{Diagnostic, PreparationRefusalKind};
use symbols::SymbolHandle;
use typed_trees::static_operand_binding::Stop;

use std::cmp::Ordering;

type ProviderRow = (SymbolHandle, SymbolHandle, SymbolHandle);
type ProviderOrder = ((u32, u32), (u32, u32), (u32, u32));
type PreparedOrder = ((u32, u32), (u32, u32));

#[inline]
fn provider_order(&(requirement, provider, member): &ProviderRow) -> ProviderOrder {
    (
        symbol_order(requirement),
        symbol_order(provider),
        symbol_order(member),
    )
}

#[inline]
fn prepared_order(&(member, signature): &(SymbolHandle, SymbolHandle)) -> PreparedOrder {
    (symbol_order(member), symbol_order(signature))
}

fn sort_and_dedup_providers(providers: &mut Vec<ProviderRow>) {
    if providers.len() <= 1
        || providers
            .windows(2)
            .all(|pair| provider_order(&pair[0]) < provider_order(&pair[1]))
    {
        return;
    }
    providers.sort_unstable_by_key(provider_order);
    providers.dedup();
}

fn requirement_bounds(providers: &[ProviderRow]) -> (u32, u32) {
    match (providers.first(), providers.last()) {
        (Some(&(first, _, _)), Some(&(last, _, _))) => (first.arena_index(), last.arena_index()),
        _ => (u32::MAX, 0),
    }
}

fn push_generic_provider_rows(
    program: &TypedTrees,
    symbol: SymbolHandle,
    providers: &mut Vec<ProviderRow>,
) {
    let Some(provider) = program.conformance_by_symbol(symbol) else {
        return;
    };
    for row in &provider.rows {
        if program
            .machine_by_symbol(row.realization_machine)
            .is_some_and(|machine| {
                !machine.type_parameters.is_empty() || !machine.conformance_bounds.is_empty()
            })
        {
            providers.push((row.requirement, symbol, row.realization_machine));
        }
    }
}

pub(super) struct SelectedMethods {
    providers: Vec<ProviderRow>,
    min_requirement_index: u32,
    max_requirement_index: u32,
    scanned_conformances: usize,
    prepared: Vec<(SymbolHandle, SymbolHandle)>,
}

impl SelectedMethods {
    pub(super) fn new(program: &TypedTrees, selections: &[crate::SelectedProvider]) -> Self {
        let mut providers = Vec::new();
        let mut selected = selections
            .iter()
            .map(|selection| program.implementation_value_head(selection.declaration))
            .collect::<Vec<_>>();
        // A call names an ordinary conformance itself, `Local::keep::<u8>(x)`
        // or through a binder it was given. Its generic member is entered at
        // the call's own closed application, as a selected provider's is.
        selected.extend(
            program
                .conformances()
                .iter()
                .filter(|conformance| {
                    conformance.type_parameters.is_empty()
                        && conformance.lifetime_parameters.is_empty()
                        && program
                            .trait_definition_by_symbol(conformance.trait_symbol)
                            .is_some_and(|declaration| !declaration.is_boundary)
                })
                .map(|conformance| program.implementation_value_head(conformance.symbol)),
        );
        if selected.len() > 1
            && !selected
                .windows(2)
                .all(|pair| symbol_order(pair[0]) < symbol_order(pair[1]))
        {
            selected.sort_unstable_by_key(|symbol| symbol_order(*symbol));
            selected.dedup();
        }
        for symbol in selected {
            push_generic_provider_rows(program, symbol, &mut providers);
        }
        sort_and_dedup_providers(&mut providers);
        let (min_requirement_index, max_requirement_index) = requirement_bounds(&providers);
        Self {
            providers,
            min_requirement_index,
            max_requirement_index,
            scanned_conformances: program.conformances().len(),
            prepared: Vec::new(),
        }
    }

    fn refresh_conformances(&mut self, program: &TypedTrees) {
        let total = program.conformances().len();
        if total <= self.scanned_conformances {
            return;
        }
        let prev_len = self.providers.len();
        for conformance in program
            .conformances()
            .iter()
            .skip(self.scanned_conformances)
        {
            if !conformance.type_parameters.is_empty()
                || !conformance.lifetime_parameters.is_empty()
                || !program
                    .trait_definition_by_symbol(conformance.trait_symbol)
                    .is_some_and(|declaration| !declaration.is_boundary)
            {
                continue;
            }
            let symbol = program.implementation_value_head(conformance.symbol);
            push_generic_provider_rows(program, symbol, &mut self.providers);
        }
        self.scanned_conformances = total;
        if self.providers.len() > prev_len {
            if !self.providers[prev_len.saturating_sub(1)..]
                .windows(2)
                .all(|pair| provider_order(&pair[0]) < provider_order(&pair[1]))
            {
                self.providers.sort_unstable_by_key(provider_order);
                self.providers.dedup();
            }
            let (min_index, max_index) = requirement_bounds(&self.providers);
            self.min_requirement_index = min_index;
            self.max_requirement_index = max_index;
        }
    }

    fn provider_row_range(&self, requirement: SymbolHandle) -> std::ops::Range<usize> {
        if self.providers.is_empty() || !requirement.is_valid() {
            return 0..0;
        }
        let arena_index = requirement.arena_index();
        if arena_index < self.min_requirement_index || arena_index > self.max_requirement_index {
            return 0..0;
        }
        let key = symbol_order(requirement);
        let start = self
            .providers
            .partition_point(|&(row_requirement, _, _)| symbol_order(row_requirement) < key);
        if start == self.providers.len() || self.providers[start].0 != requirement {
            return 0..0;
        }
        let count = self.providers[start..]
            .iter()
            .take_while(|row| row.0 == requirement)
            .count();
        start..start + count
    }

    pub(super) fn prepare_applications(
        &mut self,
        program: &mut TypedTrees,
        generated: &mut GeneratedMachines,
    ) -> Result<(), Vec<Diagnostic>> {
        self.refresh_conformances(program);
        if self.providers.is_empty() {
            return Ok(());
        }
        let mut pending = Vec::new();
        for closed in program.closed_requirement_applications() {
            let matching_rows = self.provider_row_range(closed.template);
            for row_index in matching_rows {
                let (_, provider, member) = self.providers[row_index];
                let pair = (member, closed.signature.symbol);
                let prepared_key = prepared_order(&pair);
                let slot = match self.prepared.last() {
                    None => 0,
                    Some(last) => match prepared_order(last).cmp(&prepared_key) {
                        Ordering::Equal => continue,
                        Ordering::Less => self.prepared.len(),
                        Ordering::Greater => {
                            let Err(slot) = self
                                .prepared
                                .binary_search_by_key(&prepared_key, prepared_order)
                            else {
                                continue;
                            };
                            slot
                        }
                    },
                };
                let scope = program
                    .conformance_by_symbol(provider)
                    .and_then(|record| AppliedTraitScope::from_conformance(program, record))
                    .and_then(|scope| scope.declaring_scope(program, closed.declaring_trait));
                if scope.is_some_and(|scope| {
                    program.requirement_application_matches_contract_scope(
                        closed.signature.symbol,
                        &scope,
                    )
                }) {
                    if slot == self.prepared.len() {
                        self.prepared.push(pair);
                    } else {
                        self.prepared.insert(slot, pair);
                    }
                    pending.push((closed.signature.symbol, closed.application, member));
                }
            }
        }
        for (requirement, call, member) in pending {
            let declaration = program
                .machine_by_symbol(member)
                .expect("the selection retained its member");
            let parameters = program.machine_callable_parameters(declaration);
            let arg_slice = program
                .expression_table
                .static_machine_application_arguments(call);
            if arg_slice.len() != parameters.len() {
                return Err(vec![
                    Diagnostic::error(
                        "the selected method declares a different number of static parameters from its requirement",
                    )
                    .with_refusal_kind(PreparationRefusalKind::SelectedMethodParameterCountMismatch),
                ]);
            }
            let name = declaration.name.clone();
            let mut arguments = arg_slice.to_vec();
            let owner = program
                .expression_table
                .static_machine_application(call)
                .lexical_owner;
            let application = program.expression_table.retain_static_machine_application(
                requirement,
                name,
                &arguments,
            );
            program
                .expression_table
                .static_machine_application_mut(application)
                .lexical_owner = owner;
            specialize_application_with_mode(
                program,
                member,
                &parameters,
                application,
                &mut arguments,
                generated,
                true,
            )
            .map_err(|reason| {
                let detail = match reason {
                    Stop::Unserved(reason) => {
                        format!("cannot prepare the selected method: {reason}")
                    }
                    Stop::Rejected(reason) => reason,
                    Stop::Defect(reason) => reason.to_owned(),
                };
                vec![
                    Diagnostic::error(detail).with_refusal_kind(
                        PreparationRefusalKind::SelectedMethodSpecializationFailed,
                    ),
                ]
            })?
            .ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "the selected method still has an open argument in a closed requirement",
                    )
                    .with_refusal_kind(PreparationRefusalKind::SelectedMethodOpenArgument),
                ]
            })?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn provider_rows_sort_dedup_and_filter_by_requirement_envelope() {
        let req_10 = SymbolHandle::from_parts(10, 1);
        let req_20_g1 = SymbolHandle::from_parts(20, 1);
        let req_20_g2 = SymbolHandle::from_parts(20, 2);
        let prov_a = SymbolHandle::from_parts(100, 1);
        let prov_b = SymbolHandle::from_parts(101, 1);
        let mem_a = SymbolHandle::from_parts(200, 1);
        let mem_b = SymbolHandle::from_parts(201, 1);

        let mut providers = vec![
            (req_20_g2, prov_b, mem_b),
            (req_10, prov_a, mem_a),
            (req_20_g1, prov_b, mem_b),
            (req_20_g1, prov_a, mem_a),
            (req_10, prov_a, mem_a),
        ];
        sort_and_dedup_providers(&mut providers);
        let (min_requirement_index, max_requirement_index) = requirement_bounds(&providers);
        let selected = SelectedMethods {
            providers,
            min_requirement_index,
            max_requirement_index,
            scanned_conformances: 0,
            prepared: Vec::new(),
        };

        assert_eq!(selected.min_requirement_index, 10);
        assert_eq!(selected.max_requirement_index, 20);
        assert_eq!(
            &selected.providers[selected.provider_row_range(req_10)],
            &[(req_10, prov_a, mem_a)]
        );
        assert_eq!(
            &selected.providers[selected.provider_row_range(req_20_g1)],
            &[(req_20_g1, prov_a, mem_a), (req_20_g1, prov_b, mem_b)]
        );
        assert_eq!(
            &selected.providers[selected.provider_row_range(req_20_g2)],
            &[(req_20_g2, prov_b, mem_b)]
        );
        // Out-of-envelope, missing generation, and invalid symbols return empty ranges.
        assert!(
            selected
                .provider_row_range(SymbolHandle::from_parts(9, 1))
                .is_empty()
        );
        assert!(
            selected
                .provider_row_range(SymbolHandle::from_parts(21, 1))
                .is_empty()
        );
        assert!(
            selected
                .provider_row_range(SymbolHandle::from_parts(15, 1))
                .is_empty()
        );
        assert!(
            selected
                .provider_row_range(SymbolHandle::from_parts(20, 3))
                .is_empty()
        );
        assert!(
            selected
                .provider_row_range(SymbolHandle::invalid())
                .is_empty()
        );
    }
}
