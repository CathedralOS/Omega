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

fn push_generic_provider_rows(
    program: &TypedTrees,
    symbol: SymbolHandle,
    providers: &mut Vec<ProviderRow>,
) {
    if !symbol.is_valid() || program.symbols.get(symbol).kind != symbols::SymbolKind::Conformance {
        return;
    }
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
    scanned_conformances: usize,
    scanned_applied_signatures_revision: Option<u64>,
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
        Self {
            providers,
            scanned_conformances: program.conformances().len(),
            scanned_applied_signatures_revision: None,
            prepared: Vec::new(),
        }
    }

    fn refresh_conformances(&mut self, program: &TypedTrees) -> bool {
        let total = program.conformances().len();
        if total <= self.scanned_conformances {
            return false;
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
            return true;
        }
        false
    }

    fn should_rescan_applications(
        &self,
        providers_grew: bool,
        applied_signatures_revision: u64,
    ) -> bool {
        !self.providers.is_empty()
            && (providers_grew
                || self.scanned_applied_signatures_revision != Some(applied_signatures_revision))
    }

    pub(super) fn prepare_applications(
        &mut self,
        program: &mut TypedTrees,
        generated: &mut GeneratedMachines,
    ) -> Result<(), Vec<Diagnostic>> {
        let providers_grew = self.refresh_conformances(program);
        let current_revision = program.applied_callable_signatures_revision();
        if !self.should_rescan_applications(providers_grew, current_revision) {
            return Ok(());
        }
        self.scanned_applied_signatures_revision = Some(current_revision);
        let mut pending = Vec::new();
        for requirement_group in self.providers.chunk_by(|left, right| left.0 == right.0) {
            let requirement_template = requirement_group[0].0;
            for closed in program.closed_requirement_applications_for_template(requirement_template)
            {
                for &(_, provider, member) in requirement_group {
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
    fn provider_rows_group_by_requirement_and_gate_rescans_on_revision() {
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
        let mut selected = SelectedMethods {
            providers,
            scanned_conformances: 0,
            scanned_applied_signatures_revision: None,
            prepared: Vec::new(),
        };

        let groups: Vec<&[ProviderRow]> = selected
            .providers
            .chunk_by(|left, right| left.0 == right.0)
            .collect();
        assert_eq!(groups.len(), 3);
        assert_eq!(groups[0], &[(req_10, prov_a, mem_a)]);
        assert_eq!(
            groups[1],
            &[(req_20_g1, prov_a, mem_a), (req_20_g1, prov_b, mem_b)]
        );
        assert_eq!(groups[2], &[(req_20_g2, prov_b, mem_b)]);

        // First call scans, unchanged revision skips, new revision or provider growth rescans.
        assert!(selected.should_rescan_applications(false, 7));
        selected.scanned_applied_signatures_revision = Some(7);
        assert!(!selected.should_rescan_applications(false, 7));
        assert!(selected.should_rescan_applications(false, 8));
        assert!(selected.should_rescan_applications(true, 7));
    }
}
