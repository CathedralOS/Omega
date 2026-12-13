//! Prepare the selected implementation of a generic boundary method for each
//! argument tuple used by that method's callers.

use super::application::specialize_application_with_mode;
use super::{GeneratedMachines, symbol_order};
use crate::source_state::TypedTrees;
use crate::source_state::trait_definition::AppliedTraitScope;
use diagnostics::{Diagnostic, PreparationRefusalKind};
use symbols::SymbolHandle;
use typed_trees::static_operand_binding::Stop;

type ProviderRow = (SymbolHandle, SymbolHandle, SymbolHandle);
type ProviderOrder = ((u32, u32), (u32, u32), (u32, u32));
type PreparedPairKey = (SymbolHandle, SymbolHandle);

#[inline]
fn provider_order(&(requirement, provider, member): &ProviderRow) -> ProviderOrder {
    (
        symbol_order(requirement),
        symbol_order(provider),
        symbol_order(member),
    )
}

const INLINE_PREPARED_PAIR_LIMIT: usize = 16;

fn prepared_pair_hash((member, signature): PreparedPairKey) -> usize {
    let member_bits = (member.arena_index() as u64) ^ ((member.generation() as u64) << 17);
    let sig_bits = (signature.arena_index() as u64) ^ ((signature.generation() as u64) << 17);
    let low_sig = sig_bits & 4_294_967_295u64;
    let mut mixed = member_bits ^ (low_sig << 13) ^ (sig_bits >> 11);
    mixed ^= mixed >> 33;
    mixed ^= mixed >> 16;
    mixed as usize
}

enum PreparedPairSet {
    Inline {
        entries: [PreparedPairKey; INLINE_PREPARED_PAIR_LIMIT],
        count: usize,
    },
    Spilled {
        slots: Vec<Option<PreparedPairKey>>,
        occupied_count: usize,
    },
}

impl PreparedPairSet {
    fn new() -> Self {
        Self::Inline {
            entries: [(SymbolHandle::invalid(), SymbolHandle::invalid());
                INLINE_PREPARED_PAIR_LIMIT],
            count: 0,
        }
    }

    fn contains(&self, pair: PreparedPairKey) -> bool {
        match self {
            Self::Inline { entries, count } => entries[..*count].contains(&pair),
            Self::Spilled { slots, .. } => {
                let mask = slots.len() - 1;
                let mut slot_index = prepared_pair_hash(pair) & mask;
                loop {
                    match slots[slot_index] {
                        None => return false,
                        Some(existing) if existing == pair => return true,
                        Some(_) => slot_index = (slot_index + 1) & mask,
                    }
                }
            }
        }
    }

    fn insert(&mut self, pair: PreparedPairKey) -> bool {
        match self {
            Self::Inline { entries, count } => {
                if entries[..*count].contains(&pair) {
                    return false;
                }
                if *count < INLINE_PREPARED_PAIR_LIMIT {
                    entries[*count] = pair;
                    *count += 1;
                    return true;
                }
                let mut slots = vec![None; 64];
                for existing in &entries[..*count] {
                    insert_prepared_pair_slot(&mut slots, *existing);
                }
                let inserted = insert_prepared_pair_slot(&mut slots, pair);
                let occupied_count = *count + usize::from(inserted);
                *self = Self::Spilled {
                    slots,
                    occupied_count,
                };
                inserted
            }
            Self::Spilled {
                slots,
                occupied_count,
            } => {
                if (*occupied_count + 1) * 10 >= slots.len() * 7 {
                    let mut grown = vec![None; slots.len() * 2];
                    for existing in slots.iter().copied().flatten() {
                        insert_prepared_pair_slot(&mut grown, existing);
                    }
                    *slots = grown;
                }
                let inserted = insert_prepared_pair_slot(slots, pair);
                if inserted {
                    *occupied_count += 1;
                }
                inserted
            }
        }
    }
}

fn insert_prepared_pair_slot(slots: &mut [Option<PreparedPairKey>], pair: PreparedPairKey) -> bool {
    let mask = slots.len() - 1;
    let mut slot_index = prepared_pair_hash(pair) & mask;
    loop {
        match slots[slot_index] {
            None => {
                slots[slot_index] = Some(pair);
                return true;
            }
            Some(existing) if existing == pair => return false,
            Some(_) => slot_index = (slot_index + 1) & mask,
        }
    }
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
    prepared: PreparedPairSet,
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
            prepared: PreparedPairSet::new(),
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
                    if self.prepared.contains(pair) {
                        continue;
                    }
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
                        self.prepared.insert(pair);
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
            prepared: PreparedPairSet::new(),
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

    #[test]
    fn prepared_pair_set_handles_inline_spill_growth_and_generations() {
        let mut prepared = PreparedPairSet::new();
        for item_index in (0u32..80).rev() {
            let pair = (
                SymbolHandle::from_parts(item_index, 1),
                SymbolHandle::from_parts(item_index + 500, 1),
            );
            assert!(!prepared.contains(pair));
            assert!(prepared.insert(pair));
            assert!(prepared.contains(pair));
            assert!(!prepared.insert(pair));
        }
        // Same arena indices with different generations remain distinct.
        for item_index in 0u32..40 {
            let pair_gen2 = (
                SymbolHandle::from_parts(item_index, 2),
                SymbolHandle::from_parts(item_index + 500, 1),
            );
            assert!(!prepared.contains(pair_gen2));
            assert!(prepared.insert(pair_gen2));
            assert!(prepared.contains(pair_gen2));
        }
    }
}
