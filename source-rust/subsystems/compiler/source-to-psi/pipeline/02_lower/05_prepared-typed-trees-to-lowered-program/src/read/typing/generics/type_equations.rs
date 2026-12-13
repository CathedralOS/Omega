//! Read each type where its arguments were supplied before comparing them.
//! When a named type still contains const parameters, the checker must prove
//! that their values agree.

use crate::body::{Qualification, Regions, ValueType};
use crate::canonical;
use crate::read::{Program, contracts::ClauseScope};
use crate::source_state::SourceTypeApplication;
use crate::source_state::data::TypeParameterKind;
use crate::source_state::type_identity::NormalizedTypeIdentity;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use semantic_vocabulary::{MachineId, Proposition, ScalarTerm, ScalarType};
use terminal_check_tables::Checked;

const VISITED_IDENTITY_PAIRS_INLINE_LIMIT: usize = 16;

enum VisitedIdentityPairs {
    Inline(Vec<(NormalizedTypeIdentity, NormalizedTypeIdentity)>),
    Table {
        slots: Box<[Option<(NormalizedTypeIdentity, NormalizedTypeIdentity)>]>,
        occupied: usize,
    },
}

impl VisitedIdentityPairs {
    fn new() -> Self {
        Self::Inline(Vec::new())
    }

    fn pair_hash(pair: (NormalizedTypeIdentity, NormalizedTypeIdentity)) -> usize {
        let left = pair.0.storage_index().map_or(0u64, |slot| slot as u64 + 1);
        let right = pair.1.storage_index().map_or(0u64, |slot| slot as u64 + 1);
        let mixed =
            left.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ right.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        (mixed ^ (mixed >> 30)).wrapping_mul(0x94d0_49bb_1331_11eb) as usize
    }

    fn insert(&mut self, pair: (NormalizedTypeIdentity, NormalizedTypeIdentity)) -> bool {
        match self {
            Self::Inline(entries) => {
                if entries.contains(&pair) {
                    return false;
                }
                if entries.len() < VISITED_IDENTITY_PAIRS_INLINE_LIMIT {
                    entries.push(pair);
                    return true;
                }
                let mut slots =
                    vec![None; VISITED_IDENTITY_PAIRS_INLINE_LIMIT * 4].into_boxed_slice();
                let mut occupied = 0usize;
                for existing in entries.drain(..) {
                    if Self::insert_into_slots(&mut slots, existing) {
                        occupied += 1;
                    }
                }
                let inserted = Self::insert_into_slots(&mut slots, pair);
                if inserted {
                    occupied += 1;
                }
                *self = Self::Table { slots, occupied };
                inserted
            }
            Self::Table { slots, occupied } => {
                if (*occupied + 1) * 10 >= slots.len() * 7 {
                    let mut grown = vec![None; slots.len() * 2].into_boxed_slice();
                    for existing in slots.iter().flatten().copied() {
                        Self::insert_into_slots(&mut grown, existing);
                    }
                    *slots = grown;
                }
                let inserted = Self::insert_into_slots(slots, pair);
                if inserted {
                    *occupied += 1;
                }
                inserted
            }
        }
    }

    fn insert_into_slots(
        slots: &mut [Option<(NormalizedTypeIdentity, NormalizedTypeIdentity)>],
        pair: (NormalizedTypeIdentity, NormalizedTypeIdentity),
    ) -> bool {
        let mask = slots.len() - 1;
        let mut slot_index = Self::pair_hash(pair) & mask;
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
}

impl Program<'_> {
    fn equation_operand(&self, source: &SourceTypeApplication) -> Option<SourceTypeApplication> {
        let supplied = source
            .scope
            .supplied_type_reference(self.typed, source.reference)
            .ok()?;
        let TypeReferenceNode::Named { symbol, .. } = self
            .typed
            .type_reference_table
            .type_reference(supplied.reference)
        else {
            return Some(supplied);
        };
        let actual = self.scope.iter().find_map(|(binder, value)| {
            if binder != symbol {
                return None;
            }
            let ValueType::Record(record, Qualification::NONE, Regions::NONE) = value else {
                return None;
            };
            self.record_sources.get(*record)?.application.clone()
        });
        Some(actual.unwrap_or(supplied))
    }

    fn equation_const_argument(
        &self,
        machine: MachineId,
        clause: &ClauseScope<'_>,
        source: SourceTypeApplication,
        scalar: ScalarType,
    ) -> Checked<ScalarTerm> {
        let source = source
            .scope
            .supplied_type_reference(self.typed, source.reference)
            .map_err(|detail| crate::publication::identity(machine, detail))?;
        if let TypeReferenceNode::Named { symbol, .. } = self
            .typed
            .type_reference_table
            .type_reference(source.reference)
            && let Some((_, value)) = clause
                .bound
                .iter()
                .find(|(binder, value)| binder == symbol && value.scalar_type() == scalar)
        {
            return Ok(value.clone());
        }
        self.bound_scalar_value(machine, scalar, source.reference, true)
    }

    pub(in crate::read) fn structural_type_equation(
        &mut self,
        machine: MachineId,
        clause: &ClauseScope<'_>,
        left: TypeReferenceHandle,
        right: TypeReferenceHandle,
    ) -> Checked<Option<Proposition>> {
        let operand = |reference| SourceTypeApplication {
            reference,
            scope: self.source_scope.clone(),
            substitutions: Vec::new(),
        };
        let mut pending = vec![(operand(left), operand(right))];
        let mut visited = VisitedIdentityPairs::new();
        let mut obligations = Vec::new();
        while let Some((left, right)) = pending.pop() {
            let (Some(left), Some(right)) =
                (self.equation_operand(&left), self.equation_operand(&right))
            else {
                return Ok(None);
            };
            let typed = self.typed;
            let identity = |source: &SourceTypeApplication| {
                if typed
                    .data_application_definition(source.reference)
                    .is_some_and(|data| !data.lifetime_parameters.is_empty())
                {
                    return None;
                }
                match typed.type_reference_table.type_reference(source.reference) {
                    TypeReferenceNode::Named { .. } | TypeReferenceNode::Generic { .. } => {
                        Some(source.type_identity(typed))
                    }
                    TypeReferenceNode::Reference {
                        lifetime: Some(_), ..
                    } => source.scope.type_identity_in_region_scope(
                        typed,
                        source.reference,
                        self.lifetime_owner,
                    ),
                    // The type identity includes the elements, extents and
                    // qualifications. Borrowed types also need their lifetimes.
                    _ if source.scope.admits_argument(typed, source.reference) => source
                        .scope
                        .region_free_type_identity(typed, source.reference),
                    _ => None,
                }
            };
            let (Some(left_id), Some(right_id)) = (identity(&left), identity(&right)) else {
                return Ok(None);
            };
            // Normalization does not establish formation. Read both types
            // under their actual supplying frames before using their identity.
            for source in [&left, &right] {
                let previous = std::mem::replace(&mut self.source_scope, source.scope.clone());
                let formed = self.value_type(machine, source.reference);
                self.source_scope = previous;
                // Storage identities erase lifetimes. Only an exact region-aware
                // reference identity can discharge a region-bearing equality.
                // Distinct binders can still coincide at an invocation.
                if formed?.regions() != crate::body::Regions::NONE
                    && (left_id != right_id
                        || !matches!(
                            typed.type_reference_table.type_reference(source.reference),
                            TypeReferenceNode::Reference {
                                lifetime: Some(_),
                                ..
                            }
                        ))
                {
                    return Ok(None);
                }
            }
            if !left_id.is_valid() || !right_id.is_valid() {
                return Ok(None);
            }
            if left_id == right_id {
                continue;
            }
            if !visited.insert((left_id, right_id)) {
                continue;
            }
            let table = &self.typed.type_reference_table;
            let (
                TypeReferenceNode::Generic {
                    base_symbol: left_base,
                    ..
                },
                TypeReferenceNode::Generic {
                    base_symbol: right_base,
                    ..
                },
            ) = (
                table.type_reference(left.reference),
                table.type_reference(right.reference),
            )
            else {
                // Distinct normalized types are unequal once both sides are
                // closed. Open binders could still receive the same type,
                // except where a static type partition's remainder already
                // excludes the closed side.
                let closed = |source: &SourceTypeApplication| {
                    crate::source_state::domain::index_argument_is_closed(typed, source.reference)
                };
                if closed(&left) && closed(&right) {
                    return Ok(Some(Proposition::Falsehood));
                }
                return Ok(self
                    .closed_type_equation(
                        crate::read::carriers::Scope::Own,
                        left.reference,
                        right.reference,
                    )
                    .map(|known| {
                        if known {
                            Proposition::Truth
                        } else {
                            Proposition::Falsehood
                        }
                    }));
            };
            let (Some(left_data), Some(right_data)) = (
                self.typed.data_application_definition(left.reference),
                self.typed.data_application_definition(right.reference),
            ) else {
                return Ok(None);
            };
            let application = |source: SourceTypeApplication, data| {
                crate::read::source_records::source_application_in_scope(
                    self.typed,
                    data,
                    source.reference,
                    machine,
                    source.scope,
                )
            };
            let left = application(left, left_data)?;
            let right = application(right, right_data)?;
            if left_base != right_base {
                return Ok(Some(Proposition::Falsehood));
            }
            if !left_data.lifetime_parameters.is_empty() {
                return Ok(None);
            }
            let Some(template) = self.typed.unique_data_definition_by_symbol(*left_base) else {
                return Ok(None);
            };
            for (parameter, ((_, left_arg), (_, right_arg))) in self
                .typed
                .data_type_parameters(template)
                .iter()
                .zip(left.substitutions.iter().zip(&right.substitutions))
            {
                let argument = |reference, source: &SourceTypeApplication| SourceTypeApplication {
                    reference,
                    scope: source.scope.clone(),
                    substitutions: Vec::new(),
                };
                let left = argument(*left_arg, &left);
                let right = argument(*right_arg, &right);
                match parameter.kind {
                    TypeParameterKind::Type => pending.push((left, right)),
                    TypeParameterKind::Const { type_reference }
                    | TypeParameterKind::Value { type_reference } => {
                        let scalar = self.scalar_type(machine, type_reference)?;
                        let left = self.equation_const_argument(machine, clause, left, scalar)?;
                        let right = self.equation_const_argument(machine, clause, right, scalar)?;
                        obligations.push(canonical::equal(left, right, machine)?);
                    }
                    _ => return Ok(None),
                }
            }
        }
        canonical::conjunction(obligations, machine).map(Some)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::type_identity::TypeIdentityTable;

    #[test]
    fn visited_identity_pairs_deduplicates_across_inline_and_table_growth() {
        let table = TypeIdentityTable::default();
        let identities: Vec<NormalizedTypeIdentity> = (0..40)
            .map(|entry_index| table.intern(&format!("Type{entry_index}")))
            .collect();
        let mut visited = VisitedIdentityPairs::new();

        for entry_index in 0..identities.len() {
            let pair = (
                identities[entry_index],
                identities[(entry_index + 7) % identities.len()],
            );
            assert!(visited.insert(pair), "first insert of {entry_index}");
            assert!(!visited.insert(pair), "duplicate insert of {entry_index}");
        }
        assert!(matches!(visited, VisitedIdentityPairs::Table { .. }));
        for entry_index in 0..identities.len() {
            let pair = (
                identities[entry_index],
                identities[(entry_index + 7) % identities.len()],
            );
            assert!(!visited.insert(pair), "re-check existing {entry_index}");
            let reversed = (pair.1, pair.0);
            assert!(
                visited.insert(reversed),
                "ordered pair distinct {entry_index}"
            );
            assert!(
                !visited.insert(reversed),
                "duplicate reversed {entry_index}"
            );
        }
    }
}
