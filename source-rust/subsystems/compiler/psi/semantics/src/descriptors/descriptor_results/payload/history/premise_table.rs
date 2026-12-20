// Support for descriptor_results::payload::history: interns propositions into order-preserving `SharedPremise` handles with sparse monotonic ranks for O(1) comparison and edge rebinding.

use semantic_vocabulary::{Proposition, ScalarTerm, ValueId};
use std::borrow::Borrow;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};

use crate::descriptors::descriptor_results::FlatIdMap;
use crate::substitution::{substitute_proposition_values, substitute_scalar_term_values};

// Leave ~1M rank values between neighbors so midpoint insertions rarely trigger a full renumber.
const RANK_SPACING: u64 = 1 << 20;

#[derive(Clone)]
pub(crate) struct SharedPremise(Arc<PremiseRow>);

struct PremiseRow {
    proposition: Proposition, // Canonical interned proposition; unique within its `PremiseTable`.
    values: Vec<ValueId>,     // Sorted, deduplicated `ValueId`s mentioned in `proposition`.
    closed: bool, // False when `proposition` contains a non-enumerable value form, so retirement fails closed.
    substitution_stable: bool, // True when empty substitution is a no-op, allowing unchanged premises to be cloned without re-interning.
    rank: AtomicU64, // Sparse monotonic rank matching `Proposition` order so `Ord` on `SharedPremise` is O(1).
}

impl SharedPremise {
    fn rank(&self) -> u64 {
        self.0.rank.load(AtomicOrdering::Relaxed)
    }

    pub(crate) fn mentions_any(&self, definitions: &[ValueId]) -> bool {
        if definitions.is_empty() || self.0.values.is_empty() {
            return false;
        }
        if definitions.len() > 1 && definitions.is_sorted() {
            let mut definition_cursor = 0usize;
            let mut value_cursor = 0usize;
            while definition_cursor < definitions.len() && value_cursor < self.0.values.len() {
                match definitions[definition_cursor].cmp(&self.0.values[value_cursor]) {
                    std::cmp::Ordering::Equal => return true,
                    std::cmp::Ordering::Less => definition_cursor += 1,
                    std::cmp::Ordering::Greater => value_cursor += 1,
                }
            }
            return false;
        }
        definitions
            .iter()
            .any(|value| self.0.values.binary_search(value).is_ok())
    }

    pub(crate) fn survives_payload_retirement(&self, definitions: &[ValueId]) -> bool {
        self.0.closed && !self.mentions_any(definitions)
    }

    #[cfg(test)]
    pub(crate) fn new(proposition: Proposition) -> Self {
        thread_local! {
            static TABLE: std::cell::RefCell<PremiseTable> =
                std::cell::RefCell::new(PremiseTable::default());
        }
        TABLE.with(|table| table.borrow_mut().intern(proposition))
    }
}

impl Borrow<Proposition> for SharedPremise {
    fn borrow(&self) -> &Proposition {
        &self.0.proposition
    }
}

impl AsRef<Proposition> for SharedPremise {
    fn as_ref(&self) -> &Proposition {
        &self.0.proposition
    }
}

impl PartialEq for SharedPremise {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}
impl Eq for SharedPremise {}
impl PartialOrd for SharedPremise {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for SharedPremise {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.rank().cmp(&other.rank())
    }
}

#[derive(Default)]
pub(crate) struct PremiseTable {
    rows: Vec<SharedPremise>,
}

impl PremiseTable {
    pub(crate) fn intern(&mut self, proposition: Proposition) -> SharedPremise {
        match self
            .rows
            .binary_search_by(|row| row.0.proposition.cmp(&proposition))
        {
            Ok(index) => self.rows[index].clone(),
            Err(index) => self.insert_at(index, proposition),
        }
    }

    pub(crate) fn intern_ref(&mut self, proposition: &Proposition) -> SharedPremise {
        match self
            .rows
            .binary_search_by(|row| row.0.proposition.cmp(proposition))
        {
            Ok(index) => self.rows[index].clone(),
            Err(index) => self.insert_at(index, proposition.clone()),
        }
    }

    fn insert_at(&mut self, index: usize, proposition: Proposition) -> SharedPremise {
        let rank = match self.free_rank_at(index) {
            Some(rank) => rank,
            None => {
                self.renumber();
                self.free_rank_at(index)
                    .expect("renumbered premise ranks leave a gap between neighbors")
            }
        };
        let mut values = Vec::new();
        let closed = proposition.visit_value_ids(|value| values.push(value));
        if values.len() > 1 && !values.windows(2).all(|pair| pair[0] < pair[1]) {
            if !values.is_sorted() {
                values.sort_unstable();
            }
            values.dedup();
        }
        let empty_substitutions: &[(ValueId, ScalarTerm)] = &[];
        let substitution_stable = substitute_proposition_values(&proposition, empty_substitutions)
            .is_ok_and(|mapped| mapped == proposition);
        let premise = SharedPremise(Arc::new(PremiseRow {
            proposition,
            values,
            closed,
            substitution_stable,
            rank: AtomicU64::new(rank),
        }));
        self.rows.insert(index, premise.clone());
        premise
    }

    fn free_rank_at(&self, index: usize) -> Option<u64> {
        let below = index
            .checked_sub(1)
            .and_then(|prev| self.rows.get(prev))
            .map(SharedPremise::rank);
        let above = self.rows.get(index).map(SharedPremise::rank);
        match (below, above) {
            (None, None) => Some(RANK_SPACING),
            (Some(below), None) => below.checked_add(RANK_SPACING),
            (below, Some(above)) => {
                let below = below.unwrap_or(0);
                (above - below >= 2).then(|| below + (above - below) / 2)
            }
        }
    }

    fn renumber(&mut self) {
        for (index, premise) in self.rows.iter().enumerate() {
            let rank = (index as u64 + 1) * RANK_SPACING;
            premise.0.rank.store(rank, AtomicOrdering::Relaxed);
        }
    }

    pub(crate) fn arrival_requirements(
        &mut self,
        requirements: &[SharedPremise],
        bindings: &[(ValueId, ScalarTerm)],
        parameters: &[ValueId],
    ) -> Result<Vec<SharedPremise>, &'static str> {
        let mut substitutions = FlatIdMap::new();
        for (parameter, actual) in bindings {
            if let ScalarTerm::Value { id, scalar_type } = actual
                && !substitutions.contains_key(id)
            {
                substitutions.insert(*id, ScalarTerm::value(*parameter, *scalar_type));
            }
        }
        let surviving =
            |value: ValueId| !parameters.contains(&value) || substitutions.contains_key(&value);
        let mut result = Vec::with_capacity(requirements.len() + 2 * bindings.len());
        for premise in requirements {
            let row = &premise.0;
            if row.values.iter().any(|value| !surviving(*value)) {
                continue;
            }
            let unchanged = row.closed
                && row.substitution_stable
                && !row
                    .values
                    .iter()
                    .any(|value| substitutions.contains_key(value));
            result.push(if unchanged {
                premise.clone()
            } else {
                self.intern(substitute_proposition_values(
                    &row.proposition,
                    &substitutions,
                )?)
            });
        }
        for (parameter, actual) in bindings {
            if actual.any_value_id(|value| !surviving(value)) {
                continue;
            }
            let value = substitute_scalar_term_values(actual, &substitutions);
            result.push(self.intern(Proposition::Equal(
                ScalarTerm::value(*parameter, value.scalar_type()),
                value,
            )));
            if !actual.any_value_id(|value| parameters.contains(&value)) {
                result.push(self.intern(Proposition::Equal(
                    ScalarTerm::value(*parameter, actual.scalar_type()),
                    actual.clone(),
                )));
            }
        }
        Ok(result)
    }
}

#[cfg(test)]
mod tests;
