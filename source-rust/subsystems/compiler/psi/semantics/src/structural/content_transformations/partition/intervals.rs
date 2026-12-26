// Proves equality of disjoint unions of half-open integer intervals under branch-collected
// ordering bounds.

use super::Failure;
use semantic_vocabulary::IntegerMathTerm as Term;
use std::{cell::Cell, cmp::Ordering, rc::Rc};

pub(super) type Interval = (Term, Term);

// Small tables stay linear up to this count; beyond it we promote to an open-addressed slot array.
const BOUNDS_INLINE_LIMIT: usize = 16;
const EMPTY_SLOT: u32 = u32::MAX; // Sentinel for an unoccupied slot in promoted hash tables.

fn hash_term(term: &Term) -> u64 {
    use std::hash::BuildHasher as _;
    arena::BuildIndexHasher.hash_one(term)
}

fn hash_term_pair(left: &Term, right: &Term) -> u64 {
    use std::hash::BuildHasher as _;
    arena::BuildIndexHasher.hash_one((left, right))
}

#[derive(Clone, Default)]
struct TermSet {
    entries: Vec<(u64, Term)>, // (precomputed hash, term) in insertion order.
    slots: Option<std::sync::Arc<[u32]>>, // Power-of-two open-addressed index into `entries`, promoted past `BOUNDS_INLINE_LIMIT`.
}

impl TermSet {
    fn len(&self) -> usize {
        self.entries.len()
    }

    fn iter(&self) -> impl Iterator<Item = &Term> {
        self.entries.iter().map(|(_, term)| term)
    }

    fn insert(&mut self, term: Term) -> bool {
        let hash = hash_term(&term);
        if self.slots.is_none() {
            if self
                .entries
                .iter()
                .any(|(entry_hash, existing)| *entry_hash == hash && existing == &term)
            {
                return false;
            }
            self.entries.push((hash, term));
            if self.entries.len() > BOUNDS_INLINE_LIMIT {
                self.rebuild_slots((BOUNDS_INLINE_LIMIT * 2).next_power_of_two() * 2);
            }
            return true;
        }
        // Keep load at or below 70% using integer multiplication to avoid division.
        if let Some(slots) = &self.slots
            && (self.entries.len() + 1) * 10 > slots.len() * 7
        {
            self.rebuild_slots(slots.len() * 2);
        }
        let slots_arc = self.slots.as_mut().expect("promoted slots exist");
        let capacity = slots_arc.len();
        let mask = capacity - 1;
        let mut slot_position = (hash as usize) & mask;
        loop {
            let slot_value = slots_arc[slot_position];
            if slot_value == EMPTY_SLOT {
                let entry_index = self.entries.len();
                self.entries.push((hash, term));
                if let Some(slots) = std::sync::Arc::get_mut(slots_arc) {
                    slots[slot_position] = entry_index as u32;
                } else {
                    self.rebuild_slots(capacity);
                }
                return true;
            }
            let (entry_hash, existing) = &self.entries[slot_value as usize];
            if *entry_hash == hash && existing == &term {
                return false;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![EMPTY_SLOT; capacity];
        let mask = capacity - 1;
        for (entry_index, (entry_hash, _)) in self.entries.iter().enumerate() {
            let mut slot_position = (*entry_hash as usize) & mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = entry_index as u32;
        }
        self.slots = Some(std::sync::Arc::from(slots));
    }
}

#[derive(Clone, Default)]
struct TermPairSet {
    entries: Vec<(u64, Term, Term)>,
    slots: Option<std::sync::Arc<[u32]>>,
}

impl TermPairSet {
    fn len(&self) -> usize {
        self.entries.len()
    }

    fn iter(&self) -> impl Iterator<Item = (&Term, &Term)> {
        self.entries.iter().map(|(_, left, right)| (left, right))
    }

    fn contains(&self, left: &Term, right: &Term) -> bool {
        let hash = hash_term_pair(left, right);
        let Some(slots) = &self.slots else {
            return self
                .entries
                .iter()
                .any(|(entry_hash, existing_left, existing_right)| {
                    *entry_hash == hash && existing_left == left && existing_right == right
                });
        };
        let mask = slots.len() - 1;
        let mut slot_position = (hash as usize) & mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == EMPTY_SLOT {
                return false;
            }
            let (entry_hash, existing_left, existing_right) = &self.entries[slot_value as usize];
            if *entry_hash == hash && existing_left == left && existing_right == right {
                return true;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn insert(&mut self, left: Term, right: Term) -> bool {
        let hash = hash_term_pair(&left, &right);
        if self.slots.is_none() {
            if self
                .entries
                .iter()
                .any(|(entry_hash, existing_left, existing_right)| {
                    *entry_hash == hash && existing_left == &left && existing_right == &right
                })
            {
                return false;
            }
            self.entries.push((hash, left, right));
            if self.entries.len() > BOUNDS_INLINE_LIMIT {
                self.rebuild_slots((BOUNDS_INLINE_LIMIT * 2).next_power_of_two() * 2);
            }
            return true;
        }
        // Keep load at or below 70% using integer multiplication to avoid division.
        if let Some(slots) = &self.slots
            && (self.entries.len() + 1) * 10 > slots.len() * 7
        {
            self.rebuild_slots(slots.len() * 2);
        }
        let slots_arc = self.slots.as_mut().expect("promoted slots exist");
        let capacity = slots_arc.len();
        let mask = capacity - 1;
        let mut slot_position = (hash as usize) & mask;
        loop {
            let slot_value = slots_arc[slot_position];
            if slot_value == EMPTY_SLOT {
                let entry_index = self.entries.len();
                self.entries.push((hash, left, right));
                if let Some(slots) = std::sync::Arc::get_mut(slots_arc) {
                    slots[slot_position] = entry_index as u32;
                } else {
                    self.rebuild_slots(capacity);
                }
                return true;
            }
            let (entry_hash, existing_left, existing_right) = &self.entries[slot_value as usize];
            if *entry_hash == hash && existing_left == &left && existing_right == &right {
                return false;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![EMPTY_SLOT; capacity];
        let mask = capacity - 1;
        for (entry_index, (entry_hash, _, _)) in self.entries.iter().enumerate() {
            let mut slot_position = (*entry_hash as usize) & mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = entry_index as u32;
        }
        self.slots = Some(std::sync::Arc::from(slots));
    }
}

#[derive(Clone, Default)]
struct TermMap {
    entries: Vec<(u64, Term, Term)>,
    slots: Option<std::sync::Arc<[u32]>>,
}

impl TermMap {
    fn len(&self) -> usize {
        self.entries.len()
    }

    fn get(&self, key: &Term) -> Option<&Term> {
        let hash = hash_term(key);
        let Some(slots) = &self.slots else {
            return self
                .entries
                .iter()
                .find(|(entry_hash, existing_key, _)| *entry_hash == hash && existing_key == key)
                .map(|(_, _, value)| value);
        };
        let mask = slots.len() - 1;
        let mut slot_position = (hash as usize) & mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == EMPTY_SLOT {
                return None;
            }
            let (entry_hash, existing_key, value) = &self.entries[slot_value as usize];
            if *entry_hash == hash && existing_key == key {
                return Some(value);
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn insert(&mut self, key: Term, value: Term) {
        let hash = hash_term(&key);
        if self.slots.is_none() {
            if let Some((_, _, existing_value)) = self
                .entries
                .iter_mut()
                .find(|(entry_hash, existing_key, _)| *entry_hash == hash && existing_key == &key)
            {
                *existing_value = value;
                return;
            }
            self.entries.push((hash, key, value));
            if self.entries.len() > BOUNDS_INLINE_LIMIT {
                self.rebuild_slots((BOUNDS_INLINE_LIMIT * 2).next_power_of_two() * 2);
            }
            return;
        }
        // Keep load at or below 70% using integer multiplication to avoid division.
        if let Some(slots) = &self.slots
            && (self.entries.len() + 1) * 10 > slots.len() * 7
        {
            self.rebuild_slots(slots.len() * 2);
        }
        let slots_arc = self.slots.as_mut().expect("promoted slots exist");
        let capacity = slots_arc.len();
        let mask = capacity - 1;
        let mut slot_position = (hash as usize) & mask;
        loop {
            let slot_value = slots_arc[slot_position];
            if slot_value == EMPTY_SLOT {
                let entry_index = self.entries.len();
                self.entries.push((hash, key, value));
                if let Some(slots) = std::sync::Arc::get_mut(slots_arc) {
                    slots[slot_position] = entry_index as u32;
                } else {
                    self.rebuild_slots(capacity);
                }
                return;
            }
            let (entry_hash, existing_key, existing_value) = &mut self.entries[slot_value as usize];
            if *entry_hash == hash && existing_key == &key {
                *existing_value = value;
                return;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![EMPTY_SLOT; capacity];
        let mask = capacity - 1;
        for (entry_index, (entry_hash, _, _)) in self.entries.iter().enumerate() {
            let mut slot_position = (*entry_hash as usize) & mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = entry_index as u32;
        }
        self.slots = Some(std::sync::Arc::from(slots));
    }
}

#[derive(Clone, Default)]
pub(super) struct Bounds {
    comparisons: Rc<Cell<usize>>, // Shared across branch clones so the 65_536 comparison budget bounds the entire proof.
    nonnegative: TermSet,         // Terms known to be >= 0 (e.g., unsigned fields and parameters).
    orders: TermPairSet,          // Directed pairs (lower, upper) recording lower <= upper.
    mutual_orders: Vec<(Term, Term)>, // Pairs where both directions were recorded, used to derive compound equalities.
    equal: TermMap, // Union-find parent links (larger -> smaller) for mutually ordered atoms.
}

impl Bounds {
    pub(super) fn len(&self) -> usize {
        self.nonnegative.len() + self.orders.len() + self.equal.len()
    }

    pub(super) fn nonnegative(&mut self, term: Term) {
        self.nonnegative.insert(term);
    }

    pub(super) fn order(&mut self, lower: Term, upper: Term) {
        if lower == upper {
            return;
        }
        let has_reverse = self.orders.contains(&upper, &lower);
        if has_reverse {
            // Two opposite bounds identify the atoms on this branch. Give
            // the class a stable representative before ring normalization.
            let atom = |term: &Term| {
                matches!(
                    term,
                    Term::MathValue { .. } | Term::Embed(_) | Term::IntegerLiteral(_)
                )
            };
            if atom(&lower) && atom(&upper) {
                let lower_rep = self.representative(&lower).clone();
                let upper_rep = self.representative(&upper).clone();
                if lower_rep != upper_rep {
                    let (smaller, larger) = if lower_rep < upper_rep {
                        (lower_rep, upper_rep)
                    } else {
                        (upper_rep, lower_rep)
                    };
                    self.equal.insert(larger, smaller);
                }
            }
        }
        if has_reverse {
            let mutual_pair = (lower.clone(), upper.clone());
            if self.orders.insert(lower, upper) {
                self.mutual_orders.push(mutual_pair);
            }
        } else {
            self.orders.insert(lower, upper);
        }
    }

    fn representative<'a>(&'a self, term: &'a Term) -> &'a Term {
        let mut current = term;
        while let Some(next) = self.equal.get(current) {
            current = next;
        }
        current
    }

    fn normalized(&self, term: &Term) -> Term {
        let pair = |left: &Term, right: &Term| {
            (
                Box::new(self.normalized(left)),
                Box::new(self.normalized(right)),
            )
        };
        match term {
            Term::Add(left, right) => {
                let (normalized_left, normalized_right) = pair(left, right);
                Term::Add(normalized_left, normalized_right)
            }
            Term::Subtract(left, right) => {
                let (normalized_left, normalized_right) = pair(left, right);
                Term::Subtract(normalized_left, normalized_right)
            }
            Term::Multiply(left, right) => {
                let (normalized_left, normalized_right) = pair(left, right);
                Term::Multiply(normalized_left, normalized_right)
            }
            other => self.representative(other).clone(),
        }
    }

    fn ring_compare(&self, left: &Term, right: &Term) -> Result<Option<Ordering>, &'static str> {
        let work = self.comparisons.get();
        if work >= 65_536 {
            return Err("interval partition exceeds its comparison budget");
        }
        self.comparisons.set(work + 1);
        proof_admission::compare_integer_math_terms(&self.normalized(left), &self.normalized(right))
            .map_err(|_| "interval endpoint comparison exceeds its proof budget")
    }

    pub(super) fn compare(
        &self,
        left: &Term,
        right: &Term,
    ) -> Result<Option<Ordering>, &'static str> {
        if let Some(order) = self.ring_compare(left, right)? {
            return Ok(Some(order));
        }
        if self.mutual_orders.is_empty() {
            return Ok(None);
        }
        // Equalities between compound terms also hold after adding or
        // subtracting the same expression from both sides (e.g. endpoints).
        let difference = Term::Subtract(Box::new(left.clone()), Box::new(right.clone()));
        for (eq_left, eq_right) in &self.mutual_orders {
            let equal_to_zero =
                Term::Subtract(Box::new(eq_left.clone()), Box::new(eq_right.clone()));
            if self.ring_compare(&difference, &equal_to_zero)? == Some(Ordering::Equal) {
                return Ok(Some(Ordering::Equal));
            }
            let negated_zero =
                Term::Subtract(Box::new(eq_right.clone()), Box::new(eq_left.clone()));
            if self.ring_compare(&difference, &negated_zero)? == Some(Ordering::Equal) {
                return Ok(Some(Ordering::Equal));
            }
        }
        Ok(None)
    }

    pub(super) fn ordered(&self, left: &Term, right: &Term) -> Result<bool, &'static str> {
        if let Some(order) = self.compare(left, right)? {
            return Ok(order != Ordering::Greater);
        }
        self.ordered_by_known_differences(left, right)
    }

    fn ordered_by_known_differences(
        &self,
        left: &Term,
        right: &Term,
    ) -> Result<bool, &'static str> {
        let difference = Term::Subtract(Box::new(right.clone()), Box::new(left.clone()));
        for nonnegative in self.nonnegative.iter() {
            if self.compare(&difference, nonnegative)? == Some(Ordering::Equal) {
                return Ok(true);
            }
        }
        for (lower, upper) in self.orders.iter() {
            let known = Term::Subtract(Box::new(upper.clone()), Box::new(lower.clone()));
            if self.compare(&difference, &known)? == Some(Ordering::Equal) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn nonempty<'a>(&self, intervals: &'a [Interval]) -> Result<Vec<&'a Interval>, Failure> {
        let mut result = Vec::with_capacity(intervals.len());
        for interval @ (start, end) in intervals {
            match self.compare(start, end)? {
                Some(Ordering::Less) => result.push(interval),
                // An empty interval contributes no points, whatever its stored base.
                Some(Ordering::Equal) => {}
                Some(Ordering::Greater) => {
                    return Err(Failure::Unproved("interval endpoints are not ordered"));
                }
                None => {
                    if !self.ordered_by_known_differences(start, end)? {
                        return Err(Failure::Unproved("interval endpoints are not ordered"));
                    }
                    result.push(interval);
                }
            }
        }
        Ok(result)
    }

    fn disjoint(&self, intervals: &[&Interval]) -> Result<bool, &'static str> {
        for (index, (start, end)) in intervals.iter().enumerate() {
            for (other_start, other_end) in &intervals[..index] {
                if !self.ordered(end, other_start)? && !self.ordered(other_end, start)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    pub(super) fn conserve(
        &self,
        inputs: &[Interval],
        outputs: &[Interval],
    ) -> Result<(), Failure> {
        let inputs = self.nonempty(inputs)?;
        let outputs = self.nonempty(outputs)?;
        let (shorter, longer) = if inputs.len() <= outputs.len() {
            (&inputs, &outputs)
        } else {
            (&outputs, &inputs)
        };
        // Equal coverage multiplicities transfer disjointness from either side.
        if !self.disjoint(shorter)? && !self.disjoint(longer)? {
            return Err(Failure::Unproved(
                "interval pieces overlap or leave an unproved gap",
            ));
        }
        // Coverage rises by one at a start and falls by one at an end. Match the
        // signed endpoints of input minus output. Every match cancels exactly
        // one occurrence, so gaps and overlaps cannot disappear in a length sum.
        let rises = inputs
            .iter()
            .map(|(start, _)| start)
            .chain(outputs.iter().map(|(_, end)| end));
        let mut falls = Vec::with_capacity(inputs.len() + outputs.len());
        falls.extend(inputs.iter().map(|(_, end)| end));
        falls.extend(outputs.iter().map(|(start, _)| start));
        let mut unmatched = false;
        for rise in rises {
            let mut matched = None;
            for (index, fall) in falls.iter().enumerate() {
                if self.compare(rise, fall)? == Some(Ordering::Equal) {
                    matched = Some(index);
                    break;
                }
            }
            if let Some(index) = matched {
                falls.swap_remove(index);
            } else if unmatched {
                return Err(Failure::Unproved(
                    "interval pieces overlap or leave an unproved gap",
                ));
            } else {
                unmatched = true;
            }
        }
        // With just one unmatched pair, equal total lengths prove those two
        // endpoints equal as well. This covers a join whose result length is
        // expressed as the sum of its constituents' lengths.
        if unmatched
            && self.compare(&total_length(&inputs)?, &total_length(&outputs)?)?
                != Some(Ordering::Equal)
        {
            return Err(Failure::Unproved(
                "interval pieces do not reach the whole endpoint",
            ));
        }
        Ok(())
    }
}

fn total_length(intervals: &[&Interval]) -> Result<Term, &'static str> {
    let mut total = Term::literal(semantic_vocabulary::IntegerValue::Unsigned(0));
    for (start, end) in intervals {
        let length = Term::Subtract(Box::new(end.clone()), Box::new(start.clone()));
        total = Term::Add(Box::new(total), Box::new(length));
        closed_predicates::check_integer_math_term_size(&total, &total)
            .map_err(|_| "interval length exceeds its proof budget")?;
    }
    Ok(total)
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod bounds_table_tests {
    use super::Bounds;
    use semantic_vocabulary::{IntegerMathTerm as Term, IntegerSign, IntegerType, ValueId};
    use std::cmp::Ordering;

    fn math_var(id: u64) -> Term {
        Term::MathValue {
            source_type: IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
            value: ValueId::new(id).unwrap(),
        }
    }

    #[test]
    fn bounds_tables_promote_past_inline_threshold_and_track_mutual_orders() {
        let mut bounds = Bounds::default();
        for step in (1..=36u64).rev() {
            let lower = math_var(step);
            let upper = math_var(step + 100);
            bounds.nonnegative(lower.clone());
            bounds.nonnegative(lower.clone());
            bounds.order(lower, upper);
        }
        assert!(bounds.nonnegative.slots.is_some());
        assert!(bounds.orders.slots.is_some());
        assert!(bounds.mutual_orders.is_empty());

        // Mutual compound orders populate `mutual_orders` once and allow equality derivation.
        let sum_a = Term::Add(Box::new(math_var(1)), Box::new(math_var(2)));
        let sum_b = Term::Add(Box::new(math_var(3)), Box::new(math_var(4)));
        bounds.order(sum_a.clone(), sum_b.clone());
        bounds.order(sum_b.clone(), sum_a.clone());
        bounds.order(sum_b.clone(), sum_a.clone());
        assert_eq!(bounds.mutual_orders.len(), 1);
        assert_eq!(
            bounds.compare(&sum_a, &sum_b).unwrap(),
            Some(Ordering::Equal)
        );
        assert_eq!(
            bounds.compare(&sum_b, &sum_a).unwrap(),
            Some(Ordering::Equal)
        );

        // Mutual atom orders populate `equal` past inline threshold.
        for step in (1..=20u64).rev() {
            let a = math_var(step);
            let b = math_var(step + 100);
            bounds.order(b, a);
        }
        assert!(bounds.equal.slots.is_some());
        assert_eq!(
            bounds.compare(&math_var(105), &math_var(5)).unwrap(),
            Some(Ordering::Equal)
        );
    }
}
