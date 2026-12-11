//! Prove equality of disjoint unions of half-open intervals.
use super::Failure;
use semantic_vocabulary::IntegerMathTerm as Term;
use std::{cell::Cell, cmp::Ordering, rc::Rc};

pub(super) type Interval = (Term, Term);

fn sorted_pair_contains(rows: &[(Term, Term)], a: &Term, b: &Term) -> bool {
    rows.binary_search_by(|(x, y)| x.cmp(a).then_with(|| y.cmp(b)))
        .is_ok()
}

fn sorted_pair_insert(rows: &mut Vec<(Term, Term)>, a: Term, b: Term) {
    if let Err(position) = rows.binary_search_by(|(x, y)| x.cmp(&a).then_with(|| y.cmp(&b))) {
        rows.insert(position, (a, b));
    }
}

#[derive(Clone, Default)]
pub(super) struct Bounds {
    comparisons: Rc<Cell<usize>>,
    nonnegative: Vec<Term>,
    orders: Vec<(Term, Term)>,
    equal: Vec<(Term, Term)>,
}

impl Bounds {
    pub(super) fn len(&self) -> usize {
        self.nonnegative.len() + self.orders.len() + self.equal.len()
    }

    pub(super) fn nonnegative(&mut self, term: Term) {
        if let Err(position) = self.nonnegative.binary_search(&term) {
            self.nonnegative.insert(position, term);
        }
    }

    pub(super) fn order(&mut self, lower: Term, upper: Term) {
        if lower == upper {
            return;
        }
        if sorted_pair_contains(&self.orders, &upper, &lower) {
            // Two opposite bounds identify the atoms on this branch. Give
            // the class a stable representative before ring normalization.
            let atom = |t: &Term| {
                matches!(
                    t,
                    Term::MathValue { .. } | Term::Embed(_) | Term::IntegerLiteral(_)
                )
            };
            if atom(&lower) && atom(&upper) {
                let a = self.representative(&lower).clone();
                let b = self.representative(&upper).clone();
                if a != b {
                    let (smaller, larger) = if a < b { (a, b) } else { (b, a) };
                    match self.equal.binary_search_by(|(k, _)| k.cmp(&larger)) {
                        Ok(position) => self.equal[position].1 = smaller,
                        Err(position) => self.equal.insert(position, (larger, smaller)),
                    }
                }
            }
        }
        sorted_pair_insert(&mut self.orders, lower, upper);
    }

    fn representative<'a>(&'a self, term: &'a Term) -> &'a Term {
        let mut current = term;
        while let Ok(position) = self.equal.binary_search_by(|(k, _)| k.cmp(current)) {
            current = &self.equal[position].1;
        }
        current
    }

    fn normalized(&self, term: &Term) -> Term {
        let pair =
            |a: &Term, b: &Term| (Box::new(self.normalized(a)), Box::new(self.normalized(b)));
        match term {
            Term::Add(a, b) => {
                let (a, b) = pair(a, b);
                Term::Add(a, b)
            }
            Term::Subtract(a, b) => {
                let (a, b) = pair(a, b);
                Term::Subtract(a, b)
            }
            Term::Multiply(a, b) => {
                let (a, b) = pair(a, b);
                Term::Multiply(a, b)
            }
            other => self.representative(other).clone(),
        }
    }

    fn ring_compare(&self, a: &Term, b: &Term) -> Result<Option<Ordering>, &'static str> {
        let work = self.comparisons.get();
        if work >= 65_536 {
            return Err("interval partition exceeds its comparison budget");
        }
        self.comparisons.set(work + 1);
        proof_admission::compare_integer_math_terms(&self.normalized(a), &self.normalized(b))
            .map_err(|_| "interval endpoint comparison exceeds its proof budget")
    }

    pub(super) fn compare(&self, a: &Term, b: &Term) -> Result<Option<Ordering>, &'static str> {
        if let Some(order) = self.ring_compare(a, b)? {
            return Ok(Some(order));
        }
        // Equalities between compound terms also hold after adding or
        // subtracting the same expression from both sides (e.g. endpoints).
        let difference = Term::Subtract(Box::new(a.clone()), Box::new(b.clone()));
        for (left, right) in &self.orders {
            if sorted_pair_contains(&self.orders, right, left) {
                let equal_to_zero = Term::Subtract(Box::new(left.clone()), Box::new(right.clone()));
                if self.ring_compare(&difference, &equal_to_zero)? == Some(Ordering::Equal) {
                    return Ok(Some(Ordering::Equal));
                }
            }
        }
        Ok(None)
    }

    pub(super) fn ordered(&self, a: &Term, b: &Term) -> Result<bool, &'static str> {
        if let Some(order) = self.compare(a, b)? {
            return Ok(order != Ordering::Greater);
        }
        self.ordered_by_known_differences(a, b)
    }

    fn ordered_by_known_differences(&self, a: &Term, b: &Term) -> Result<bool, &'static str> {
        let difference = Term::Subtract(Box::new(b.clone()), Box::new(a.clone()));
        for nonnegative in &self.nonnegative {
            if self.compare(&difference, nonnegative)? == Some(Ordering::Equal) {
                return Ok(true);
            }
        }
        for (lower, upper) in &self.orders {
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
