//! Schedule arithmetic and the possible endpoints of one acyclic pass.
use super::Failure;
use std::fmt;

const MAX_EXPRESSION_BYTES: usize = 2048;

/// Keep the constant summand separate. Otherwise one symbolic call inside
/// a long block generates a parenthesized "+ 1" per subsequent operation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Bound {
    term: String,
    offset: u64,
    pub maximum: Option<u64>,
    pub resolved: bool,
}

impl fmt::Display for Bound {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.term.is_empty() {
            return write!(output, "{}", self.offset);
        }
        output.write_str(&self.term)?;
        if self.offset != 0 {
            write!(output, " + {}", self.offset)?;
        }
        Ok(())
    }
}

impl Bound {
    pub fn is_constant(&self) -> bool {
        self.term.is_empty()
    }

    pub fn units(amount: u64) -> Self {
        Self {
            term: String::new(),
            offset: amount,
            maximum: Some(amount),
            resolved: true,
        }
    }

    pub fn input(term: String, maximum: Option<u64>) -> Self {
        Self {
            term,
            offset: 0,
            maximum,
            resolved: true,
        }
    }

    pub fn unresolved(term: String, maximum: Option<u64>) -> Self {
        Self {
            resolved: false,
            ..Self::input(term, maximum)
        }
    }

    pub fn capped(&self, limit: u64) -> Self {
        Self {
            resolved: self.resolved,
            ..Self::input(format!("min({self},{limit})"), Some(limit))
        }
    }

    // Input transfers can build expressions without composing two costs.
    // Account for retained text on those paths and when cloning scalar facts.
    pub fn storage_steps(&self) -> Result<usize, Failure> {
        if self.term.len() > MAX_EXPRESSION_BYTES {
            return Err(Failure::Limit);
        }
        Ok(self.term.len().div_ceil(16))
    }

    pub fn reduced(&self) -> Self {
        if self.term.is_empty() {
            return Self::units(self.offset.saturating_sub(1));
        }
        Self {
            resolved: self.resolved,
            ..Self::input(
                format!("max(0, {self} - 1)"),
                self.maximum.map(|value| value.saturating_sub(1)),
            )
        }
    }

    fn compose(
        &self,
        other: &Self,
        compute: fn(u64, u64) -> Option<u64>,
        term: String,
        offset: u64,
    ) -> Result<Self, Failure> {
        if term.len() > MAX_EXPRESSION_BYTES {
            return Err(Failure::Limit);
        }
        let maximum = self
            .maximum
            .zip(other.maximum)
            .map(|(left, right)| compute(left, right).ok_or(Failure::Overflow))
            .transpose()?;
        Ok(Self {
            term,
            offset,
            maximum,
            resolved: self.resolved && other.resolved,
        })
    }

    pub fn plus(&self, other: &Self) -> Result<Self, Failure> {
        let term = match (self.term.is_empty(), other.term.is_empty()) {
            (true, _) => other.term.clone(),
            (_, true) => self.term.clone(),
            _ => format!("({} + {})", self.term, other.term),
        };
        let offset = self
            .offset
            .checked_add(other.offset)
            .ok_or(Failure::Overflow)?;
        self.compose(other, u64::checked_add, term, offset)
    }

    pub fn factor(&self) -> String {
        if !self.term.is_empty() && self.offset != 0 {
            format!("({self})")
        } else {
            self.to_string()
        }
    }

    pub fn times(&self, other: &Self) -> Result<Self, Failure> {
        if self.maximum == Some(0) || other.maximum == Some(0) {
            return Ok(Self::units(0));
        }
        if self.term.is_empty() && other.term.is_empty() {
            return Ok(Self::units(
                self.offset
                    .checked_mul(other.offset)
                    .ok_or(Failure::Overflow)?,
            ));
        }
        let term = if other.term.is_empty() {
            format!("{} × {}", other.offset, self.factor())
        } else {
            format!("{} × {}", self.factor(), other.factor())
        };
        self.compose(other, u64::checked_mul, term, 0)
    }
}

fn alternative(left: Option<Bound>, right: Option<Bound>) -> Result<Option<Bound>, Failure> {
    match (left, right) {
        (Some(left), Some(right))
            if left == right || (left.term.is_empty() && right.term.is_empty()) =>
        {
            Ok(Some(if left.offset >= right.offset {
                left
            } else {
                right
            }))
        }
        (Some(left), Some(right)) => Ok(Some(left.compose(
            &right,
            |first, second| Some(first.max(second)),
            format!("max({left}, {right})"),
            0,
        )?)),
        (left, right) => Ok(left.or(right)),
    }
}

#[derive(Clone, Default)]
pub(super) struct Paths {
    pub normal: Option<Bound>,
    pub stopped: Option<Bound>,
    pub back: Option<Bound>,
}

impl Paths {
    pub fn charge(amount: u64) -> Self {
        Self {
            normal: Some(Bound::units(amount)),
            ..Self::default()
        }
    }

    pub fn choice(self, other: Self) -> Result<Self, Failure> {
        Ok(Self {
            normal: alternative(self.normal, other.normal)?,
            stopped: alternative(self.stopped, other.stopped)?,
            back: alternative(self.back, other.back)?,
        })
    }

    pub fn then(mut self, next: Self) -> Result<Self, Failure> {
        let Some(prefix) = self.normal.take() else {
            return Ok(self);
        };
        let add = |cost: Option<Bound>| cost.map(|cost| prefix.plus(&cost)).transpose();
        self.choice(Self {
            normal: add(next.normal)?,
            stopped: add(next.stopped)?,
            back: add(next.back)?,
        })
    }

    pub fn finish(mut self, count: &Bound) -> Result<Self, Failure> {
        let Some(iteration) = self.back.take() else {
            return Ok(self);
        };
        // The last pass exits (possibly early). Its prefix and cleanup are
        // independent of the maximum path that returned to the header.
        Self {
            normal: Some(count.times(&iteration)?),
            ..Self::default()
        }
        .then(self)
    }

    pub fn total(self) -> Result<Bound, Failure> {
        alternative(self.normal, self.stopped)?.ok_or(Failure::Unsupported("no reachable exit"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn crash_skips_caller_tail() {
        let crash = Paths {
            stopped: Some(Bound::units(12)),
            ..Paths::default()
        };
        let call = Paths::charge(2).choice(crash).unwrap();
        assert_eq!(
            call.then(Paths::charge(9))
                .unwrap()
                .total()
                .unwrap()
                .maximum,
            Some(12)
        );
    }
    #[test]
    fn scalar_transfers_cannot_grow_expressions_indefinitely() {
        let input = Bound::input("a".repeat(MAX_EXPRESSION_BYTES), None);
        assert!(input.storage_steps().is_ok());
        assert!(matches!(
            input.reduced().storage_steps(),
            Err(Failure::Limit)
        ));
    }

    #[test]
    fn overflow_never_saturates() {
        let large = Bound::units(u64::MAX);
        assert!(large.times(&Bound::units(2)).is_err());
        assert!(large.plus(&Bound::units(1)).is_err());
    }
}
