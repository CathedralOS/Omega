//! Schedule arithmetic and the three possible endpoints of one acyclic pass.
use super::Failure;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Bound {
    pub expression: String,
    pub maximum: Option<u64>,
    pub constant: bool,
}

impl Bound {
    pub fn units(amount: u64) -> Self {
        Self {
            expression: amount.to_string(),
            maximum: Some(amount),
            constant: true,
        }
    }

    pub fn input(expression: String, maximum: Option<u64>) -> Self {
        Self {
            expression,
            maximum,
            constant: false,
        }
    }

    pub fn reduced(&self) -> Self {
        if let (true, Some(value)) = (self.constant, self.maximum) {
            return Self::units(value.saturating_sub(1));
        }
        Self::input(
            format!("max(0, {} - 1)", self.expression),
            self.maximum.map(|value| value.saturating_sub(1)),
        )
    }

    fn combine(
        &self,
        other: &Self,
        operator: &str,
        compute: fn(u64, u64) -> Option<u64>,
    ) -> Result<Self, Failure> {
        let maximum = self
            .maximum
            .zip(other.maximum)
            .map(|(left, right)| compute(left, right).ok_or(Failure::Overflow))
            .transpose()?;
        if self.constant
            && other.constant
            && let Some(value) = maximum
        {
            return Ok(Self::units(value));
        }
        let expression = if operator == "max" {
            format!("max({}, {})", self.expression, other.expression)
        } else {
            format!("({} {operator} {})", self.expression, other.expression)
        };
        if expression.len() > 2048 {
            return Err(Failure::Limit);
        }
        Ok(Self::input(expression, maximum))
    }

    pub fn plus(&self, other: &Self) -> Result<Self, Failure> {
        if self.maximum == Some(0) {
            return Ok(other.clone());
        }
        if other.maximum == Some(0) {
            return Ok(self.clone());
        }
        self.combine(other, "+", u64::checked_add)
    }

    pub fn times(&self, other: &Self) -> Result<Self, Failure> {
        if self.maximum == Some(0) || other.maximum == Some(0) {
            return Ok(Self::units(0));
        }
        self.combine(other, "×", u64::checked_mul)
    }
}

fn alternative(left: Option<Bound>, right: Option<Bound>) -> Result<Option<Bound>, Failure> {
    match (left, right) {
        (Some(left), Some(right)) if left != right => {
            Ok(Some(left.combine(&right, "max", |first, second| {
                Some(first.max(second))
            })?))
        }
        (left, right) => Ok(left.or(right)),
    }
}

#[derive(Default)]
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
    fn overflow_never_saturates() {
        let large = Bound::units(u64::MAX);
        assert!(large.times(&Bound::units(2)).is_err());
        assert!(large.plus(&Bound::units(1)).is_err());
    }
}
