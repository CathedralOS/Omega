// Symbolic work-bound algebra (`Bound`, `Expr`) and three-channel acyclic path
// accumulator (`Paths`) for schedule arithmetic.

use super::Failure;
use semantic_vocabulary::{MachineId, OperationId, ValueId};
use std::fmt;

const MAX_EXPRESSION_NODES: u16 = 256; // Hard AST node cap per `Bound`; prevents exponential tree blowup.

/// Canonical origin of a symbolic scalar or length input participating in a bound.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum InputOrigin {
    EntryScalar {
        machine: MachineId,
        argument_index: usize,
    },
    EntryViewLength {
        view_index: usize,
    },
    UnresolvedCalleeScalar {
        machine: MachineId,
        argument_index: usize,
    },
    UnresolvedOperationLength {
        machine: MachineId,
        operation: OperationId,
    },
    UnresolvedBlockValue {
        machine: MachineId,
        value: ValueId,
    },
}

impl fmt::Display for InputOrigin {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::EntryScalar {
                machine,
                argument_index,
            }
            | Self::UnresolvedCalleeScalar {
                machine,
                argument_index,
            } => write!(output, "m{}.arg{argument_index}", machine.get()),
            Self::EntryViewLength { view_index } => write!(output, "length(view{view_index})"),
            Self::UnresolvedOperationLength { machine, operation } => {
                write!(output, "length(m{}.op{})", machine.get(), operation.get())
            }
            Self::UnresolvedBlockValue { machine, value } => {
                write!(output, "m{}.v{}", machine.get(), value.get())
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Expr {
    Input(InputOrigin),
    Cap { inner: Box<Bound>, limit: u64 },
    Reduce { inner: Box<Bound> },
    Add(Box<Expr>, Box<Expr>),
    ConstantMul { factor: u64, inner: Box<Bound> },
    Product(Box<Bound>, Box<Bound>),
    Max(Box<Bound>, Box<Bound>),
}

impl Expr {
    fn collect_origins(&self, origins: &mut Vec<InputOrigin>) {
        match self {
            Self::Input(origin) => origins.push(*origin),
            Self::Cap { inner, .. } | Self::Reduce { inner } | Self::ConstantMul { inner, .. } => {
                inner.collect_origins(origins)
            }
            Self::Add(left, right) => {
                left.collect_origins(origins);
                right.collect_origins(origins);
            }
            Self::Product(left, right) | Self::Max(left, right) => {
                left.collect_origins(origins);
                right.collect_origins(origins);
            }
        }
    }
}

impl fmt::Display for Expr {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Input(origin) => write!(output, "{origin}"),
            Self::Cap { inner, limit } => write!(output, "min({inner},{limit})"),
            Self::Reduce { inner } => write!(output, "max(0, {inner} - 1)"),
            Self::Add(left, right) => write!(output, "({left} + {right})"),
            Self::ConstantMul { factor, inner } => {
                write!(output, "{factor} × {}", inner.display_factor())
            }
            Self::Product(left, right) => {
                write!(
                    output,
                    "{} × {}",
                    left.display_factor(),
                    right.display_factor()
                )
            }
            Self::Max(left, right) => write!(output, "max({left}, {right})"),
        }
    }
}

/// Parenthesizes a symbolic bound with a nonzero additive offset when printed as a factor.
pub(super) struct Factor<'bound>(&'bound Bound);

impl fmt::Display for Factor<'_> {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.expr.is_some() && self.0.offset != 0 {
            write!(output, "({})", self.0)
        } else {
            write!(output, "{}", self.0)
        }
    }
}

/// Keep the constant summand separate. Otherwise one symbolic call inside
/// a long block generates a parenthesized "+ 1" per subsequent operation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Bound {
    expr: Option<Expr>, // Symbolic tree, or `None` for a pure constant (`offset` only).
    offset: u64,        // Constant units accumulated outside `expr`.
    nodes: u16, // Node count in `expr` (`0` when `None`); bounded by `MAX_EXPRESSION_NODES`.
    pub maximum: Option<u64>, // Numeric ceiling when every participating input has a maximum; never saturates.
    pub resolved: bool, // True only when every input origin traces back to the selected entry.
}

impl fmt::Display for Bound {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Some(expr) = &self.expr else {
            return write!(output, "{}", self.offset);
        };
        write!(output, "{expr}")?;
        if self.offset != 0 {
            write!(output, " + {}", self.offset)?;
        }
        Ok(())
    }
}

impl Bound {
    pub fn is_constant(&self) -> bool {
        self.expr.is_none()
    }

    pub fn node_count(&self) -> usize {
        usize::from(self.nodes)
    }

    pub fn collect_origins(&self, origins: &mut Vec<InputOrigin>) {
        if let Some(expr) = &self.expr {
            expr.collect_origins(origins);
        }
    }

    pub fn display_factor(&self) -> Factor<'_> {
        Factor(self)
    }

    pub fn units(amount: u64) -> Self {
        Self {
            expr: None,
            offset: amount,
            nodes: 0,
            maximum: Some(amount),
            resolved: true,
        }
    }

    pub fn input(origin: InputOrigin, maximum: Option<u64>) -> Self {
        Self {
            expr: Some(Expr::Input(origin)),
            offset: 0,
            nodes: 1,
            maximum,
            resolved: true,
        }
    }

    pub fn unresolved(origin: InputOrigin, maximum: Option<u64>) -> Self {
        Self {
            resolved: false,
            ..Self::input(origin, maximum)
        }
    }

    pub fn capped(&self, limit: u64) -> Self {
        if self.expr.is_none() {
            return Self::units(self.offset.min(limit));
        }
        if self.maximum.is_some_and(|current| current <= limit) {
            return self.clone();
        }
        Self {
            expr: Some(Expr::Cap {
                inner: Box::new(self.clone()),
                limit,
            }),
            offset: 0,
            nodes: self.nodes.saturating_add(1),
            maximum: Some(limit),
            resolved: self.resolved,
        }
    }

    // Input transfers can build expressions without composing two costs.
    // Charge fuel proportional to retained tree size (`div_ceil(4)`) on those
    // paths and when cloning scalar facts.
    pub fn storage_steps(&self) -> Result<usize, Failure> {
        if self.nodes > MAX_EXPRESSION_NODES {
            return Err(Failure::Limit);
        }
        Ok(usize::from(self.nodes).div_ceil(4))
    }

    pub fn reduced(&self) -> Self {
        if self.expr.is_none() {
            return Self::units(self.offset.saturating_sub(1));
        }
        Self {
            expr: Some(Expr::Reduce {
                inner: Box::new(self.clone()),
            }),
            offset: 0,
            nodes: self.nodes.saturating_add(1),
            maximum: self.maximum.map(|value| value.saturating_sub(1)),
            resolved: self.resolved,
        }
    }

    fn compose(
        &self,
        other: &Self,
        compute: fn(u64, u64) -> Option<u64>,
        expr: Option<Expr>,
        nodes: u16,
        offset: u64,
    ) -> Result<Self, Failure> {
        if nodes > MAX_EXPRESSION_NODES {
            return Err(Failure::Limit);
        }
        let maximum = self
            .maximum
            .zip(other.maximum)
            .map(|(left, right)| compute(left, right).ok_or(Failure::Overflow))
            .transpose()?;
        Ok(Self {
            expr,
            offset,
            nodes,
            maximum,
            resolved: self.resolved && other.resolved,
        })
    }

    pub fn plus(&self, other: &Self) -> Result<Self, Failure> {
        let (expression, nodes) = match (&self.expr, &other.expr) {
            (None, None) => (None, 0),
            (None, Some(right_expr)) => (Some(right_expr.clone()), other.nodes),
            (Some(left_expr), None) => (Some(left_expr.clone()), self.nodes),
            (Some(left_expr), Some(right_expr)) => (
                Some(Expr::Add(
                    Box::new(left_expr.clone()),
                    Box::new(right_expr.clone()),
                )),
                self.nodes.saturating_add(other.nodes).saturating_add(1),
            ),
        };
        let offset = self
            .offset
            .checked_add(other.offset)
            .ok_or(Failure::Overflow)?;
        self.compose(other, u64::checked_add, expression, nodes, offset)
    }

    pub fn times(&self, other: &Self) -> Result<Self, Failure> {
        // A proven zero factor collapses the product to 0 even when the other
        // side is symbolic.
        if self.maximum == Some(0) || other.maximum == Some(0) {
            return Ok(Self::units(0));
        }
        if self.expr.is_none() && other.expr.is_none() {
            return Ok(Self::units(
                self.offset
                    .checked_mul(other.offset)
                    .ok_or(Failure::Overflow)?,
            ));
        }
        let (expression, nodes) = if other.expr.is_none() {
            (
                Some(Expr::ConstantMul {
                    factor: other.offset,
                    inner: Box::new(self.clone()),
                }),
                self.nodes.saturating_add(1),
            )
        } else {
            (
                Some(Expr::Product(
                    Box::new(self.clone()),
                    Box::new(other.clone()),
                )),
                self.nodes.saturating_add(other.nodes).saturating_add(1),
            )
        };
        self.compose(other, u64::checked_mul, expression, nodes, 0)
    }
}

fn alternative(left: Option<Bound>, right: Option<Bound>) -> Result<Option<Bound>, Failure> {
    match (left, right) {
        (Some(left), Some(right))
            if left == right || (left.expr.is_none() && right.expr.is_none()) =>
        {
            Ok(Some(if left.offset >= right.offset {
                left
            } else {
                right
            }))
        }
        (Some(left), Some(right)) => {
            let nodes = left.nodes.saturating_add(right.nodes).saturating_add(1);
            let combined = left.compose(
                &right,
                |first, second| Some(first.max(second)),
                Some(Expr::Max(Box::new(left.clone()), Box::new(right.clone()))),
                nodes,
                0,
            )?;
            Ok(Some(combined))
        }
        (left, right) => Ok(left.or(right)),
    }
}

// Three disjoint exit channels for a walked CFG segment. Keeping `stopped`
// separate ensures a crash or no-normal call never pays the caller's tail.
#[derive(Clone, Default)]
pub(super) struct Paths {
    pub normal: Option<Bound>, // Worst-case cost of paths that continue sequentially or return normally.
    pub stopped: Option<Bound>, // Worst-case cost of paths that halt (`Crash`, `EliminateEmpty`, `PrivilegeExit`, `InvokeNoNormal`).
    pub back: Option<Bound>, // Worst-case cost of paths returning to the active loop header; closed by `finish`.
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
        let mut current = Bound::input(
            InputOrigin::EntryScalar {
                machine: MachineId::new(1).expect("machine id"),
                argument_index: 1,
            },
            None,
        );
        for _ in 1..MAX_EXPRESSION_NODES {
            current = current.reduced();
        }
        assert!(current.storage_steps().is_ok());
        assert!(matches!(
            current.reduced().storage_steps(),
            Err(Failure::Limit)
        ));
    }

    #[test]
    fn overflow_never_saturates() {
        let large = Bound::units(u64::MAX);
        assert!(large.times(&Bound::units(2)).is_err());
        assert!(large.plus(&Bound::units(1)).is_err());
    }

    #[test]
    fn display_and_origin_collection_preserve_symbolic_notation() {
        let machine = MachineId::new(1).expect("machine id");
        let scalar = Bound::input(
            InputOrigin::EntryScalar {
                machine,
                argument_index: 1,
            },
            Some(16),
        );
        let view = Bound::input(InputOrigin::EntryViewLength { view_index: 2 }, Some(32));
        let shifted = scalar.plus(&Bound::units(3)).expect("add units");
        let scaled = shifted.times(&view).expect("multiply bounds");
        let capped = scaled.capped(100);
        assert_eq!(capped.to_string(), "min((m1.arg1 + 3) × length(view2),100)");

        let mut origins = Vec::new();
        capped.collect_origins(&mut origins);
        origins.sort_unstable();
        origins.dedup();
        assert_eq!(
            origins,
            vec![
                InputOrigin::EntryScalar {
                    machine,
                    argument_index: 1,
                },
                InputOrigin::EntryViewLength { view_index: 2 },
            ]
        );
    }

    #[test]
    fn capped_preserves_tighter_maxima_folds_constants_and_keeps_unresolved_provenance() {
        let machine = MachineId::new(1).expect("machine id");

        // Pure constants fold directly without creating symbolic `Cap` nodes.
        let lowered = Bound::units(200).capped(100);
        assert_eq!(lowered, Bound::units(100));
        assert!(lowered.is_constant());
        assert_eq!(lowered.node_count(), 0);

        let unchanged_const = Bound::units(3).capped(100);
        assert_eq!(unchanged_const, Bound::units(3));
        assert!(unchanged_const.is_constant());

        // A looser or equal cap never weakens a tighter proven maximum or inflates nodes.
        let bounded_scalar = Bound::input(
            InputOrigin::EntryScalar {
                machine,
                argument_index: 1,
            },
            Some(16),
        );
        assert_eq!(bounded_scalar.capped(100), bounded_scalar);
        assert_eq!(bounded_scalar.capped(16), bounded_scalar);
        let tighter = bounded_scalar.capped(8);
        assert_eq!(tighter.maximum, Some(8));
        assert_eq!(tighter.to_string(), "min(m1.arg1,8)");
        assert_eq!(tighter.node_count(), 2);

        // An unbounded symbolic input acquires the cap as its maximum.
        let unbounded = Bound::input(
            InputOrigin::EntryScalar {
                machine,
                argument_index: 2,
            },
            None,
        );
        let capped_unbounded = unbounded.capped(64);
        assert_eq!(capped_unbounded.maximum, Some(64));
        assert_eq!(capped_unbounded.to_string(), "min(m1.arg2,64)");

        // Unresolved bounds preserve `resolved == false` and their origin even when capped to 0.
        let unresolved_origin = InputOrigin::UnresolvedCalleeScalar {
            machine,
            argument_index: 3,
        };
        let unresolved = Bound::unresolved(unresolved_origin, Some(10));
        assert_eq!(unresolved.capped(100), unresolved);
        let zero_capped = unresolved.capped(0);
        assert!(!zero_capped.resolved);
        assert_eq!(zero_capped.maximum, Some(0));
        let mut origins = Vec::new();
        zero_capped.collect_origins(&mut origins);
        assert_eq!(origins, vec![unresolved_origin]);
    }
}
