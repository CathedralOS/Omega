// A native optimization phase stops when its work passes the budget, so a pass
// that grows superlinearly fails deterministically instead of stalling the build.
//
// `OptimizationWorkBudget` holds five nonzero ceilings calibrated for a
// reference extent of `1 << 16` input units. `for_extent` multiplies every
// ceiling by the number of started reference extents, so a linear pass that
// fits at the reference extent fits at every size. `OptimizationWorkUsage`
// counts the work a pass did on the same five axes.

const OPTIMIZATION_REFERENCE_EXTENT: u64 = 1 << 16;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct OptimizationWorkBudget {
    pub(crate) rule_evaluations: u64, // Maximum rule predicate evaluations per reference extent.
    pub(crate) candidates: u64, // Maximum candidate rewrites constructed per reference extent.
    pub(crate) validation_steps: u64, // Maximum validator steps executed per reference extent.
    pub(crate) commits: u64,    // Maximum accepted rewrites committed per reference extent.
    pub(crate) iterations: u64, // Maximum pass fixpoint iterations per reference extent.
}

::wire::record_views! {
    record OptimizationWorkBudget;
    copied {
        rule_evaluations: u64,
        candidates: u64,
        validation_steps: u64,
        commits: u64,
        iterations: u64,
    }
}

impl OptimizationWorkBudget {
    #[inline]
    pub const fn new(
        rule_evaluations: u64,
        candidates: u64,
        validation_steps: u64,
        commits: u64,
        iterations: u64,
    ) -> Result<Self, InvalidOptimizationWorkBudget> {
        if rule_evaluations == 0
            || candidates == 0
            || validation_steps == 0
            || commits == 0
            || iterations == 0
        {
            return Err(InvalidOptimizationWorkBudget);
        }
        Ok(Self {
            rule_evaluations,
            candidates,
            validation_steps,
            commits,
            iterations,
        })
    }

    #[inline]
    pub const fn for_extent(self, extent: u64) -> Self {
        let multiple = if extent == 0 {
            1
        } else {
            ((extent - 1) >> OPTIMIZATION_REFERENCE_EXTENT.trailing_zeros()) + 1
        };
        Self {
            rule_evaluations: self.rule_evaluations.saturating_mul(multiple),
            candidates: self.candidates.saturating_mul(multiple),
            validation_steps: self.validation_steps.saturating_mul(multiple),
            commits: self.commits.saturating_mul(multiple),
            iterations: self.iterations.saturating_mul(multiple),
        }
    }

    #[inline]
    pub const fn encode(self) -> [u8; 40] {
        encode_work_counters([
            self.rule_evaluations,
            self.candidates,
            self.validation_steps,
            self.commits,
            self.iterations,
        ])
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InvalidOptimizationWorkBudget;

::wire::fixed_error_display!(
    InvalidOptimizationWorkBudget,
    "every optimization work-budget axis must be nonzero"
);

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct OptimizationWorkUsage {
    pub rule_evaluations: u64,
    pub candidates: u64,
    pub validation_steps: u64,
    pub commits: u64,
    pub iterations: u64,
}

impl OptimizationWorkUsage {
    #[inline]
    pub const fn within(self, budget: OptimizationWorkBudget) -> bool {
        self.rule_evaluations <= budget.rule_evaluations()
            && self.candidates <= budget.candidates()
            && self.validation_steps <= budget.validation_steps()
            && self.commits <= budget.commits()
            && self.iterations <= budget.iterations()
    }

    #[inline]
    pub const fn encode(self) -> [u8; 40] {
        encode_work_counters([
            self.rule_evaluations,
            self.candidates,
            self.validation_steps,
            self.commits,
            self.iterations,
        ])
    }
}

#[inline]
const fn encode_work_counters(fields: [u64; 5]) -> [u8; 40] {
    let a = fields[0].to_le_bytes();
    let b = fields[1].to_le_bytes();
    let c = fields[2].to_le_bytes();
    let d = fields[3].to_le_bytes();
    let e = fields[4].to_le_bytes();
    [
        a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], b[0], b[1], b[2], b[3], b[4], b[5], b[6],
        b[7], c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7], d[0], d[1], d[2], d[3], d[4], d[5],
        d[6], d[7], e[0], e[1], e[2], e[3], e[4], e[5], e[6], e[7],
    ]
}

#[cfg(test)]
mod tests {
    use super::{
        InvalidOptimizationWorkBudget, OPTIMIZATION_REFERENCE_EXTENT, OptimizationWorkBudget,
        OptimizationWorkUsage,
    };

    #[test]
    fn budgets_refuse_a_zero_axis() {
        for bad in [
            OptimizationWorkBudget::new(0, 1, 1, 1, 1),
            OptimizationWorkBudget::new(1, 0, 1, 1, 1),
            OptimizationWorkBudget::new(1, 1, 0, 1, 1),
            OptimizationWorkBudget::new(1, 1, 1, 0, 1),
            OptimizationWorkBudget::new(1, 1, 1, 1, 0),
        ] {
            assert_eq!(bad, Err(InvalidOptimizationWorkBudget));
        }
    }

    #[test]
    fn extent_scaled_ceilings_grow_once_per_started_reference_extent() {
        let budget = OptimizationWorkBudget::new(10, 20, 30, 4, 5).unwrap();
        assert_eq!(budget.for_extent(0), budget);
        assert_eq!(budget.for_extent(OPTIMIZATION_REFERENCE_EXTENT), budget);
        assert_eq!(
            budget.for_extent(OPTIMIZATION_REFERENCE_EXTENT + 1),
            OptimizationWorkBudget::new(20, 40, 60, 8, 10).unwrap()
        );
        assert_eq!(
            budget.for_extent(3 * OPTIMIZATION_REFERENCE_EXTENT),
            OptimizationWorkBudget::new(30, 60, 90, 12, 15).unwrap()
        );
        let linear =
            OptimizationWorkBudget::new(1, 1, 2 * OPTIMIZATION_REFERENCE_EXTENT, 1, 1).unwrap();
        for extent in [
            1,
            OPTIMIZATION_REFERENCE_EXTENT,
            7 * OPTIMIZATION_REFERENCE_EXTENT + 5,
        ] {
            assert!(2 * extent <= linear.for_extent(extent).validation_steps());
        }
        let extent = 64 * OPTIMIZATION_REFERENCE_EXTENT;
        assert!(extent * extent > linear.for_extent(extent).validation_steps());
        let wide = OptimizationWorkBudget::new(1, 1, u64::MAX / 2, 1, 1).unwrap();
        assert_eq!(
            wide.for_extent(3 * OPTIMIZATION_REFERENCE_EXTENT)
                .validation_steps(),
            u64::MAX
        );
        let unit = OptimizationWorkBudget::new(1, 1, 1, 1, 1).unwrap();
        assert_eq!(
            unit.for_extent(u64::MAX).rule_evaluations(),
            1u64 << (64 - OPTIMIZATION_REFERENCE_EXTENT.trailing_zeros())
        );
    }

    #[test]
    fn usage_checks_every_budget_axis() {
        let budget = OptimizationWorkBudget::new(1, 2, 3, 4, 5).unwrap();
        assert!(OptimizationWorkUsage::default().within(budget));
        let exact = OptimizationWorkUsage {
            rule_evaluations: 1,
            candidates: 2,
            validation_steps: 3,
            commits: 4,
            iterations: 5,
        };
        assert!(exact.within(budget));
        assert_eq!(budget.encode(), exact.encode());
        let encoded = budget.encode();
        assert_eq!(&encoded[0..8], &1u64.to_le_bytes());
        assert_eq!(&encoded[8..16], &2u64.to_le_bytes());
        assert_eq!(&encoded[16..24], &3u64.to_le_bytes());
        assert_eq!(&encoded[24..32], &4u64.to_le_bytes());
        assert_eq!(&encoded[32..40], &5u64.to_le_bytes());
        for excess in [
            OptimizationWorkUsage {
                rule_evaluations: 2,
                ..exact
            },
            OptimizationWorkUsage {
                candidates: 3,
                ..exact
            },
            OptimizationWorkUsage {
                validation_steps: 4,
                ..exact
            },
            OptimizationWorkUsage {
                commits: 5,
                ..exact
            },
            OptimizationWorkUsage {
                iterations: 6,
                ..exact
            },
        ] {
            assert!(
                !excess.within(budget),
                "over-budget work admitted: {excess:?}"
            );
        }
    }
}
