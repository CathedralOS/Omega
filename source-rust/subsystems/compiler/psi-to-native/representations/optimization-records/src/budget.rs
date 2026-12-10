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

    pub const fn for_extent(self, extent: u64) -> Self {
        let blocks = extent.div_ceil(OPTIMIZATION_REFERENCE_EXTENT);
        let multiple = if blocks == 0 { 1 } else { blocks };
        Self {
            rule_evaluations: self.rule_evaluations.saturating_mul(multiple),
            candidates: self.candidates.saturating_mul(multiple),
            validation_steps: self.validation_steps.saturating_mul(multiple),
            commits: self.commits.saturating_mul(multiple),
            iterations: self.iterations.saturating_mul(multiple),
        }
    }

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
    pub const fn within(self, budget: OptimizationWorkBudget) -> bool {
        self.rule_evaluations <= budget.rule_evaluations()
            && self.candidates <= budget.candidates()
            && self.validation_steps <= budget.validation_steps()
            && self.commits <= budget.commits()
            && self.iterations <= budget.iterations()
    }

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

const fn encode_work_counters(fields: [u64; 5]) -> [u8; 40] {
    let mut encoded = [0u8; 40];
    let mut index = 0;
    while index < 5 {
        let bytes = fields[index].to_le_bytes();
        let base = index * 8;
        let mut byte = 0;
        while byte < 8 {
            encoded[base + byte] = bytes[byte];
            byte += 1;
        }
        index += 1;
    }
    encoded
}

#[cfg(test)]
mod tests {
    use super::{
        InvalidOptimizationWorkBudget, OPTIMIZATION_REFERENCE_EXTENT, OptimizationWorkBudget,
        OptimizationWorkUsage,
    };

    #[test]
    fn budgets_refuse_a_zero_axis() {
        assert_eq!(
            OptimizationWorkBudget::new(0, 1, 1, 1, 1),
            Err(InvalidOptimizationWorkBudget)
        );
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

    #[test]
    fn const_budget_and_usage_encoding_produce_exact_le_words() {
        const BUDGET: OptimizationWorkBudget = match OptimizationWorkBudget::new(1, 2, 3, 4, 258) {
            Ok(b) => b,
            Err(_) => panic!("valid const budget"),
        };
        const ENCODED: [u8; 40] = BUDGET.encode();
        assert_eq!(ENCODED[0], 1);
        assert_eq!(ENCODED[8], 2);
        assert_eq!(ENCODED[16], 3);
        assert_eq!(ENCODED[24], 4);
        assert_eq!(ENCODED[32], 2);
        assert_eq!(ENCODED[33], 1);
        let usage = OptimizationWorkUsage {
            rule_evaluations: 1,
            candidates: 2,
            validation_steps: 3,
            commits: 4,
            iterations: 258,
        };
        assert_eq!(usage.encode(), ENCODED);
    }
}
