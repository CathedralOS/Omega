//! Exact value predicates and write-effect implication for synchronization waits.
//!
//! Wait exit conditions and atomic writes keep their exact predicate and bitmask
//! semantics instead of collapsing to booleans. Everything unrecognized maps to
//! `Unknown` and fails closed (`implies` returns `false`).

use crate::storage::synchronization::Scalar;
use semantic_vocabulary::IntegerValue;

/// Predicate that an observed atomic value must satisfy to take a wait-exiting
/// (or wake-claiming) branch.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(in crate::storage::synchronization) enum ValuePredicate {
    /// `v == expected`
    Eq(u64),
    /// `v != forbidden`
    Ne(u64),
    /// `(v & mask) == expected`
    MaskEq { mask: u64, expected: u64 },
    /// `(v & mask) != forbidden`
    MaskNe { mask: u64, forbidden: u64 },
    /// Unrecognized or data-dependent predicate; fail-closed (never discharged).
    Unknown,
}

impl ValuePredicate {
    /// Logical negation of this predicate. `Unknown` stays `Unknown`.
    pub(in crate::storage::synchronization) const fn negate(self) -> Self {
        match self {
            Self::Eq(k) => Self::Ne(k),
            Self::Ne(k) => Self::Eq(k),
            Self::MaskEq { mask, expected } => Self::MaskNe {
                mask,
                forbidden: expected,
            },
            Self::MaskNe { mask, forbidden } => Self::MaskEq {
                mask,
                expected: forbidden,
            },
            Self::Unknown => Self::Unknown,
        }
    }
}

/// Guaranteed write effect executed on an atomic cell along every normal path.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(in crate::storage::synchronization) enum WriteEffect {
    /// `v' = value`
    StoreConst(u64),
    /// `v' = v | mask`
    FetchOrConst(u64),
    /// `v' = v & mask`
    FetchAndConst(u64),
    /// Unrecognized, dynamic, or non-guaranteed write; fail-closed.
    Unknown,
}

impl WriteEffect {
    /// Returns `true` only when executing `self` on any prior 64-bit state `v`
    /// mathematically guarantees that the post-write value `v'` satisfies `pred`.
    pub(in crate::storage::synchronization) const fn implies(self, pred: ValuePredicate) -> bool {
        match (self, pred) {
            (Self::StoreConst(c), ValuePredicate::Eq(k)) => c == k,
            (Self::StoreConst(c), ValuePredicate::Ne(k)) => c != k,
            (Self::StoreConst(c), ValuePredicate::MaskEq { mask, expected }) => {
                (c & mask) == expected
            }
            (Self::StoreConst(c), ValuePredicate::MaskNe { mask, forbidden }) => {
                (c & mask) != forbidden
            }

            // For `v' = v | m`:
            // - `(v' & mask) == expected` holds for all `v` iff every bit in
            //   `mask` is forced to 1 by `m` and expected to be 1 (`mask != 0`
            //   or `expected == 0`, with `(m & mask) == mask && expected == mask`).
            (Self::FetchOrConst(m), ValuePredicate::MaskEq { mask, expected }) => {
                (m & mask) == mask && expected == mask
            }
            // - `(v' & mask) != forbidden` holds for all `v` iff `m` forces at
            //   least one bit in `mask` to 1 where `forbidden` has 0.
            (Self::FetchOrConst(m), ValuePredicate::MaskNe { mask, forbidden }) => {
                ((m & mask) & !forbidden) != 0
            }
            // - `v' != k` holds for all `v` iff `m` forces at least one bit to 1
            //   where `k` has 0.
            (Self::FetchOrConst(m), ValuePredicate::Ne(k)) => (m & !k) != 0,
            // - `v' == k` holds for all `v` only when `m == u64::MAX && k == u64::MAX`.
            (Self::FetchOrConst(m), ValuePredicate::Eq(k)) => m == u64::MAX && k == u64::MAX,

            // For `v' = v & m`:
            // - `v' == 0` holds for all `v` iff `m == 0`.
            (Self::FetchAndConst(m), ValuePredicate::Eq(k)) => m == 0 && k == 0,
            // - `v' != k` holds for all `v` iff `k` has a 1-bit cleared by `m`.
            (Self::FetchAndConst(m), ValuePredicate::Ne(k)) => (k & !m) != 0,
            // - `(v' & mask) == expected` holds for all `v` iff `m` clears every
            //   bit in `mask` and `expected == 0`.
            (Self::FetchAndConst(m), ValuePredicate::MaskEq { mask, expected }) => {
                (m & mask) == 0 && expected == 0
            }
            // - `(v' & mask) != forbidden` holds for all `v` iff `forbidden` has
            //   a 1-bit inside `mask` that `m` forces to 0.
            (Self::FetchAndConst(m), ValuePredicate::MaskNe { mask, forbidden }) => {
                ((forbidden & mask) & !m) != 0
            }

            (Self::Unknown, _) | (_, ValuePredicate::Unknown) => false,
        }
    }

    /// Greatest lower bound (Must-lattice intersection) across control-flow joins.
    pub(in crate::storage::synchronization) const fn meet(self, other: Self) -> Self {
        match (self, other) {
            (Self::StoreConst(a), Self::StoreConst(b)) if a == b => Self::StoreConst(a),
            (Self::FetchOrConst(a), Self::FetchOrConst(b)) => {
                let both = a & b;
                if both != 0 {
                    Self::FetchOrConst(both)
                } else {
                    Self::Unknown
                }
            }
            (Self::FetchAndConst(a), Self::FetchAndConst(b)) if a == b => Self::FetchAndConst(a),
            _ => Self::Unknown,
        }
    }
}

/// Extract an exact non-negative `u64` constant from a synchronization `Scalar`.
pub(in crate::storage::synchronization) fn scalar_to_u64(scalar: Scalar) -> Option<u64> {
    match scalar {
        Scalar::Boolean(b) => Some(u64::from(b)),
        Scalar::Integer {
            value: IntegerValue::Unsigned(v),
            ..
        } => u64::try_from(v).ok(),
        Scalar::Integer {
            value: IntegerValue::Signed(v),
            ..
        } => u64::try_from(v).ok(),
        Scalar::IeeeFloat(_) | Scalar::Callable { .. } => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn r11_01b_wrong_wake_bitmask_is_rejected() {
        let claim_pred = ValuePredicate::MaskEq {
            mask: 1,
            expected: 1,
        };
        assert!(WriteEffect::FetchOrConst(1).implies(claim_pred));
        assert!(WriteEffect::FetchOrConst(3).implies(claim_pred));
        assert!(!WriteEffect::FetchOrConst(2).implies(claim_pred));
        assert!(!WriteEffect::FetchOrConst(0).implies(claim_pred));
        assert!(WriteEffect::StoreConst(1).implies(claim_pred));
        assert!(!WriteEffect::StoreConst(2).implies(claim_pred));
        assert!(!WriteEffect::Unknown.implies(claim_pred));
    }

    #[test]
    fn consuming_zero_falsifies_claim_predicate() {
        let claim_pred = ValuePredicate::MaskEq {
            mask: 1,
            expected: 1,
        };
        assert!(WriteEffect::FetchAndConst(0).implies(claim_pred.negate()));
        assert!(WriteEffect::StoreConst(0).implies(claim_pred.negate()));
        assert!(!WriteEffect::FetchAndConst(1).implies(claim_pred.negate()));
    }

    #[test]
    fn write_effect_implies_is_sound_over_small_bitvectors() {
        // Exhaustively verify `effect.implies(pred)` implies `eval(pred, apply(effect, v))`
        // for all 4-bit prior states `v in 0..16`.
        let effects = [
            WriteEffect::StoreConst(0),
            WriteEffect::StoreConst(1),
            WriteEffect::StoreConst(2),
            WriteEffect::StoreConst(3),
            WriteEffect::FetchOrConst(0),
            WriteEffect::FetchOrConst(1),
            WriteEffect::FetchOrConst(2),
            WriteEffect::FetchOrConst(3),
            WriteEffect::FetchAndConst(0),
            WriteEffect::FetchAndConst(1),
            WriteEffect::FetchAndConst(2),
            WriteEffect::FetchAndConst(3),
            WriteEffect::Unknown,
        ];
        let mut preds = vec![ValuePredicate::Unknown];
        for k in 0..4u64 {
            preds.push(ValuePredicate::Eq(k));
            preds.push(ValuePredicate::Ne(k));
            for m in 0..4u64 {
                preds.push(ValuePredicate::MaskEq {
                    mask: m,
                    expected: k,
                });
                preds.push(ValuePredicate::MaskNe {
                    mask: m,
                    forbidden: k,
                });
            }
        }
        for &effect in &effects {
            for &pred in &preds {
                if effect.implies(pred) {
                    for v in 0..16u64 {
                        let post = match effect {
                            WriteEffect::StoreConst(c) => c,
                            WriteEffect::FetchOrConst(m) => v | m,
                            WriteEffect::FetchAndConst(m) => v & m,
                            WriteEffect::Unknown => unreachable!(),
                        };
                        let holds = match pred {
                            ValuePredicate::Eq(k) => post == k,
                            ValuePredicate::Ne(k) => post != k,
                            ValuePredicate::MaskEq { mask, expected } => (post & mask) == expected,
                            ValuePredicate::MaskNe { mask, forbidden } => {
                                (post & mask) != forbidden
                            }
                            ValuePredicate::Unknown => false,
                        };
                        assert!(
                            holds,
                            "unsound implies: effect={effect:?}, pred={pred:?}, v={v}, post={post}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn write_effect_meet_preserves_common_bits_only() {
        assert_eq!(
            WriteEffect::FetchOrConst(3).meet(WriteEffect::FetchOrConst(1)),
            WriteEffect::FetchOrConst(1)
        );
        assert_eq!(
            WriteEffect::FetchOrConst(2).meet(WriteEffect::FetchOrConst(1)),
            WriteEffect::Unknown
        );
        assert_eq!(
            WriteEffect::StoreConst(1).meet(WriteEffect::StoreConst(2)),
            WriteEffect::Unknown
        );
    }
}
