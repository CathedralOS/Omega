//! Vectorizable loop idiom recognizers and lowering helpers.
//!
//! Directory map (mirrors `source/.../selected-instructions/analyses/auto_vectorize/idioms/`):
//! - `absolute_difference` (`absolute_difference.rs`, `absolute_difference/`): absolute-difference select and accumulate planning.
//! - `reduction` (`reduction.rs`, `reduction/`): reduction recurrence recognition, header forwarding, and finish lowering.
//! - `saturating` (`saturating.rs`): saturating scale-and-clamp pattern recognition.
//! - `widening` (`widening.rs`, `widening/`): widening load/normalize/select DAG fusion and compaction.

use super::*;

pub(super) mod absolute_difference;
pub(super) mod reduction;
pub(super) mod saturating;
pub(super) mod widening;
