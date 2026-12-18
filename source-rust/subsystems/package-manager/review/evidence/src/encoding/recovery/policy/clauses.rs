// Clause-level policy decoders for bounded canonical recovery.
//
// We group the six clause recovery submodules (`behavior`, `contracts`, `declarations`,
// `expressions`, `signatures`, and `structural_expressions`) that decode shared semantic
// terms embedded inside callable, public-API, and baseline policy components.

use super::*;

pub(in crate::encoding::recovery) mod behavior;
pub(in crate::encoding::recovery) mod contracts;
pub(in crate::encoding::recovery) mod declarations;
pub(in crate::encoding::recovery) mod expressions;
pub(in crate::encoding::recovery) mod signatures;
pub(in crate::encoding::recovery) mod structural_expressions;
