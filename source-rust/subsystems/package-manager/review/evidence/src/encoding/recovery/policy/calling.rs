// Calling-plane policy decoders for bounded canonical recovery.
//
// We group the four calling-related recovery submodules (`callable_policy`,
// `calling_application`, `intrinsic`, and `physical_calling_policy`) so the parent
// `policy` reader can recover callable surfaces, calling plans, intrinsic vocabularies,
// and physical ABI contracts under one shared budget.

use super::*;

pub(in crate::encoding::recovery) mod callable_policy;
pub(in crate::encoding::recovery) mod calling_application;
pub(in crate::encoding::recovery) mod intrinsic;
pub(in crate::encoding::recovery) mod physical_calling_policy;
