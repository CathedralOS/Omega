// We group the copy- and extension-elimination rewrites over selected
// instructions under one entry point and re-export shared rewrite helpers:
// - `copied_call_operand`: folds a `CopyI64` producer directly into a following
//   call instruction's `Use` operands.
// - `copy_removal`: deletes a same-block `CopyI64` whose output has only local
//   non-interfering uses and redensifies virtual register IDs.
// - `redundant_extension`: downgrades an integer zero- or sign-extension to
//   `CopyI64` when its unique producer already normalizes the upper bits.

pub(crate) use crate::selected_rewrites::rewrites::*;

#[path = "copied_call_operand/copied_call_operand.rs"]
pub(crate) mod copied_call_operand;

#[path = "copy_removal/copy_removal.rs"]
pub(crate) mod copy_removal;

#[path = "redundant_extension/redundant_extension.rs"]
pub(crate) mod redundant_extension;
