/*
We implement direct-call copied-operand folding (`copied_call_operand`),
same-block register copy removal (`copy_removal`), and redundant carrier
extension elimination (`redundant_extension`) where the producer instruction
already normalizes the upper bits.
*/

pub(crate) use crate::selected_rewrites::rewrites::*;

#[path = "copy_and_extension_rewrites/copied_call_operand/copied_call_operand.rs"]
pub(crate) mod copied_call_operand;

#[path = "copy_and_extension_rewrites/copy_removal/copy_removal.rs"]
pub(crate) mod copy_removal;

#[path = "copy_and_extension_rewrites/redundant_extension/redundant_extension.rs"]
pub(crate) mod redundant_extension;
