/*
We implement direct-call copied-operand folding (`copied_call_operand`),
same-block register copy removal (`copy_removal`), and redundant carrier
extension elimination (`redundant_extension`) where the producer instruction
already normalizes the upper bits.
*/

pub(crate) use crate::selected_rewrites::rewrites::*;

pub(crate) mod copied_call_operand;

pub(crate) mod copy_removal;

pub(crate) mod redundant_extension;
