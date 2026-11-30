/*
The structural queries the descriptor and reference graphs need: which places an
operation reads (`operation_place_inputs`), the declared source of a structural
place and the access it grants (`structural_source_contract`), and how a
structural path resolves. Whole-unit validation used to live here as well; it
served only the native abstract-operations optimizer and is archived with it, at
this file's path under `_recycling/`.
*/

pub(crate) mod function_structure;
pub(crate) mod operation_contracts;
pub(crate) mod structural_catalog;
