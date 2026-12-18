// We expose the structural queries that descriptor and reference flow graphs
// need over a `PsiOptimizationFunction`: which places an operation reads
// (`function_structure::operation_place_inputs`), the declared source type and
// access of a structural place (`operation_contracts::structural_source_contract`),
// and how a structural path resolves to a type or borrowed storage projection
// (`structural_catalog`).

// Scope boundary: whole-unit validation used to live in this module for the
// retired native abstract-operations optimizer and is intentionally excluded.

pub(crate) mod function_structure;
pub(crate) mod operation_contracts;
pub(crate) mod structural_catalog;
