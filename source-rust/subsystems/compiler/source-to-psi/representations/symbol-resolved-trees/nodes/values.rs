/*
We represent symbol-resolved value expressions (`values::expression`), static
member projections, and symbol/table subtree copying in `SymbolResolvedTrees`.
*/

pub mod expression;

#[cfg(test)]
mod static_input_record_tests;
