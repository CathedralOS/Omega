use crate::source_state::TypedTrees;
use crate::source_state::types::TypeReferenceHandle;

pub(crate) fn retain_computed_result_types(
    source_symbols: &crate::source_symbols::SymbolTable,
    program: &mut TypedTrees,
    reference: TypeReferenceHandle,
    cast_domain: Option<numerics::arithmetic::ArithmeticDomain>,
) {
    super::retain_arithmetic_result_type(
        source_symbols,
        &mut program.type_reference_table,
        reference,
        cast_domain,
    );
    program
        .type_reference_table
        .retain_collection_result_types(source_symbols, reference);
}
