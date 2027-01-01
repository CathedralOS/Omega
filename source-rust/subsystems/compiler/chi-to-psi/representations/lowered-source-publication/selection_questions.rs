// Support module for `lowered-source-publication`: provides fail-closed
// declaration custody lookup for source questions captured by Stage 05.

use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
use symbols::SymbolHandle;

/// Source-free declaration custody lookup that fails closed on invalid or
/// missing symbols without requiring `TypedTrees`.
pub fn declaration_custody_with(
    symbol: SymbolHandle,
    lookup: impl FnOnce(SymbolHandle) -> Option<DeclarationCustody>,
) -> Result<DeclarationCustody, &'static str> {
    // Fail closed on invalid handles before invoking `lookup` so stale or
    // uninitialized symbols can never match a default entry.
    if !symbol.is_valid() {
        return Err("declaration custody has a missing or stale symbol");
    }
    lookup(symbol).ok_or("declaration custody has a missing or stale symbol")
}
