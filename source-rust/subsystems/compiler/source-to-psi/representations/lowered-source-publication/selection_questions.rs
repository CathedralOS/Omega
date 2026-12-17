//! The source questions stage 05 captured for one lowered form. They retain
//! exact operands and grant no permission.

use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
use symbols::SymbolHandle;

/// Source-free declaration custody lookup that fails closed on invalid or
/// missing symbols without requiring `TypedTrees`.
pub fn declaration_custody_with(
    symbol: SymbolHandle,
    lookup: impl FnOnce(SymbolHandle) -> Option<DeclarationCustody>,
) -> Result<DeclarationCustody, &'static str> {
    if !symbol.is_valid() {
        return Err("declaration custody has a missing or stale symbol");
    }
    lookup(symbol).ok_or("declaration custody has a missing or stale symbol")
}
