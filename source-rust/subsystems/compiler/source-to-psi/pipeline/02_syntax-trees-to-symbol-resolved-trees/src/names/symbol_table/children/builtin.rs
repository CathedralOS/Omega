use crate::source_symbols::{SymbolTableBuilder, builtin_type_member_symbols};
use symbols::{SymbolHandle, SymbolKind, SymbolNameRef};

pub(in crate::resolution::names::symbol_table) fn insert_builtin_type_symbol_children(
    builder: &mut SymbolTableBuilder,
    builtin_symbol: SymbolHandle,
    builtin_type: (SymbolKind, SymbolNameRef<'static>),
) {
    let SymbolNameRef::Static(name) = builtin_type.1 else {
        return;
    };
    let Some(builtin_type) = crate::resolution::names::builtin_type_atom_by_symbol_name(name)
    else {
        return;
    };

    builder.insert_children(builtin_symbol, builtin_type_member_symbols(builtin_type));
}
