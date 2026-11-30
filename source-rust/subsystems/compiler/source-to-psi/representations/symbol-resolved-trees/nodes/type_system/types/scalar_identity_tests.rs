use super::TypeReference;
use crate::source_symbols::{SymbolTableBuilder, builtin_type_symbols};
use symbols::{BuiltinTypeAtom, PrimitiveType, SymbolKind, SymbolNameRef};

#[test]
fn resolved_scalar_identity_ignores_diagnostic_spelling() {
    let mut builder = SymbolTableBuilder::new();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let nominal = builder
        .insert_children(
            root,
            builtin_type_symbols()
                .into_iter()
                .chain([(SymbolKind::Data, SymbolNameRef::Static("u32"))]),
        )
        .handles()
        .nth(symbols::BUILTIN_TYPE_COUNT)
        .unwrap();
    let symbols = builder.finish();
    let named = |symbol, name: &str| TypeReference::Named {
        symbol,
        name: name.into(),
        supplied_operand_owner: Default::default(),
    };
    assert_eq!(
        named(
            symbols.builtin_atom_symbol(BuiltinTypeAtom::Bool).unwrap(),
            "qualified::Alias"
        )
        .primitive_type(&symbols),
        Some(PrimitiveType::Bool)
    );
    assert_eq!(named(nominal, "u32").primitive_type(&symbols), None);
    assert_eq!(
        named(
            symbols
                .builtin_atom_symbol(BuiltinTypeAtom::AtomicU32)
                .unwrap(),
            "u32"
        )
        .primitive_type(&symbols),
        None
    );
}
