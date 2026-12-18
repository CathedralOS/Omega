// Unit tests for on-demand installation and identity of arbitrary-width
// integer carriers (`u13`, `i13`) and unbounded integer family heads (`u`, `i`).

use crate::source_symbols::{
    BuiltinTypeAtom, SymbolKind, SymbolNameRef, SymbolTableBuilder, builtin_type_symbols,
};
use numerics::integer_carrier::FixedInteger;
use semantic_vocabulary::compiler_evaluation::DeclarationCustody;

#[test]
fn a_carrier_without_a_fixed_slot_has_one_installed_symbol() {
    let mut builder = SymbolTableBuilder::new();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    builder.insert_children(
        root,
        builtin_type_symbols()
            .into_iter()
            .chain([(SymbolKind::Data, SymbolNameRef::Static("u7"))]),
    );
    let mut table = builder.finish();
    let odd = BuiltinTypeAtom::Integer(FixedInteger::unsigned(13));
    let word = BuiltinTypeAtom::Integer(FixedInteger::unsigned(32));
    assert_eq!(table.builtin_atom_symbol(odd), None);
    let fixed = table.builtin_atom_symbol(word).unwrap();
    assert_eq!(table.builtin_type_atom(fixed), Some(word));
    assert_eq!(
        table.declaration_custody(fixed),
        DeclarationCustody::Toolchain
    );

    table.install_integer_types([
        FixedInteger::unsigned(13),
        FixedInteger::unsigned(32),
        FixedInteger::unsigned(13),
        FixedInteger::signed(13),
    ]);
    let installed = table.builtin_atom_symbol(odd).unwrap();
    assert_eq!(table.name(installed), "u13");
    assert_eq!(table.get(installed).kind, SymbolKind::BuiltinType);
    assert_eq!(table.builtin_type_atom(installed), Some(odd));
    assert_eq!(
        table.declaration_custody(installed),
        DeclarationCustody::Toolchain
    );
    assert_ne!(
        table.builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::signed(13))),
        Some(installed)
    );
    /* A carrier with a fixed slot keeps it and gains no second symbol. */
    assert_eq!(table.builtin_atom_symbol(word), Some(fixed));
    assert_eq!(table.root_children_named("u32").count(), 1);
    /* Installing a carrier again finds the symbol it already has. */
    table.install_integer_types([FixedInteger::unsigned(13)]);
    assert_eq!(table.builtin_atom_symbol(odd), Some(installed));
    assert_eq!(table.root_children_named("u13").count(), 1);

    /* A declaration spelled like a carrier is that declaration, not the carrier. */
    let declared = table.root_children_named("u7").next().unwrap();
    assert_eq!(table.builtin_type_atom(declared), None);
    assert_eq!(
        table.declaration_custody(declared),
        DeclarationCustody::Missing
    );
    let seven = BuiltinTypeAtom::Integer(FixedInteger::unsigned(7));
    assert_eq!(table.builtin_atom_symbol(seven), None);
    table.install_integer_types([FixedInteger::unsigned(7)]);
    let carrier = table.builtin_atom_symbol(seven).unwrap();
    assert_ne!(carrier, declared);
    assert_eq!(table.builtin_type_atom(carrier), Some(seven));
}

#[test]
fn the_integer_family_heads_are_installed_once_and_name_unbounded_carriers() {
    use numerics::integer_carrier::IntegerSign;
    let mut builder = SymbolTableBuilder::new();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    builder.insert_children(root, builtin_type_symbols());
    let mut table = builder.finish();
    assert_eq!(table.integer_family_symbol(IntegerSign::Unsigned), None);
    table.install_integer_families();
    let unsigned = table.integer_family_symbol(IntegerSign::Unsigned).unwrap();
    let signed = table.integer_family_symbol(IntegerSign::Signed).unwrap();
    assert_ne!(unsigned, signed);
    assert_eq!(table.integer_family(unsigned), Some(IntegerSign::Unsigned));
    assert_eq!(table.integer_family(signed), Some(IntegerSign::Signed));
    assert_eq!(
        table.builtin_type_atom(unsigned),
        Some(BuiltinTypeAtom::UnboundedInteger(IntegerSign::Unsigned))
    );
    table.install_integer_families();
    assert_eq!(table.root_children_named("u").count(), 1);
    assert_eq!(table.root_children_named("i").count(), 1);
    let word = table
        .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(32)))
        .unwrap();
    assert_eq!(table.integer_family(word), None);
}
