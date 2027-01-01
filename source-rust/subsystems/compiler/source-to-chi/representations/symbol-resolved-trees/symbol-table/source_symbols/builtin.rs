// Builtin function symbol inventory seeded into Stage 02's additive side-table.

use symbols::{BuiltinFunction, SymbolKind, SymbolNameRef};

// @Volatile: slot order must match `symbols::BuiltinFunction::ALL`.
pub fn builtin_function_symbols() -> [(SymbolKind, SymbolNameRef<'static>); BuiltinFunction::COUNT]
{
    BuiltinFunction::ALL
        .map(|(_, spelling)| (SymbolKind::BuiltinFunction, SymbolNameRef::Static(spelling)))
}

#[cfg(test)]
mod builtin_ordinal_tests {
    use super::{BuiltinFunction, SymbolKind, builtin_function_symbols};
    use symbols::BuiltinTypeAtom;

    #[test]
    fn builtin_function_ordinals_track_the_symbol_table() {
        let table = builtin_function_symbols();
        for (ordinal, (function, spelling)) in BuiltinFunction::ALL.into_iter().enumerate() {
            assert_eq!(
                function.ordinal(),
                ordinal,
                "closed function inventory must retain the canonical ordinal for {:?}",
                function,
            );
            assert_eq!(
                table[function.ordinal()].1.as_str(),
                spelling,
                "ordinal for {:?} does not match the symbol table position",
                function
            );
            assert_eq!(
                BuiltinFunction::from_ordinal(function.ordinal()),
                Some(function),
                "ordinal for {:?} must recover its closed identity",
                function,
            );
        }
        for (function, ordinal) in [
            (BuiltinFunction::FloatMaximum, 0),
            (BuiltinFunction::AsmHlt, 3),
            (BuiltinFunction::ContentOld, 33),
            (BuiltinFunction::IntegerEmbed, 71),
            (BuiltinFunction::AsmWriteTpidrEl1, 99),
            (BuiltinFunction::AsmAarch64LoadFence, 100),
            (BuiltinFunction::AsmAarch64FullFence, 102),
        ] {
            assert_eq!(
                function.ordinal(),
                ordinal,
                "{function:?} must keep its published slot number"
            );
        }
        assert_eq!(BuiltinFunction::from_ordinal(BuiltinFunction::COUNT), None);
    }

    #[test]
    fn content_old_owns_the_stable_callable_entry_builtin_slot() {
        let table = builtin_function_symbols();
        assert_eq!(BuiltinFunction::ContentOld.ordinal(), 33);
        assert_eq!(BuiltinFunction::ContentOld.name(), "old");
        assert_eq!(table[33].1.as_str(), "old");
        assert!(
            table.iter().all(
                |(kind, name)| *kind != SymbolKind::BuiltinFunction || name.as_str() != "entry"
            ),
            "the retired ContentEntry builtin must not survive under its source spelling"
        );
    }

    /* The integer family is open-ended; a value-like spelling is not a type name. */
    #[test]
    fn builtin_type_spellings_cover_the_roster_and_the_integer_family() {
        for name in [
            "bool", "address", "f32", "u32", "i", "u", "u0", "i7", "u257",
        ] {
            assert!(BuiltinTypeAtom::is_builtin_type_spelling(name), "{name}");
        }
        for name in [
            "addr", "count", "ui", "u8x", "i_1", "uint", "U32", "Never", "",
        ] {
            assert!(!BuiltinTypeAtom::is_builtin_type_spelling(name), "{name}");
        }
    }
}
