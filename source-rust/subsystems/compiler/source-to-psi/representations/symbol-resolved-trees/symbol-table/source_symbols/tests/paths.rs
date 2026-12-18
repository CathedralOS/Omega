// Unit tests for descendant path lookup (`find_descendant_by_path`) and
// parent-chain display path formatting (`display_path`).

use super::{main_console_symbols, main_entry_symbols};
use crate::source_symbols::SymbolHandle;

#[test]
fn resolves_descendant_by_sibling_walk() {
    let symbols = main_entry_symbols();
    let root = symbols.root();
    let entry = symbols
        .find_descendant_by_path(root, ["main", "entry"])
        .expect("entry should resolve");

    assert_eq!(symbols.name(entry), "entry");
    assert_eq!(
        symbols.find_descendant_by_path(root, ["main", "missing"]),
        None
    );
}

#[test]
fn formats_symbol_display_path_from_parent_chain() {
    let symbols = main_console_symbols();
    let write_line = symbols
        .find_descendant_by_path(symbols.root(), ["main", "console", "write_line"])
        .expect("write_line should resolve");

    assert_eq!(
        symbols.display_path(write_line, "::"),
        "main::console::write_line"
    );
    assert_eq!(symbols.display_path(SymbolHandle::invalid(), "::"), "");
}
