/*
    Fixtures shared by the symbol-table tests: entry, console and running
    inventory symbol tables built from sourced declarations.
*/

mod generated_extension;
mod hierarchy;
mod module_namespaces;
mod package_scope_separation;
mod paths;
mod provenance;
mod source_scoped_bindings;

use crate::source_inputs::SourceMap;
use crate::source_symbols::{
    SymbolHandle, SymbolKind, SymbolNameRef, SymbolTable, SymbolTableBuilder,
};
use source_admission::SourceOrigin;
use source_provenance::PackageKeyIdentity;
use source_text::{SourceSpan, Span};
use std::path::PathBuf;
use std::sync::Arc;

#[test]
fn a_nominal_callable_type_selects_the_requirement_of_its_own_trait() {
    let mut builder = SymbolTableBuilder::new();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let owners = builder.insert_children(
        root,
        [
            (SymbolKind::Trait, SymbolNameRef::Static("First")),
            (SymbolKind::Trait, SymbolNameRef::Static("Second")),
            (SymbolKind::Machine, SymbolNameRef::Static("Unrelated")),
        ],
    );
    let requirements: Vec<_> = SymbolTableBuilder::child_handles(owners)
        .map(|owner| {
            let members = builder
                .insert_children(owner, [(SymbolKind::State, SymbolNameRef::Static("read"))]);
            SymbolTableBuilder::child_handles(members).next().unwrap()
        })
        .collect();
    let symbols = builder.finish();
    let lookup = |name: &str| {
        symbols
            .lookup_source_type(name, SourceSpan::default())
            .unique()
    };
    assert_eq!(lookup("First::read"), Some(requirements[0]));
    assert_eq!(lookup("Second::read"), Some(requirements[1]));
    assert_eq!(lookup("First::missing"), None);
    assert_eq!(lookup("Unrelated::read"), None);
}

fn main_entry_symbols() -> SymbolTable {
    let mut builder = SymbolTableBuilder::new();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = builder.insert_children(
        root,
        [(SymbolKind::Machine, SymbolNameRef::Borrowed("main"))],
    );
    let mut children = SymbolTableBuilder::child_handles(children);
    let main = children.next().expect("main should be present");
    builder.insert_children(
        main,
        [(SymbolKind::State, SymbolNameRef::Borrowed("entry"))],
    );

    builder.finish()
}

fn sourced_symbol_table<const N: usize>(
    metadata: [(SourceOrigin, Option<PackageKeyIdentity>); N],
) -> (SymbolTable, Vec<SymbolHandle>) {
    let mut sources = SourceMap::default();
    let source_spans = metadata.map(|(origin, package_identity)| {
        let source_id = sources
            .add_with_metadata(
                PathBuf::from(format!("source-{}.omg", sources.len())),
                String::from("machine"),
                PathBuf::from("package"),
                package_identity,
                origin,
            )
            .source_id;
        SourceSpan::new(source_id, Span::new(0, 7))
    });
    let mut builder = SymbolTableBuilder::with_sources(Some(Arc::new(sources)));
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = builder.insert_children(
        root,
        source_spans.map(|source_span| (SymbolKind::Machine, SymbolNameRef::Source(source_span))),
    );
    let authored = SymbolTableBuilder::child_handles(children).collect();

    (builder.finish(), authored)
}

fn main_console_symbols() -> SymbolTable {
    let mut builder = SymbolTableBuilder::new();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = builder.insert_children(
        root,
        [(SymbolKind::Machine, SymbolNameRef::Borrowed("main"))],
    );
    let mut children = SymbolTableBuilder::child_handles(children);
    let main = children.next().expect("main should be present");
    let children = builder.insert_children(
        main,
        [(SymbolKind::Object, SymbolNameRef::Borrowed("console"))],
    );
    let mut children = SymbolTableBuilder::child_handles(children);
    let console = children.next().expect("console should be present");
    builder.insert_children(
        console,
        [(SymbolKind::State, SymbolNameRef::Borrowed("write_line"))],
    );

    builder.finish()
}

mod closed_contract_scope;

/*
    `u13` is a builtin type the same way `u32` is: one symbol per carrier,
    whose atom is the carrier. Only where the symbol sits differs: eight
    carriers have fixed root slots, the others are installed on request.
*/
mod integer_types;
