# Resolved names

Start with the [resolved syntax side table](symbol-table/resolved_syntax_side_table.omg)
for the result attached to a syntax node. The [resolution stage](../../pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees)
builds the table. [Typing](../typed-trees/README.md) consumes it.

- Start with [source inputs](source_inputs/source_inputs.omg) to see what the resolver reads.
- Follow a name through [lexical lookup](lookup_and_source_queries/lexical_lookup.omg) and [declaration selection](declarations/declaration_selection.omg).
- Check [symbol table updates](lookup_and_source_queries/symbol_table_mutation.omg) to see how the result is recorded.

[Source representations](../README.md) · [Rust resolved trees](../../../../../../source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol_resolved_trees.rs)
