# Syntax trees

Start at [syntax_trees.rs](syntax_trees.rs). `SyntaxTrees` owns source identity,
roots and tables. Their fields show the representation: declarations,
expressions, statements, type references and retained source text. Construction,
checkpoints, page adoption and root publication stay beside those structures.

| Follow the field or operation | Definition |
| --- | --- |
| `SyntaxTreeTables.items` | [declarations/mod.rs](declarations/mod.rs): item variants, their table and root handles; adjacent files own machines, data, domains, conformances, generic parameters, capabilities and proof declarations |
| `SyntaxTreeTables.expressions` | [expressions/values.rs](expressions/values.rs): expression rows and their table; [display.rs](expressions/values/display.rs) formats diagnostic names and [float_spelling.rs](expressions/float_spelling.rs) retains authored floats |
| `SyntaxTreeTables.statements` | [statements/control_flow.rs](statements/control_flow.rs): executable statements and transitions; [assembly.rs](statements/assembly.rs) owns assembly records |
| `SyntaxTreeTables.type_references` | [types/mod.rs](types/mod.rs): type syntax and constraints. [preparation.rs](types/preparation.rs) owns expanded occurrences, normalized constant operands and their declaration origins |
| `SyntaxTreeTables.text` | [text/owner.rs](text/owner.rs): retained source pages; [identifiers.rs](text/identifiers.rs) defines names and paths that refer to them |
| `ParsedSource`, `ParsedSources`, `ParsedUnit` | [files/parsed.rs](files/parsed.rs): source/root associations and standalone reusable parses |
| Copying between forests | [copying/items.rs](copying/items.rs) and [bodies.rs](copying/bodies.rs): declaration/body copying, preserving shared handles and text ownership |
| Copying between tables in one forest | [copying/statement_paths.rs](copying/statement_paths.rs): expression arguments and identifier paths retained by statements |
| Logical equality and page identity | [storage/equality.rs](storage/equality.rs), [relocation.rs](storage/relocation.rs), [paged_tables.rs](storage/paged_tables.rs) |
| Dense side-table indexing | [storage/side_table.rs](storage/side_table.rs): `SyntaxTableCounts`, `DenseHandleIndex`, `DenseSyntaxIndex`, `DenseSideTable`, and `DenseSentinelTable` for additive downstream passes |
| Constant declarations | [constants.rs](declarations/constants.rs) keeps the parsed initializer. [constant_preparation.rs](declarations/constant_preparation.rs) records the materialized value and obligations for that occurrence when resolution needs them. |

The [parser](../../pipeline/00_ingest/01_tokens-to-syntax-trees/src/parser.rs) produces this
representation. [Symbol resolution](../../pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees)
is its next consumer. Source spelling, syntax structure and storage identity
remain distinct; these trees do not claim that names, types or proofs are valid.

## Ownership

Generic handle/span arithmetic belongs to [foundation/arena](../../../../../foundation/arena/src/arena/arena.rs).
Both individual and whole-span appends use its contiguous-span checks. Parser
code accesses the public table fields directly; it has no private span builder
or table-access wrapper layer. Tree copying belongs here and keeps the meaning
of each source and destination table explicit.

The paged-table macro, equality and relocation remain here because they apply
syntax-specific equality, source ownership and page-admission rules. Moving them
to foundation would make foundation depend on this representation. Keyword and
punctuation classification similarly belongs to the token vocabulary.

Unit tests live beside their owning modules (`forest_tests.rs` and per-module
`tests.rs` files). No test bodies live in the representation files. Root exports
retain the public vocabulary used by compiler consumers; domain folders expose
the code that defines it.
