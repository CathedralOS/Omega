# Resolving names in parsed Omega source

Stage 02 resolves names over frozen `SyntaxTrees` into the additive
[resolved side-table](../../../representations/symbol-resolved-trees/side_table.rs)
without cloning or mutating syntax nodes. It records same-package sibling
imports and identifies the `BuildPlan` receiver, assembly services, and
authenticated SIMD routines by declaration (checking complete implementation
digests for SIMD recognition).

Stage 02 binds quotient relations, satisfied traits, test groups, field owners,
and cast domains to `SymbolId` rows. Test registrations select a trait in the
author's import scope before body deferral, and domain policy aliases bind to
conformance symbols alongside other static arguments so Stage 04 keys closed
plans by those symbols.

[File imports](src/side_table/declarations.rs) reuse path components and both
candidate spellings throughout resolution. Build files in the same package
share a run of module IDs; the resolver assigns scopes in source order before
grouping the IDs.

Each generated entry state has a scope for parameters, locals, and contracts.
Only an authored state introduces a callable name, so a helper named `entry`
resolves through ordinary lexical lookup.

Start at [src/lib.rs](src/lib.rs) and [src/side_table/side_table.rs](src/side_table/side_table.rs).
The primary entry points (`resolve_to_side_table`, `resolve_side_table`, and
`resolve_side_table_with_deferred_stdlib`) move frozen `SyntaxTrees` zero-copy
into `ResolvedSyntaxProgram`, pre-size dense sentinel side-tables from
`DenseSyntaxIndex`, and run the two-pass resolver (`declarations` then
`bodies`). Partial entry points (`resolve_member_types`,
`index_product_declarations`) serve declaration-description queries and product
indexing without running full body resolution.

The [symbol index](src/side_table/symbols.rs) marks the built-in
`MachineControl` symbol when publishing intrinsic declarations; Stage 05 uses
this identity to check assembly authority, while a user declaration with the
same spelling retains its own identity.

The [body resolver](src/side_table/bodies.rs) binds a named array length on
the array type reference and names inside a computed length on their expression
handles, and records each signature parameter by declaration span so later
stages identify the same binder during specialization.

Each dependent arrow binds a local symbol scoped to its codomain. Mathematical
application arguments and result types see symbols bound earlier in the same
parameter list. A mathematical match binds each payload to its case's selected
field, carrying that field symbol and captured subject into arm references.

The [side-table declarations pass](src/side_table/declarations.rs) records the
declaring data symbol for each case when it allocates the case symbol so Stage
03 uses that pair for constructors and patterns, including cases reached
through file aliases.

| If you want to know… | Start here |
| --- | --- |
| What runs, and in what order? | [`src/lib.rs`](src/lib.rs) and [`src/side_table/side_table.rs`](src/side_table/side_table.rs) run declaration indexing (`declarations.rs`) followed by body resolution (`bodies.rs`), attaching all bindings to `ResolvedSideTable`. |
| How are symbols, namespaces, and paths indexed? | [`src/side_table/symbols.rs`](src/side_table/symbols.rs) allocates `SymbolId` rows; [`src/side_table/symbols/lookup_and_paths.rs`](src/side_table/symbols/lookup_and_paths.rs) owns lexical/module/file-alias path lookup. |
| How are builtins, intrinsics, and the Build prelude seeded? | [`src/side_table/symbols/build_and_intrinsics.rs`](src/side_table/symbols/build_and_intrinsics.rs) and [`src/side_table/build_prelude.rs`](src/side_table/build_prelude.rs) seed root builtin types, builtin functions, fixed `core::*` declarations, and Build prelude bindings using [source inputs and top-level bindings](../../../representations/symbol-resolved-trees/symbol-table/source_symbols.rs). |
| Which declarations come from the toolchain library? | The [bundled declaration catalog](../../../representations/source-files/bundled-declarations/src/lib.rs) passes exact library bytes to the resolver once source loading establishes ownership. |
| Which layout constructor preserves a value's ownership? | [Declaration indexing](src/side_table/declarations.rs) records the symbol for core `LayoutStorage` after authenticating the selected file and checking the sealed catalog; aliases resolve to that symbol. |
| Which implementation does `apply::<\|engine\|::Vector>` supply? | [Body resolution](src/side_table/bodies.rs) and [statements/expressions](src/side_table/bodies/statements_and_expressions.rs) record the selected declaration and trait at the argument's source span; the same alias in another file can denote a different implementation. |
| How are type references, generic arguments, and array lengths bound? | [Type reference resolution](src/side_table/bodies/type_references.rs) binds nominal heads, alias expansions, domain constraints, and array length expressions directly into `ResolvedSideTable`. |
| How are calls, statements, and call routes resolved? | [Statements and expressions](src/side_table/bodies/statements_and_expressions.rs) binds locals, calls, operators, transitions, and `CallRoute` entries on dense syntax handles. |

## Porting the pass to Omega

In Omega, start at [resolve_syntax.omg](../../../../../../../source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/resolve_syntax.omg).
Follow qualified names through [namespace resolution](../../../../../../../source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/names/namespace_resolution/path_and_constructor_lookup.omg)
and contracts through [clause resolution](../../../../../../../source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/names/clause_resolution).
The corresponding Rust side-table decisions live in [lookup_and_paths.rs](src/side_table/symbols/lookup_and_paths.rs),
[declarations.rs](src/side_table/declarations.rs), and [bodies.rs](src/side_table/bodies.rs).

Rust's [name resolver](https://rustc-dev-guide.rust-lang.org/name-resolution.html) separates import resolution from lexical scope walking, making shadowed names easy to trace. Zig's [AstGen](https://github.com/ziglang/zig/blob/0.15.2/lib/system/zig/AstGen.zig) lowers local syntax to untyped instructions that [Sema](https://github.com/ziglang/zig/blob/0.15.2/src/Sema.zig) analyzes on demand. Omega's parallel split is the handoff from indexed declarations to requested machine bodies.
