# Resolving names in parsed Omega source

Stage 02 records same-package sibling imports and identifies the BuildPlan receiver, assembly services and authenticated SIMD routines by declaration. SIMD recognition checks the complete implementation digest.

Stage 02 binds quotient relations, satisfied traits, test groups, field owners and cast domains to declaration symbols. Test registrations select a trait in the author’s import scope before body deferral.

Domain policy aliases bind to conformance symbols alongside other static arguments. Stage 04 keys closed plans by these symbols.

[File imports](src/side_table/declarations.rs) reuse path components and both
candidate spellings throughout resolution. Build files in the same package
share a run of module IDs. The resolver assigns scopes in source order before
grouping the IDs.

Each generated entry state has a scope for parameters, locals and contracts.
Only an authored state introduces a callable name. A helper named `entry`
therefore resolves through the usual lexical lookup.

Start at [resolve.rs](resolve.rs). Its `resolve` entry point indexes declarations, completes entry files, or extends a previously resolved forest. Resolution turns a name such as `kit::pick` into a reference to a specific declaration, letting the source compiler index declarations up front and resolve a machine's body on demand.

The [symbol index](src/side_table/symbols.rs) marks the built-in `MachineControl` symbol when publishing intrinsic declarations. Stage 05 uses this identity to check assembly authority. A user declaration with the same spelling retains its own identity.

The [body resolver](src/side_table/bodies.rs) binds a named array length on the array type reference and names inside a computed length on their expression handles. It records each signature parameter by declaration span so later stages can identify the same binder during specialization.

Each dependent arrow binds a local symbol scoped to its codomain. Mathematical application arguments and result types can see symbols bound earlier in the same parameter list.

The [side-table resolver](src/side_table/declarations.rs) records the declaring data symbol for each case when it allocates the case symbol. Stage 03 uses that pair for constructors and patterns, including cases reached through file aliases.

| If you want to know… | Start here |
| --- | --- |
| Which targets accept a machine's inline assembly? | [Assembly preparation](src/declarations/assembly/assembly.rs) intersects the instruction catalog targets for each body. The resolved machine keeps that target set when place instructions become ordinary assignments. |
| Where does a transition block get its branches? | [Dispatch preparation](src/declarations/dispatches.rs) saves each runtime subject once and lowers the ordered arms. A complete Boolean pattern table can end with an unconditional branch. Named transition targets arrive from stage 01 with a single bare name and no receiver, so [transition target resolution](src/names/declarations/targets/transitions.rs) resolves only bare names or converts callable value bindings to value calls. |
| What does a domain head test? | A qualified path retains its underlying type and domain declarations. [Match resolution](src/names/bodies/expressions/expressions.rs) and [transition resolution](src/names/bodies/statements/statements.rs) attach the same membership test to the saved subject before checking field patterns or guards. |
| Why does a resolved body contain an extra local? | [Statement lowering](src/lowering/bodies/statement/statement.rs) saves subexpressions that source evaluation order requires to run once. Typing infers each compiler-generated temporary's type from its stored expression. |
| Who can supply a bodyless machine? | [Machine supply](src/lowering/machines/machine_supply.rs) verifies compiler-provided signatures. [Machine token bindings](src/selections/machine_token_bindings.rs) checks resolved operand shapes for token-bearing declarations. |
| What runs, and in what order? | [`resolve`](src/lib.rs) indexes declarations (via `ResolutionRequest`, `EntryFileResolution`, or `ExtensionRequest`), then [completes requested machine bodies](src/deferred_bodies.rs). Appended source follows the same two steps. |
| What does a build pay for up front? | [`resolve`](src/lib.rs) indexes declarations; [`complete_machine_bodies`](src/deferred_bodies.rs) finishes only the requested owners and their dependencies. |
| When does resolution run more than once? | Only when a call omits arguments that the callee's `requires` equations recover, such as `CompactBinary::packed_field` without `Element` and `N`. Both operations go through [`resolve_completing_calls`](src/declarations/machine_equations/machine_equations.rs): the normal pass runs first and is kept if completion has nothing to rewrite or refuse; otherwise the provisional pass resolves leniently, inserts the recovered arguments into syntax, and resolves again. |
| Which declarations come from the toolchain library? | The [bundled declaration catalog](../../../representations/source-files/bundled-declarations/src/lib.rs) passes exact library bytes to the resolver once source loading establishes ownership. |
| Which layout constructor preserves the value's ownership? | [Declaration indexing](src/side_table/declarations.rs) records the symbol for core `LayoutStorage` after authenticating the selected file and checking the sealed catalog. Aliases resolve to that symbol. |
| Which implementation does `apply::<\|engine\|::Vector>` supply? | [Static argument resolution](src/side_table/bodies.rs) records the selected declaration and its trait at the argument's source span. The same alias in another file can denote a different implementation. |
| Which names are visible at a use site? | [Lexical scopes](src/names/namespaces/scopes.rs), [qualified paths](src/names/namespaces/paths.rs), and [name resolution](src/names/namespaces/lookup.rs) query the [source symbol table](../../../representations/symbol-resolved-trees/symbol-table/source_symbols.rs) for the captured package and file. |
| How do aliases, generics, and trait defaults become ordinary declarations? | [Declaration preparation](src/declarations/declarations.rs) rewrites the parsed forest before symbol assignment. |
| What does `Alias::Case` name? | A transparent alias creates no case owner, so [name resolution](src/names/namespaces/lookup.rs) (`alias_case_carrier`) expands the alias to its data declaration and selects that declaration's case. Case values, record and case literals, pattern heads and `is` tests use it, though a same-named data declaration still wins. Constant evaluation follows the same expansion in [declaration selection](src/declarations/declaration_selection/declarations.rs) (`data_through_aliases`), giving `const C: Alias<u64> = Alias::Case { .. }` a canonical value. |
| Where do mnemonics get targets, clobbers and flag effects? | [Assembly preparation](src/declarations/assembly/assembly.rs) reads authored instructions and builds the block graph for [statement lowering](src/lowering/bodies/statement/assembly.rs). Packed integer instructions pass written inputs to a shared parameter so one instruction can read either an owned array or an existing reference. |
| Where does a syntax node become a resolved node? | [Lowering](src/lowering/lowering.rs) dispatches by item, expression, statement, or type reference. |
| Which call or operator did an expression select? | [Selections](src/selections/selections.rs), including [operator homes](src/selections/machine_token_bindings.rs) and [authored selections](src/selections/authored_selections/authored_selections.rs). |
| Where does a constant initializer go? | [Constants](src/constants/constants.rs) tracks initializers, dependencies and substitution across phases. |
| How does a build-generated file see existing declarations? | [Generated source](src/generated_source.rs) extends the retained base and maps new selections onto existing declaration identities. |

For a call such as `read_at::<held.count>(items)`, the receiving binder
determines how to resolve the selection. A value binder reads the field of the
caller's local or parameter. Typing receives the member expression with its
resolved receiver. [Call arguments](src/names/declarations/targets/calls.rs)

When a product names an imported proof declaration, the resolver traces its
parameter types and definition to find the machine bodies typing needs—a stored
condition may be the only reference to one of them. For a quotient, it also
follows the relation and selected equivalence conformance. [Declaration dependencies](src/constants/initializer_dependencies/initializer_dependencies.rs)

A binder such as `A: |proof|::Type<u>` names a type for the rest of a
mathematical definition or machine signature. The resolver inserts the core
universe sort into the local scope before resolving later parameters, so type
references pick the local binder over a same-named package type. Scalar value
binders occupy only the value namespace. Inside a sort such as `Type<max(u, succ(v))>`,
the resolver binds the universe operations and lexical binders `u` and `v`, and
typing preserves those bindings for the proof reader.

A mathematical match binds each payload to its case's selected field.
Arm references carry that field symbol and captured subject, matching machine
expressions.

## Porting the pass to Omega

In Omega, start at [resolve_syntax.omg](../../../../../../../source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/resolve_syntax.omg).
Follow qualified names through [namespace resolution](../../../../../../../source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/names/namespace_resolution/path_and_constructor_lookup.omg)
and contracts through [clause resolution](../../../../../../../source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/names/clause_resolution).
The corresponding Rust decisions live in [namespace lookup](src/names/namespaces/lookup.rs),
[contracts](src/names/clauses/contracts.rs) and [measures](src/names/clauses/measures.rs).

Keep the pass order explicit when porting: operators acquire homes before symbol assignment, constant substitution needs the symbol table, authored selection recording needs substituted values, and completing a machine body needs existing declaration identities. These dependencies hold regardless of Rust's module visibility or ownership types.

When a conformance overrides a trait default, [default selection](src/selections/conformance_blocks.rs) drops the synthesized machine and returns the new indices of surviving declarations so deferred bodies and [service reaches](src/selections/service_reaches.rs) stay aligned.

Rust's [name resolver](https://rustc-dev-guide.rust-lang.org/name-resolution.html) separates import resolution from lexical scope walking, making shadowed names easy to trace. Zig's [AstGen](https://github.com/ziglang/zig/blob/0.15.2/lib/system/zig/AstGen.zig) lowers local syntax to untyped instructions that [Sema](https://github.com/ziglang/zig/blob/0.15.2/src/Sema.zig) analyzes on demand. Omega's parallel split is the handoff from indexed declarations to requested machine bodies.

## Time one operation

```sh
mbx bench -p source-compiler --features test-support --bench resolver_timing -- body imports 100
```

Pass `full`, `deferred`, `body`, or `extension`, followed by an input name and a positive repeat count. `tiny`, `imports`, `generics`, and `reach` exercise a single machine, cross-file overloads, a generic array extent, and an authored boundary-service reach. `machines-N` scales independent declaration count while keeping the requested body fixed—for example, `body machines-4096 4` completes `main` four times in a 4,096-declaration package.

The [harness](benchmarks/resolver_timing.rs) times only the resolver call. Source setup, parsing, input copies and result checks run outside the timer. `extension` stops before joining a typed consumer; `body` starts from an open package and requests `main`. Published per-host compiler baselines live in [wiki/benchmarks](../../../../../../../wiki/benchmarks/README.md).

Generated addition and subtraction on 32-bit assembly registers carry wrapping
arithmetic directly on the operation, recording fixed instruction overflow
behavior without creating a source operator declaration.
