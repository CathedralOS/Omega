# Resolving names in parsed Omega source

Start at [resolve.rs](resolve.rs). Its `resolve` entry point indexes declarations, completes entry files, or extends a previously resolved forest. Resolution turns a name such as `kit::pick` into a reference to a specific declaration, letting the source compiler index declarations up front and resolve a machine's body on demand.

Each dependent arrow binds a local symbol scoped to its codomain. Mathematical application arguments and result types can see symbols bound earlier in the same parameter list.

| If you want to know… | Start here |
| --- | --- |
| Which targets accept a machine's inline assembly? | [Assembly preparation](src/declarations/assembly/assembly.rs) intersects the instruction catalog targets for each body. The resolved machine keeps that target set when place instructions become ordinary assignments. |
| Where does a transition block get its branches? | [Dispatch preparation](src/declarations/dispatches.rs) saves each runtime subject once and lowers the ordered arms. A complete Boolean pattern table can end with an unconditional branch. |
| What does a domain head test? | A qualified path retains its underlying type and domain declarations. [Match resolution](src/names/bodies/expressions/expressions.rs) and [transition resolution](src/names/bodies/statements/statements.rs) attach the same membership test to the saved subject before checking field patterns or guards. |
| Why does a resolved body contain an extra local? | [Statement lowering](src/lowering/bodies/statement/statement.rs) saves subexpressions that source evaluation order requires to run once. Typing infers each compiler-generated temporary's type from its stored expression. |
| Who can supply a bodyless machine? | [Machine supply](src/lowering/machines/machine_supply.rs) verifies compiler-provided signatures. [Machine token bindings](src/selections/machine_token_bindings.rs) checks resolved operand shapes for token-bearing declarations. |
| What runs, and in what order? | [`resolve`](src/lib.rs) indexes declarations (via `ResolutionRequest`, `EntryFileResolution`, or `ExtensionRequest`), then [completes requested machine bodies](src/deferred_bodies.rs). Appended source follows the same two steps. |
| What does a build pay for up front? | [`resolve`](src/lib.rs) indexes declarations; [`complete_machine_bodies`](src/deferred_bodies.rs) finishes only the requested owners and their dependencies. |
| When does resolution run more than once? | Only when a call omits arguments that the callee's `requires` equations recover, such as `CompactBinary::packed_field` without `Element` and `N`. Both operations go through [`resolve_completing_calls`](src/declarations/machine_equations/machine_equations.rs): the normal pass runs first and is kept if completion has nothing to rewrite or refuse; otherwise the provisional pass resolves leniently, inserts the recovered arguments into syntax, and resolves again. |
| Which declarations come from the toolchain library? | The [bundled declaration catalog](../../representations/source-files/bundled-declarations/src/lib.rs) passes exact library bytes to the resolver once source loading establishes ownership. |
| Which names are visible at a use site? | [Lexical scopes](src/names/namespaces/scopes.rs), [qualified paths](src/names/namespaces/paths.rs), and [name resolution](src/names/namespaces/lookup.rs) query the [source symbol table](../../representations/symbol-resolved-trees/symbol-table/source_symbols.rs) for the captured package and file. |
| How do aliases, generics, and trait defaults become ordinary declarations? | [Declaration preparation](src/declarations/declarations.rs) rewrites the parsed forest before symbol assignment. |
| What does `Alias::Case` name? | A transparent alias creates no case owner, so [name resolution](src/names/namespaces/lookup.rs) (`alias_case_carrier`) expands the alias to its data declaration and selects that declaration's case. Case values, record and case literals, pattern heads and `is` tests use it, though a same-named data declaration still wins. Constant evaluation follows the same expansion in [declaration selection](src/declarations/declaration_selection/declarations.rs) (`data_through_aliases`), giving `const C: Alias<u64> = Alias::Case { .. }` a canonical value. |
| Where do mnemonics get targets, clobbers and flag effects? | [Assembly preparation](src/declarations/assembly/assembly.rs) reads authored instructions and builds the block graph for [statement lowering](src/lowering/bodies/statement/assembly.rs). Packed integer instructions pass written inputs to a shared parameter so one instruction can read either an owned array or an existing reference. |
| Where does a syntax node become a resolved node? | [Lowering](src/lowering/lowering.rs) dispatches by item, expression, statement, or type reference. |
| Which call or operator did an expression select? | [Selections](src/selections/selections.rs), including [operator homes](src/selections/domain_operator_homes.rs) and [authored selections](src/selections/authored_selections/authored_selections.rs). |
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

The Omega implementation starts at [resolver.omg](../../../../../source/subsystems/compiler/source_to_psi/pipeline/syntax_trees_to_symbol_resolved_trees/resolver.omg). Map each operation across both sides: in Rust, qualified uses flow from [names/namespaces/paths.rs](src/names/namespaces/paths.rs) into [name lookup](src/names/namespaces/lookup.rs); in Omega, [imports.omg](../../../../../source/subsystems/compiler/source_to_psi/pipeline/syntax_trees_to_symbol_resolved_trees/imports.omg) determines visible source units and [names.omg](../../../../../source/subsystems/compiler/source_to_psi/pipeline/syntax_trees_to_symbol_resolved_trees/names.omg) binds uses. Contracts and measures start at [names/clauses/contracts.rs](src/names/clauses/contracts.rs) and [names/clauses/measures.rs](src/names/clauses/measures.rs), matching Omega's [contracts.omg](../../../../../source/subsystems/compiler/source_to_psi/pipeline/syntax_trees_to_symbol_resolved_trees/contracts.omg) and [measures.omg](../../../../../source/subsystems/compiler/source_to_psi/pipeline/syntax_trees_to_symbol_resolved_trees/measures.omg).

Keep the pass order explicit when porting: operators acquire homes before symbol assignment, constant substitution needs the symbol table, authored selection recording needs substituted values, and completing a machine body needs existing declaration identities. These dependencies hold regardless of Rust's module visibility or ownership types.

When a conformance overrides a trait default, [default selection](src/selections/conformance_blocks.rs) drops the synthesized machine and returns the new indices of surviving declarations so deferred bodies and [service reaches](src/selections/service_reaches.rs) stay aligned.

Rust's [name resolver](https://rustc-dev-guide.rust-lang.org/name-resolution.html) separates import resolution from lexical scope walking, making shadowed names easy to trace. Zig's [AstGen](https://github.com/ziglang/zig/blob/0.15.2/lib/system/zig/AstGen.zig) lowers local syntax to untyped instructions that [Sema](https://github.com/ziglang/zig/blob/0.15.2/src/Sema.zig) analyzes on demand. Omega's parallel split is the handoff from indexed declarations to requested machine bodies.

## Time one operation

```sh
mbx bench -p source-compiler --features test-support --bench resolver_timing -- body imports 100
```

Pass `full`, `deferred`, `body`, or `extension`, followed by an input name and a positive repeat count. `tiny`, `imports`, `generics`, and `reach` exercise a single machine, cross-file overloads, a generic array extent, and an authored boundary-service reach. `machines-N` scales independent declaration count while keeping the requested body fixed—for example, `body machines-4096 4` completes `main` four times in a 4,096-declaration package.

The [harness](benchmarks/resolver_timing.rs) times only the resolver call. Source setup, parsing, input copies and result checks run outside the timer. `extension` stops before joining a typed consumer; `body` starts from an open package and requests `main`.

See paired benchmarks for the [resolver reorganization](../../../../../../../../wiki/drafts/measurements/psi_resolver_layout.md) and [assigning service reaches to machines](../../../../../../../../wiki/drafts/measurements/psi_service_reach.md), plus the [paired measurements](../../../../../wiki/drafts/measurements/psi_resolver_layout.md) recording the layout change's cost.

Generated addition and subtraction on 32-bit assembly registers carry wrapping
arithmetic directly on the operation, recording fixed instruction overflow
behavior without creating a source operator declaration.
