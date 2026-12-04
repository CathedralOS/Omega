# Core language definitions

This owner defines language-level leaf contracts and their laws. It has no
source-program graph, target compiler, interpreter, Build execution or host I/O
dependency. Its only runtime crate dependency is record encoding. At compiler build time it uses
source provenance to calculate the seven bundled core file revisions that saved Psi
can authenticate without access to the source tree. Retained evaluated constants live with
[exact literal records](../numeric-literals/).

| Source | Responsibility |
| --- | --- |
| [Atomic ordering](src/atomic/atomic.rs) | Memory orders, ordering plans and compatibility laws. |
| [Build](src/build/) | Operations on Products and the binding protocol shared with the Build host. |
| [Declaration catalogs](src/catalogs/) | Bundled file identities, builtin names and arities, sealed intrinsics, byte predicates and numeric operations. |
| [Source semantics](src/source_semantics/) | Binding, access, carry and domain contracts, along with authored cast and operator spellings. |
| [Layout](src/layout/) | The LayoutStorage constructor and source spellings for data layout queries. |
| [Inline assembly](src/inline_assembly/inline_assembly.rs) | Authored assembly declarations and operand constraints. |
| [Descriptor tables](src/native/descriptor_tables.rs), [static interrupts](src/native/static_interrupts.rs), [native calls](src/native/native_call.rs) | Segment register and interrupt operations, native register identities and integer result banks. |

These functions neither compile a program nor grant a checking verdict. Source
settlement and independent checkers consume the same declarations and laws.
Generic storage and arithmetic remain in foundation; syntax trees and later
program forms remain in their representation owners.
