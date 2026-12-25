# Bootstrap compiler reference

[Compiler map](README.md) · [Compiler stages](#compiler-stages) · [Retention inventory](#retention-inventory) · [Earlier measurements](#executed-nominal-values-and-source-set-construction)

Earlier measurements refer to the sources and paths at the recorded revisions.
The retired Omega application only reproduced itself. The [hosted compiler](../../../source/application/) remains the self-hosting goal.

The [self-host subset](../SUBSET.md) describes the target coverage. Every supported facility must preserve Omega semantics. Unsupported forms fail explicitly. Under
[validation subjects](../../../wiki/spec/build/validation_subjects.md), unused
files in dependency packages (`core`, `allocation`, `system`) are skipped via
[demand-driven unit loading](packages/reachability/demand.epsilon), while every unit of
the subject package, Build-selected provider/ceiling owners, and their
transitive `use` closure stay checked in full. The maintained Rust
compiler is a development comparator, never a semantic stage hidden inside the
bootstrap route. Bootstrap acceptance uses ordinary language checks and contracts.
Formal verification of the complete compiler lies outside those criteria.

The stable artifact names and task IDs `D` and `C` in older records identify the
bootstrap compiler and Omega compiler respectively. Remaining closure work is
tracked in GitHub issues under [bootstrap/CONTRACT.md](../../CONTRACT.md).

The [math-kernel fixture suite](../../../tests/fixtures/bootstrap/compiler_cases/math_kernel)
builds the production modules directly. `kernel-proof-evidence` checks a closed
term of type Two and rejects an ill-typed term. `kernel-source-proof` checks
the same distinction through the source-declaration verifier.
`kernel-self-test` compiles and runs the kernel's own thirteen test groups.
The [construction measurements and replay command](../../../tests/bootstrap/independent/WHOLE_REQUEST.md#complete-math-kernel)
identify the inputs and emitted Alpha tapes.

The [kernel regression](../../../tests/fixtures/bootstrap/compiler_cases/math_kernel/kernel-terms)
compiles the full product term and universe-level modules. Its [Omega
driver](../../../tests/fixtures/bootstrap/kernel_terms/pass/complete/main.omg) exercises sparse
reset, hash collisions, constant storage exhaustion, structural equality on
separately allocated trees, free-variable lookup and recursor arity.
The [substitution regression](../../../tests/fixtures/bootstrap/compiler_cases/math_kernel/kernel-substitution)
adds the complete substitution module and executes capture-avoiding substitution
under a lambda, including a free variable that must shift across the binder.
The [weak-head normalization regression](../../../tests/fixtures/bootstrap/compiler_cases/math_kernel/kernel-normalization)
compiles the complete normalizer with those three modules. It applies an
identity function, stops under a lambda and checks the exact budget error.
The [typechecker regression](../../../tests/fixtures/bootstrap/compiler_cases/math_kernel/kernel-typing)
adds the complete typing module. Its [driver](../../../tests/fixtures/bootstrap/kernel_terms/pass/typing/main.omg)
checks a constructor against its type and requires the unbound-variable error
when inferring a variable in an empty context.
The [inductive regression](../../../tests/fixtures/bootstrap/compiler_cases/math_kernel/kernel-inductive)
adds the complete inductive checker. Its [driver](../../../tests/fixtures/bootstrap/kernel_terms/pass/inductive/main.omg)
checks the two-constructor Nat family and requires the empty block to fail.
The [signature regression](../../../tests/fixtures/bootstrap/compiler_cases/math_kernel/kernel-signature)
adds prefix signature checking. Its [driver](../../../tests/fixtures/bootstrap/kernel_terms/pass/signature/main.omg)
checks the transitive assumption mask and rejects a declaration whose type
refers to an unavailable declaration.
The [quotient signature regression](../../../tests/fixtures/bootstrap/compiler_cases/math_kernel/kernel-quotient-signature)
builds eight production kernel files together. Its driver checks all twenty
quotient declarations, reads the assumptions of two declarations, and requires
the signature checker to reject an invalid extension.
The [quotient regression](../../../tests/fixtures/bootstrap/compiler_cases/math_kernel/kernel-quotient)
constructs all twenty quotient declarations. It checks that each has a type and
that exactly the seven axiom declarations omit a body.

Calls and arrays in static type arguments retain their ordinary expression
nodes. For example, a domain's access plan can name an array of reflected
operations. The type application records the expression handle, so later
checking can inspect the selected operations and their source sites.
[Static arguments](parser/type_operands.epsilon)

Transparent trait refinements retain their base type, inherited operation selectors,
postconditions and authored operational bounds. An omitted bound inherits the
base contract. The construction compiler reports incomplete coverage when it
must check a refinement as conformance evidence.
[Transparent refinements](../../../wiki/spec/language/conformances.md#transparent-refinements)

Boundary traits and their operations retain separate static parameter ranges.
Each applied reach operand keeps its own type arguments. The native bootstrap
services accept monomorphic identities. [Service specialization controls](../../../tests/fixtures/bootstrap/compiler_cases/applied_service_reach)

## Compiler stages

The parser asks `scan_significant_token` for the next grammar token. The method
skips trivia, checks that the scanner advanced correctly, and distinguishes a
token from end of input and an internal failure. The scalar compiler checks
the parsed declarations and bodies and calls the Alpha encoder directly.
These stages share one Epsilon translation unit. Whole-file lexical validation
and token production use the same identifier and whitespace extents.
Validation can advance through punctuation one byte at a time when every
possible longer spelling consists of valid punctuation bytes. For example,
both bytes in `::` are valid on their own and neither can start an import.
The token scanner still reports `::` as one token. Validation delegates a
slash to the scanner because it can open a comment. It keeps a range
together so the second dot of `0..3` cannot start a fraction. Both passes
check a leading `r` for a raw string before treating it as an identifier.
When the parser asks for a significant token, it skips a whitespace run
and preserves the scanner's trailing whitespace and end observations.

| Stage | Input and result | Implementation |
| --- | --- | --- |
| Tokenization | Given validated source bytes and a cursor, produce a token kind, span and next cursor, or a lexical diagnostic. | [Scanner](source-to-tokens/scan.epsilon) and [byte classification](source-to-tokens/byte_classes.epsilon) |
| Parsing | Consume tokens from each source unit and fill the parser's declaration, statement and expression tables. | [Parser](parser/parser.epsilon) and [shared representations](representations.epsilon) |
| Declaration resolution | Resolve a name span to a declaration index using the requesting unit's package, module, imports and visibility. | [Resolver](resolution/declarations.epsilon) and [source set](packages/source_set.epsilon) |
| Checking and lowering | Check supported bodies and select the Alpha instructions for their operations. | [Scalar compiler](scalar_compilation.epsilon) |
| Alpha emission | Encode instructions, resolve label fixups and validate the tape before publication. | [Tape encoder](alpha/tape.epsilon) |

The Rust compiler's front end also separates tokenization, parsing and name
resolution. Its later stages produce Psi. The Epsilon compiler's executable
product is an Alpha tape. [Rust pipeline](../../../source-rust/subsystems/compiler/source-to-psi/pipeline)

A parameter can borrow a whole scalar binding. Passing `@mutable value`
to a parameter of type `@mutable u32` lends its storage to the callee.
Reading or assigning `$parameter` uses that storage. The caller can reuse
the binding when the call returns. A shared reborrow grants read access.
A write through an exclusive call invalidates earlier facts about the
same location. Projected scalar fields and packed array elements require
additional checks for the owner's invariants and storage width.
[Scalar borrow cases](../../../tests/fixtures/bootstrap/compiler_cases/scalar_reference_parameters)

Borrowing a scalar in a predicate-free carrier family preserves the
declaration and scalar width, including through a type alias. A read
such as `$value as -Id` dereferences the parameter before removing the
domain. Accesses bind first, then the prefixes in the current group,
then the cast. Parentheses can keep a prefix outside the cast.
Shared and mutable references use the same table of up to 3,904
distinct qualified scalar types per compilation. The constructor
resolves a named referent when loading the signature. Indexed and
access-controlled qualifications remain unsupported.
[Qualified scalar borrows](../../../tests/fixtures/bootstrap/compiler_cases/qualified_references/cases.tsv)

A shared scalar, record or fixed-array parameter can borrow a named binding
or a supported field directly. For example, `read(cell.number)` and
`read(@cell.number)` lend the same field. Passing `@mutable cell.number`
to a reader still requires writable storage and reserves the field
exclusively while the caller evaluates the remaining arguments. A sibling
field stays available. A writable parameter still needs an explicit
exclusive borrow or a compatible incoming reference.
[Shared argument cases](../../../tests/fixtures/bootstrap/compiler_cases/shared_place_arguments)

A domain declaration retains its carrier type, its declared name and any family
indices. For `domain<T> View<T>::Ready<T, 7>`, the parser records `View<T>`
as the carrier and the ordered arguments `T, 7` on `Ready`. File-qualified
carriers use the same type grammar as unqualified carriers. Resolving a domain
and checking its access policy are later compiler operations.

A pure numeric `match` can establish a bound for the value it returns.
Every arm and the fallback must meet that bound. When a predicate selects
an arm, the checker may use its truth value to bound that arm's result.
A literal-pattern comparison introduces no predicate fact. [Match bounds](../../../tests/fixtures/bootstrap/compiler_cases/match_bounds)

Inside a transition block, `env.depth > 0` can justify
`env.depth = env.depth - 1`. The guard applies while the assignment evaluates
its operands. A guard on a mutable local `u64` count can survive a call that
writes elsewhere. Assignment to the count or a call that may write through a
loan of it invalidates the guard. Guards over immutable scalar inputs survive
later writes. [Block guard cases](../../../tests/fixtures/bootstrap/compiler_cases/transition_block_guards)

At a call, `files <= index` and `index < entries.length` leave room to
increment `files`. A strict `count < offsets.length` also proves
`count + 1u64 <= offsets.length`. Equality alone supplies no such room.
For recursion ranked by `high - low`, keeping `low` and passing a checked
immutable `middle` as the new upper endpoint proves progress when
`low <= middle && middle < high`.
[Count and rank cases](../../../tests/fixtures/bootstrap/transitive_orders/standard/cases.tsv)

In a guard such as `end > start && marker(tag)`, the true arm can use
`end - start` when both offsets are immutable. The marker runs normally.
It can invalidate a comparison over mutable storage. A false disjunction
likewise establishes that both operands were false.
[Compound guard cases](../../../tests/fixtures/bootstrap/compiler_cases/compound_guard_facts)

A guard on an exact unsigned sum can justify a narrower result when the
same operands are added in the selected arm. For example, a source span
can add its offsets in `u64`, check the sum against 4294967295, and return
the checked endpoint as `u32`. [Guarded sum casts](../../../tests/fixtures/bootstrap/compiler_cases/guarded_sum_casts)

### Private helper arrivals

A private nested helper with no authored `requires` can infer one unsigned
parameter interval needed by fixed-array reads. The compiler checks its body
under that proposed condition, then revisits every ordinary and terminal arrival
before the owner may emit. Actual argument identities, representation-preserving
carrier removal, pure terminal guards and recorded mutation effects govern the
proof. A guarded field's declared upper bound can close `index < count <= extent`.

This provision covers same-owner static arrivals with an acyclic predecessor
graph. Public/free entries, explicit contracts, uncalled helpers and recursive
arrivals do not acquire inferred conditions. Ordinary calls currently transport
literal or existing entry facts. Broader copied-value and call-site inference
remains `Incomplete`. The constructor regressions named `private-arrival-*`
check these boundaries, including exact product declarations on the full
`SyntaxTrees` carrier.

## Retention inventory

| Retained file | Canonical role | Deletion condition |
| --- | --- | --- |
| `omega_compiler.epsilon.sources` | Canonical ordered membership, byte lengths, and SHA-256 identities of Epsilon-written compiler closure `D`. | Delete only when an adjacent compiler input format carries and verifies the same source-member custody directly. |
| Epsilon source members | The members separate representations, request/UTF-8 validation, lexing/parsing, source-set ownership and resolution, Alpha tape construction, scalar compilation, and outcome encoding. | Replace a completed component only atomically with an equally complete final Epsilon implementation and synchronized manifest identity. |

Target identity is an exact immutable compiler-invocation input. `build.omg`
under [the hosted application](../../../source/application/build.omg) does not declare a support
list or repeat target host/boundary policy; exact
multi-target requests fan out into independently checked child compilations.

The v2 construction entry interprets a ground application Build and the
empty activated core default. It checks the application role, the authored
`alpha_bootstrap::ProgramEntry` binding, and ProcessExit selections for the
six supported targets. Local Build helpers receive the caller's mutable Build
handle. Every helper body is checked. Only executed calls contribute a
selection, and each target retains its own provider. The file's own imports resolve each designated Product operand.
During Build lookup, Product machine headers retain their parameters, return
types and source spans. Free machine bodies occupy one brace-delimited span.
Domain predicates stay live because a service parameter can require a
qualified view before Product compilation. A missing predicate cannot
establish that qualification.
Provider implementations retain their checked signatures and forwarding bodies.
During Build replay, a ProcessExit implementation whose body needs another
backend keeps its source location. Selecting it for Alpha reports Incomplete
at that body. A separate target can select it while Alpha uses the checked
native forwarder. Product compilation checks its demanded bodies before
publication.
[Build designators](../../../wiki/spec/build/declarations.md)

An incomplete activation stops before code publication. A completed pure
application compiles from its resolved entry declaration. The selected
terminal provider remains separate from the runtime's process-domain grant.

The default construction entry has no process domain. A standalone Alpha
embedding can pass its independently approved, immutable deployment to
`Main::construct_standalone`. The entire guest frame must match. The
constructor then executes the scoped Build, resolves its entry and selected
provider, checks each call's reach and emits Alpha HALT with the evaluated
signed i32 status. A different deployment refuses before publication.
The independent process-domain test builds an embedding with a fixed
deployment and checks the full status alongside the Linux seed observation.
[Standalone test](../../../tests/bootstrap/independent/services/process_domain/)

A standalone deployment can also supply the distinct package roots of a
verified immutable Git snapshot. The application registers direct Product dependencies by importing `{omega}/build/dependency.omg` and calling
`Build::dependency(builder, |dependency|::from_source(Source::Path { location: "…" }))`.
Each executed registration must match a distinct captured package by its
canonical path relative to the application. The capture supplies the default
alias and source bytes. Every registered package runs its own Build, selects
a `BuildProduct::Package`, and may select providers for its targets. Conflicting
selections for the same service and target refuse the deployment. A captured
core package supplies its empty default Build. Dependency Packages may register
their own transitive `Path` and `Bundled` dependencies and per-edge service
ceilings. Cycles and unreachable non-core packages refuse before Product
compilation.

A reached `Build::service` for a file supplied to the Build retains its
checked declaration. For an external file outside that Build scope, it
retains the requesting package, file import and authored service operand.
After every package registration is authenticated, Product compilation checks
the imported file for one visible, non-generic boundary trait. This applies
to a reached descriptor even when the Build never installs it on an edge.
A descriptor in an uncalled helper issues no Product request. An installed
ceiling uses the service from its requester's own Product graph.

To prepare this embedding, pass the snapshot, immutable commit,
request, output path and package roots in ordinal order to the origin verifier
with `--embedding FILE`. The hosted command uses `omega` on `PATH` to build
its version-two source-row reader. Use `--omega PATH` to choose the compiler
or `--reader PATH` to reuse a trusted reader built from
`tests/bootstrap/independent/deployment_source_rows/build.omg`. The reader
checks that each source interval fits and consumes the complete declared
arena before publishing any rows. The host compares each Product and Build
path and its exact bytes against Git. A source present in only one inventory
fails the check.
[Origin verifier](../../../tests/bootstrap/independent/deployment_origins/)

The manifest, not directory enumeration or path order, selects and orders D's
members. `./target/release/xtask source-closure` validates every
declared length, digest, source byte, path, strictly increasing stable
identity, and exact source inventory before concatenating bytes without separators.
The second line of `omega_compiler.epsilon.sources` is
`# packed <byte-count> <sha256>`. Update it with the member rows whenever
D changes. Use the canonical decimal length and lowercase SHA-256 of the
concatenated members, excluding gate entries. The packer checks this pin
before publication. The shell and interpreted gates independently compare
the packed bytes with the same pin.
A digest binds source custody; it does not prove compiler correctness.
Earlier parser measurements remain historical observations of their original
source subjects, not measurements of the current closure.
The authoring files preserve one Epsilon translation unit and its packed
diagnostic coordinates.

The [source-to-executable gate](../../../tests/bootstrap/interpreted/omega-executable/README.md)
connects parsed scalar machines to checking and the shared Alpha encoder.
Its public request route validates OCREQ and retains the selected unit table offset.
Full semantic admission remains unfinished as detailed below.
The direct `compile(source, entry)` boundary is an internal compilation customer,
not a replacement public request protocol.

The internal `compile_set(source, entry_unit, entry)` customer accepts a bounded
source set with at most 2,048 package identities, 4,096 direct dependency
aliases, and 16,384 Product units across the graph. Standalone v1 requests to
the constructor share those `OmegaSourceSet` bounds. Unrooted v2 guest requests
remain limited to 64 packages, 256 aliases and 512 Product units; only a v2
frame that exactly matches the embedded deployment can use the larger tables and
up to 16,384 combined Product and Build units, including at most 2,048 Build
units.
Each unit has invocation-owned package membership, an exact
source interval and a logical package-relative path. Each import selects
one complete filename in that package or a direct dependency. The parser
rejects the retired `module` header. Types and calls retain
their exact declaration identity across units. Source-order changes do not
select a different imported declaration.

The compiler normally retains one syntax tree for resolution, checking, and
Alpha emission. When that tree fills, it retries with file-local arenas and a
shared declaration directory. For multi-file inputs of at least 256 KiB it can
index each file first. It keeps that result when the counted expressions or
path members exceed the pooled table's capacity. Otherwise it uses the ordinary
pooled parse, including its usual diagnostic order. In the file-local path
each source unit owns its indexed syntax. Its first load assigns program-wide
declaration ordinals. Expressions, type references and statement handles stay
file-local. Each subsequent load restores the current declaration headers.
When a request needs compact parameter slots, the file keeps its own
parameter syntax. Each state records the first local row of that syntax
and its program slot. Revisiting the file restores the nested mappings.
The permanent root slots stay assigned throughout compilation.
The compiler releases retained syntax on success and refusal. A single file
keeps its original resource diagnostic. Free machines may take or return by-value scalars, records or sums,
and may contain nested states. A [returned shared slice](../../../tests/bootstrap/independent/cases/returned_views/main.omg)
can borrow quoted image bytes or the signature’s single shared reference input.
The call keeps the actual input borrowed while its result is in use. Terminal
calls can lend a local to another state of the same machine in their shared
activation. The checker verifies that the receiving state consumes the loan
before its next terminal transfer. It can still forward unrelated input
references. Transfers that need the local beyond that point retain the caller’s
frame, which the bootstrap checker refuses on a recursive cycle.
[Terminal loan checks](../../../tests/fixtures/bootstrap/compiler_cases/terminal_backing)

An [immutable local slice](../../../tests/bootstrap/independent/cases/local_views/main.omg)
copies the descriptor and preserves its backing through aliases and returns.
Image bytes and shared incoming storage outlive that local. A slice into
owned local storage or an exclusive input still requires a retained loan.
A terminal transfer can end a local mutable subrange loan when every
argument uses only incoming parameters, scalar locals, literals or binary
operations on them. Passing a local view keeps its backing loan active.
The checker still tests each new argument against its siblings.
A machine without a result completes with Unit.
The declaration directory retains names, visibility, owner files and disjoint
ranges for data declarations, fields, sum cases, payloads, machines, states
and parameters. Up to 16,384 machines and 32,768 state labels can span a
construction request. Each file still parses at most 4,096 roots and
4,096 states. The name index assigns disjoint link ranges from actual
declaration counts. Each of its five declaration kinds has 4,096 buckets.
Demand and resolution visit candidates in source order and check the full
name and file. For an attached constant, demand retains all matching
members in the carrier's file until resolution can check the carrier and
visibility. [Attached constant tests](../../../tests/fixtures/bootstrap/compiler_cases/attached_constants/cases.tsv)
cover colliding names, distinct carriers and private members.
The demand queue tags each item with its declaration
kind, so machine 4,096 cannot be mistaken for data declaration zero.
[Product machine directory controls](../../../tests/bootstrap/independent/hosted/product_rows/product_machine_rows.epsilon)

Nested machines and explicit states share their owner's file and receive
distinct program labels. [The state directory test](../../../tests/bootstrap/independent/hosted/product_rows/product_state_rows.epsilon)
checks parent and subtree links after replay at the last two labels.
Only states returning a fixed array consume one of the 16,384 result
shape slots. Assigning these slots independently keeps large state IDs
out of the nested element range. After the last slot, another array
result stops signature checking with `Incomplete`. Scalar results still fit.
The state directory test checks this boundary and the first nested shape.

The directory retains imports with the rest of each file's syntax. The
ordinary resolver checks the whole file, including aliases on either side
of a declaration. During Product validation each import gets an ordinal
from its file's first import and its local row. The first 16,384 resolved
targets stay available for subsequent visits in the same invocation.
The resolver still checks visibility and the declaration name at each
use. Later imports, pooled syntax and Build lookups resolve their file
through the ordinary package graph. Each new directory starts empty.

Build lookup and Product parsing validate each demanded source while
following imports. Once every queued unit passes, the first parse reads
those same immutable ranges in source order within the same call. This
applies both to a pooled parse and to the initial file directory probe.
If any unit fails, the parser repeats the lexical checks in source order
to report the same first error as an ordinary parse. Standalone probes,
retries and separate parser calls validate their own views. Within a
single deployment graph walk, successive Builds reuse each
Product file's successful lexical check and the position of its last `use`
keyword. They resolve the imports again and build independent demand queues.
The temporary Build slot always gets a fresh check. Returning from graph
replay on either success or failure disables reuse before Product compilation.
No result survives into a later request. The
[preflight test](../../../tests/bootstrap/independent/hosted/build_rows/build_preflight.epsilon)
reverses import order and changes bytes without changing any file bounds.

Build lookup retains up to 16,384 data declarations and type aliases combined
across imported files and the appended Build. Record fields and sum cases
share a pool of 65,536 members. Each file still has 4,096 roots and 16,384
members. The [data storage controls](../../../tests/bootstrap/independent/hosted/build_rows/build_data_rows.epsilon)
check both limits and the source spans of declarations across file boundaries.
Run them like the type-row control below, substituting `build_data_rows.epsilon`.

Build lookup can keep up to 65,536 machine states across its demanded files
and the appended Build. A deferred body still owns a state for its signature.
Boundary declarations and inline implementations also contribute states,
so the state count can exceed the number of free machines. Each append
retains its 4,096-state limit. Free machines and the Build call stack share
the same 65,536 indices. Build helpers follow the imported machines, so
the recursion guard must cover even the last signature. An ordinary Product
directory still holds 16,384 machines. Owned machines retain their separate
4,096-row limit.
[State storage controls](../../../tests/bootstrap/independent/hosted/build_rows/build_state_rows.epsilon)

Build lookup retains up to 16,384 imports across demanded Product files
and the appended Build. Each file has its own list of up to 4,096 ordered
roots. Releasing that list leaves the file's imports available for lookup.
The ordinary parser keeps its 4,096-import limit.
The [root and import test](../../../tests/bootstrap/independent/hosted/build_rows/build_root_rows.epsilon)
checks that the Build can use the last shared row without overwriting
earlier imports. Run it like the type-row control below, substituting
`build_root_rows.epsilon`.

The Build parser records each Product file's first import, free machine and
ordinary trait row. The next file's start closes the range, so skipped files
own empty ranges. The appended Build owns the remaining imports. Qualified
lookups check visibility and ambiguity within the selected file. Bare test
operands still search across files. Resetting the parser discards these ranges.

[Build lookup](../../../tests/bootstrap/independent/hosted/build_rows/build_constant_rows.epsilon)
retains up to 65,536 constant declarations across imported files. It keeps
their names for resolution and discards deferred initializer expressions.
The [Product directory](../../../tests/bootstrap/independent/hosted/product_rows/product_constant_rows.epsilon)
retains up to 16,384 constants for replay and evaluation. In both tables
constants and mathematical `let` declarations share rows. [Product demand](packages/reachability/declaration_demand.epsilon)
stops at the name of a demanded mathematical definition with `Incomplete`.
Its parameters and term need mathematical checking before use. A boundary
definition has no initializer to evaluate. Unused dependency definitions
remain outside demand. [Cases](../../../tests/fixtures/bootstrap/compiler_cases/math_let_demand/cases.tsv)
cover both paths. Each declaration consumes one of the file's 4,096 roots.
Product replay checks the retained prefix separately from
the file's local count. Single-pool compilation keeps its 4,096 roots.
The scalar checker reserves array handles 65,536 through 73,727 for
array constants, 73,728 through 90,111 for state results and 90,112 through
94,207 for nested elements. Only evaluated arrays consume a shape slot.
An array reserves its slot before following any initializer aliases. Its
declaration number still selects the image offset.

The hosted Build at `35660575f7a` reached constant 8,193 at
`REC_ERR_INVALID_TAG` in the record storage package's `limits.omg`
(source arena byte 31,566,129). Its imported files contain 10,135
constant declarations.

Build lookup keeps up to 65,536 [requirement rows](../../../tests/bootstrap/independent/hosted/build_rows/build_requirement_rows.epsilon)
across imported files and the authored Build. Each file can contribute up
to 16,384 rows. Deferred machine predicates release their expressions, but
the state still refers to the original rows in declaration order. Pending
call arguments and struct fields return to their saved counts with the
discarded expression. Each nested expression still has to fit the available
space. Ordinary parsing keeps the 16,384-row limit across the whole input.

Build lookup retains up to 524,288 type references across its demanded Product
files and the authored Build. Each file can contribute at most 16,384. Type
rows keep their original spans and indices, including references between
nodes in a nested type. A parameter or a case payload field always owns
at least one type row, so both backing tables cover the same extent.

In the 570-file CLI selection at `cffe9d4be687`,
the first 258 files contributed 65,361 type references. The first argument
of `br_eq` in `source/foundation/bignum/bignum.omg` needed row 65,537.

The scalar checker uses the first 16,384 type indices directly. During
Build lookup, later fixed arrays get compact handles from 16,384 through
65,535. Each handle points back to the parser row with the element type
and length. This keeps borrowed arrays inside the reference encoding
and leaves synthetic shapes starting at 65,536. Product compilation still
uses its separate per-file directory for cross-file array shapes.

The 357-file construction input at `a675929dc4bc` exposed this boundary.
The system Build demanded 246 files. The 220 before unit 315 contributed
16,280 type references. Parsing `upper: f32` in `clamp_f32` then requested
row 16,385 at source arena byte 3,116,192. That file alone uses 130 rows.
A two-file control with 8,192 and 8,194 rows resolves its last type as
`[u16; 42]`. Combining those declarations in one file returns a capacity
refusal when the last array requests rows 16,385 and 16,386.

The [type-row control](../../../tests/bootstrap/independent/hosted/build_rows/build_type_rows.epsilon) checks both allocation bounds and the source of each array shape. From the repository root, build [`deployment_evaluator`](../../../tests/bootstrap/independent/epsilon/deployment_evaluator/cli/build.omg), run it to produce `evaluator_dir` with its matching checked Delta closure and seed-built executable, and pass `evaluator_dir` with `tests/bootstrap/independent/hosted/build_rows/build_type_rows.epsilon`:

```sh
work=$(mktemp -d)
./target/release/xtask source-closure bootstrap/omega/compiler/omega_compiler.epsilon.sources "$work/compiler.epsilon"
cat "$work/compiler.epsilon" tests/bootstrap/independent/hosted/build_rows/build_type_rows.epsilon > "$work/source.epsilon"
src_len=$(wc -c < "$work/source.epsilon")
printf 'EEREQ\001\000\000\001\000\000\000' > "$work/check.eereq"
printf "\\%03o\\%03o\\%03o\\%03o" \
  $((src_len & 255)) $(((src_len >> 8) & 255)) $(((src_len >> 16) & 255)) $(((src_len >> 24) & 255)) |
  xargs printf >> "$work/check.eereq"
printf '\000\000\000\000' >> "$work/check.eereq"
sha256sum "$evaluator_dir/epsilon.delta" |
  awk 'BEGIN{for(n=0;n<256;n++)h[sprintf("%02x",n)]=sprintf("\\%03o",n)}{for(i=1;i<=63;i+=2)printf "%s",h[substr($1,i,2)]}' |
  xargs printf >> "$work/check.eereq"
cat "$work/source.epsilon" >> "$work/check.eereq"
"$evaluator_dir/deployed-evaluator" < "$work/check.eereq" > "$work/observation"
printf '\000\052\000\000\000' | cmp - "$work/observation"
```

Build lookup retains up to 131,072 path members. Every retained machine
needs a name alongside the imports and paths used in its signature. The ordinary parser
keeps its 16,384-row limit. When appending a Product file, the Build file
or a deferred helper, the parser checks both the remaining shared capacity
and the 16,384 rows available to that append. Earlier paths keep their
original indices and byte spans. If parsing a deferred helper fails, the
constructor reports the parser's status and location in the helper's file.

The 367-unit application at `9c2c6b05092` exhausted the old table at byte
1,622 of `system/bindings/console_process_posix.omg`. Starting the parser
with 16,362 occupied rows and appending the helper from byte 1,102
reproduces that position. The larger table holds all 72 statements and
ends at 16,979 path members. The
[path control](../../../tests/bootstrap/independent/hosted/build_rows/build_path_rows.epsilon)
runs with the same command above by substituting `build_path_rows.epsilon`
for `build_type_rows.epsilon` and expecting five zero bytes (guest exit 0).

The parser admits at most 16,384 parameters in one file. A multi-file request
can exceed that total. Machine roots keep permanent argument slots across
files, and nested machines reuse the remaining slots while their file is
loaded. The root parameters across the request plus the largest nested
parameter count in any one file must fit in 65,536 slots. Emitted code gives
different nested machines distinct argument storage so a call preserves the
caller's values. Parameter ranges, source coordinates and declared effect
bounds survive the release of the file.
The [parameter directory control](../../../tests/bootstrap/independent/hosted/product_rows/product_parameter_rows.epsilon)
checks both ends of the split at capacity. An array parameter keeps a
handle based on the resolved element and length, so two checks of a
signature share one shape even when the slot is reused in a later file.
The checker addresses locals from 65,536, staged arguments from 81,920
and expression cells from 98,304. The emitter uses the same ranges.

A state body, its lexical scope, and its checked terminal instructions belong
to the current file. Calls across files resolve a machine root; nested states
remain visible through their lexical owner.

A structural callable alias stores the signature on the right of `= machine`.
The parser uses the same signature record for trait requirements. Parameters,
result, predicates, and effect rows belong to that signature. An outer alias
binder and a static parameter of the signature have separate ranges.

For a Unit machine with one static callback, construction checks a final
invocation after any mutable local declarations. The callback alias may take
mutable references. Its argument types and effect ceilings also constrain a
selected implementation. An unused template is checked without allocating
an entry label. For a statement such as `apply::<write>(@mutable result);`,
the compiler resolves the local selection before assigning labels and
emits ordinary direct calls to the adapter and to `write`. Repeating the
same selection shares that body. Different selections of one adapter,
cross-file selections and runtime callable values still report `Incomplete`.
[Static callback cases](../../../tests/fixtures/bootstrap/compiler_cases/static_callables) ·
[Callable contracts](../../../wiki/spec/language/machine_values.md)

A transparent type alias owns its target type expression. Scalar and nominal
aliases resolve in the file that declares each target, including through a
chain of imports. A scalar alias may also name one predicate-free
`domain<T> T::Tag` qualification. Each link retains the family selected
by its own imports. Expanding `data Tagged = Byte in Tag;` preserves the
plain type of `Byte` and requires an explicit domain cast to change between
the two. Constructors and signatures use the resulting declaration
identity. Cycles and public signatures that expose private names reject.
The file directory retains a qualified named carrier until the signature
or field checker resolves the complete type. Indexed domains such as
`Run::Live<P, T>` still stop there without granting any access.
Closed aliases can select a record with one or two unconstrained type
parameters and named fields independent of those parameters. A field may
carry a single unapplied domain independent of both binders. The template
check leaves the complete field type in place. Layout still requires a
supported carrier and qualification, and each write must establish it.
For example,
two aliases of `Token<u8>` share one type. An alias of `Token<u32>` has a
different type even if both records store only a byte. Arguments can name a
scalar or a non-generic record with an optional predicate-free marker family.
Each application uses one of the 4,096 record slots. Its key includes the
record declaration and each argument's carrier and family in order. Only
the declaring record supplies field offsets, size and copy permission.
Signatures, fields and locals can name the closed application directly.
Given a destination of type `Token<u8>`, the literal `Token { value: 42 }`
selects the same arguments. A bare type annotation still lacks that
selection, and a literal naming a different alias keeps its own arguments.
Public interfaces check visibility of the declaration, carriers and marker
domains. In a closed type argument a dependency's unindexed marker
can name a specific record in the declaring file. For example, the
[parallel lexer](../../../source/subsystems/compiler/source-to-psi/pipeline/00_ingest/00_source-files-to-tokens/parallel_lex.omg)
uses `StripWorkerSlot in |strip_state|::StripSlotMemory` with an imported
slot type. The marker and record must both resolve to the declarations in
[strip_pool_state.omg](../../../source/library/system/strip_pool/strip_pool_state.omg).
The longer spelling `|strip_state|::StripWorkerSlot::StripSlotMemory`
selects the same marker. The parser keeps the boundaries of the carrier
and its member across comments and nested type arguments. The selected
record must match both the argument and the marker's declared carrier.
The [marker controls](../../../tests/fixtures/bootstrap/compiler_cases/record_markers/cases.tsv)
check this identity without establishing membership for a value. An access
policy or predicate still requires its own checks.

[Scalar array records](../../../tests/fixtures/bootstrap/compiler_cases/array_templates/cases.tsv)
can instead declare one field of type `[T; N]` with parameters
`<T, const N: u64>`. The element binder may require `[copy]`.
For example, [Lanes](../../../source/library/hardware/simd/simd.omg)
stores `values: [T; N]`. Each closed application selects a plain scalar
and a positive integer literal with an optional `u64` suffix. It reserves
its own field in the existing field table and checks the resulting array
layout, including the record's copy requirement. Both arguments participate
in type identity even when the arrays have equal byte sizes.
Other dependent layouts, linear custody and stored lifetimes still require
additional checking.

[Direct record applications](../../../tests/fixtures/bootstrap/compiler_cases/record_applications/cases.tsv)
· [Qualified fields](../../../tests/fixtures/bootstrap/compiler_cases/qualified_templates/cases.tsv)
· [Closed applications](../../../tests/fixtures/bootstrap/compiler_cases/applied_aliases/cases.tsv)
· [Transparent aliases](../../../wiki/spec/language/generics.md#transparent-type-aliases)

[Alias resolution](resolution/type_aliases.epsilon) · [Executable cases](../../../tests/fixtures/bootstrap/compiler_cases/type_aliases)
· [Qualified aliases](../../../tests/fixtures/bootstrap/compiler_cases/qualified_aliases/cases.tsv)

A bodiless `boundary data` declaration supplies an opaque nominal type.
Its shared and exclusive borrows can pass through checked calls without a
selected representation. An affine record containing an unbound opaque field
can also travel by reference. Accessing its fields or placing an owned value
requires a layout. This bootstrap request does not yet select opaque carriers.
Two loans of one opaque root overlap for exclusive-access checks even when
the referent's byte extent is unknown.
[Opaque representation selection](../../../wiki/spec/build/opaque_representations.md)

A fixed-array literal uses the declared element type and count. Each initializer
runs once in increasing index order. Byte elements occupy one byte, while word
and copy-record elements use their checked stride. A policy-qualified element
needs a value with that policy. The product loan checker uses one explicitly
qualified zero to initialize both nine-element traversal arrays. An ordinary
call can lend a local fixed array to a shared or exclusive scalar-array
parameter. The callee indexes the caller's storage. Separately written types
must agree on element type and extent, including across source files. Calls
can forward an incoming loan, and a terminal state transfer can carry one of
its owner's incoming loans. A transfer lending a local retains its backing for
the callee's complete terminal chain.

Each file's imports resolve before signature or body checking. Record and case
payload fields retain the scalar type or nominal declaration resolved in their
own file. A fixed-array field also retains its logical count and resolved element
type, including a nominal element declared in a later file. The layout checker can then follow forward and nested records across files and
detect a by-value cycle. Public interfaces are checked against their owner's
imports. The compiler gives parameters permanent addresses. Bodies reuse
local syntax rows and get fresh storage addresses, so a callee can use the
same local row number while its caller's value remains live. Call cycles and
effects are checked before publishing the tape.

Shared byte-slice parameters carry a borrowed range and its live length across
a file boundary. Sum predicates and machine entry requirements resolve in the
declaring file. The checked case bounds, parameter bounds and crash ceilings
remain available after that file's syntax is released. [Fixed-array value
parameters](../../../tests/fixtures/bootstrap/compiler_cases/array_parameters) retain their
element identity and extent. Passing a copyable array captures its value before
the next argument runs. Nested array fields, array results, other references and clauses naming
services still use the pooled checker. The single-unit public resource limits
remain in force.
[Per-unit compilation](packages/units.epsilon)

A file import binds its explicit alias or its filename stem. For example, the parser uses
`use representations/tokens/numeric.omg;` and `|numeric|::IntegerSuffix::None`
to select the suffix case from its token file. The constructor checks the
whole logical filename and package visibility before selecting a declaration.

A bare name selects a declaration from its own file. An import from another
package names a direct dependency, or uses the toolchain's core mount in
`use {omega}/language/core/types/never.omg;`. Cross-package selections require a
public declaration. Public field and call-interface types cannot expose
private records. Every supplied declaration is checked, including unused
units and bodies. Run `omega run tests/bootstrap/independent/cases/directory_names/build.omg -- CONSTRUCTOR`
to check file selection, visibility, path validation and rejection of retired
imports. Successful cases execute the emitted Alpha tape.

The constructor checks each direct Product dependency's reach ceiling at the
calls reachable from the selected entry. The Build reflects boundary services
with `Build::service` and supplies a shared view of those identities to
`|dependency|::add`. Omitting the view admits an empty set. Reflection
currently accepts monomorphic services. The Product checker expands their
boundary ancestors and checks each package crossing independently.
[Dependency reach](packages/reachability/dependency_reach.epsilon)

The ground Build evaluator records an executed
`Optimizations::enable(@mutable builder.optimizations, Optimization::Case)`
against the current BuildPlan. Its 69 selection tags and writable counter
operation are checked against the toolchain's installed Build prelude. Each
activation starts with empty selections. An uncalled helper contributes none,
and enabling a case twice refuses the activation. The deployment keeps the
root's complete set of tags, count and first source site next to its resolved
entry. Each supplier has its own selection. Only successful graph replay
restores the root profile for Product compilation. The current Alpha publisher
reports Incomplete at the first selected operation if a completed Build needs
an optimization profile. [Build selections](packages/build/optimizations.epsilon)

The [ground Build evaluator](packages/build/build.epsilon) starts with the
Build's direct imports. A declaration lookup in a helper can demand another
Product file. Independent operations in that pass can queue more files.
The evaluator discards the provisional choices and retries with the expanded
set. Completed suppliers keep their selections across retries. Only a pass
with no outstanding file demands can commit its choices.

The ground Build evaluator resolves immutable locals within the declaring machine. A
local can have a target's name. A bare target value in a provider selection or
native binding must still resolve to the toolchain target at that statement.
A qualified ProgramEntry slot resolves its target namespace independently.
A source value can pass through a dependency description before registration.
Evaluating the registration publishes one edge even when its result is discarded.
A path selects an invocation-supplied package root. A bundled name selects the
invocation's designated bundled package by identity.
[Build value evaluation](packages/build/dependencies.epsilon)

The Epsilon entry is [construct_omega.epsilon](../construct_omega.epsilon).
It reads package, direct-alias and unit rows followed by a borrowed arena
for source bytes, logical paths and names. The arena must exactly fill the
input after the tables. It can exceed 8 MiB only for a v2 input that matches
the complete independently supplied deployment byte for byte. A matched
v2 deployment can describe up to 16,384 Product and Build files combined,
including at most 2,048 Build files.
The compiler preserves their source ordinals for package resolution,
absolute diagnostic coordinates and Build selections. The per-file syntax
cache has room for every Product descriptor. Only demanded files receive
a slot. Guest-only inputs retain their 512 Product-row limit.
Package roles distinguish ordinary packages from the explicitly
trusted core and standard library; spelling alone grants no such role. The
selected entry is a source-unit ordinal and name span. This internal input
context is separate from OCREQ package acquisition and admission. A successful
invocation writes Alpha tape; a refusal writes its source coordinate and exits
nonzero. The implementation remains under construction; Epsilon source
acceptance alone does not establish compilation of the Omega compiler closure.

An [address](../../../wiki/spec/language/counts_and_addresses.md) in the
Alpha constructor is a distinct 64-bit scalar. It accepts unsuffixed
magnitudes through 18446744073709551615 and preserves all bits in named
constants, calls and stored values. Explicit casts from supported unsigned
integers to `address` and from `address` to `u64` preserve the representation.
Address comparisons use unsigned order. A numeric address supplies no
reference, live storage or permission to access memory. Address arithmetic,
narrowing and signed conversions remain outside this subset.
[Address controls](../../../tests/fixtures/bootstrap/compiler_cases/address_values/cases.tsv)
exercise these boundaries.

For immutable `address` and `u64` parameters the entry checker retains
`embed(base) + embed(length) <= address::Bound` as a mathematical bound.
An exact endpoint of 2^64 fits the contract even though it cannot be stored
in either parameter. For nonzero literal lengths the checker compares
the base with 2^64 minus the length. It can also forward the same ordered
pair of parameters, including through immutable copies. This proves the
[geometry](../../../wiki/spec/resources/memory.md#backing-geometry-and-authority)
alone. It cannot grant memory, admit a provider or establish a domain.
[Extent checks](../../../tests/fixtures/bootstrap/compiler_cases/address_extents/cases.tsv)

An entry contract may name that same relation through a transparent
mathematical `let`, including [core no_wrap](../../../source/library/core/memory/extent.omg).
The defining file must resolve `Strict<0>` from the core proof foundation.
The checker verifies the two plain binders and the complete formula there.
Callers substitute their own immutable parameters into the checked relation.
The predicate has no runtime value. Other formulas, boundary declarations
and storage permissions remain outside this rule.
[Named predicate checks](../../../tests/fixtures/bootstrap/compiler_cases/extent_predicates/cases.tsv)

Each operand may also select a field of an immutable record parameter
or shared borrow. The proof retains the root parameter, full byte offset
and final field declaration. Passing the second of two adjacent regions
cannot reuse facts about the first, even when both have the same type.
For a record literal the checker uses the checked initializer for each
field, regardless of source order. Missing initializers and mutable
projections supply no evidence.
[Field checks](../../../tests/fixtures/bootstrap/compiler_cases/extent_fields/cases.tsv)

A record can require the same relation between two direct fields of
`self`. Each address and length belongs to at most one pair. Record
literals must prove each pair from their initializers. The all-zero
state satisfies these range conditions. A whole-record replacement
must itself be valid. Separate writes to either member and mutable
scalar borrows of a constrained record remain outside this subset.
An immutable record or shared loan preserves the relation for calls
when both fields come from the same complete parent location.
[Record invariants](../../../tests/fixtures/bootstrap/compiler_cases/extent_invariants/cases.tsv)

An unprotected record domain can name the same address and length
condition. A machine may require membership of an immutable value
parameter using the domain name, the carrier and domain, or an import
qualified name. D resolves the predicate in the declaring file and
requires the exact carrier. Calls must prove the condition for the
actual parameter. Plain instances of the record remain unconstrained.
Only referenced domains in dependencies enter the demand queue.
Indexed predicates, protected issuance and casts into these domains
remain outside this subset.
[Record domain preconditions](../../../tests/fixtures/bootstrap/compiler_cases/extent_domains/cases.tsv)

The emitted subset retains a nullary `u8` program entry. Free and nested
machines may use plain unsigned `u1` through `u32`, `i32`, `i64`, `u64`, `bool8`, `address`, `u32 in Trapping`,
`u64 in Trapping`, `u64 in Wrapping`, copy records, copy sums with supported payloads,
and Unit results. Omitted results independently mean Unit; a nested declaration
never inherits its enclosing machine's result. Initialized and zero-established
locals retain their declared types, and mutable bindings permit checked stores.
A named record binding on a copyable value evaluates its initializer into one
local. Each bound field reads that snapshot at its checked layout offset.
The checker requires full field coverage or an explicit rest. Linear moves still
require ownership checking before the bootstrap compiler can emit them.
[Record binding controls](../../../tests/fixtures/bootstrap/compiler_cases/record_bindings)
It supports
resolved ordinary free calls, nested argument calls, scalar comparisons,
short-circuit Boolean operations, and parameterized same-owner tail transfers.
Boolean transition subjects may depend on runtime values, with Boolean or
wildcard guards, a comma between arms and an optional trailing comma. An arm
can transfer to a machine or produce a value. Booleans, integers, local names
and qualified sum cases with or without named payloads use the ordinary result
checker and Alpha emitter. In a subjectless transition the compiler checks every
condition as a Boolean and checks every target, including targets after an
unconditional arm. At runtime it evaluates conditions in source order until
one succeeds. A wildcard or literal `true` establishes coverage in this subset.
An operand of a transition subject may use a local with a keyword spelling,
including `target`. The ordinary name resolver checks that binding.
Boolean literals and `self` retain their expression roles. Match expressions
and the type spelling `Self` remain outside this transition-subject slice.
Constant transition subjects retain their specialized code path.

When a checked Boolean controls a branch, [condition emission](alpha/control/conditions.epsilon)
can jump directly on the comparison. A two-arm Boolean transition evaluates its
subject once. Logical operands run in source order, and a skipped operand has
no effects. Using the same expression as a value still yields a Boolean word.
The [short-circuit regression](../../../tests/fixtures/bootstrap/compiler_cases/predicate_transition/boolean-subject-short-circuit.omg)
checks the mutations observed after taking the false arm.

The bootstrap compiler implements intrinsic equality and inequality for values
of the same payload-free sum. It reads the left case before evaluating the
right operand, which can call a machine or change the left operand's backing.

An unrestricted `[copy]` sum uses a private eight-byte case tag followed by
storage for its largest admitted payload. The compiler checks each field's
type, copyability and bounded size. Named initializers evaluate in source order
and must initialize every field of their selected case once unless a final
`..` requests zero for omitted fields. Record and case literals check this
marker separately at each nesting level. Zero storage establishes the first
case with zero-initialized payload fields.

An affine sum can own a sized affine record or another inhabited sum in
its active case. For example, the hosted CLI stores a `ScalarProgram` in
`SavedInput::Portable` and a `Refusal` in `SavedInput::Refused`. Layout
checks the nested type before reserving space. An unrestricted sum still
requires every payload field to be copyable. An arm can waive an owned
field and bind a copyable sibling. Binding the affine field itself remains
`Incomplete` because arm capture would copy it.
[Affine payload checks](../../../tests/fixtures/bootstrap/compiler_cases/affine_payloads/cases.tsv)

Case transitions evaluate the subject once. A braced arm can bind a field by
its own name, rename it with `field as name`, or waive it with `field as _`.
An explicit `..` waives remaining fields. The checker resolves the source
field within the selected case, checks duplicate fields and binding names, and
exposes each binding only in that arm's target. A fresh affine sum can be
returned or held in a local. A terminal transition can inspect its tag and
bind copyable payloads. Passing an existing affine local by value and
payload equality guards still need broader checking.

The standard `ByteRead` declaration permits `Eof` and requires the signed
payload of `Byte` to lie between 0 and 255. The checker resolves each
case against its owning declaration and checks both endpoints on the same
payload field. Every declared case must occur exactly once in the predicate.
Each construction establishes the selected case’s range. Pattern matching
carries this range into the selected arm. A machine guard or an explicit
entry requirement can establish a signed bound. A signed upper bound gives
no evidence for the lower bound. [Case requirements](checking/patterns/case_requirements.epsilon)
[Payload binding rules](../../../wiki/spec/language/patterns.md) and
[runnable selection](../../../tests/bootstrap/conformance/omega/values/payload_bindings.omg)
and [zero omission](../../../tests/bootstrap/conformance/omega/values/payload_omission.omg)

A signature census runs before bodies resolve calls or transfers. Unsupported
overload families refuse; identical admitted signatures reject as duplicates
regardless of binder spelling. Every body and arm is checked, including those
unreachable from the selected entry. Machine clauses beyond the requirements
and the crash and blocking ceilings described below,
other runtime carriers/policies, arithmetic beyond the checked unsigned families below,
and other dynamic subjects remain explicit coverage boundaries. Nested declarations use canonical `machine`; the retired `state`
alias is no longer accepted. The spelling `state` remains an ordinary identifier.
Ordinary calls to visible nested declarations use their own parameter and result
signature, entry requirements, effect acknowledgements and checked call loans.
Lexical helpers take precedence over a free machine with the same name; a local
value binding still takes precedence over a helper. A Unit call resumes at the next
statement, including when the call is parenthesized. A caller discarding a
copyable result writes `_ = call();`. The callee still executes and its loans,
entry conditions and effects are checked. A statement `match` checks each arm
against Unit. Writing `_ =` before the match cannot discard the joined result.
[Call result use](../../../wiki/spec/language/effects.md) ·
[Call checker](checking/calls/ordinary_calls.epsilon)

Each machine owns the helpers declared after its executable body. Terminal
transfers search the caller's children and then each enclosing declaration
scope. Sibling branches may define different helpers with the same name.
Parameters and locals belong to the individual invocation. A child receives
an enclosing value through an explicit argument. The parser admits up to
4,096 state bodies per file. Construction can address 32,768 states across files.

Terminal transfers can name a visible global machine. The destination receives
the staged argument values and inherits the current return address. Its entry
contract, reach and loan checks apply at the transfer.

For an Exact `u32` or `u64` addition with a literal addend, the compiler
can use the authored entry bound or an immutable snapshot to prove the other
operand fits. The upper limit is the carrier maximum minus the addend. Entry
predicates and branch guards retain both words of a wide endpoint, including
the borrow across a low zero word in a strict comparison.

An integer value match evaluates its subject once and tries value patterns
in source order. A literal followed by an `if` guard tests the pattern
before evaluating the guard. A false guard resumes at the next arm, which
can repeat the same literal. Value and block arms share this condition.
Every arm and the fallback must produce the expected type.
Integer transitions and value matches share the path expression for a
file-selected constant such as `|limits|::MAX`. The normal constant checker
resolves the supplier, visibility, value and carrier. A bare name still
denotes a binding. Case paths have a separate member after the type.
Boolean constant transitions remain incomplete.
A signed pattern retains the minus and operand spans. The subject
carrier determines whether the value fits. The POSIX network provider uses
negative error codes in transition arms. The math kernel dispatches on term tags in
`term_subterm_count` and `whnf_focus_slot`.
[Integer match regressions](../../../tests/fixtures/bootstrap/compiler_cases/integer_matches)
· [File-selected guards](../../../tests/fixtures/bootstrap/compiler_cases/transition_constants)

Named case patterns in a value match use the same syntax record as transition
guards. Each arm owns its qualified case name, payload bindings, waivers and
source range. A nested match preserves the enclosing pattern. The parser can
read the complete Vec push and grow postconditions in the system library.
The producer executes named patterns on copyable sums with copyable results.
It evaluates the subject once, selects the first matching case, and exposes
payload bindings only inside that arm. A match needs all cases or a fallback.
A braced named arm with a single result uses the same value and pattern checks.
A braced arm can initialize immutable scalar locals from pure expressions and
return its tail value. Each initializer can read its payload bindings and
preceding locals. The checker validates each arm in its own scope, including
unselected arms. At runtime only the selected arm initializes its locals.
Other statement forms in these named value arms still report Incomplete.
A match requiring ownership transfer still reports Incomplete.
[Executed cases and refusals](../../../tests/fixtures/bootstrap/compiler_cases/case_matches) ·
[Parser checks](../../../tests/bootstrap/interpreted/omega-parser/main.epsilon)

A selected Boolean match or transition arm can use its predicate for exact
arithmetic and fixed-array indexing. The final match fallback can use the last
failed predicate. Statement-level `match` arms also supply interval and 64-bit
unsigned word-ceiling bounds for a mutable or borrowed place while no
intervening assignment, call effect, or inner branch inside the active arm
overlaps that place; immutable by-value integers keep those facts across
enclosing statement matches. The checker scopes this fact to evaluation of the
arm and requires its predicate and operands to preserve the compared values.
An unproved entry bound points at the invoking call or terminal target.
An unsupported entry predicate points at its authored requirement.
[Branch checking](checking/bounds/branch_facts.epsilon) ·
[Production universe-level walk](../../../tests/fixtures/bootstrap/compiler_cases/branch_facts)

For a stable field comparison such as `end == start + 12`, the checker can
use a bound on the sibling field `start` within the same predicate. It applies
the literal offset with checked unsigned arithmetic and keeps the existing
guard depth limit. For successive writes it follows immutable positions back
to a literal using verified result bounds. For a copy with a known source
length, it charges the full length against the space guaranteed by the guard.
An index after the copy needs one more byte than an end position. The
[guarded offset cases](../../../tests/fixtures/bootstrap/transitive_orders/standard/cases.tsv)
cover both outcomes in pr450 through pr456 and pr458 through pr469.
A conditional writer needs a bound in every branch. The largest bound
controls the next write. A checked prefix fits a reserved span when its
exact length is at most the reserved size. A callee can also guarantee a
lower bound on a checked sum when each operand and addition matches
the caller’s exit contract. The checker saves the upper bound of an immutable
`u64` local at its declaration. Subsequent uses can narrow that bound under
their own guards without recomputing the initializer chain. A returned
position carries its remaining-length bound only for the same slice.
Repeated signed offsets can establish a guard
for a cast when their carriers, immutable operands and operations agree.

A requirement such as `start + count <= 4096` binds both unsigned parameters
to one ceiling. Callers can supply a checked sum guard, forward the same bound,
or substitute a smaller operand with a proved order. Reassigning either upper
bound invalidates its entry evidence. The sum and both comparison operands use
plain Exact arithmetic.

Longer expressions such as `used + machines + cases < 64` retain the exact
unsigned term and its inclusive upper limit. A call can discharge the bound
with constant arguments, a branch guard, or the caller’s bound after argument
substitution. A write to a participating parameter invalidates the evidence.
[Literal term ceilings](checking/bounds/term_ceilings.epsilon) ·
[Call and mutation tests](../../../tests/fixtures/bootstrap/compiler_cases/term_ceilings)

Callers can also pass the checked expression as one scalar argument or use it
as a fixed-array index. If `nm <= 4` and `nc <= 8`, the upper bound of
`nm + nc` is 12. The checker combines inclusive bounds only for exact sums
and products over immutable inputs. It also accepts a matching compound
entry requirement when individual parameter bounds are too loose.
Within a selected branch, an unsigned comparison with a bounded immutable
argument can also prove an arithmetic operand fits. For example, the right
side of `m < count && (position + m) < limit` can use the ceiling on `count`
and the independent ceiling on `position`.
[Guarded argument bounds](../../../tests/fixtures/bootstrap/compiler_cases/guarded_argument_bounds)

An ordinary call inside a match arm can use the comparison that selected it.
The inductive validator saves two bounds in a Boolean local before calling
the constructor checker. The bounds survive because both inputs are
immutable. A saved comparison against mutable storage cannot establish its
current value at the call.
[Guarded call contracts](../../../tests/fixtures/bootstrap/compiler_cases/guarded_call_contracts)

[Scalar argument and array index cases](../../../tests/fixtures/bootstrap/compiler_cases/argument_ceilings)

A guard `a <= limit - b` proves `a + b` fits the unsigned carrier of
`limit` after the subtraction has passed its own check. The universe-level
normalizer uses this condition before adding a parameter offset to its
constant floor.
[Guard comparisons](checking/bounds/guard_comparisons.epsilon) ·
[Production normalizer](../../../tests/fixtures/bootstrap/compiler_cases/universe_normalization)

[Entry contracts](checking/contracts/entry_bounds.epsilon) ·
[Word bounds](checking/bounds/word_bounds.epsilon) ·
[Level constructors](../../../tests/fixtures/bootstrap/compiler_cases/level_constructors) ·
[Level successor and refusal tests](../../../tests/fixtures/bootstrap/compiler_cases/word_bounds)

Anonymous constant arithmetic retains its mathematical meaning. The bounded
folder supports integral `+`, `-`, `*`, and `/` when every intermediate lies in
`0..255`, plus comparisons and Boolean operations. This is an implementation
coverage bound, not an Omega carrier inferred from the destination. Fractional,
negative, and wider intermediates return `Incomplete`; division never silently
truncates. Anonymous remainder and width-dependent bitwise/shift operations
also return `Incomplete`. Typed operations need their own checked lowering.

An explicit constant cast between plain unsigned carriers preserves the
entire value. For example, Psi declares its type spans with expressions
such as `|program_arena|::MAX_TYPES as u16`. Evaluate the named constant
in its declared carrier and check both words against the destination width.
Literals and nested casts also check each intermediate carrier. An implicit
width change remains invalid. This rule does not grant a domain or reinterpret
signed values.
[Unsigned constant cast tests](../../../tests/fixtures/bootstrap/compiler_cases/unsigned_constant_casts)

For plain unsigned subtraction, the compiler checks both operands against
the same carrier and proves the result is nonnegative. A checked ordering
premise such as `low <= high` admits `high - low`. In `capacity - used`, a declared
ceiling on `used` can establish the proof. In `value - count`, a floor on
`value` can establish it. Subtracting zero preserves every bit of the value.
An unsigned difference that returns is at least zero and at most its left
operand. Calls and state transfers can use a checked ceiling on that operand.
A Trapping subtraction still checks for underflow on Alpha.
The interval checker accepts nonnegative literal endpoints through
2,147,483,647. A wider literal cannot supply an endpoint from its low word.
A direct out-of-range `u8` literal and division by zero reject. Full rational
folding, broader explicit landing, and other typed runtime operations remain work.

The compiler assigns checked homes to parameters, locals, pending arguments
and expression temporaries. The acyclic profile places each home in a fixed
1 GiB window above Alpha's downward-growing return stack. Reentrant code uses
the same layouts relative to an invocation base. The Alpha tape limit remains **16,777,212 bytes**.
This map describes the emitted Omega program, not the Epsilon evaluator or
Gamma runtime that executes the compiler; those have separate memory profiles.

| Region | Half-open address range or origin | Admission |
| --- | --- | --- |
| Tape and inline data | `[0, L)`, `L <= 0x00fffffc` | Existing encoder and seed materializer check the unchanged raw tape limit. |
| Alpha return stack | Origin `0x10000000`, grows downward | Alpha checks each complete eight-byte push and pop against its memory extent. |
| Acyclic checked value backing | `[0x20000000, 0x60000000)` | Nonzero rounded extents and the accumulated arena must fit `0x40000000` bytes. |
| Reentrant invocation frames | Origin `0x100000000`, grows upward | Each machine layout fits 1 GiB, including its nested states. Alpha bounds each access to its memory extent. |

The acyclic backing window is disjoint from tape and stack, and its exclusive end is
below signed `i32`'s maximum and AlphaBootstrapV5's `0x2000000000` memory extent.
Array products are admitted by `count <= capacity / stride` before multiplying;
record/payload growth and cell allocation use `extent <= capacity - used`
before adding. Word rounding remains within positive `i32` arithmetic. Every
checked index plan repeats the extent/product check before emitting an address.
These are private compiler limits; Omega's array, provider and ownership rules
are unchanged. Layout or arena overflow retains its existing `Incomplete`
refusal before tape publication.

The normal request controls in
[`directory_names`](../../../tests/bootstrap/independent/cases/directory_names/main.omg)
cover the exact and first overflowing array, record, payload and arena extents;
a product that would wrap `i32` multiplication; independent live regions; and
borrowed-byte descriptors after relocation. Its complete `SyntaxTrees` customer
retains the product declaration's fields, bounds and data dependencies. It
reserves two 45,156,664-byte owners and checks their final word and an earlier
constrained field through separate calls. The arena-boundary customer reserves
an unused parameter region, so testing a 1 GiB reservation does not execute a
1 GiB initialization loop. Source-owned seed observations require a replay
against the exact selected compiler identity.

The state graph selects the addressing mode before assigning any cells.
Direct homes share one byte count across all files. Reentrant homes use one
count per machine, including parameters, temporaries and every nested state.
Both check the remaining capacity before adding each cell. Independent
invocation layouts do not consume the direct window. The storage controls
reserve three full frames without entering them and refuse both the first
oversized frame and a nested state that overflows its enclosing frame.

Each call evaluates arguments left to right and copies each value into a pending
cell before evaluating the next. With reentrant emission enabled by
`terminates?`, ordinary calls get a fresh frame for their parameters, locals
and expression temporaries. A borrowed parameter holds its caller's address,
so a write through a mutable loan is visible when the caller resumes. A
terminal transition forwarding incoming loans reuses the current frame after
staging all arguments. On a transfer to another machine the emitter first
assembles the target parameters above that frame, then copies them down before
jumping. States of the same machine occupy disjoint storage in that frame.
A receiving state can consume a loan of another state's local before
transferring again. For loans that require the caller's frame, the emitter
uses a returning call and forwards its result. The caller's backing survives the callee's
terminal chain. The invocation checker refuses this lowering if the lending
edge lies on a cycle, where preserving another caller on each turn could
accumulate frames. [Terminal backing](checking/storage/terminal_backing.epsilon) ·
[Execution and refusal tests](../../../tests/fixtures/bootstrap/compiler_cases/terminal_backing)

The [invocation checker](checking/calls/invocation_cycles.epsilon) groups states that
can call or transfer back to each other. A machine with `terminates by n` can
use the canonical natural order of a plain unsigned parameter. Within the same
package, a terminal transfer can pass its original entry value or subtract a
positive literal after proving the subtraction cannot underflow. Every cycle
must contain a strict decrease. The checker detects cycles made entirely of
equal transfers, including a smaller cycle within a larger component. A
transfer that needs to retain its caller's frame cannot close a ranked cycle.

For a distance such as `4294967295u32 - pos`, the maximum comes from the
carrier itself. The checker requires both words of the written literal or
resolved constant to match the unsigned maximum. It compares distances
at the same width and uses the checked increase of the entry counter to
prove a strict decrease. Forwarding an unchanged counter contributes no
progress. Scaled or shifted full-width distances remain outside this subset.

For a saturated distance such as `span.limit -| index`, the field and
the counter must have the same unsigned type. The caller can start beyond
the limit because the distance then equals zero. A strict step must forward
the same record with its field preserved, establish that the old counter
was below that field and advance the counter. An increase on the zero
plateau supplies no progress. An exact subtraction still needs its entry
bound.

A lexicographic witness lists its components in order, for example
`terminates by (remaining, 0u64, limit - index)`. Each component is
an unsigned parameter, a small natural constant or a supported distance.
Every subtraction needs its own entry proof. A transfer compares
equal-length witnesses from left to right. The first strict decrease
allows later components to reset. An increase or an unknown comparison
before that decrease supplies no proof. Equal transfers still need a
strict decrease elsewhere on every cycle.

Other ranking views and ranked ordinary calls currently return `Incomplete`.
Every member of an unranked cycle must declare `terminates?`, including
states that transfer control within a single machine. Reusing a stack frame
does not establish progress. When a ranked transfer uses a saved arithmetic
result, bounds on mutable operands must hold when the arithmetic runs.
A later guard on a reassigned divisor cannot prove that the saved quotient
was smaller.
[Natural ranking](checking/calls/natural_ranking.epsilon) ·
[Ranked cycles](../../../tests/fixtures/bootstrap/compiler_cases/natural_rank_cycles) ·
[Invocation tests](../../../tests/fixtures/bootstrap/compiler_cases/invocation_cycles)

A fixed-array constant of plain scalar elements owns a checked, immutable
Alpha image. Forward length and element constants use normal name resolution.
Array aliases reuse their target's image after checking the element type and
extent. Assigning the array to a mutable local copies its value. The lexer
uses this form for its sixteen-byte scan tables.
[Checking](checking/storage/constant_arrays.epsilon) · [Array constant cases](../../../tests/fixtures/bootstrap/compiler_cases/constant_arrays)

An array constant can also hold fixed rows of plain scalars. The compiler
checks every row length and every scalar before publishing the image.
Rows keep their own padding and interned shape across files. Copying one
row into a local requires the same scalar type and logical length. A
mutable copy never grants write access to the image. Use a local row
before indexing its elements. Chained indexing and a third dimension
remain outside this subset.
[SIMD feature masks and row controls](../../../tests/fixtures/bootstrap/compiler_cases/constant_array_rows)

The acyclic emission profile uses fixed addresses. The
[activation frame tests](../../../tests/fixtures/bootstrap/compiler_cases/activation_frames)
execute recursive aggregate locals, overlapping evaluation of by-value arguments
and loans through calls and transitions on Alpha.
No admitted source operation converts these private addresses to numeric values.
Signed `i32` and `i64` values retain their sign through storage, parameters and returns.
Signed carriers compare directly with each other and with unsigned values
through 32 bits. When comparing against a `u64`, a set high bit puts the
unsigned word above every signed value. Otherwise signed Alpha order already
agrees with mathematical order. Both operands are evaluated once, left to
right, for a Boolean value or a branch.
[Mixed word comparisons](../../../tests/fixtures/bootstrap/compiler_cases/mixed_word_comparisons)
cover both operand orders and the boundaries at zero and the sign bit.
A high unsigned literal cannot establish a negative bound or exclude the
minimum signed value in a guard.
Widening `i32` or an unsigned carrier through 32 bits
to `i64` preserves its mathematical value. Signed indices require both a
nonnegative lower bound and an upper bound within the array. [Signed word cases](../../../tests/fixtures/bootstrap/compiler_cases/signed_words)
Comparisons between unsigned words bias both operands by the high bit first.
The construction writer can widen any output byte with `as i32`. A narrowing
from an unrestricted `u32` has no such proof. The core output helper
`(value & 0xFF) as u8` uses its mask to prove the result is within `0..255`.
For `i32`, a literal mask of contiguous low ones admits either operand order.
The Alpha emitter evaluates the other operand once, then normalizes signed
remainder modulo `mask + 1`. Integer expressions accept binary, octal, decimal
and hexadecimal spellings and digit separators. An expression with an
explicit supported integer suffix
retains that carrier through storage,
calls, domain casts, and returns. A mismatched destination rejects at the
literal. Other valid integer carriers retain their spelling in the parser and
remain outside executable coverage. Signed literals cover the full ranges of `i32` and `i64`. Exact arithmetic
on an unbounded `i64` input remains outside this construction profile. The compiler accepts unsigned literals through
18446744073709551615 for `u64` and emits both words in one Alpha immediate.
Narrow integer predicates and index bounds require the complete magnitude to
fit their proof representation. For plain `u32` addition, the compiler tracks which bits may be set
in each operand and admits disjoint masks. It admits multiplication by a value
whose only possible values are zero and one power of two if shifting the other
mask cannot discard a bit. These proofs apply to byte widening and immutable
scalar bindings. Mutable bindings and unknown word inputs retain the full
carrier mask. Both operands execute once in source order.
Plain `u64` addition by a nonnegative literal is admitted when
checked upper bounds prove the complete result at most 2147483647. The emitted
word addition is then exact; unproved plain arithmetic remains unsupported.
For plain `u32` and `u64`, a [three-operand bound](../../../tests/fixtures/bootstrap/compiler_cases/variable_sum)
such as `a + b <= limit` also proves the sum fits its carrier. Callers can
supply the bound using the checked remaining capacity `limit - b`. Equality
requires both directions or an exact subtraction with the same operands.
For expressions such as `((pos + groups + member) as u64) < view.length`,
the bootstrap compiler retains the checked arithmetic and the identity of
the slice. A strict bound permits a read at that index. An inclusive bound
permits the index to reach the end. A caller can forward either fact across
source files when the operands and the slice match. See the
[slice extent checks](../../../tests/fixtures/bootstrap/compiler_cases/slice_extent_bounds).
For `u64` slice offsets, `count <= bytes.length - start` and
`start + count <= bytes.length` describe the same range. A caller must
establish the bound for the slice it actually passes. Within that range,
`index < count` proves both that `start + index` fits and that it selects
an element. See the [remaining slice capacity cases](../../../tests/fixtures/bootstrap/compiler_cases/residual_slice_extent).

Two guarded choices may select a start and a count independently, each
defaulting to zero. The start guard must bound the start by the slice length.
When the count is selected, its guard must bound it by the length remaining
after that same start. Replacing the start with zero can only increase the
remaining length. Both guards and selected values must be stable.

At a call, equality between preserved fields supplies inclusive order in
both directions. A nested result bound follows the immutable result only
at the declared field and combined offset, with the corresponding slice
argument. For a checked sum below a call result, the result's unconditional
ceiling also bounds the sum. Only strict order gives one unit of headroom.
The [call and index fixtures](../../../tests/fixtures/bootstrap/transitive_orders/standard/cases.tsv)
cover these rules in `pr500` through `pr504`. For indexed projections, the
checker requires the same collection, selector and field on both reads,
and checks that each read is stable.

A fixed window such as `start + 3 <= bytes.length` also covers `bytes[start + 2]`.
An earlier failed transition guard can bound `start` for the next guard when
its value is immutable. The lexer uses both facts to classify integer suffixes.
[Production lexer check](../../../tests/bootstrap/independent/cases/lexer_suffixes/main.omg)

A `u64` count can also equal the length of a specific slice. A call checks
that equality in both directions. Inside the callee, `index < count` then
suffices to read the slice. See the [slice length equality cases](../../../tests/fixtures/bootstrap/compiler_cases/slice_length_equality).

At a call, an immutable record projection can inherit an upper bound from
its initializer when every arm proves the same field lies below the same
immutable parameter, with the requested strictness. A failed conjunction
can also establish an order. For instance, if either cursor has work and
the first cursor was not selected whenever the second was exhausted, the
second cursor must have work. Each alternative needs its own proof.

The checker keeps `items.length <= limit || items.length <= backing.length`
as a disjunction. Only after excluding the inline case can an index into
`items` use that contract to access `backing`. A conditional requirement
`items.length <= slots.length / 2u64` uses the mathematical sum of two
copies of the item count. Truncating division gives no converse lower bound
on that sum. A full view of an immutable descriptor keeps its length even
when the elements are mutable. A partial view needs its own length proof.
See the [call and slice cases](../../../tests/fixtures/bootstrap/transitive_orders/standard/cases.tsv).

The certificate scanner tests a cursor against a shared slice's length before
passing the indexed byte to a predicate. That guard remains valid across calls
when both the cursor and descriptor are immutable. Its saturating cursor advance
also keeps a checked subtraction in a local and compares against that limit.
[Scanner programs and refusal cases](../../../tests/fixtures/bootstrap/compiler_cases/guarded_slice_scans)
For a literal scale, the bootstrap checker divides the available unsigned
capacity by the scale and checks the input against that bound. This covers the
decimal scanner in `math-kernel/proof_evidence.omg`. On the successful path,
`acc <= 429496720` and `digit <= 9` leave room for both `acc * 10` and the
addition. The same rule applies to other literal bases and to commuted operands.
[Scaled arithmetic cases](../../../tests/fixtures/bootstrap/compiler_cases/scaled_u32)

Qualified `u32 in Trapping` supports addition, subtraction and multiplication;
qualified `u64 in Trapping` supports addition and subtraction. Each selected
core operator checks overflow or underflow and realizes an abnormal Alpha Trap.
For unsigned subtraction by a nonnegative literal, a checked lower bound on the
left operand can discharge the underflow route. Both operands still contribute
their own effects and Alpha still performs the runtime check.
The explicit `+%`, `-%`, and `*%` operators accept unqualified unsigned
operands of width 1 through 32 or 64. At least one operand establishes the
carrier. Both operands evaluate once, left to right, and the result is the
bare carrier reduced modulo its width. An enclosing Exact operation must
establish its own bounds. The [wrapping operator gate](../../../tests/fixtures/bootstrap/compiler_cases/wrapping_operators)
exercises word overflow, narrow underflow, precedence and carrier mismatches.

Binary AND, OR and XOR preserve the policy on supported `u32` and `u64`
Wrapping and Trapping values. A plain operand of the same width can pair
with a qualified operand. Both operands must pass their own checks before
the ordinary Alpha bitwise operation runs. See the
[policy operand cases](../../../tests/fixtures/bootstrap/transitive_orders/multi_unit/cases.tsv)
under pr457.

Qualified `u64 in Wrapping` supports addition, subtraction and multiplication
modulo 2^64. These operations introduce no crash effect and retain the policy
on the result. The qualified operand selects the family; a same-carrier plain peer is allowed,
and a receiving annotation never inserts qualification. Trapping `u64` multiplication
and the remaining runtime operators decline explicitly. Named checked-value
variants retain the selected realization; operands evaluate once, left to right,
with private scratch preserving a captured left value across a right-hand call. Comparisons retain carrier/policy identity rather
than treating every word as interchangeable. Ordinary arguments, locals and
results never acquire or drop a domain implicitly: `as +Trapping` and
`as -Trapping`, or `as +Wrapping` and `as -Wrapping` on `u64`, express the
supported domain changes. Core comparisons admit a
plain peer of the same carrier, as specified by the policy-domain operator
family; that does not qualify the peer. Carrier casts accept supported plain unsigned identities,
anonymous landing within the supported literal range, and exact widening
between these carriers. On `u32` or `u64`, `value as T +Trapping` checks
the carrier conversion and then the destination domain, evaluating the
operand once. A value already qualified by Trapping must first remove it.
An explicit cast from `bool8` to a supported plain integer checks the operand
as a Boolean. Its representation is already zero for false and one for true.
The result needs at most one bit, including for a parameter or a call.
[Boolean casts](../../../tests/fixtures/bootstrap/compiler_cases/boolean_integer_casts)

An unsigned cast to a narrower carrier through `u32` preserves the value when
its checked width or a current bound proves it fits. For example, a `u64` below
4,294,967,296 narrows to `u32`. A Boolean transition can carry the complementary
bound into its default arm after handling the other Boolean value. Word masks participate in width
reasoning. Exact shifts require a count below 64 and left shifts also require
a representable result. Alpha word helpers are emitted when referenced.
Remaining unsupported conversions and domain establishment produce coverage refusals.

This closed slice projects the primitive operators and the fixed core policy
comparison and arithmetic families specified by [numeric values](../../../wiki/spec/language/numeric_values.md#policy-domains);
it does not claim general
operator-declaration or package/core admission. Imports, custom operators and
user domains remain unsupported. Core comparisons are crash-free, including comparisons on
Trapping operands. Evaluating an operand can still contribute a crash route.

An omitted crash clause promises crash-free execution at each public, private
and nested entry. `crashes? Trap` and `crashes? Abort` publish separate
possible causes. Ordinary calls and terminal transfers propagate those causes
through the checked graph. An unused helper must meet its own promise.
A single unconditional `crash Trap;` establishes the stronger `crashes Trap`
guarantee and executes as an Alpha trap. Guarded routes, execution of Abort,
and more general proofs of guaranteed crashing remain incomplete.
[Crash contracts](../../../wiki/spec/language/effects.md#guarded-crashes) ·
[Executable checks](../../../tests/bootstrap/independent/cases/crash_routes/main.omg)

A bare `blocks` or `blocks true` publishes a possible block on the machine
that declares it. A public machine with an omitted bound and any machine
declaring `blocks false` promise that their bodies cannot block. Private
machines, including nested helpers, infer an omitted bound. The compiler
propagates published ceilings back through ordinary calls and same-owner
terminal transfers until it reaches every caller, including transfer cycles.
An unentered nested helper contributes nothing to its owner's bound. Its own
body must still satisfy its contract.

The incoming-edge table reserves 49,152 rows with four 32-bit integers
apiece, or 786,432 logical payload bytes. Three 16,384-entry integer arrays
hold incoming list heads, per-state effects and the work queue, totaling
196,608 more logical bytes. Evaluator memory measurements include its
representation of these tables and the rest of the compiler.

Every call to a possibly blocking callee needs its own `block` acknowledgement,
including a call in an argument or a transfer in an unselected arm.
Redundant acknowledgements preserve the caller's bound. The existing Alpha
calls and jumps implement both forms. Global terminal calls, suspension and
host service admission remain outside this executable slice.
[Call-site acknowledgements](../../../wiki/spec/language/effects.md#call-site-acknowledgements)
and [terminal calls](../../../wiki/spec/language/state_contracts.md#terminal-calls-in-transition-arms)

Visibility uses canonical `public`; retired `pub` is an ordinary identifier,
not a declaration modifier.

A fixed-array type identifies its element and declared length. Plain arrays
occupy type IDs in `[200000, 300000)` and Trapping arrays in `[300000, 400000)`.
Within either band, rows below 16,384 refer to live parser type syntax.
For an array in a retained nominal declaration, the row is 16,384 plus its
field ID. That field retains the resolved element type and logical count after
the compiler releases the declaring file's syntax. Layout, indexed access and
borrowed byte ranges all consult those same two values.

A fixed-array store captures the address before checking its right-hand side.
The captured backing remains available for shared reads through the store.
The checker refuses a conflicting mutable borrow of the same backing.
[Indexed store controls](../../../tests/fixtures/bootstrap/compiler_cases/indexed_guard_values)

Exact shifts check the original count against the shifted value's width.
For a left shift the checker also bounds the significant bits of the result.
These bounds can discharge a later exact narrowing. Unsigned complement uses
the operand's own width, including for non-power-of-two carriers.
[Word operation controls](../../../tests/fixtures/bootstrap/compiler_cases/exact_word_operations)

Records retain declaration identity, field qualification and copy/affine
multiplicity. In the private Alpha layout, a scalar cell occupies one
eight-byte word. A fixed array of plain `u8` stores one byte per element.
Its indexing instructions read or write exactly one byte. The whole array is
rounded up to a word boundary so record copies and zeroing can use whole words.
Bounds checks use the declared element count. The `SourceUnit` byte array
occupies 128 KiB and the construction application's byte array occupies 8 MiB
inside its `ConstructionInput` record. Layout recursion is bounded
at 64 steps. Compound extents and the complete private storage arena are
bounded by the 1 GiB backing window described above. By-value cycles,
owned linear values, opaque or authority-bearing types, stored references, selected cleanup and
unsupported domains decline before allocation. An intact affine local with no
contained cleanup may leave scope; it is never implicitly copied.

The first default-domain solver admits direct scalar-field `<=` literal bounds,
with the literal checked against the field's carrier. Zero establishment proves
these predicates recursively. Every field store must preserve the declared
bound immediately, using the same unsigned upper-bound evidence as indexed
access and explicit entry contracts. Unknown predicates and temporary invariant violations decline. A checked
record copy preserves all nested field validity. Calls retain only declared
validity, not stale stronger facts about fields they may mutate.

Copy records support exhaustive literals, nested field projection, owned local
storage, parameter/result transport and captured-place assignment. Literals
evaluate their fields in authored order; arguments evaluate left to right and
copy values into distinct staging storage before the next call can overwrite
its result.

[Sized affine records](../../../tests/fixtures/bootstrap/compiler_cases/affine_results/cases.tsv)
can start in a fresh literal or call result, including as by-value arguments.
At a state result or a terminal arm, a whole owned local or parameter of the
exact result type can leave the activation as `x` or `move x`. The checker
requires exclusive access to the place. A continuing arm with the same type
as the result still has a continuation and cannot use this rule.

[Whole record moves](../../../tests/fixtures/bootstrap/compiler_cases/affine_moves/cases.tsv)
into a local or by-value argument transfer ownership with either spelling.
The checker retires the source for the rest of the state, including later
arguments and the destination of a store whose value moves that destination.
Moves in a terminal transition target stay in that arm. Moves in a subject
or guard persist into the targets that follow it. At a continuing join the
checker conservatively declines a later use if any checked path moved the
record. A fixed affine field can move from a readable owned record local,
whether declared with `let` or `mutable`.
The checker retires its byte range and permits disjoint sibling accesses.
Reading the parent or any overlapping field then fails. Moving from a
borrow and partial initialization remain outside this subset.

Fixed arrays may be retained, zero-established and copied inside these records.
Fixed arrays of `u8`, bare `u64`, and copy records support indexed reads and
whole-element writes through a checked core operation plan. The plan retains the concrete
element type, layout stride, array length, collection, selector, access mode,
parent backing and bounds evidence. A call returning a copy record or an indexed record can supply a named field
in an rvalue. Each field suffix retains its base expression and name span. The
compiler resolves the field against that record declaration and applies its
checked field offset. Fields of statically indexed records can also be borrowed or written. Each
field keeps its declared bounds and writability. A literal selector borrows the
selected element. A computed selector conservatively borrows its backing array. Explicit shared or mutable removal of the array
shell's `Trapping` domain preserves element types
and closes its empty restoration debt. Reads use shared views and writes use
mutable views. A mutable incoming record or fixed array can also be forwarded to a shared
parameter of the same referent. Its child loan is checked at call activation
and closes when the call returns. Bare fixed arrays of supported plain integers, Booleans and copy records
use zero-initialized storage and the same checked selectors and element stride
as a record field. Shared and mutable array parameters retain the declaring
identity of a record element across package boundaries.

The toolchain's `collections/byte_observation.omg` supplies eight bodyless
machines over byte slices. `valid_utf8`, `no_nul`, `ascii_only` and
`non_empty` inspect the selected range. The two loads (`load_u32_le` and
`load_u64_le`) and two stores (`store_u32_le` and `store_u64_le`) require
proof that the offset plus four or eight bytes fits the actual view, using
mathematical addition. Alpha accesses just those bytes in little-endian
order, including at unaligned offsets. Stores require a mutable view.
The checker conservatively treats the whole borrowed range as written.

Resolution verifies the toolchain package role, logical file path and
complete source contents before selecting an implementation. An authored
machine with a body and the same name follows
ordinary resolution. [Byte observation cases](../../../tests/bootstrap/independent/cases/byte_observations/main.omg)

The Alpha tape target has neither the AArch64 nor the x86-64 instruction
set. Its `cpu_supports` implementation therefore returns false for both
core feature catalogs, including Neon and Sse2. Only the exact toolchain
files `hardware/aarch64.omg` and `hardware/x86_64.omg` supply this operation.
The caller still checks and evaluates the argument of the corresponding
`Feature` type. The host running the constructor has no bearing on this
[CPU feature policy](../../../wiki/spec/build/configuration.md#target-cpu-feature-policies).

A machine can require `|bytes|::no_nul(path)` on a shared byte parameter.
The caller must prove this for the actual view. A positive observation or
an inherited requirement on the same immutable input provides that proof.
For a quoted argument the checker inspects the decoded bytes, so both
`\0` and `\x00` fail the requirement.
[Byte view contracts](../../../tests/fixtures/bootstrap/compiler_cases/byte_view_contracts/cases.tsv)

The [filesystem path declaration](../../../source/library/system/filesystem/filesystem_host.omg)
is an example of a supported byte domain. The constructor checks a single
`no_nul(@self[..])` obligation on `[u8]` against the imported core operation.
Each declaration retains its own identity, including when another file uses
the same name or predicate. A shared view can gain that qualification with
`as +` when its decoded literal, incoming domain or entry requirement proves
the predicate. The CLI checks the branch first and passes the view into a
nested machine with that requirement. An explicit `as -` removes the named
qualification while preserving the descriptor and backing.
[Byte domain cases](../../../tests/fixtures/bootstrap/compiler_cases/byte_domains/cases.tsv)

A machine taking `@[u8]` can read the live length of a shared byte slice.
A literal index needs a proved lower bound on that length. A scalar index
can also carry the declared requirement `index < bytes.length`. A narrow
unsigned index can use `(index as u64) < bytes.length`. Callers discharge
that requirement for the same index and slice. This licenses the read even
when the slice length exceeds the maximum value of the index carrier. Any
arithmetic on the narrow index still needs its own overflow proof. A half-open
endpoint can use `index <= bytes.length`; it still needs a strict bound for
a byte read. Two parameters with the same plain `u8`, `u32` or `u64` type
may require `start <= index` or
`start < index`. At each call or transfer the compiler substitutes both
actual arguments. Literals, pure selected comparisons and preserved entry
requirements can establish the relation on that exact pair. A selected comparison may also order immutable local integers. For example, `available >= count` establishes that `available - count` fits when a local holds the count returned by a helper. If `index > cutoff` and `cutoff` is unsigned,
`index` is positive even when the value of `cutoff` is unknown. A true conjunction
can supply either of its comparisons. With `index < bytes.length`, the plain
`u64` successor `index + 1` cannot overflow and can reach the endpoint.
Reading at that successor requires a further bound. A preserved strict pair
`unit < limit` likewise establishes that `unit + 1` fits its unsigned carrier. Callers can borrow a whole scalar array or a half-open subrange, including
an empty range. For dynamic endpoints the compiler checks that both are
`u64`, that `start <= end`, and that `end` fits the array extent. A terminal
call borrowing such a range retains its backing just as a literal range does. The descriptor carries the original address and
the live length in two words. The caller retains the shared loan through
argument evaluation. The storage test forwards the final two bytes of the
construction input and reads the last byte through a nested call.
[Shared slice checking](checking/storage/shared_slices.epsilon) · [Alpha slice emission](alpha/values/shared_slices.epsilon)

For a shared fixed-array parameter `block: @[Element; COUNT]`, `block as @[Element]`
yields a descriptor spanning the same `COUNT` elements. An explicit borrow of an
owned array place can form the same view. Both use the checked range's backing,
element stride, loan and return provenance. The parser retains other reference
cast targets for later checking. General layout reinterpretation and mutable
slice results remain outside this construction profile.

A shared incoming slice can also be narrowed with pure, checked `u64`
endpoints. The compiler proves `start <= end <= source.length` for that exact
slice; omitted endpoints mean zero and the captured length. Equality admits
empty views at the end without authorizing a read. The emitted descriptor
retains the same backing, evaluates start before end exactly once, and stages
before any callee parameter is overwritten. Nested transfers may narrow an
incoming shared loan but cannot introduce local array backing.

A shared slice retains its exact element type when forwarded. The descriptor
counts elements. Fixed ranges, narrowed views and reads use the same stride as
their backing arrays. Byte arrays use packed bytes, while the other supported
plain scalars occupy one Alpha word per element. A string literal supplies
`@[u8]`. The production level-parameter lookup takes `@[u16]`, compares an
immutable local index with that slice's length, and returns the original
16-bit handle. [Typed slice tests](../../../tests/bootstrap/independent/cases/typed_slices/main.omg)

A shared slice of records retains the declared element identity across files.
A range advances by the checked record size. Indexing it as a value requires a
copyable record and a proof that the index is within the live element count.
The resulting record can outlive a later write to the source array.
[Record slice tests](../../../tests/fixtures/bootstrap/compiler_cases/record_slices)

The hosted CLI passes semantic digests as `@[[u8; 32]]`. Shared slices can
carry fixed arrays of plain scalars. Across files the scalar and resolved
row length must both match. The descriptor counts rows, and a subrange
advances by the padded storage size of each row. A checked row copy has
its own storage. Indexing the copy requires a separate column bound.
[Array slice tests](../../../tests/fixtures/bootstrap/compiler_cases/array_slice_elements)

An exclusive parameter `view: @mutable [Element]` can receive a writable array
range or a reborrow of another exclusive descriptor. The caller holds the
backing loan while it evaluates the other arguments. A callee can forward
the descriptor to a shared reader or assign `view[index] = value` after proving
`index < view.length`. Copyable records use their complete layout and packed
bytes retain their neighbors. Two explicit constant endpoints give the
narrowed descriptor a known length, including zero for an empty range.
[Exclusive slice tests](../../../tests/fixtures/bootstrap/compiler_cases/exclusive_slices)

Exclusive locals and results still need backing-lifetime support. Effectful
or inclusive endpoints and bounds relating arbitrary dynamic subrange
lengths also remain outside this profile.

The [shared subrange cases](../../../tests/fixtures/bootstrap/compiler_cases/shared_subranges/)
cover endpoint order, backing identity, empty and open ranges, argument staging
and tail reuse. Run the suite through the constructor and execute the accepted
tapes on Alpha. The second command separately exercises the live Build-path
helpers on a valid path, a traversal and an empty path component.

```sh
omega build --build-dir build/compiler-cases tests/bootstrap/independent/cases/compiler_cases/cli/build.omg
./build/compiler-cases/omega-program \
  tests/fixtures/bootstrap/compiler_cases/shared_subranges "$constructor" "$output"
omega run tests/bootstrap/independent/cases/directory_names/build.omg -- "$constructor" \
  --case quoted-image-original-valid-path --case quoted-image-original-traversal \
  --case quoted-image-original-empty-component
```

The storage test runs the production `path_length` on two nonzero `SourceRange`
elements of the production `SourceSet`. It checks a copy taken before a write,
a keyword-spelled field and the field beside the last element. It evaluates
both capacity differences from `source_set_add` at the boundary and with an
extra source byte or path byte. The unit-count store from `source_set_add`
uses the proved upper bound of its Trapping sum, including 511 + 1 at the
capacity of 512. Alpha still performs the checked addition. The complete
23,348-byte `source.omg` passes the layout of the real `SourceSet`. It
also accepts the three record references of `source_set_add`.
It reads `path` as a parameter in the nested helper even though a sibling
machine has that name. The compiler recognizes the shared slice parameter of `span_spells`.
It checks the nested reader's `index < spelling.length` requirement. The full
file passes the bodies of `source_set_add`, `add_package`, `add_dependency`
and `store_name`. Its next coverage refusal identifies `source_set_byte_or_nul`
at file byte 14,466. [Storage test](../../../tests/bootstrap/conformance/omega/storage/indexed_record_fields.omg)

Index bounds come from literals, immutable snapshots, declared scalar-field
upper bounds, or explicit checked machine entry requirements. The requirement
profile supports `true`, conjunction, and unsigned formal or projected-field
bounds against a literal using `<`, `<=`, `>` and `>=`. An exact unsigned addition by a literal translates both endpoints. For
example, a checked `index + 3` is at least three, and `index < 100` also bounds the
result by 102. The caller must first establish that the addition fits its carrier.
[Record-field order contracts](../../../tests/fixtures/bootstrap/compiler_cases/record_order)
can compare an unsigned parameter with a field of a shared record parameter.
A caller must prove the inequality for the actual record and field it supplies.
A comparison can use an immutable copy of a shared parameter’s field. The
checker follows the copy to the original field and record. With a checked
`index + 1` and `index < context.size`, it can prove the subtraction
`context.size - (index + 1)` fits. If the successor was saved in a local,
the index must still have its original value.

Each retained entry bound records an inclusive minimum and an optional inclusive maximum. Every call and transfer must discharge the exact target
requirements; unsupported predicates cannot disappear. A selected Boolean guard can establish bounds at a nested call or transfer.
A call in a sibling argument preserves comparisons on integer literals and
immutable by-value integers. Comparisons on borrowed storage require a fresh
check after a potentially overlapping write. No private requirement is inferred from a later access.
An overlapping write or exclusive call invalidates the entry version. Call
mutation ranges are retained before checking the next operand, including within
the same expression; disjoint sibling ranges preserve their evidence. When a transition condition calls a
machine, its target may use independently established bounds that survived
the call. The checker discards proof derived from the condition itself and
checks retained writes before reusing an entry bound.
The [call-effect history](checking/calls/call_effects.epsilon) indexes these writes
by caller state. A terminal match arm rewinds to its saved prefix before the
checker visits its sibling.
The collection is captured before
the selector and the resulting destination before the RHS; selector mutation
cannot redirect a pending store. A scoped collection loan remains live during
selector evaluation and, for assignment, through the RHS. Whole-array overlap
is conservative: this slice does not yet prove separate element loans disjoint.

Shared and mutable record-reference parameters carry the original referent
address. An explicit `$source` copies a named reference's copyable record,
and `$target = replacement` writes the whole record through a mutable
reference. Both use the full referent's range for loan and bound checks.
A caller can borrow several owned records or their projected fields
in one call. Explicit argument borrows retain their loan checks during
evaluation of later arguments. When a call or nested transfer forwards an
incoming reference as a bare parameter, the checker binds its loan at call
activation. A later argument can copy a field before activation. At activation
the checker compares each forwarded loan with the other live argument loans.
Two shared loans can overlap, and an exclusive loan can sit beside a disjoint
sibling. Overlap with an exclusive loan refuses in either argument order,
including when a nested transfer forwards one exclusive parameter twice.
The referenced root cannot be rebound. Transfers borrowing local records or
arrays retain their caller's backing under the frame rules above.
Escaping local references, stored references and implicit shared lending decline. Mutation through a shared reference rejects. All these checks finish before
any executable bytes are published.

The `--omega-storage` customer takes exact SourceId, SourceUnit, ModulePath,
`source_unit_clear`, `source_unit_append`, `source_unit_byte_or_nul` and
`module_path_append` declarations from `source/subsystems/compiler/source_to_psi/representations/source_files/source.omg`, adds
`storage_controls.omg`, and executes the emitted result. The real private
helpers now state their existing guarded bounds explicitly and remove the
array-shell policy through checked shared/mutable views. The customer checks
clear's preserved byte, zero/final/full append boundaries, absent reads and
ModulePath capacity. It writes distinct values to the first and last two
bytes of the application's `ConstructionInput`, then copies a nine-byte array
inside a record and checks the neighboring field. Generic controls check disjoint mutation, captured indexed
assignment, original-reference forwarding and explicit scalar entry contracts.
Refusals cover missing/stale bounds, mutating guard operands, same-expression
call invalidation, overlapping argument loans and local-backed tail transfers.
The parser and compiler contain no special cases for these helper names.

```sh
omega build --build-dir /tmp/compiled-vm-source-test tests/bootstrap/compiled_vm/source_test/build.omg
/tmp/compiled-vm-source-test/omega-program --omega-storage
```

The `--omega-control` source-built customer extracts the exact canonical
`is_identifier_start` and `is_identifier_continue` declarations from
`source/subsystems/compiler/source_to_psi/pipeline/source_files_to_tokens/lexer.omg`, adds the checked-in boundary-calling wrapper, compiles
them with this bootstrap compiler, and executes the emitted tape. Its companion
source-owned controls exercise parallel transfers, skipped looping operands,
nested comparisons, type/arity/range/grammar refusals and reset behavior:

```sh
/tmp/compiled-vm-source-test/omega-program --omega-control
```

Extraction and request framing supply bytes, not language meaning; no compiler
path recognizes these helper names or source shapes.

The source-owned `controls_values.epsilon` customer exercises parameter/local
semantics, nested argument calls, caller preservation, forward calls, state
transfers, and refusal/reset behavior. Run it through the source-built peer:

```sh
/tmp/compiled-vm-source-test/omega-program --omega-values
```

This reconstructs the source Gamma compiler and its successor evaluators before
running the manifested bootstrap compiler and executing its emitted artifacts.
Host framing checks bytes without supplying language semantics; the native Alpha
seed and documented source/tape admission remain trust inputs. The development
comparator (`tests/bootstrap/compiled_vm/test/build.omg`, run with `--omega-values`)
can also run these controls and retains its separately disclosed reference model
dependency.

The scalar failure paths also record the canonical OCOUT outcome tuple
(outcome tag, coordinate space, code, coordinate, canonical ordinals, limit,
requested). Parser exhaustion projects onto its assigned resource code, tape
capacity reports under emitted-artifact coordinates, and source refusals
anchor at the retained span. The assigned `Reject` codes 1–12 remain
`malformed_request`, the eight lexical refusals projected from
the scanner's retained diagnostic, `duplicate_name` at the later
declaration's name, `missing_entry` with no coordinate, and
`integer_literal_out_of_range` at the refused literal's first byte. The
embedded projections now cover the full assigned inventory: the syntax
`Reject` codes 13–89 and the scalar checking codes 90–97 all anchor in
canonical source, and the `Incomplete` coverage provisions project
resource codes 15–23 onto canonical source and 24–25 onto the
coordinate-free space. Producers still record the unassigned marker for
the syntax, checking, and coverage refusals themselves, so the encoder
keeps refusing those recorded tuples until the recording side is wired. The
[outcome gate](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/bootstrap/omega-outcome/README.md) exercises the
embedded tables, exact and refused frame encodings, bounded arithmetic, and
the recorded tuples through the selected evaluator.

The manifested members (`D`) exist but are incomplete; both descriptive compiler
tapes remain absent. The [standalone request contract](../../../wiki/spec/build/compiler_request.md)
owns OCREQ/OCOUT, including complete snapshots, subject binding, validation order,
and shared diagnostic selection. D's request decoder currently validates the
outer envelope and phase-1 declared-extent provisions in `request/outcome.epsilon`
plus the phase-2/6 subject and invocation field/tag shape pass in
`request/request_and_utf8.epsilon`. The decoder checks owner variants, local
versus default Build selection, revision shape, relative path ordering and
shared graph references. It drains the graph from the selected root and
refuses duplicate identities, cycles and unreachable rows. The scalar
adapter uses the retained application offset in `packages/units.epsilon`.
Package-key hashing and digest order, full VFS checks, toolchain admission
and subject commitment still need semantic validation. The assigned OCOUT header,
outcome-code, coordinate-space, phase, and scalar-resource tables are embedded
there as projections with the canonical failure-frame encoder. The contract's
lexical `Reject` codes 2–9 and the named declaration, entry, and literal
refusals 10–12 are assigned and implemented in D; the syntax `Reject`
inventory, the remaining checking codes, and the `Incomplete` coverage
provisions are assigned in the contract and still need producer wiring and
the semantic phases over the decoded fields under OMEGA-D/OMEGA-C in
GitHub issues and [bootstrap/CONTRACT.md](../../CONTRACT.md).
A raw-single-file stdin convention cannot replace the sealed request.
[Build execution](../../../wiki/spec/build/execution.md) owns the admitted checkpoint,
one-way generated-source continuation, and dependency-bundle no-rerun contract.

Its retained Alpha encoder targets `AlphaBootstrapV5` directly: at most
16,777,212 raw tape bytes, targets below that exact extent, and at most 1,864,134
nine-byte-dominated fixups. These are outer compiler-resource bounds, not Omega
language limits, and move only with the common seed/checker profile.
The four direct address-writing paths admit offsets `0..16777211`, matching
that payload provision; finalization additionally requires every target to lie
on an instruction start inside the actual payload. The
[whole-member D customer](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/epsilon/interpreted-omega-experiment/README.md)
checks exact forward fixups, sealing, undefined-label failure, and exact/adjacent
address admission through the selected Epsilon evaluator. It also constructs
a 79-byte echo/count tape through D's emitters and executes those exact emitted
bytes with the selected Alpha seed, covering all three symbolic operand shapes,
forward/backward targets, and call/return on empty, NUL, and high-byte input.
This is execution evidence, not a checked compiler refinement. It does not establish
full-size tape realization or a completed D compiler.

Epsilon cannot safely express a reusable validate-once source cursor: machines
and fields are public, while immutable views cannot be stored in data. `D`'s
parser therefore validates once and streams the same source through private
states of one canonical invocation. Its retained slices sequence empty,
trivia-only, ordinary `use path::member;`, basic `[public] data`, and ordinary
machine roots whose current bodies contain neutral path calls and simple
assignments.
The explicit slow [complete-D parser customer](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/bootstrap/omega-parser/README.md)
checks this manifested implementation through the lower chain. Sum-valued
parser guards use Epsilon case transitions; scalar equality is not a sum test.
One root table preserves source order for imports, data, machines, domains, ordinary traits and boundary traits. Optionally
public ordinary machines retain an arbitrary name-like path, optional
parentheses containing a comma-separated state-parameter list, and a body from
the retained statement slice. An optional leading target selector is
retained as an exact span on the same machine row; selection and activation
remain later phases.

A free machine may bind one of the fixed operator spellings before its name.
The [parser gate](../../../tests/bootstrap/interpreted/omega-parser/main.epsilon)
checks the operator span, optional file alias and ordinary declaration path
independently. In `machine + |units|::Distance::add` the name ends in `add`.
In `machine |units|::Distance::get` the first pipe opens the file alias.
Construction of an operator declaration or an externally attached machine
requires checked operand selection and attachment. This compiler reports
incomplete for those declarations and for operator-bearing trait rows.

A named type can take type arguments. The parser records each application as
a constructor and one argument, so `Pair<u8, List<@[u16]>>` retains the
argument order and the reference to the inner slice. A numeric or Boolean
literal argument points to its expression node. In `Lanes<f32, 4>` the first
argument is a type, and the second retains the integer spelling and suffix.
Cast targets use the same named-type grammar. Parentheses in `(value as u32) < limit`
separate the cast from the comparison. A leading lifetime list
belongs to its named constructor. Both closers in `>>` keep their own positions
in type syntax. Generic layout and substitution still require resolution.
[Type syntax tests](../../../tests/bootstrap/interpreted/omega-parser/main.epsilon)

Machine, state and trait signatures retain `suspends` and `suspends?` as
distinct clauses. Scalar construction reports incomplete at an unsupported
suspension clause. Opaque data such as `ReadyActivation` uses the ordinary
ordered lifetime, type and const parameter list before its multiplicity.
Records and sums retain `[linear]` on the declaration. For a nonempty linear
record with plain scalar fields or other such linear records, the checker
computes offsets for an existing `@` or `@mutable` parameter. Nested fields use
the child's checked extent within the parent loan. The checker verifies field names, access and declared bounds
as for ordinary records. The layout supplies no by-value size, so constructing,
storing or transferring the record still requires exactly-once custody support.
An affine sum with a linear record in any active payload can also
describe an existing loan. Keep the maximum case extent and the
loan requirement separately. A larger copyable sibling case cannot
make the sum available by value. A loan of the sum can be forwarded,
or the sum can be nested in another loan, while its active payload
remains owned by the original lender. Moving the payload out, creating
the sum by value, explicitly linear sums, protected fields and
by-value arrays of linear records remain incomplete.
A closed generic linear record from a supplier can supply a field span
in a linear loan in either package. A direct generic case payload still
requires a supplier loan. Stored fields contribute their checked extents. Erased witnesses still require visible, well-formed types. For an
attached domain such as `EachAt::Custody`, only declarations on the named
carrier participate in lookup. An ambiguous member on that carrier fails.
The checker validates references in the supplier's predicates, including
layout queries on type parameters. Measuring storage proves no predicate
and permits neither construction nor access to the protected field.

The [payload loan controls](../../../tests/fixtures/bootstrap/compiler_cases/linear_payload_loans/cases.tsv)
include both case orders, aliases, shared and exclusive forwarding,
recursive cases and overlapping arguments.
The [loan controls](../../../tests/fixtures/bootstrap/compiler_cases/linear_loans)
check machine bodies without manufacturing a linear value at the entry.
The [nested controls](../../../tests/fixtures/bootstrap/compiler_cases/nested_linear_loans)
cover projections through several loans, recursive layouts and attempts to
store or move a child.
A linear field or an affine case payload may retain an unprotected
address range domain on a linear record. The qualifier is part of the
field's type identity. D checks the predicate after layout, including
for a domain declared in another file. An existing loan can pass through
unchanged and sibling fields remain accessible. Public fields and case
payloads must name a public carrier and a public domain. This subset excludes
projecting into the qualified child, reborrowing it as a plain record,
assigning it or creating an owned instance.
[Qualified linear loans](../../../tests/fixtures/bootstrap/compiler_cases/qualified_linear_loans/cases.tsv)
The [multiplicity controls](../../../tests/fixtures/bootstrap/compiler_cases/data_multiplicity)
exercise a copyable record, both linear shapes and conflicting properties.
An empty `[erased]` marker retains its multiplicity and checked static
parameters. It supplies no runtime extent or referent, including through a slice or fixed-array alias.
Generic declarations retain erased fields and case payloads for dependency,
binder and visibility checks. Each argument is checked against its parameter.
An index can name a matching value binder or an earlier field of the same
record or case. A runtime index cannot fill a constant parameter. Integer
indices use the same suffix and range checks as ordinary expressions.
A template with an erased field cannot supply
a shared record or array layout. Concrete linear records keep erased fields
for type and name checks. These fields have no runtime offset and contribute
zero bytes to an existing loan. Construction, transfer or runtime projection
of witnesses and predicates on erased markers still require proof checking.
An erased record template can contain explicitly erased fields. Their names,
visibility, type arguments and domain references are checked even for a private
template. The record remains erased and supplies no runtime layout.

The parser retains `Result::<T>::Empty` as an applied literal with zero
fields. Its span ends at `Empty`, leaving the separator to its enclosing
expression. The `move` prefix accepts a contextual name such as `library`
wherever an ordinary name can start its operand.

In `Supply::<Role>::profile::<Handler>(storage)`, the receiver is the
applied type `Supply<Role>`. The call selects `profile` and owns the single
machine argument `Handler`. Both statement calls and value calls retain the
type receiver. Scalar lowering reports incomplete at the call until it can
resolve that applied requirement.

A qualified type owns its carrier and the domain terms selected by the author,
in order. In `Extent in Granted & Resident<Provider, Source>` the second term retains
both static arguments. Scalar and array checking select a built-in numeric
policy only when it is the entire qualification and has no arguments.

A bodyless boundary machine retains its ordered lifetime, type and static
parameters on the same owned signature as an ordinary machine. Selecting the
native process-exit primitive requires a concrete signature.

An applied static machine operand, such as `compact_write_packed<Element>`,
retains its head and nested arguments in the type-reference tree. A plain
machine path keeps its member range. The executable checker requires a
supported specialization before emitting a call with an applied operand.

An applied type can occupy either side of equality in a requirement or
transition condition. The [operand parser](parser/type_operands.epsilon)
tries the ordinary type grammar on a snapshot. If the surrounding expression
requires a comparison instead, it keeps the original expression and tables.

A fixed-array type in an expression, such as `Kind == [Element; COUNT]`, points
into the same type-reference tree as a field annotation. Each reference prefix
owns its access and lifetime. In `@'a mutable @'b [u8]`, the outer reference
can replace the inner view, and the inner view gives shared access to the bytes.
Compilation still requires a checked specialization before using a type operand.

A data declaration or alias retains lifetime, type and typed constant
parameters in the same ordered table used by machine signatures. In
`Lanes<Element, const COUNT: u64>`, the array field `[Element; COUNT]` retains the element type
and extent name in its declaring scope. Specialization is still required
before layout or execution. A data declaration can forward lifetimes through
a named field type. In `source/library/system/calling/calling.omg`, the `Rejected` case of
`BoundaryPlanResult<'reason>` stores a `CallingPolicyRejection<'reason>`.
The parser retains each binder and argument in source order. The checker
rejects duplicate binders, unbound field lifetimes and applications with the
wrong lifetime arity. A valid declaration with explicit data lifetimes still
reports incomplete until the compiler checks loans carried through storage.
Free and nested machines can use a named lifetime on a direct reference.
For a shared slice result, its lifetime selects the matching input. A call
retains the loan on that argument alone. A result lifetime carried by no
input can use immutable image bytes. Multiple possible input backings still
require a broader return relation. The [machine lifetime
regression](../../../tests/fixtures/bootstrap/compiler_cases/machine_lifetimes)
checks selection of the second argument, mutation of the other backing, and refusal
when a body returns the wrong input.
A boundary operation's final `requires` or `ensures` expression can end at
the declaration semicolon. For example, `ArrayAccess::index` retains
`index < items.length` as an entry obligation. A bodyless free machine still
needs its designated implementation before its contract can be used.

Each boundary operation owns its ordered type, lifetime and const parameters.
Machine and operation declarations share the binder parser. A type or const
parameter cannot stand in for a lifetime in the signature. The Linux `ProcessArguments::argument` signature retains the same
binder on its borrowed input and returned byte slice. Duplicate or unbound
names reject. Calling a lifetime-generic host operation still needs a checked
provider signature.

See [lifetimes and carried borrows](../../../wiki/spec/language/lifetimes.md).

A domain declaration retains its visibility, binders, carrier type and ordered
predicate expressions. The core numeric policy declaration
`public domain<T> T::Wrapping requires |integer|::is_fixed_width_integer::<T>();`
owns one type binder and one predicate. For example,
`public domain [u8]::Utf8 requires |bytes|::valid_utf8(@self[..]);`
in `source/library/system/calling/calling.omg` retains the slice carrier and the call on
its borrowed subject. A declaration ending directly in `;` has zero predicates.
The parser rejects the retired subject binder and brace body. The compiler
reports incomplete at the domain keyword until it checks the carrier and its
proof obligations.

For `domain<T> T::Name;`, the constructor checks one unconstrained type
binder with the same carrier, no indices, no policy and no predicates.
It keeps a distinct scalar identity per declaration and carrier for
`bool8`, `u8`, `u32`, `u64`, `i8`, `i16`, `i32` and `i64`. Explicit
`as +Name`, `as -Name` and `as =Name` preserve the stored bits. Changing
carriers requires removing the domain first. File-qualified applications
resolve after indexing so an earlier file can name a later declaration.
Generic records and indexed qualifications still require separate checking.
[Carrier domain cases](../../../tests/fixtures/bootstrap/compiler_cases/carrier_domains/cases.tsv)

Domains, ordinary traits, conformances, free machines and nested states use the same ordered
parameter list. A bare type binder such as `T` and a typed `const` binder
have distinct kinds and share duplicate-name checking. Each type binder retains
its own optional `[copy]` or `[linear]` requirement, independently of the
enclosing declaration and its other binders. For example, `posix_console_read_byte<const Raw:
PosixConsoleRawOperations>()` in `source/library/system/console/console.omg` owns a
parameter named `Raw` with that declared type. Nested states and sibling
declarations own separate parameter ranges and may reuse a name. A duplicate
within a list and the retired `Policy satisfies CallingPolicy` binder are syntax
errors. Executable construction reports incomplete at a machine's first
static binder until it can check and instantiate its arguments.
A conformance such as `CAbiPolicy<Record> satisfies |layout|::FixedLayout<Record>`
owns its parameter range. A `public machine` inside its body belongs to that
conformance. Selecting a service provider requires a concrete implementation.
An unapplied family is refused even when its target service has no parameters.
[Typed static parameters](../../../wiki/spec/language/generics.md#typed-static-parameters)

Free and nested machines use the same parser for a ranking subject and its
optional view. The clause ends before the next header clause or body.

An ordinary `trait` retains each bodyless machine signature in
its declaring trait's range. `ConsoleByteOperations` and
`PosixConsoleRawOperations` in std use this form. The parser keeps ordinary
traits in a separate table from boundary services. A concrete single-member
trait can take shared and mutable references together with scalar arguments
and return Unit or a scalar. The checker resolves the requirement in the
declaring file before it compares each parameter, result and effect with the
machine declaring `satisfies Trait::member`. The selected machine still owes
its body checks. Static callback templates retain their narrower Unit contract
over mutable arguments.
[Ordinary signature cases](../../../tests/fixtures/bootstrap/compiler_cases/ordinary_signatures/cases.tsv)

A named implementation can supply one concrete member inline when the
ordinary trait is in the same file. The constructor checks the full body,
including nested helpers, even when there are no calls. Both
`Owner::member(...)` and `|file|::Owner::member(...)` resolve the owner
before choosing its member. A member cannot serve as a free entry or hide a
free machine with the same name. The implementation and the trait must be
in the subject package. Selected realizations, generic blocks and ordinary
blocks with multiple members remain outside this subset.
[Named implementation cases](../../../tests/fixtures/bootstrap/compiler_cases/inline_conformances/cases.tsv)

A boundary requirement can interleave `native callback name from Selected` with
ordinary parameters. The parser records the native position and binder while
counting only the ordinary parameters as source arguments. The checker looks
up the binder in that requirement and rejects duplicate callback names.
Construction reports incomplete until it can resolve the callable requirement
and realize its target calling plan.
[Callback contract](../../../wiki/spec/build/private_callbacks.md)

A nongeneric `[public] boundary trait`
can declare bodyless machine requirements. Each trait owns its name, visibility,
source span and ordered requirements. A requirement's name, parameters, return
type, predicates and effect clauses retain their original spans and handles.
Requirement names may repeat across overloads. Reach, invocation, crash and
blocking clauses use the ordinary machine-header parser. Each `invokes Entry`
on a free machine or trait requirement owns a distinct binding-name span, including the file qualifier in
`invokes |firmware|::Entry`. The rows preserve source order. Checking an entry ceiling needs the binding and
its direction, so this compiler currently returns `Incomplete` on such contracts.
Omitting a termination clause promises termination. A requirement may opt
out with `terminates?`. A bare `terminates` clause is retired. An inline
implementation supplies its own progress evidence just like a free machine.
The checker resolves a memberless service to its exact declaration, including
its package and module. A boundary can inherit marker services from its own file
or an explicitly imported file. The checker closes each reach over the exact
parent graph and rejects inheritance cycles. The parser also retains named
arguments on parent applications. Checking an ordinary applied parent such as
`Calling<Policy>` or inheriting an operation-bearing service remains incomplete.
[Boundary parent checks](../../../tests/fixtures/bootstrap/compiler_cases/service_parents)

An ordinary call contributes its callee's published
reach. An omitted ceiling infers that reach through every checked call. An
explicit ceiling publishes its authored set and rejects an excess at the
contributing call. The construction suite uses the actual core process service
declarations across a package edge and runs the resulting tape on Alpha.
[Service checker](resolution/services/services.epsilon) ·
[Construction suite](../../../tests/bootstrap/independent/services/service_reach/)

A Build can receive the core sandbox stream declarations before it selects a
provider. The bootstrap checker resolves each requirement's parameter and result
types, public reach and supported numeric result predicates. Abstract operations
can borrow named records and scalars through shared and mutable parameters.
Their result types remain restricted to the supported scalars and shared
scalar slices. Loading the
declarations alone supplies no callable host endpoint. The regression executes
an entry that imports the bundled streams, then checks refusal of an uninstalled
write and malformed variants of those same declarations.
[Stream declaration checks](../../../tests/bootstrap/independent/cases/abstract_requirements/main.omg)
· [Service parameters](../../../tests/fixtures/bootstrap/compiler_cases/service_parameters/cases.tsv)

In an ordinary subject package, a concrete implementation of a boundary
declared in the same file may define every operation inline. The constructor
matches operations by name in requirement order and checks every body, even
when no caller uses it. Each operation must appear exactly once. This subset
supports monomorphic shared and mutable borrows, plain scalar inputs, Unit
and scalar results, declared service reach and an explicit `terminates?`
opt-out within the requirement. The bodies must be nonblocking and carry
no predicates. Both declared and inferred reach must fit the requirement.
These checks supply no Build selection or direct call through the provider.
[Boundary implementations](../../../tests/fixtures/bootstrap/compiler_cases/boundary_members/cases.tsv)

A boundary may declare one terminal operation taking an ordinary `i32` and
returning a fieldless record whose sole default predicate is the literal
`false`. The checker resolves its result under the boundary's source unit.
Its requirement publishes the owner's service reach and promises crash-free termination. Both statement and expression calls check the single signed status argument.
Wrong arity or a mismatched value rejects at the call or argument. Calling
the uninstalled requirement with a well-typed status returns `Incomplete` at
its boundary keyword.

Like the product scalar lowerer, the isolated Alpha adapter accepts a
parameterless entry returning either an ordinary byte or Unit. A normally
returning Unit entry yields process status zero. An explicit `_ -> {}` (or
a guarded `true -> {}`) completes a Unit state and returns to its caller.
A tail `match` inside a Boolean arm can supply the enclosing result. The
checker follows the join to the enclosing state and checks each leaf against
its return type and postconditions. A semicolon ends a statement match and
gives its arms a Unit result. [Nested result cases](../../../tests/fixtures/bootstrap/compiler_cases/nested_block_results)

A braced transition arm can initialize locals, assign to checked places and
return a final expression. The arm owns its locals. Every arm must satisfy
the declared result type and exit predicates, including arms skipped at
runtime. A transfer to another machine with an outstanding exit proof
still reports incomplete.
[Transition checking](checking/patterns/transition_blocks.epsilon)

A bare call such as `next(x)` transfers control when it fills the entire
arm. In `value() % 43` and `value(x) as u64`, the call produces an operand.
The parser keeps the call's arguments and acknowledgements and continues
the result expression at the operator. [Result cases](../../../tests/fixtures/bootstrap/compiler_cases/transition_blocks)

A transition arm can call a Unit machine before yielding its result. A call
such as `reset(kernel);` resolves its target, checks arguments and effects,
and executes only when its arm runs. A call can invalidate a guard over
mutable storage. [Statement calls](checking/calls/statement_calls.epsilon) ·
[Regression cases](../../../tests/fixtures/bootstrap/compiler_cases/transition_statement_calls)

A state that owes a value rejects an empty-brace target. Entry selection grants no
stream or exit service. [Product entry result](https://github.com/CathedralOS/Omega/blob/e4cee53018c/_recycling/source-alpha-prototype/subsystems/compiler/source_to_psi/pipeline/checked_trees_to_scalar_operations/scalar.omg)

A conformance target uses the ordinary type-reference arena. For example,
the Linux ARM64 filesystem provider's `|layout|::FixedLayout<LinuxArm64StatRecord>`
retains its file-qualified trait and argument. The bootstrap service selector
accepts plain service names and reports incomplete coverage for applied targets.
An inline provider machine owns its type and constant parameters in the same
state header as a free machine. The concrete console and process-exit checks
report an unspecialized member at its binder.
[Provider resolution](resolution/services/providers.epsilon)

A construction package can also include the authored core
`ProcessExitPrimitive` and std `NativeProcessExit`. The checker resolves the
primitive to the exact public declaration in the toolchain core root and checks
its `satisfies` member, reach, result and termination. A map can select that
existing declaration by naming its exact trait and slot, or supply an inline
machine that forwards its own signed parameter. Selecting an ordinary forwarder
also checks its own signature and body. The v1 package installs neither a provider nor
a process domain. Calling the requirement, primitive or wrapper still refuses.
[Provider checker](resolution/services/providers.epsilon) ·
[Standard provider](../../../source/library/system/process_exit/process_exit.omg)

The same proof of an empty default domain applies to ordinary checked
machines. A machine returning such a type can end in a checked Trap or
transfer to another non-returning machine. Calls still check their arguments
and propagate blocking, reach and crash obligations. On Alpha the transfer
jumps to the checked callee without pushing a return address. Zero
initialization and record literals cannot establish a value of the empty
type. [Published no-return](../../../wiki/spec/language/state_contracts.md#published-no-return) ·
[Uninhabited types](../../../wiki/spec/language/data_and_literals.md#the-uninhabited-type-never)
[Core ProcessExit](../../../source/library/core/process/process_exit.omg) ·
[Process-exit contract](../../../wiki/spec/language/process_exit.md)

A source-ordered machine-clause ledger retains exact
non-generic `satisfies Trait::requirement` bindings and nonempty `reaches`
ceilings over comma- or plus-separated service identifiers. It also retains
the modality and single named cause of each unguarded crash clause. A satisfying clause
may additionally own the exact `via`, `Binding`, and `CompilerIntrinsic` spans
for the payload-free closed external binding. That form terminates one bodyless
external-leaf machine with its canonical empty implicit entry. The ledger also
retains the private ranking witness `terminates by <path>` with its authored
subject and exact `by` span. An explicit `-> View::Path` adds the view's
members and arrow span. Tuple components retain their expression handles
in source order through the argument links. Argumented views, rank ranges,
generic satisfies arguments, aliases, other external binding cases, and empty or
installation-bound reach rows remain incomplete. The parameter list
retains optional `const` and shared/mutable/write-only
binding-reference forms. Omega writes these as `@T`, `@mutable T` and
`@write T`. Borrow expressions use the same `@` marker. Binary `&`
computes bitwise AND.
Record fields, sum cases and the fields of each case payload have independent
schema-number scopes. The parser retains each authored u64 identity, including
`#0`, and checks duplicates and mixed numbering within its scope. The first
declared case remains the zero representation regardless of its schema number.
Retirement declarations still report incomplete bootstrap coverage.
[Case identity](../../../wiki/spec/language/data_and_literals.md#construction-and-case-identity)

Machine parameters retain `name: Type`. The parser rejects the retired `self` receiver. Parameter types, data
fields, case-payload fields, and immediate machine return types share one engine
for bare named/Self/Unit, outer references, unqualified domains, inclusive
literal ranges, and nested fixed arrays and slices. References may retain an
exact explicit lifetime. The type `Self` retains its own syntax node. Every
parameter row records its const and mutability flags;
the owning implicit or explicit state owns the optional return node.

The retained nonempty-body slices include ordinary semicolon-terminated call
statements without acknowledgements, evidence arguments, or result discard,
and terminal expression statements over the retained primary path/literal slice,
plus a restricted canonical transition core.
Each call owns a flattened receiver-member span, an exact target
member, and a contiguous span of argument expression handles. Its current
value arguments are exact name/self paths, booleans, nonnegative
integer literals, decimal float literals, or string tokens represented by tagged expression nodes;
the same lane accepts shallow named struct literals over those primary field
values. Zero arguments and trailing commas are supported. Calls may also own a
separate nonempty `::<...>` list of path-only static operands. Each call keeps
its own list even when a value argument is another generic call. A plain
`<` enters the comparison grammar. Qualified
paths are retained exactly; const arguments, evidence projections, nested
static applications, lifetime arguments, and empty or trailing-comma static
lanes remain incomplete. Ordinary assignments retain
separate target and value handles. Their current target grammar is a self/name
place path followed by zero or more indexes, each with a path, decimal, or
canonical range over the retained path/decimal bound slice; current values are
self-member paths, qualified-name paths, booleans, nonnegative
integer literals, or strings. Integer
nodes retain the complete source span and the start of any explicit carrier suffix;
strings retain the exact token span and scanner-proven decoded byte length
without a decoded-byte mirror. Float nodes retain the decimal spelling and its optional
`f32` or `f64` suffix. An empty exponent or unknown float suffix is a syntax
rejection. Floating-point value checking and emission are still incomplete.
Assignment values, local initializers, ordinary
call arguments, and transition subjects share one bounded precedence reducer
over `||`, `&&`, equality, comparison, contextual `in`, `|`, `^`,
`&`, `<<`, `>>`, `+`, `-`, `*`, `/`, and `%`. Each ordinary operator
produces a binary syntax node. In `pick() in A | B & Rules::C`, the parser
records one call and three membership tests. Each test names its domain path
and refers to the same call node. The parser joins the tests in source order,
first taking the union with `B`, then the intersection with `Rules::C`.
An unparenthesized membership may continue into comparison, equality, or
logical operators. A tighter operator requires grouping the Boolean result.
Parentheses delimit reduction frames and preserve their exact transient source
extent without manufacturing a group syntax node. A call on a parenthesized
value, such as `(input.at)(input.state, n)` in core's Cauchy library, retains
the callee expression and its ordered argument range. Construction needs
callable type checking and indirect dispatch before it can emit that call.
[Machine values](../../../wiki/spec/language/machine_values.md)

Recursive logical `!`,
fixed-width integer complement `~`, and arithmetic negation `-` prefixes wrap
a completed operand from the admitted primary, group, and cast slice before
that value enters the binary frame; borrow/reference and other contextual
unary forms remain incomplete. Postfix indexing may start from a retained path
in any framed-value consumer or continue a completed literal, call, cast, or
indexed value. A completed indexed value can take up to 128 named field
suffixes. Repeated brackets retain a left-to-right expression chain. Each
bracket reuses the canonical index/range representation. Index
operands may themselves contain that same postfix form. A 128-frame context
stack suspends every live outer bracket coordinate while the inner indexed
expression is retained, then rejoins the completed inner handle as the outer
operand. This covers nested range starts and ends without copying syntax rows;
adjacent depth fails as the existing private `ExpressionDepth` resource.
Shallow struct literals
accept an exact one-member record or two-member case type path and a comma-
separated named field list with an optional trailing comma. Canonical adjacent
fields without commas, nested struct literals, and richer field expressions
remain incomplete until the shared postfix and field-expression paths admit
them. The implicit entry state and every
authored `state` own independent parameter, return-type, and contiguous mixed-
statement spans. A retained transition has either no subject or one precedence-
correct subject over path, boolean, and nonnegative decimal integer
primaries, and expands each
boolean, integer, or wildcard arm into an ordinary statement targeting one
named state. Arms also retain bare name paths and qualified two-member case
paths with optional braces. Braced case patterns own a contiguous field ledger
over shorthand, renamed and waived bindings and fixed path-expression matches, preserving the
distinction between `Type::Case` and `Type::Case {}` plus exact binding and
field spelling for later resolution. A named terminal target uses the ordinary call-argument parser. Its argument
span is contiguous even when a nested call publishes argument rows first.
Operands share precedence, grouping, casts, short-circuit expressions, ordinary
calls, references, shallow struct literals and the existing indexed paths.
An index may instead use any canonical bound-presence/inclusivity
shape (`..`, `..end`, `..=end`, `start..`, `start..end`, or `start..=end`)
over those retained bounds. It is represented by a separate range expression
rather than folded into the indexed node. Target argument lists retain an
optional trailing comma. A
subjectless block retains each condition as an ordinary expression with its own
source span. A wildcard has a distinct guard kind. Computed or multiple subjects, record/tuple patterns, renamed or
waived fields, non-path fixed values, proof selectors, richer guards, richer
target arguments,
terminal/value/self targets, continuations, and `match` remain implementation-
incomplete. Richer expressions and statements likewise stop the root as
incomplete, and no body is skipped as opaque text.
Local-data statements retain `let name: Type` and `mutable name: Type` in a
dedicated row, along with any initializer. `mutable` is contextual, so `let mutable: Value;` still binds an
immutable local named `mutable`. Locals share the borrow-capable type engine and the
same bounded expression reducer as assignments, including repeatable postfix
indexing with path or decimal indexes and the same canonical range shapes;
absent initializers are represented by an explicit presence bit rather than a
valid-looking handle. Ordinary call
initializers share the statement-call target, static-argument, runtime-argument,
and delimiter parser but own a distinct expression row with an explicit
optional receiver handle. Call arguments retain the existing primary slice and
reuse the same reducer.
Casts reuse the expression and type engines for assignments, locals and
both kinds of call argument. A carrier target retains its type handle.
Each explicit domain addition, removal or retention keeps its domain span. In
`value as BaseType +Domain` the added-domain row owns the completed carrier expression.
The carrier span ends at `BaseType` and the outer span ends at `Domain`. A bare sign
following a cast starts a domain entry. Parentheses permit arithmetic on its
result. A single `as` accounts for all its entries together. The scalar
compiler checks the input and output arithmetic policies before evaluating
the operand once. Both `-Trapping +Wrapping` and `+Wrapping -Trapping`
therefore exchange policies on a u64. A second `as` starts a separate cast.
One terminal expression statement may close a state directly. Its current
values are a self/name/member path, boolean, nonnegative decimal
integer, string, or a path followed by one or more indexes with path, decimal,
or canonical range operands, and such a primary may continue through the shared
binary-operator reducer — including a statement-leading path — with `}`
terminating the statement only when no expression group is open. The statement
points directly to the shared expression node; indexing has no assignment-only
syntax representation.

Each completed machine owns zero or one implicit entry followed by its explicit
states in source order, matching the canonical parser. Outer and nested
`requires` clauses retain shared predicate-expression rows with exact owner
slices, including repeated clauses, conjunctions and calls. The parser does not
infer predicates or resolve their meaning; the compiler's narrower checked
requirement profile is described above. Parameters, a return,
implicit statements, or an otherwise empty machine require the implicit entry;
an explicit-state-only machine without those forms does not manufacture one. A
free machine uses the generated `entry` identity, while an attached machine
names its entry with the final authored declaration-path member. Machine and
termination-witness paths share the general path-member arena. A machine
snapshots its declaration path before reading parameter types and clauses. A trailing
parameter comma rejects as malformed. Constrained slice elements and the
`Slice<Element>` spelling, return types placed after clauses, other generics, remaining
machine-clause forms beyond the supported contracts, and `boundary` forms; target
declarations and public target-scoped combinations, other public roots,
other bodyless declarations, and other body forms
remain incomplete. The parser never skips a body as opaque
syntax. In the current 73-root `C` closure, all 113
machine-header parameter occurrences, all 73 root parameter lists, and all 73
root headers are representable. All 73 roots are complete: all 57 bodies that
reach parsing, plus sixteen target-scoped bodyless external leaves. The bodyful
set includes
four initial call-only roots, seven roots using the retained assignment slice,
four target-provider roots using path-only static call arguments, the string-argument
`psi` package build root, `Lexer::initialize`, the canonical Omega package build
root, `Lexer::{is_whitespace,push_decoded}` through explicit states and
transitions, and `ConsoleNativeProvider::{write,write_line}` through exact
satisfies and reach clauses, plus `Lexer::tokenize` through the same ordinary
call/assignment/transition statement grammar and `Lexer::emit_punctuation`
through retained addition. `Lexer::is_identifier_start`,
`Lexer::is_identifier_continue`, and
`Lexer::hex_digit_value` complete through precedence-aware transition subjects
and subtraction. `SourceUnit::append` and `TokenStream::push_decoded` complete
through retained indexed assignment places. `SourceUnit::byte_or_nul` completes
through the same indexed expression in terminal value position, and
`TokenStream::push` completes once its indexed place and named transition-target
argument are both retained. `Lexer::{retain_token,classify_keyword,
lex_identifier,lex_whitespace,consume_suffix}` complete through canonical local
bindings and the shared additive initializer path. `Lexer::{lex_line_comment,
lex_block_comment,copy_source_to_decoded,is_raw_string_candidate}` complete
through retained call-valued local initializers.
`Lexer::{validate_utf8,dot_starts_float,reject_raw_string_candidate}` complete
through retained additive ordinary call arguments; `Lexer::lex_next` advances
through the same syntax. Path-valued casts complete
`Lexer::{consume_digits,lex_punctuation,lex_next}` and
`Parser::load_current`. Reusing the indexed-expression builder for local
initializers completes `Lexer::span_equals`; the three Parser roots that use the
same form advance to qualified token-pattern guards. Retaining qualified case
paths, shorthand bindings, and fixed path matches then completes `Main::main`,
`Lexer::digit_in_base`, and `Parser::{parse_data,skip_trivia,parse}`. The
shared grouping and multiplicative reducer then completes
`Lexer::{decode_at,lex_cooked_string}`. Recursive logical-not retention completes
`Lexer::lex_number`. The sixteen external leaves are the four
`ConsoleNativeProvider::{read_line,read_byte,write_byte,exit_process}`
realizations for each selected target. `console_write_bytes` completes through
shared indexed transition-target arguments: `bytes[0]` owns an integer index,
while `bytes[1..]` owns an open-ended range index. Closing the current root
census does not imply that the parser implements unexercised Omega syntax or
that `D` has semantic, lowering, or emission closure.

Data syntax retains an optional `[copy]` property, repeated `requires`
predicates, bare named fields,
payload-free cases, contextual `case: Type` fields, structured case payloads
over the same bare named type leaf, one unqualified `Base in Domain`
constraint, recursively nested fixed arrays `[Type; length]`
with an unsuffixed decimal length, optional final member/case semicolons, mixed
field/case order, and relative spans in separate live-prefix tables. A single
named domain can qualify the leaf, an inner array or the outer array. Its
constrained type node wraps the carrier selected by the source brackets. A case reaches its
contiguous payload-field span in a separate arena; direct and payload fields
share one binding control path. Type references are postorder tagged nodes: a
constrained root points to its base and stores the start and end of the domain name, while
an outer Reference points backward to its complete referee tree and retains
shared/mutable/write-only access plus an optional exact lifetime span.
FixedArray and Slice nodes point backward to their element; FixedArray also
retains the exact length span. SelfType and Unit need no payload.
The constrained type node owns the domain spelling through its final member, including a file-qualified carrier. Array lengths
retain exact spans without interpreting their values. Data predicates retain source-ordered
ordinary expression roots and clause spans; each data row owns its exact
requirement span, including an empty span for a declaration with no predicates.
The common expression builder owns precedence, groups, paths, literals and
operators. Completing a predicate leaves the next `requires` or body-opening
brace to the data-header parser. These are retained syntax, not an assertion
that D already proves the data's default-domain obligations. Scalar range type
suffixes are syntax failures at their opening bracket. Bracket syntax
uses a bounded invocation-local frame stack and emits named, array, and slice
nodes in postorder, so every child index points backward. A borrowed element
uses the same nested type context as an application argument. Each reference
keeps its own access and lifetime, including both levels of an argument vector
written as `@[@[u8]]`.
Compact kind/index ledgers reach the use/data/machine rows and field/case child
spans instead of duplicating coordinates. The checker reports incomplete for indexed or intersected
domains, combined or exclusive constraints, and expression-bound constraints.
Other pending forms include constrained slice elements, the `Slice<Element>`
spelling, rich array elements and lengths, numbered identities and field
relevance.

The ordinary parser limits are 4,096 root/use/data/machine/state rows and
16,384 path-member/data-member/direct-field/payload-field/case/machine-parameter/
machine-clause/data-requirement/type-node/statement/call-statement/call-expression/
cast-expression/assignment/local-data/transition/expression/binary-expression/
unary-expression/
indexed-expression/
argument/transition-pattern-field/static-machine-
argument/struct-literal/struct-field rows,
plus 128 scratch type-array frames and 128 expression values, binary operators,
unary prefixes, group boundaries, and nested-index contexts.
Only rows below their corresponding count may be inspected after `Complete`;
every other status may leave unowned partial prefixes and authorizes no
syntax-tree consumer. A repeated invocation invalidates old rows by resetting
every count. Root capacity dominates use/data/machine capacity, while `States`
becomes independently exhaustible as soon as one machine may own multiple
states. Data-member capacity dominates direct-field/case capacity. Fields,
parameters, and state returns share the type-node table, making `TypeNodes`
independently exhaustible. Its equal ceiling dominates payload-field and
machine-parameter capacity because each retained row owns at least one type node.
Import paths, call receivers, and path expressions share the
independently exhaustible path-member arena after each machine snapshots its
declaration path. Every retained call or transition-target argument owns one
expression row, so `Expressions` dominates the equal argument table. Every
call, assignment, local-data statement, or
transition-arm row owns one statement, so `Statements` dominates all equal
statement-variant tables. Every local owns at least one type node, so
`TypeNodes` also dominates the equal local-data table. Assignments own two
expressions, making the
expression table independently exhaustible. Every retained struct field owns
one value expression
and every struct literal owns its expression node, so `Expressions` dominates
both equal struct tables. Static arguments, machine clauses, native callbacks and transition-pattern
fields each have their own 16,384-row limit. The Build path pool can hold
more names than these tables, so each append must also fit the table that
owns the name.
Every binary row owns its expression node, so `Expressions` dominates that
equal table as well.
Every unary row likewise owns its expression node, so `Expressions` dominates
that equal table as well.
Every indexed row likewise owns its expression node, so it introduces no new
resource distinction.
Every range row likewise owns its expression node, so `Expressions` dominates
the equal range table.
Every call-expression row likewise owns its expression node, and every retained
receiver is another expression node, so `Expressions` dominates the equal call-
expression table.
Every cast-expression row likewise owns its expression node, so `Expressions`
dominates that equal table.
Every terminal expression statement points directly to an existing expression
handle and adds no variant table; the equal statement and expression ceilings
remain independently exhaustible across the other retained forms.
The meaningful
resource distinctions are therefore `Roots`, `States`, `PathMembers`,
`DataMembers`, `TypeNodes`, `TypeDepth`, `ExpressionDepth`, `Statements`, and
`Expressions`.
These are private compiler budgets to profile against the real compiler
closure, not Omega source limits; exhaustion maps to `Incomplete` through
`request/outcome.epsilon`'s embedded scalar-resource projection: parser resources
occupy wire codes 3..11 under canonical-source coordinates, the request's
declared section extents occupy codes 1..2 under request coordinates, and the
Alpha tape capacities occupy codes 12..14 under emitted-artifact coordinates.

No source identity, package alias, token ledger, decoded mirror, or transferable
preflight fact is retained. The [standalone request contract](../../../wiki/spec/build/compiler_request.md) binds each relative tree to a package-owned
source unit and fixes public diagnostic/outcome framing at the outer compiler
edge. A
public validate/advance split would be false authority, while revalidating the
whole view at every token would be quadratic; neither belongs in the compiler.

### Executed nominal values and source-set construction

The earlier 818,946-byte compiler closure compiled the unchanged source
`NumericBase` declaration and `lexer_digit_in_base` machine. A 2,143-byte Omega
customer checks all 256 bytes against four independently written base predicates.
The source-constructed native Epsilon evaluator `b1cc4441…fe2e0` compiled it to
5,972 Alpha bytes (`2549c1a5…6077d7`); the executable exits 42. The same invocation
checks the parsed payload refusal, rebuilds the default nullary sum, and compiles
a namespace call across two supplied source units/packages. Removing the direct
edge refuses without a partial tape; restoring it produces the same 32-byte
Alpha tape (`9b296423…f3617d`), again exiting 42.

That invocation took 397.410 seconds with 4,972,452 KiB child peak RSS on one
shared CPU. Its 826,054-byte Epsilon source is
`c0a97e83da77dcea839d206e22b6ed209bb0a2c7eeae5ea67ef8c218f813b48b`;
request identity is
`26797a045d9cef3f50bd17410a011a45c3c623b09fdb462d2041b9027735280b`.
Its complete observation matches the independent model byte for byte:
`0aea09be26dd2ad86b37885ce3220ba4957c72cc9a10909a90c57ff28be073d2`.
This reuses the constructed evaluator; it is not a new cold construction.

The control customer at that revision covered 19 emitted executables and 37
refusal/reset checks (57.610 seconds in the model). Ten additional construction
entry observations cover source-order changes, duplicate package display names,
private and competing imports, non-transitive file imports, namespace qualification
and Unit call statements. The complete parser customer, including the distinction
between `ns::call()` and `value.call()`, passes in the model. The storage customer
also passes all 13 executables and 36 refusals with both the current qualified-byte
`SourceUnit`/`ModulePath` and its ordinary-byte counterpart. Every tape and the complete
observation are byte-identical. The ordinary-buffer fixture migration belongs with
that source change; its canary and boundary checks are unchanged.

The actual Omega compiler closure was also supplied to the production Epsilon
construction entry: 265 units / 3,698,937 source bytes, request
`d8217eeb57d3801b3a6413291013dd0bb0d6d8323ea0c77c59807202b7b8031b`.
The independent model consumed it in 144.051 seconds (978,020 KiB peak RSS)
and returned `Incomplete` at packed-source coordinate 841, unit zero relative
711: the `crashes` clause of construction `main.omg`'s `malformed` machine.
This is a measured whole-input frontier, not an Omega compiler artifact or a
self-rebuild. The existing missing effects, broader source constructs and full
public request admission remain separate compiler work.

On the Omega sources at `b95769558667`, the independent Epsilon model ran the
bootstrap compiler on 284 units / 3,822,481 source bytes, request
`aa8891b09b5edbff0cb48bddb21eb20061b5e9ee1552e19a70339799211263dc`.
Before crash support it returned `Incomplete` at the first `crashes Trap`
clause in `application/construction/main.omg`. The compiler at `0b29148fc65e` parsed
that declaration and its `crash Trap;` terminal, then returned `Incomplete`
at the `blocks` clause of `read_byte()` on line 30, packed source offset
1,034 / unit offset 904. Both runs emitted only the refusal coordinate.

With ordinary blocking-call checks, the independent model ran both that frozen
input and the 284-unit source graph at `0b29148fc65e`. The latter contains
3,822,250 source bytes, request
`94895e169fd2f36b6a2b0c93f5db3a3911432d5de63d6210bd8bd9a762387d38`.
Both runs passed the `read_byte()` header and ordinary call syntax, then
returned `Incomplete` at packed byte 2,571 / unit byte 2,441. On line 71,
`read_input()` uses `true -> blocks? rows(...)` to enter a nested machine.
That transfer needs its own checked envelope. Both observations ended at the
refusal coordinate. The source graph has yet to reach checking of the
`ByteRead` payload and the Console and ProcessExit services.

With per-state blocking checks, the independent model ran the frozen
`b95769558667` graph above and the 284-unit graph at `2486977ecd06`
(3,822,983 source bytes, request
`8f3357f02c77d9c2700ba3343d65d62ed24cf7424a4a23e9e65615b5e1714506`).
Both runs parsed the marked `rows` target and returned `Incomplete` at
the multiplication in its third argument, `input.package_count as u64 * 3`.
The refusal is at line 71, column 65, packed byte 2,613 / unit byte 2,483.
The production entry emitted the nine-byte observation
`0002000000350a0000` on each input. Full-graph semantic checking and
production of the Omega compiler binary remain open.

The 284-unit product at `1cc98ba38f97` captures the row count before lending
the input to `rows`. Its request contains 3,823,097 source bytes, SHA-256
`828343948802ab708fc629de2156dfc933ad05bd41d65202fb8eced22e9c6528`.
With per-state blocking checks alone, the independent Epsilon model returned
`Incomplete` at the `+` in `rows(input, index + 1, count)`, line 88,
column 51. With shared terminal-call argument parsing, the same production
entry crossed that call and the rest of `read_input`. It returned
`00020000005a1e0000` at `target` in
`requester < input.package_count && target < input.package_count`,
line 209, column 55, packed byte 7,770 / unit byte 7,640.
On the original frozen `b95769558667` graph, the identical compiler and
construction entry passed the cast and multiplication in the earlier row-count
calculation. They reached the same `target` token at line 206, column 55,
packed byte 7,656 / unit byte 7,526, observation `0002000000e81d0000`.
The `2486977ecd06` graph and the frozen single-unit row-count projection
(`3c7966ee415014061465b97e08418728241b29144fa9069243f9ebb30372304e`)
reproduced the unmodified and published coordinates respectively. Each of
the four observations contains only the refusal coordinate.

With keyword-spelled transition operands, the model ran the unchanged
284-unit product from `6be46283b514` above. It completed parsing
`application/construction/main.omg` and reached
`compilation/00_scalar_operations_to_alpha.omg`. In `alpha_new_mark`,
`mark as u64 +Trapping` returned `Incomplete` at the plus, line 131,
column 21, packed byte 18,143 / unit byte 4,389. The nine-byte observation
was `0002000000df460000`.
The frozen `b95769558667` input reached the same source unit and local
coordinate, packed byte 18,029, observation `00020000006d460000`.
Neither run reached semantic checking of the entire source graph.

With carrier conversion followed by an explicit domain addition, the same
production entry passed `mark as u64 +Trapping` and the intervening emitter
machines. On the published 284-unit input it reached
`ScalarOperationKind::Copy -> copy(emitter, body, operation)` on line 577,
column 38 of `compilation/00_scalar_operations_to_alpha.omg`. The model
returned `Incomplete` at the called name, packed byte 37,331 / unit byte
23,577, observation `0002000000d3910000`. The frozen input reached the
same unit and coordinate at packed byte 37,217, observation
`000200000061910000`. Each nine-byte output contains the refusal coordinate.


At that revision, D classified lowercase `copy` as a keyword. The current
scanner emits an identifier, and the data-property grammar recognizes `[copy]`.
The Windows filesystem provider can import `copy.omg` and call through `|copy|::`.
Line 612 of the historical input declares `machine copy(...)` inside the same enclosing
machine. At the time, D's terminal target parser accepted an identifier or a
boolean result, and its nested machine name parser accepted an identifier. The
[terminal-call rule](../../../wiki/spec/language/state_contracts.md#terminal-calls-in-transition-arms)
resolves a called target as a machine and applies ordinary argument and
completion rules.

### Restored V1 borrow spelling

The V1 product at `d8a8825e3c23` uses `@mut` for Omega borrows. Its
284-unit request contains 3,823,380 source bytes, wire SHA-256
`636c924b64ae1d2a1c827466dfdcf868a89e935847e0c0f4a15b7235ba2f6405`.
The Epsilon code that implements the Omega compiler still uses Epsilon
receivers and byte views spelled `&mut self` and `&[u8]`.

At that revision, `_recycling/tests/epsilon/refinement/model.py` expects `@` in an
Epsilon receiver. It rejected both the unmodified and integrated Epsilon
compiler sources at packed byte 39,463, the receiver in
`request/request_and_utf8.epsilon` line 27. Both observations were
`0207279a0000`. The full-product comparison below uses the independent
model from `8092cfd9c0a5`, SHA-256
`036633fe351bd0da5e4bf8426b2ccdb87287fe423868fe686750d5135fa24490`,
on the supplied source bytes.

On that product, the unmodified compiler returned `0002000000df460000`
at the `+Trapping` in `alpha_new_mark`, packed byte 18,143. The integrated
compiler returned `0002000000d3910000` at the ordinary nested `copy`
call, packed byte 37,331 / unit byte 23,577, line 577, column 38. The
compiler and production entry together were 845,417 Epsilon bytes, SHA-256
`95ea6b8b9cd7d2e1d186c70bcda1ba1cf9821b0451f751779ea3978df196ffdd`.
Both full-product observations end with the refusal coordinate.

### Same-carrier cast comparison

The carrier-cast rule says, “The operand of a carrier cast must carry no
domain.” It defines `plain as BaseType +Domain` as `(plain as BaseType) as +Domain`. The bootstrap
producer below follows this rule for arithmetic policy domains as well.
[Carrier casts](../../../wiki/spec/language/domains.md#carrier-casts)

The input below selects `main`. For each row in the table, replace the body
of `mark` with the listed expression and use the listed type for both its
return and `marked`.

```omega
machine mark(value: u32 in Trapping) -> u32 in Trapping { (value as u32) as +Trapping }
machine main() -> u8 {
    let marked: u32 in Trapping = mark(3 as +Trapping);
    transition marked == 3 { true -> pass(), _ -> miss() }
    machine pass() -> u8 { 42 }
    machine miss() -> u8 { 1 }
}
```

| Body of `mark` | Return type and `marked` | Bootstrap | Rust |
| --- | --- | --- | --- |
| `(value as u32) as +Trapping` | `u32 in Trapping` | Reject | 42 |
| `value as u32 +Trapping` | `u32 in Trapping` | Reject | Reject |
| `value as u32` | `u32` | Reject | 42 |
| `(value as u32) as -Trapping` | `u32` | Reject | Reject, absent domain |
| `value as -Trapping` | `u32` | 42 | 42 |
| `(value as -Trapping) as u32 +Trapping` | `u32 in Trapping` | 42 | 42 |
| `value as +Trapping` | `u32 in Trapping` | Reject | Reject, repeated domain |

The bootstrap producer was 839,302 Epsilon bytes, SHA-256
`e30d71de073d6933f0e4a9ac3b6b530284443e50f06098ad7f4e4d29d4cfb601`.
The independent Epsilon model ran its source. Its two 306-byte Alpha tapes
ran on Linux and exited 42. All five rejected inputs emitted zero tape bytes.
The Rust-built compiler ELF from published commit
`1f4fe6db8a27f3e28f446ec277522394980f1908` was SHA-256
`9b91b6827fea60db11f69feedbbddf149a399d261b75b9e7d77cae2e7c4aa31b`.
Its native comparison entry checked that `main()` equaled 42. A second
Linux entry forwarded `main()` as the process status for the parenthesized
expansion. In the two-step Rust form, the inner cast drops `Trapping`.
Removing it again gives the diagnostic that the operand's type `u32` does
not carry `Trapping`. The combined form diagnoses the original qualified
operand and asks for explicit removal first.
The Rust lowerer in that revision accepts an arithmetic policy on an
identical scalar carrier and produces the plain target qualification.
Its `operations/lowering/src/read/casts.rs` Git blob
`dc22719ef09bb175c5e1fa7c8745984c65e926d5` also appears in
`87e11d9cecd7`. The native observations above used the earlier binary.
The same Rust ELF also compiled the retired `value as u32 in Trapping` spelling
for a plain `u32` operand and produced exit 42. The bootstrap parser returns
`Incomplete` at that spelling.

### Renamed payload bindings on the complete compiler product

The exact 304-unit construction input from `e45acdff0a9` has 3,955,617
bytes, SHA-256 `bc2b6ba207d220480187465055431f022fb5dab95040b85cd68733a99341a1ac`.
The independent Epsilon model from `8092cfd9c0a5` ran the bootstrap compiler
and its ordinary construction entry on these unchanged bytes. Before payload
renaming it returned Incomplete at byte 87,497, the `as` in
`Selection::Machine { handle as callee }`. The 871,346-byte updated guest
(SHA-256 `6ff7efc90597dc4bdda9eb9f7022f7927a4ddaa85ee3eb049eb278fa368fba88`)
returned `00020000000fc60100` at packed byte **116,239**. This is unit 6,
byte 2,047, line 48 column 18 in `scalar.omg`, on the `in` of
`[u64 in Trapping; 131072]`. The result contains the Incomplete coordinate
and no Alpha tape. [Next source construct](https://github.com/CathedralOS/Omega/blob/e4cee53018c/_recycling/source-alpha-prototype/subsystems/compiler/source_to_psi/pipeline/checked_trees_to_scalar_operations/scalar.omg)

The isolated binding, zero-omission and authored-order programs each emitted
Alpha tape that ran to exit 42 on the seed. The order control evaluates two
mutating calls in reverse declaration order and checks both saved values, the
omitted zero and the final counter. [Bindings](../../../tests/bootstrap/conformance/omega/values/payload_bindings.omg),
[omission](../../../tests/bootstrap/conformance/omega/values/payload_omission.omg)
and [initializer order](../../../tests/bootstrap/conformance/omega/values/payload_field_order.omg)

### Nested expression call controls

`omega build --build-dir build/compiler-cases tests/bootstrap/independent/cases/compiler_cases/cli/build.omg && ./build/compiler-cases/omega-program tests/fixtures/bootstrap/compiler_cases/nested_calls CONSTRUCTOR NEW_DIRECTORY`
runs a supplied source-built Epsilon constructor on closed-source-set requests.
The positive cases execute the emitted tapes on the audited Alpha seed; twins
exercise signatures, lexical visibility, runtime capture, entry requirements,
blocking and trapping ceilings, and mixed ordinary/terminal cycles. The test
retains exact requests and observations. This does not claim that a development
source model alone establishes the closed-set construction route.

### Per-item streaming syntax tables and `?` operational modality

Multi-unit parsing and compilation no longer force every file into a single
pooled 16,384-slot syntax arena. `OmegaParser::parse_unit_streaming` and
`OmegaParser::parse_set_streaming` flush completed top-level items into
accumulated totals and reset the syntax arenas before the next root, while
single-unit `parse_view` preserves its existing pooled `ResourceFailure`
diagnostics.

Construction can retain 65,536 expressions and 32,768 path members in one
Product file. Only that file uses the extra rows. General expression IDs
index the checked value, place, slice, index and scratch tables. Calls,
casts, indexes and other individual forms keep their own 16,384-row bounds.
Loading the Alpha request handler on `8c7e65387b4` needed expression
32,769 at line 14,958 of `publication/canonical_publish.omg`. Expression
cells start at 98,304, after the parameter, local and argument regions.
The [hosted CLI measurement](../../../wiki/development/bootstrap/macos-arm64.md#hosted-product-file-sizes)
explains why the two general tables need more room.

`OmegaScalarCompiler::prepare_construction` now retains memberless
`boundary trait` services and `reaches`, `blocks?`, `blocks false`, and
`terminates?` clauses in per-file tables (`construction.active == 1`), storing
resolved service identities per machine and nested machine across per-file
syntax resets. Each authored ceiling is checked against direct boundary operations
and reach propagated along incoming calls and transfers. When a single unit exceeds a per-file limit,
`prepare_construction` streams it to surface lexical or syntax errors and
reports `Incomplete` at the first unsupported construct instead of falling back
into a false pooled `PathMembers` overflow. The parser also accepts `blocks?`
on machine and nested-machine headers and call-site `blocks?` / `suspends?`
acknowledgements (including `blocks? |alias|::member(...)`).

`omega build tests/bootstrap/independent/product/streaming_parse/cli/build.omg` (running the built binary with `EVALUATOR`) verifies
streaming parsing on bundled product files (`never.omg`, `codec.omg`), the
preserved single-unit `PathMembers` 16,384/16,385 boundary, and per-file
multi-unit compilation of `boundary trait` / `reaches` / `blocks?` /
`terminates?` / `blocks? |h|::w()` with positive and negative twins on a
seed-built Alpha Epsilon evaluator.

A top-level `asm machine` in the bootstrap subset has a straight-line body
ending in `ret;`. Callers pass inputs and mutable destinations as ordinary
arguments. The parser retains each mnemonic and its operands in source order.
The checker selects the instruction contract before assigning a destination.
An unknown mnemonic reports incomplete coverage. A modeled instruction with
the wrong arity, lane shape or destination reports a source error. An anonymous
assembly statement or a missing return is a syntax error.

The hosted CLI uses `vpcmpeqb` for sixteen byte comparisons and `vpmovmskb`
to pack their high bits into a `u32`. The compiler also lowers `vpaddb` as
sixteen wrapping byte additions. Alpha computes the result into temporary
storage so either input can alias the output. All three use the same
destination checks as source assignment. The [packed-byte test suite](../../../tests/fixtures/bootstrap/compiler_cases/packed_bytes)
executes the emitted tapes and checks operand refusals.

### Top-level scalar constants and `Console` / `ProcessExit` entry lowering

The bootstrap Omega compiler now parses, validates, evaluates, and lowers
top-level `[public] const NAME: Type = expr;` declarations across both
single-unit and per-file multi-unit builds (`construction.active == 1`). It
supports scalar carriers (`bool8`, `u8`, `u32`, `i32` including `-2147483648`
and `-0`, and full 64-bit `u64` literals), constant-to-constant references
across module and package boundaries, checked arithmetic (`+`, `-`, `*` with
overflow/underflow rejection), unsigned division and remainder, and
boolean operators (`!`, `&&`, `||`). It
uses evaluated constants in expressions, fixed-array lengths (`[Element; CAPACITY]` and
`[Element; |alias|::CAPACITY]`), data field bounds, machine `requires` bounds, and
`transition` guards while respecting local/parameter shadowing, visibility,
collision, and cycle checks. A record or sum can own a scalar constant in
its declaring file. `Size::VALUE` and `Cost::VALUE` have distinct declaration
identities. `|sizes|::Size::VALUE` checks the visibility of both the carrier
and the constant. A sum case and a constant cannot share a member name on
the same carrier. Aggregate-valued initializers still report `Incomplete`.
[Scoped constant coverage](../../../tests/fixtures/bootstrap/compiler_cases/attached_constants)

When constant evaluation reaches an unsupported call, string, array literal
or named path in a scalar initializer, it reports the original expression
in the declaring file. A form without a more precise site uses the current
constant declaration. Evaluating an imported dependency temporarily changes
that fallback. Returning restores the caller's site and preserves any failure
already recorded by the dependency.
[Constant diagnostics](../../../tests/fixtures/bootstrap/compiler_cases/constant_diagnostics)

[Unsigned constant division](../../../tests/fixtures/bootstrap/compiler_cases/unsigned_constant_division/cases.tsv)
checks both operands at the declared width and rejects a zero divisor.
The quotient and remainder use both 32-bit halves through all 64 steps,
including when the divisor exceeds the signed range. In a `const` declaration,
only a typed operand can select truncating division. A wholly anonymous
quotient must divide evenly in this subset. Fractional intermediates return
`Incomplete`. An anonymous remainder has no integer operator and rejects.
The same evaluator handles array capacities and imported constants.

[Unsigned word constants](../../../tests/fixtures/bootstrap/compiler_cases/unsigned_constant_words/cases.tsv)
exercise the interpreter's finite floating-point limits and the mask
expressions used by PE imports and Psi wire headers. Addition, subtraction
and multiplication check both words and the result width. A typed operand
selects the width for bitwise AND, OR and XOR. The shifted value must have
its own width. Literal, named and cast counts are checked in their own
carriers before testing the full count against that width. Exact left
shifts also require the result to fit. Signed shifts, policy changes and
general count expressions remain outside this subset.

For runtime unsigned division by a known positive constant, the checker
can divide the numerator's upper bound by the same constant. This works
across both 32-bit halves and leaves a variable divisor conservative.
For example, dividing a u64 by 4294967296 leaves at most 4294967295,
so adding 4294967296 is safe.
[Wide divisor checks](../../../tests/fixtures/bootstrap/compiler_cases/wide_divisor_bounds/cases.tsv)
cover exact ceilings and sums one past the limit.

For standalone process entry lowering,
`resolution/services/services.epsilon`, `resolution/services/providers.epsilon`, `packages/build/build.epsilon`,
`packages/units.epsilon`, and `scalar_compilation.epsilon` now:
- accept the crash-free and terminating defaults on `ProcessExit`
  declarations and providers and allow optional `terminates?` on trait/boundary
  requirement headers, `"blocks"` after `requires` expressions, and proper
  nested-state header dispatch (`resume_machine_header()`) after parameterized
  nested machine headers;
- recognize `StandardInput`, `StandardOutput`, `ProcessExit`, and `Console`
  (`read_byte() -> ByteRead` validating exact `Eof`/`Byte(i32)`/`Error` layout,
  `write_byte(byte: i32)`, and sibling members) in both pooled and per-file
  modes (including uninhabited `Never` records. Per-file indexing checks root
  kinds locally and exposes program-wide signatures while keeping each
  root table and its count local to the loaded file);
- lower `Console::read_byte()` to Alpha opcode 17 (`read`) constructing
  `ByteRead` in an allocated expression cell and `Console::write_byte(byte)` to
  Alpha opcode 18 (`write`), enforcing `blocks?` acknowledgement, blocking
  propagation, transitive `reaches StandardInput` / `reaches StandardOutput` /
  `reaches ProcessExit`, and Build-owned provider selection (refusing ambient
  I/O or exit power when uninstalled);
- resolve the nineteen ordinary Build target values for provider selection.
  Alpha, ten native targets (including `ios_arm64` and `ios_arm64_simulator`),
  and five WebAssembly targets have `ProgramEntry` slots. Entries and providers are distinct per target.
  Each executed binding retains the resolved machine declaration in its
  target's slot. The request must match both its file and its name. Only
  an executed Alpha choice supplies the standalone process.
- check closed Product provider selections against the named implementation.
  Each unconstrained type argument must select the same scalar or the same
  concrete data declaration in both files. Value arguments, open providers,
  and scoped test specializations remain unsupported. A checked selection
  alone does not specialize generic member bodies.
  An embedding can call `Main::plan_deployment(deployment, roots, target)`
  with the same exact v2 frame and roots and one concrete target ordinal
  from `build_target`. It returns the root declaration span after replaying
  the package graph. A plan stops before Product admission, provider
  execution, optimization or tape publication. The guest input cannot
  choose the purpose or target. The construction entry always selects Alpha.
  The [entry test](../../../tests/bootstrap/independent/hosted/build_rows/build_target_rows.epsilon)
  binds two identically named machines from different files and repeats the
  Build without Alpha. The [hosted observer](../../../tests/bootstrap/independent/hosted/hosted_requests.epsilon)
  checks the six hosted entries against the captured CLI request.
  For the five WebAssembly targets, `Build::bind_native` accepts an inferred
  `ForeignBinding::DllImport` literal containing a `DllImport::WasmImport`
  from the core `process/external_binding.omg` file. Both `module` and
  `name` must be nonempty, NUL-free UTF-8 string literals after escape
  decoding. The same import cannot bind a desktop, UEFI or Alpha target.
  This checks an inert Build selection. It supplies no import to Alpha
  and does not support WebAssembly exports or computed coordinates.
- check a named `FunctionFieldBinding` in a ground Build helper. The
  `parameter` selector must identify a readable borrow in the bound
  requirement. The `field` selector must name a plain `address` field of
  that record or of a record stored by a family such as `CLayout<T>`.
  The family must alias core `LayoutStorage<T, Policy<T>>` and the named
  implementation must select core `Layout<T>` for its own type parameter.
  The formal can borrow the application directly or via a ground alias.
  Resolution uses the declaring file of each reference. Only earlier
  immutable locals of this helper may supply a named locator. The Alpha
  constructor checks these inert descriptions even in uncalled helpers.
  It does not implement foreign dispatch, compute a physical offset,
  execute a calling plan or confer access to a table.
