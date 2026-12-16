# Source-to-Terminal pipeline

Psi compiles source through eight numbered stages, from lexing to publication.
Lexing, parsing, resolution, typing, typed preparation and lowering each have a
Cargo entry point. The [source driver](../driver/driver.rs) runs the resolution
and typing loop for deferred bodies.

## Follow the compilation route

| Operation | Input and output |
| --- | --- |
| [Lex and parse one file](../driver/parse_source_batch/parse_source_batch.rs) | The [lexer](00_ingest/00_source-files-to-tokens/src/lexer.rs) emits tokens; the [parser](00_ingest/01_tokens-to-syntax-trees/src/parser.rs) consumes them and returns a syntax page before the worker reuses scratch memory. |
| [Resolve names](00_ingest/02_syntax-trees-to-symbol-resolved-trees/resolve.rs) | Syntax pages become source-owned [resolved trees](../representations/symbol-resolved-trees/symbol_resolved_trees.rs). |
| [Type declarations and bodies](01_analyze/03_symbol-resolved-trees-to-typed-trees/src/lowerer/lowerer.rs) | Resolved trees become [typed source](../representations/typed-trees/typed_trees.rs). |
| [Prepare typed source](01_analyze/04_typed-trees-to-prepared-typed-trees/src/preparation.rs) | After [compile-time evaluation](../compile_time_invocations/compile_time_invocations.rs), ordered passes produce prepared trees for stage 05. |
| [Lower to Terminal](02_lower/05_prepared-typed-trees-to-lowered-program/src/compilation/compilation.rs) | Typed source becomes the [complete checker input](../representations/lowered-program/lowered_program.rs), including demanded generic bodies and proof records. |
| [Check the program](03_check/06_lowered-program-to-checked-program/src/verdict/verdict.rs) | The checker verifies the lowered input and produces its verdict and proof records. The [accepted-source factory](03_check/07_checked-program-to-psi/src/production/accepted.rs) binds that verdict to its source. |
| [Close logical provider demand](03_check/07_checked-program-to-psi/src/provider_supply/provider_supply.rs) | Records reached requirements and selected checked bodies for requested roots. [The source compiler](../source_to_psi.rs) binds those choices to the published artifact and deployment for [native admission](../../psi-to-code/driver/inputs/published_application.rs). |

The [Product driver](../driver/compile_product/compile_product.rs) drives the
numbered stages. Its [constant evaluation](../compile_time_invocations/constants/constants.rs)
and [call evaluation](../compile_time_invocations/calls/calls.rs) answer
preparation requests and return results to the waiting stage.

Psi 03 is typing. The notes below document these stages and their contracts.
Fixture names starting with `pass/` or `fail/` without a `tests/fixtures/`
prefix refer to the
[former corpus](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/README.md#the-former-corpus).

## Lexing and parsing

A value-position `match` (including a tail expression at the end of a machine)
keeps its subject and ordered source-linked arms through every source
representation; it is not shorthand for `transition`. For scalar expressions,
the compiler evaluates the subject once, checks patterns in order, and passes
only the selected arm's value outward. Source replay checks exact arms and
exhaustiveness separately and cannot treat the last arm as an implicit default.

The [dispatch contract](../../../../../wiki/spec/language/patterns.md) is
broader than current lowering. Wildcards and full Boolean value sets satisfy
exhaustiveness. Runtime scalar lowering currently supports Boolean and integer
subjects, Boolean/integer/float results, and f32/f64 subjects via retained
floating comparisons; anonymous-only numeric subjects get no invented default
width. Structural, domain and payload patterns remain unsupported. Conditional
joins can select whole immutable plain-affine locals alongside fresh
scalar-case or record constructors; fresh record children may contain nested
dispatches without consuming outer candidates, while exact edge transfers and
residual cleanup remain required. The former
`pass/expressions/owned_match_record_values` fixture checked independent
Terminal replay and native payload observations.

Source checking accepts fresh plain-owned constructors (including nested
records, sums and arrays) on result paths when every child is fresh or
unrestricted; loans, linear contents, nominal cleanup and owned call results
still lack an ownership join. An explicitly initialized affine local keeps one
whole ownership timeline regardless of initializer shape or mutability, and
selecting it does not make the result copyable (checked by
`pass/expressions/match_fresh_owned`; `fail/expressions/match_result_double_move`
rejected a second move). Checked constructors do not imply native aggregate
result transport. Checking still validates every arm's type, including
unreachable arms. Comparison facts stay scoped to the selected branch, expire
on writes to their inputs, and never escape the join. The interpreter forwards
an existing destination only into the selected arm, preserving anonymous
numeric conversion without arithmetic desugaring.

Declared storage, parameter, return, typed-peer and exact-cast destinations
propagate into result arms and array elements. Each anonymous arm keeps exact
intermediates until its own integral, in-range conversion; even unreachable
fractional results fail. Width permission follows result edges—never subjects
or patterns—and independent call or constructor destinations keep separate
ownership. One shared numeric destination collector drives width acceptance and
fractional-origin warnings for both ordinary arithmetic and Match results. A
typed arm fixes the result type before an outer cast; otherwise a numeric
result must be proven anonymous to inherit the cast destination. The shared
result-type query reads declarations, nested Match joins and builtin signatures
after resolving selected meanings. Comparisons return Booleans, and shifts keep
their left operand's type. Typing retains policy-only builtin references so
computed arithmetic keeps Wrapping/Saturating/Trapping without inheriting input
range predicates or relying on incidental result annotations. Cast policies
stay attached until explicit erasure, and incompatible Match arm policies fail
before any outer cast. A typed Match arm sets the target type for its anonymous
peers even without an outer destination. Policy casts wrap their exact target
predicates in the type table. Numeric Match joins keep a shared exact reference
or widen ranges to a common type and policy; they never export one arm's
predicate as true for another arm. Unknown results enter this numeric path only
when genuinely anonymous numeric. Direct operators supply their declared builtin
type/policy result (even when concrete and independent of generic operand
binders); range analysis treats them as calls with that result type rather than
builtin token arithmetic, while children still check their own arithmetic
requirements. Semantic-domain, predicate-bearing and selected trait results
needing instantiated references remain unresolved; declaration-local result
subjects cannot become caller facts.

Semantic qualification casts keep a result-type handle over the exact authored
target. Ordinary domain normalization supplies aliases, indexed identities,
predicates and routes, while the cast proves membership independently. Match
joins compatible normalized domain results rather than collapsing distinct
domains to one bare type; an outer erasing cast cannot fix mismatched arms, so
erasure must be explicit per arm. Static unrouted scalar domains add no
ownership join, while routed origins, borrowed results and transfers from
existing owners keep separate checks. Raw dependent range predicates are never
merged by printed spelling.

The former `pass/expressions/match_domain_results` fixture checked same-domain
selection, while `fail/expressions/match_mixed_result_domains` rejected joining
kilometres with miles before an outer bare-type cast. Predicate- and route-free
scalar casts retain explicit `Qualification` nodes with their exact operands
and normalized result types. Source replay verifies the authored selection,
unique checked membership use, declaration requirements, alias expansion and
canonical indices; a raw payload node cannot replace the cast. Terminal
declarations keep the full scalar type: canonical domain sets are shared across
the reachable call closure, explicit qualification binds a fresh successor value
with no runtime tag or operation, and every edge, call and result preserves
that type. `psi inspect` published that fixture, and `value_dispatch` replays
both selections from canonical bytes. Explicit same-type erasure uses the same
node and a strict subset qualification edge (including bare destinations); its
authored cast must survive source replay even if a later cast restores the tags,
and raw payload reconstruction cannot silently drop it. Qualified scalar calls
and Match results keep exact membership grants for compatible formals, including
closed indices. Predicate/routed proof and erasure, plus structural
qualification transport, remain separate requirements rather than bare-type
fallbacks.

The former `pass/expressions/explicit_scalar_tag_erasure` fixture published an
erased qualified Match/call result and recorded its host build result. No
runtime tag is added: ordinary jumps pass fresh values, and Boolean pattern
equality reuses existing comparison and branch logic.

`omega --check tests/fixtures/pass/expressions/declared_operator_match_result/main.omg`
checks a wider declared operator result joined with an anonymous numeric arm.
It uses the legacy signature-plus-satisfier form rather than direct supply:
[declaration-owned machine bodies](../../../../../wiki/spec/language/expressions.md#executable-supply)
are now specified, with parser/corpus migration and executable association
tracked under `OPERATOR-MACHINE-SUPPLY` in `TASKS.md`. Rewrite that fixture to
a test-owned operator family instead of keeping its unauthorized primitive
extension. Scalar computation and source replay must preserve the exact body
association; satisfaction alone cannot select it.

Before asserted predicates become result facts, every executing cast must prove
its asserted ranges from the live source environment. The arithmetic validator
checks that requirement, and the expression scanner tracks reachability for
nested casts. Policy qualification cannot repair initial membership, and bounds
of composed operations describe each node's wrapped or saturated output, not an
unbounded mathematical intermediate. Float membership requires same-format
finite non-NaN source and bound facts; unsupported cases fail proof checking.
Matching full-width suffixed integer leaves keep their own type through the
same consumer-edge ownership, including bitwise complement.

The former `pass/expressions/anonymous_numeric_match_subject` fixture tested a
Match whose subject and tested patterns are exact anonymous numbers. Checking
and source replay recompute first-match selection with the exact-number
evaluator so only the chosen arm lowers to code, without inventing a fixed-width
subject or runtime rational type. Even a leading wildcard cannot drop a call,
typed value or undefined subject; all-arm typing, coverage and destination
checks stay separate from selective execution.

The former `pass/expressions/match_float_results` fixture tested f32 result
selection in calls. Match passes f32/f64 results through the same typed
continuation as other scalars, preserving format and bit payload without
arithmetic, conversion or comparison. Boolean/integer subjects and exact
anonymous selection work here, while floating subjects share `IeeeFloatCompare`
(evaluating the subject once and each reached pattern once, preserving NaN and
signed zero across Terminal, interpreter and native replay). The former
`pass/expressions/match_float_interpretation` and
`pass/expressions/match_float_subjects` fixtures tested named, call, indexed,
projected and computed float subjects in both formats (recoverable from the
former corpus). A float result does not permit integer equality on a float
subject, and domain-qualified float subjects still lack pattern syntax for
their constraints.

The [lexer](00_ingest/00_source-files-to-tokens/src/lexer.rs) reads loaded source records
and preserves each token's source ID and byte span. Numeric metadata and decoded
literal bytes record spelling only, not typed values or proof facts. The lexer
accepts only explicit whitespace, ASCII identifiers and byte escapes without
querying host Unicode tables; literal decoding copies source bytes and expands
fixed escapes without choosing a host Unicode encoding. The Rust lexer has its
own behavior tests, and the product lexer needs no mirrored token serialization
format.

The [parser](00_ingest/01_tokens-to-syntax-trees/src/parser.rs) builds syntax roots and
arena tables. Its main loop calls
[declarations/items.rs](00_ingest/01_tokens-to-syntax-trees/src/declarations/items.rs) to
dispatch across grammar domains, preserving spelling, spans and literal
structure for later stages to resolve symbols, types, effects and proofs.

Follow [the parser map](00_ingest/01_tokens-to-syntax-trees/README.md) from there into
declarations, expressions, types, parameters, contracts, machine bodies,
transitions and statements. Expression parsing runs an explicit frame loop,
with [operators](00_ingest/01_tokens-to-syntax-trees/src/expressions/operators.rs) owning
precedence and operator rules. Nested expressions, groups, arguments and
aggregates use explicit frames, though type references and some grammar
crossings still recurse, so parsing is not fully stackless.

`src/lib.rs` is the library entry and coordinator. Subdirectories under `src/`
hold implementations directly with no wrapper grammar facade; behavior tests
live under `tests/` and timing harnesses under `benchmarks/`.

Keep every clause as written separately from its normalized meaning: empty
`reaches` differs from omitted `reaches`, and every `suspends` or `blocks`
keyword keeps its span on machines and structural signatures. Synthesized or
omitted clauses never get synthetic source spans. Requirement applications keep
their authored lifetime, type, const and machine arguments, and contracts and
math bundles retain logical source structure rather than selecting a proof
producer or runtime aggregate early.

Anonymous `%` expressions stay trees for later well-formedness checks rather
than folding into integer literals. Explicit crashes remain distinct from
ordinary terminal transitions. Retired syntax produces a diagnostic instead of
parsing into a compatibility tree; parser diagnostics must match the current
spec.

## Value-generic staging

The [value-binder contract](../../../../../wiki/spec/language/generics.md#value-binders-and-const-requirements)
distinguishes `Count: u32` (may be runtime) from static `const Count: u32`.
Machine signatures already separate binder kinds, substitute runtime subjects,
and lower operands with checked representation and ownership
(`monomorphization::runtime_value_bindings`). Reject runtime subjects in const
positions; failed constant evaluation never falls back to a guessed value or
runtime code.

Runtime proof values are not canonical static index bytes. Scope and name
resolution, parameter modes, contract dependencies and result identity survive
Terminal and artifact replay. Contract support, domain-qualification support
and layout-affecting uses still reject and stay under `RUNTIME-VALUE-GENERICS`
on the [execution board](../../../../../TASKS.md).

The [structural type-equation rules](../../../../../wiki/spec/language/generics.md#structural-type-equations-and-inference)
infer only from exact type/domain applications and their explicit arguments.
Matching a declared domain application can determine its index, whereas proving
a scalar bound cannot invent a generic capacity or fill in a missing domain
argument. Explicit arguments stay fixed, and ordinary compatibility, type,
const and predicate checks still apply. Contracts and guards keep ordinary
implicit proof facts without creating new type structure.

The current compiler and `declared_range_endpoint_inference` fixtures still use
scalar range annotations and range-shell inference pending migration under
`CANONICALIZE-SCALAR-RANGE-CONTRACTS` on the [board](../../../../../TASKS.md).
That code does not implement structural inference, and its passing tests do not
validate the replacement syntax.

Local scalar calls without an outer result-operation owner still enter the
shared computation plan even when their arguments are pure; operand purity
never skips state-local sequencing. Whole record copies use the existing owned
block edge (unrestricted payloads copy backing; affine payloads move). Bounded
field reads recover the declared interval on the fresh scalar result without
needing equality with the constructor's initializer; field bounds stay proof
integers until intersected with the signed or unsigned integer type. Nested
forwarding preserves each declaration-local enclosing field and final scalar
field across canonical bytes, proof equations and original record backing,
covering same-typed siblings, deeper integer/Boolean reads and affine moves.
Native bounded field reads emit `ScalarStructuralField` with the root, full
path and final field ID rather than projected `PrimitiveScalarRead`; the
verified constructor and declared interval justify the fresh value while the
physical load uses the exact integer type without dropping bounded identity.
Bounded field stores still need their own invariant-establishment proof.

Fresh record locals join the scalar graph's ordered statement effects: field
computations finish in source order, and nested guards or selected arguments
see the completed root before affine cleanup. Whole-place copies and moves join
through owned block arguments and fresh homes, with nested affine children
transferring directly into the parent record. Shared origin reduction preserves
a common moved-child origin while distinct child origins establish a new parent
origin. The selected exit rebinds only final live local owners in declaration
order before reverse-order disposal, avoiding per-move survivor remapping.
`owned_scalar_graphs/record_moves.rs` tests move chains, field reads, distinct
child origins, affine formals beside locals, resumptions and malformed
receipt/cleanup rejection over canonical Terminal bytes.
`owned_scalar_graphs/record_stores.rs` runs local scalar-field stores through
the same sequence (nested destinations, RHS calls, independent copies, moved
homes and captured scalars) using the current home and
`StructuralScalarFieldStore` without adding a reference type or wire op. Plain
`let` allows member writes under existing rules; `mutable` gates whole-local
rebinding. Bounded leaf stores still need reconstructed invariant checks,
native owned/local field stores remain unsupported, parameter-origin moves into
locals still need a formal/local ownership join, and cyclic record construction
stays rejected until repeated initialization and per-iteration ownership are
closed. Connect these shared operations instead of adding generic-only
fallbacks.

Closed builtin typed arithmetic shares its value query with immutable integer
analysis and fixed-width kernels, preserving type checks and integer
division/remainder. Exact constant points survive full-width unsigned
intermediates independently of signed compatibility intervals; every operand
must fit and every typed operation must stay in range before later
cancellation. Integer results decode with the callee's declared signedness
before literal creation or proof-integer normalization. Const data arguments
and array lengths keep their own fit and layout checks. These numeric rules
stay independent of the removed scalar annotation syntax.

`STRUCTURAL-GENERIC-MATCHING` tracks exact type/domain application decomposition
across source, type identity, checking, evaluation and artifact consumers. Keep
rejecting unsupported forms until representation and proof support are complete.

`FINITE-GENERIC-DISPATCH` implements the
[explicit family contract](../../../../../wiki/spec/language/generics.md#finite-specialization-boundary)
and [runtime callable rows](../../../../../wiki/spec/terminal-psi/dynamic_dispatch.md#finite-generic-method-families).
The legacy implementation pending
[machine values and some migration](../../../../../wiki/drafts/designs/machine_values_some.md)
used instantiated slots for runtime selection. Finite-family selector calls
currently keep their requirement target and decline, so tuple expansion,
runtime family selection and indexed result ownership remain unimplemented.
Explicit source disjunctions—not integer ranges or current callers—define the
family roster. Keep const rejection, target coverage and table completeness;
general reflection, implicit boxing and runtime-sized inline storage are out of
scope.

## Resolution and closed-instance normalization

A `module` path creates namespace symbols without shifting the root's ordered
declaration slots. Semantic paths include the namespace while physical member
ownership and exact package origin stay separate. Cross-file imports link
logical paths to exact loaded sources. Certified package aliases can qualify
public declarations in other loaded sources of the same direct dependency, with
each import validating its own source; aliases never rename nominal identities
or grant transitive access. Parsing keeps static `::` calls distinct from
value-member `.` calls.

Record and case constructors keep their full static name and field evaluation
order in syntax. Resolution selects either a `Data` declaration or an actual
`Variant` child of the chosen owner and rejects competing matches—path length
never decides constructor kind. Lookup separates ambiguity from absence,
checking case eligibility before precedence; rejection errors name competing
declarations and keep the source's import context. Resolved constructors store
the type, case and field symbols plus the full constructor and case identifier
spans. The same source-aware lookup serves structural indices so equal
canonical values preserve each occurrence without bypassing package visibility
or direct-dependency rules, following the
[construction contract](../../../../../wiki/spec/language/data_and_literals.md#construction-and-case-identity)
in ordinary namespace resolution rather than a separate constructor scope.

Payload-free qualified case values (including package-qualified paths) normalize
to the same resolved constructor after lexical value bindings are checked.
Scoped fields, named states and conformance binders also claim the path head
first; a failed suffix cannot fall back to a module case. Normalized cases keep
the original occurrence and case owner and undergo normal common-field,
default, payload and opaque-construction checks, while case membership keeps
its own declaration role. The former `pass/modules/package_bare_cases` fixture
tested package use, and `module_machine_indices::qualified_case_values` tests
lexical precedence, ambiguity, access rules and construction checks. Closed
generic sum paths keep the authored base-type and case spans while selecting
the specialized owner, proving a membership test is not payload construction
(checked by `pass/generics/closed_sum_case_membership`). Proof-position case
membership uses the same route (tested on the bundled optional type's zero
theorem in `pass/collections/std_option_surface`).

Nominal data references, scalar free-machine calls and literal constants in
bodies have namespace coverage. Scalar constants support qualified Terminal
selection and standalone execution; nominal aggregate body uses have
checked-source coverage. Constant substitution uses module/package selection
after lexical lookup and preserves the selected declaration at the use site.
The rest of the [module/name contract](../../../../../wiki/spec/language/modules.md)
follows the same rule for indexed domain constraints, operator homes and
qualified case membership in domain proof facts. Computed constants in root and
nested modules keep their authored initializer for the same checked evaluation.

Closed integer- and Boolean-indexed constraints on scalar constants replay
nested declared domain memberships in each fact author's import context.
Forwarded indices keep their caller parameter list through type and range
checking rather than becoming rebindable anonymous integers, and Booleans never
turn into 0/1 integers. Unused private declarations owe the same domain proofs
as public ones regardless of public value encoding.
`module_machine_indices::indexed_domains` tests source-free Terminal execution
plus false, mismatched, private, file-local, transitive, ambiguous-import and
cyclic negative controls.

Scalar constants also accept type-polymorphic marker domains and closed
type-independent predicates, checking the full index tuple even when unused.
Declared integer fact operands keep their type across arithmetic and nested
membership: comparisons cannot mask earlier Exact overflow or borrow the
subject's width. Anonymous peers convert to that type, while authored operators
still require ordinary typed selection. Generic `self` and type-property bounds
are unavailable to this early evaluator. Scalar aliases check every constituent
via the same source-owned membership replay; nested aliases keep Boolean truth,
rejections name the failing domain, and the original alias stays intact for
typed expansion and identity normalization. The recursion guard keys on
declaration source ownership as well as logical name so matching paths in
different packages do not trigger false cycles. Predicates alone never prove
routed authority. Generic type-alias heads bind in the author's parameter list
before early module validation, and repeated preparation keeps the selected
declaration address rather than reinterpreting it as a type binder. Typed alias
validation applies each constituent family to the alias's subject in its exact
binder scope without equating unrelated same-named types; alias-owned bounds
and indices stay gated until application evidence survives expansion, and
compiler-owned alias atoms still need typed proof records.

Trait-default preparation keeps the source map and import bindings during
rechecks so later passes cannot merge equal logical domain paths from distinct
packages. Shared symbol selection distinguishes a generic family's type
qualifier from a foreign module qualifier. Validation groups repeated
normalized domain names within their declaring module and checked package:
different owners may supply different predicates while capacity specializations
within one owner must match. Distinct owners must keep distinct semantic IDs
because qualification implication uses ID equality; managed domains key on
package commitment, build/product scope and logical path. Early indexed-family
preparation keeps the selected declaration instead of re-parsing a rendered
path, and qualification casts share annotation selection and carry that symbol
into their result type. Same-path ordinary and indexed domains from separate
packages keep distinct catalog IDs and execute source-free in
`module_machine_indices::indexed_domains`, while mutable recasts reject
swapping their requirements. Unmanaged sources lack portable package
commitments, so cross-owner name collisions stay rejected—host paths and load
order are not identities.

Generic data fields written `Element in Element::Domain` select an exposed
type-polymorphic family in the template author's scope before substituting `Element`.
Normalization keeps the authored occurrence and an address verified by ordinary
lookup, preserving the certified dependency prefix on colliding logical paths.
Closed scalar constant-record projections reach source-free Terminal with
qualified fields, and array specialization preserves the qualified type
structurally. Constructor membership, private/file-local visibility, lexical
shadowing and package collision checks stay independent. Runtime record locals
still need structural lowering, and non-Exact arithmetic-policy projections
reject until scalar production and source replay carry that policy together.
Retired source-checker tests do not count as coverage. Scalar result
annotations must be proved by the producing body: normal exits prove machine
and result requirements, closed indices keep declaration binders, and routed
qualifications need approved origin on the lowered form.

Computed Boolean indices use the typed index probe. For predicate-constrained
and module-qualified applications, family discovery must keep exact source
selection and never check a placeholder `false` as the constrained
declaration's index. Computed module constants must evaluate before dependent
declarations read their Boolean value; untyped fact folding cannot replace this
route because it drops authored operand widths and selected operation
ownership.
`module_machine_indices::indexed_domains::computed_boolean_domain_indices_reach_source_free_terminal`
and `..._do_not_publish_placeholder_membership` test this through source-free
Terminal, while false chained predicates, foreign private lookups, mixed types
and missing unary ownership reject.

Module-owned constants with foreign nominal or closed generic value types keep
separate declaration, type and initializer owners, and name expressions keep
full spans even inside aggregate initializers. Closed constructors join the
constant's template/argument tuple before body substitution using the same
destination normalization as local construction. Declaration finalization
checks nominal constructor identity even for unused private constants; public
or index encoding eligibility is checked separately.
`module_machine_indices::constant_attachments` tests scalar field reads through
checked compilation and source-free Terminal execution (nested generic records,
private initializer imports, same-leaf competitors, and rejections for wrong
types, private API exposure, sibling imports and transitive packages), without
establishing native aggregate result transport or generic type-scoped
`const Type::NAME`.

Trait defaults keep two owners: the synthesized implementation and its states
belong to the conforming package, while copied body operands keep the author's
lexical source context. Generated state names inherit implementation origin
instead of borrowing the foreign requirement's span, preserving private helper
access inside the default without exposing the consumer's private names.
`module_machine_indices::trait_defaults` tests ordinary, inherited and
specialized defaults through checked compilation and decoded Terminal
execution, including same-leaf competitors, local overrides and
private/file-local/direct-dependency rejections.

Executable case membership and bare case values resolve the full module/package
base-type path before recording the data and case symbols. Local bindings still
shadow value paths; dependency aliases are neither runtime values nor extra
symbol parents. Authored selection keeps the full path span, and the checked
interpreter consumes those symbols directly rather than re-looking up by
display name. Membership checks the subject's nominal owner and never falls
back to ordinary equality on same-named values.
`module_machine_indices::qualified_cases` covers checked evaluation, payload
cases, local and projected borrows, private/direct-dependency rules and
competing same-leaf owners. Ambiguous case selection reports both declarations
and the importer's visibility. Declared domains and eligible cases share one
ambiguity-preserving lookup so neither unique nor ambiguous domains can hide
competing cases. A module-owned domain's type-qualified spelling
(`u64::Distance` for `units::u64::Distance`) resolves via the shared table
rule: narrow imports of the declaration or broad imports of its module expose
it to constraints, casts, membership and proof facts, requiring the authored
type to select the attached type; contested spellings keep the pooled error
rather than picking one. Other module-owned declared domain forms remain
limited, though header-level tests verify the shared namespace independently.
The former `pass/modules/qualified_case_membership` fixture tested the
four-source package case, and `case_membership` controls check common-field tag
observation plus required owner and case occurrences. This does not yet support
native Boolean membership on a freshly constructed case: the checked sequence
still needs intermediate case construction and structural membership
observation (see `STATE-LOCAL-VALUE-FRONTIER` on the
[execution board](../../../../../TASKS.md); returning a constructed case or
using consuming dispatch does not satisfy it).

Later source extensions reuse the selected declaration's detached resolved
initializer, keeping constructor selection in the declaring source and
deep-copying aggregate children at each use without re-reading base source (see
the [generated-source continuation](01_analyze/03_symbol-resolved-trees-to-typed-trees/README.md)).

Closed record and sum applications select their exact module-owned template and
full argument tuple. Nominal arguments keep declaration identity across nested
applications and arrays, and repeated qualifications or narrow imports of one
declaration share one instance. Each use keeps its own access check, and typed
lowering verifies the application against the generated type's origin;
same-leaf templates and arguments in different modules stay distinct.
Constructors rejoin the same template and argument tuple across copied nested
applications and common/payload fields; materialized declaration handles hold
the instance link while generated names are display metadata. Statement walks
track parameters and earlier locals before relabeling constructors, bare paths
keep constant-prefix precedence, static `::` paths never project through
runtime bindings, and value projections remain `.` expressions. The former
`pass/modules/closed_sum_constructors` fixture and
`package_compilation_inputs::module_generic_data` test these rules and reject
private or transitive access. Ordinary methods on closed templates keep the
template attachment when synthesized (even from another module), resolve the
closed receiver type before publishing inherited fields and states, and rejoin
static type/receiver and method state at call sites. Same-leaf methods cannot
borrow another type's fields, copied inherited fields keep their original
declaration origin, and method binders follow existing synthesis, borrowing and
per-use package rules. The former `pass/modules/closed_template_methods`
fixture and `package_compilation_inputs::module_template_methods` checked this
source boundary; native receiver storage and execution have separate checks.

Generated-source normalization borrows the retained resolved base for nominal
argument and domain lookup without synthesizing templates or expanding the flat
root-owned nominal boundary. Unsupported scoped constants, module-owned
specialized templates, traits, conformances, domains and operators still reject
before bare-name transforms. Closed data applications resolve named constant
indices through the shared source-aware resolver before folding (with loader
import bindings reaching evaluation probes), check the declared type, keep
declaration and initializer ownership per argument, and attach the canonical
value to the final symbol. Shared instances do not inherit a caller's
visibility, and equal values deduplicate without losing distinct selections.
Parenthesized structural literal arguments use the same encoder and preserve
authored expressions through atom replacement and copying; direct values have
no named-constant declaration and check index eligibility separately from
named-constant copy/cleanup rules.

Concrete data fields and payloads evaluate closed integer expressions in data
applications and root-owned domain families through a private typed probe,
checking exact primitive types, builtin operators and package selection before
fixed-width arithmetic and retaining one canonical result plus all constant and
operator occurrences. Nongeneric machine parameters, results, locals and casts
resolve named integer/Boolean indices and compound constant expressions in
lexical scope before calling the same probe. Boolean destinations also route
literals through the probe, with parsing preserving comparisons and logic
instead of folding them as integers; fixed-width integer comparisons can yield
Boolean indices, runtime bindings cannot act as constants, and public entry
signatures keep public visibility separately from body/internal uses. Root
scalar references also use resolved substitution so locals and explicit
receiver fields can shadow constant names. Named aggregate indices in those
machines also resolve lexical paths before legacy materialization (including
fixed-array destinations, so runtime-qualified roots never bind same-spelled
static aggregates); destination syntax selects value routing without bypassing
lexical lookup, and the prepass keeps declaration ownership without
materializing values (`pass/modules/fixed_array_machine_indices`;
`fail/modules/runtime_fixed_array_index` rejected runtime qualifiers).

Module-owned fixed-array constants with integer/Boolean literal leaves use the
same selector and structural encoder, validating extents and element types even
when private and unused without erasing explicit integer conversions
(`pass/modules/module_array_constant_indices`, including `settings::Sizes::SIZE`
and scalar `settings::Sizes::MAX`). Scoped constants bind an exact nongeneric
data type in their declaring module and keep its span for visibility checks:
relative attached names prefer the local module, narrow imports expose only the
selected leaf, and duplicate declarations, case collisions and runtime
qualifiers reject. Scoped numeric/Boolean literals also substitute into scalar
bodies and computed machine indices, validating unused private initializers.
Floating literals round directly to their declared format: public `f32`/`f64`
literals encode format, exact landed bits, declaration type and package owner
(preserving signed infinities and signed zeros while sharing encodings for
literals that round identically), and remain ineligible as generic/domain
indices or unused const binders (`pass/modules/public_float_constants`; package
review keeps the same encoding across serialization).

Call-free integer/Boolean initializers evaluate at build time, including leaves
of fixed-array, closed-record and case-payload literals
(`computed_constant_initializers` uses `[SIZE * 2, 3]` as an array index;
`computed_nominal_constants` reads computed record fields from source-free
Terminal). Aggregate identity is the canonical literal rebuilt from evaluated
leaves with exact constructor and field owners. Closed integer/Boolean machine
calls also evaluate in these leaves, and scalar `f32`/`f64` constants also
support nested helper calls and Boolean-selected results while keeping exact
bits (still ineligible as generic/domain indices). The
[initializer admission owner](../compile_time_invocations/constants/initializers.rs)
verifies crash freedom before execution and again on receiving replay. Closed
type- and const-generic helper calls use ordinary checked specialization
(including nested integer, Boolean and float calls); detached recipes keep the
authored target and static arguments, and replay validates that ownership
before specializing and evaluating a private probe—specialization commitments
never authorize swapping in another template instance
(`module_machine_indices::machine_initializers`). Provider applications,
aggregate-producing expressions, selected float ops, aggregate floats and
public NaN initializers still need evaluation and representation support.

Closed module-owned record/case constants (including nested records and fixed
arrays) use the structural encoder after resolving each type and constructor in
its own source, applying scalar-constant scope checks to module-local
nongeneric attachments. Receiving generic and domain arguments re-check the
exact nominal type before accepting canonical values—matching layouts or labels
do not grant identity—and fields encode in declaration order
(`module_machine_indices::nominal`; foreign-template attachments have
`constant_attachments` source-free coverage, while generic attachment heads
stay separate). Closed nominal literal constants also substitute into bodies
after resolving initializers in their declaring source, preserving constructor,
case and field selections across deep copies so same-named caller types cannot
hijack them; receiving locals, calls and results check exact nominal
declarations, and field owners set field checks and numeric conversion. Every
retained named constant (even unused private ones) requires a recursively
copyable type with no cleanup, including inactive case payloads and empty-array
element types; generic atom eligibility does not grant named-constant
permission (`pass/modules/nominal_constant_bodies`, `package_compilation_inputs`,
and `pass/constants/lexical_aggregate_values`). Running
`psi inspect --machine keep` on that nominal body fixture reported no
source-independent checked scalar control plan, which nominal aggregate
execution still needs.

Integer/Boolean array body references use the same selector and deep-copy
literal trees per use, checking declared dimensions and element identity
(including empty and nested-empty arrays). Literal scalar indexing preserves
element type, bounds and indexing meaning: the checked interpreter evaluates
the copy while Terminal production selects the literal leaf without creating
constant storage, and nested scalar projections execute from decoded bytes.
Integer/Boolean array literals and array-valued constant projections build
owned Terminal payloads (including nested/empty dimensions) on the ordinary
ordered-operation path alongside immutable locals, scalar stores and calls,
evaluating runtime scalar elements in index order across mutating calls and
short-circuit control while still requiring closed unselected siblings so
selection cannot drop effects (`selected_row`, `selected_empty_row`,
`computed_row`). Array call/transfer transport and native construction remain
separate dependencies, dynamic selectors/slicing/borrowed projections still
reject (typed-local copies already allow indexing), and nominal aggregate body
substitution stays separate (`module_machine_indices`).

Comparisons preserve operand types and use the shared typed integer order op,
requiring anonymous peers to convert cleanly. Boolean equality/inequality
composes constants and comparisons without losing authored selections; Boolean
`&&` and `||` evaluate only the selected right operand while validating both
(`pass/modules/boolean_logic_indices`, `pass/modules/literal_boolean_indices`).
Comparisons between two anonymous numbers use exact rationals without picking
an integer or float type, rejecting undefined rationals even when unselected
(`pass/modules/rational_boolean_indices`). Scalar `match` indices keep full
source trees for the
[typed evaluation owner](../compile_time_invocations/compile_time_invocations.rs),
including exhaustiveness and unselected-arm checks
(`pass/modules/match_constant_indices`). Open templates, machine-computed
nominal aggregate indices, constrained destinations, authored operators and
module-owned domain families remain outside this probe. Domain indices keep
declared family identity so equal results share canonical type identity without
losing constant or operator occurrences; unrelated root constants and
literal/binder applications keep working. Import loading checks source-path
candidates (including enclosing prefixes) rather than scanning the whole
package for arbitrary files.

The [foreign-domain import contract](../../../../../wiki/spec/language/modules.md#import-scope-and-exposure)
requires file-local broad/narrow visibility, no transitive activation and
declaring-owner-first attached paths; loading a file never exposes sibling
domains. The current module-domain limit stays until namespace-aware operator
homes and declaration selection preserve those identities. The
[establishment contract](../../../../../wiki/spec/resources/authority.md#requirement-and-exact-machine-routes)
also allows exact machine targets, requiring a distinct exact-machine identity
instead of converting to a selected satisfier. `MODULE-NAMESPACE-RESOLUTION`
and `DOMAIN-ISSUER-ROUTES` on the [execution board](../../../../../TASKS.md)
track this work.

The former corpus tested these rules under `pass/modules/`:
`qualified_declarations`, `qualified_constants` (both inspected with
`--machine combat::damage`), `qualified_constant_indices`,
`compound_constant_indices`, `domain_constant_indices`,
`machine_constant_indices`, `boolean_machine_indices`,
`comparison_machine_indices`, `boolean_equality_indices` and
`aggregate_machine_indices`.

[Resolution](00_ingest/02_syntax-trees-to-symbol-resolved-trees/resolve.rs) owns
declaration identity and lexical lookup—not type checking, borrow rules, proofs
or runtime support. Its private
[generic-data normalization](00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/declarations/generic_data/generic_data.rs)
closes eligible data applications before stamping names without introducing new
public representations. Known-builtin anonymous remainder formation checks
before reduction and declines if an authored operator name could apply. Each
rewritten application keeps its original base/arguments at the use site, copies
remap those origins rather than minting authored roots, cloned attached methods
keep their template and closed owner, and missing or ambiguous templates fail.
[Build-time evaluation](../compile_time_invocations/compile_time_invocations.rs)
owns the single-use pre/post-typing continuation and its ordered
const/layout/wire work; orchestration cannot recombine its rows or reuse its
permissions.

Receiver identity has two parts—lexical storage root and final projected
member—and both must be preserved. Lookup sees current-state parameters and
already-declared locals only; self-initializers and later locals never pick a
same-named field, free machine or type. Projected lookup unwraps one collection
layer per index, retains case-payload and nominal-owner identity, and filters
eligible owners before ordinary precedence so a shadowing type cannot hide an
inherited payload method. Unresolved projected or call-result receivers never
fall back to a free same-named callable; bounds, case reachability, index
effects and access checks happen later.

Operator contracts (including domain-owned operators) resolve in their own
parameter list. Nested conformance applications keep their own argument packs
rather than borrowing the enclosing list or inferring omitted arguments. Exact
requirement lifetime names resolve binder indices during typing. Measures keep
their own declaration and parameter symbols in full and seeded resolution so
ranking reads resolved bindings rather than matching by spelling. Proof-only
`zero_value::<Value>()` keeps its resolved type graph without deciding all-zero
validity, and named-transition evidence stays separate from runtime arguments.

Signature-free requirement compatibility is checked before normalization
rewrites authored paths: overloaded exact families produce one declaration
error plus source-ordered use errors. Explicit boundary requirements retain
exact package, attached owner/path, parameter list, signature, visibility and
contract; bodylessness, reach or catalog membership never synthesizes one.

## Typing and source custody

[Typing](01_analyze/03_symbol-resolved-trees-to-typed-trees/src/lowerer/lowerer.rs) checks
type identity and compatibility and builds typed signatures and contracts so
checking never reparses syntax. A typed reference is not an active loan, and a
type's cleanup rule is not a drop schedule; proofs, flow invalidation and ABI
layout run later.

The typing coordinator orders declaration lowering and finalization.
[Conformances](01_analyze/03_symbol-resolved-trees-to-typed-trees/src/declarations/items.rs)
own header selection, lifetime arguments, implementation parameter binding and
publication; proposition definitions live with declarations while proposition
applications remain expressions. Shared
[type parameters](01_analyze/03_symbol-resolved-trees-to-typed-trees/src/declarations/contracts_and_signatures.rs)
and [callable signatures](01_analyze/03_symbol-resolved-trees-to-typed-trees/src/declarations/contracts_and_signatures.rs)
stay independent of data and state lowering. Contract facts, invocations and
parameter-domain checks share owners, while type-reference normalization owns
domain-alias expansion and domain constraints. Full typing and seeded
continuation run the same operations while keeping their separate publication
and rollback contracts.

Missing measure-body field selectors bind through the measure parameter's
declared nominal type, leaving existing nonzero selectors intact without
replacing conflicting IDs by spelling.

[Call-result typing](01_analyze/03_symbol-resolved-trees-to-typed-trees/src/expressions/call_and_product_selections.rs)
picks computed-receiver methods from the producer's declared return type after
lowering receiver children—never from its body or a returned-place proof—while
keeping resolved pattern-bound call targets and root/member identity.
Binary-expression lowering uses a thin recursive path in resolution and typing
instead of holding large aggregate/call scratch per binary node.

Typed reach and operational records keep exact owner, keyword and target spans
separate from normalized semantic rows across copies and specialization. Nested
evidence applications keep every non-lifetime slot, using expected binders for
compatibility checking rather than filling in omitted arguments. Erased
arrival/bundle subjects never get runtime storage.

[Stage 04](01_analyze/04_typed-trees-to-prepared-typed-trees/src/preparation.rs)
specializes static calls before domain preparation, preserving or remapping
typing's record-pattern identities. Specialized bodies keep the template's
lexical owner, conformance applications and requirements, and generated fields
and signatures inherit only the visibility and supply authorized by those
original selections.

Resolution and typing record what the source selected, and the lowered-form
route settles late calls, operators and proof records before accepting a
program. Public contracts stay visible while bodies and internal states remain
private; lexical locals and source-free synthesis never receive synthetic
package owners. See [typing](01_analyze/03_symbol-resolved-trees-to-typed-trees/README.md)
for the source frontier and
[lowered-form checking](03_check/06_lowered-program-to-checked-program/README.md) for the
proof, flow and ownership boundary; unhandled execution and late requirements
fail explicitly.
