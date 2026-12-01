# Termination, ranking, and progress

Termination is a positive eventual-terminal-outcome guarantee under authored
requirements and pinned callee/provider progress premises. It does not promise
a particular result, fairness, wakeup, deadlines, no suspension, or no blocking.
`ensures` is partial correctness: it constrains a reached return edge but does
not prove that edge is reached. [Effects](effects.md) independently constrains
possible suspension, blocking, and crashes.

Permitted endpoints include normal return, a covered crash, and a call to an
operation that [cannot return normally](state_contracts.md#published-no-return)
and itself guarantees termination (omits `terminates?`), such as the canonical
[process-exit transfer](process_exit.md) or an operating-system handoff. The
promise authorizes none of them; crash contracts and service reach/capability
requirements remain independent. A machine that conditionally exits and
otherwise returns satisfies the default termination guarantee when every
admitted path has the required progress. A call with no normal return closes the
caller's continuation. It discharges the caller's progress obligation only
through independently established callee progress, with all applicable premises
discharged; its operands and preceding calls still require progress, and
recursive calls remain subject to the ordinary joint-ranking and cycle-descent
rules, so a machine cannot cite its own termination guarantee. With termination
established, normal return follows when the applicable checked contracts
exclude crashes and external terminal transfers. That exclusion is not inferred
by inspecting the member signatures of reach identities.

An exit does not establish a normal-return `ensures` clause and does not
necessarily violate it. Unconditional eventual-disposition guarantees must
account for terminal outcomes separately; ranking alone does not prove release.

## Published guarantees and private witnesses

Named decision: `question-mark-operational-modality`, settled 2026-11-30.
Termination is the uniform default across the entire language: private machines,
public exports, trait requirements, generic callable requirements, proofs,
automatic cleanup hooks, and foreign/boundary bindings all guarantee termination
unless they explicitly opt out with `terminates?`.

The source clause family separates the non-termination opt-out from a cyclic
machine's private ranking witness:

```omega
terminates?
terminates by remaining
terminates by remaining -> |nat|::Nat::Descending
terminates by items -> Slice::Length
terminates by index -> |nat|::Nat::IncreasingTo(limit) in 0..=limit
```

These are alternative clause forms, not statements. Like every machine header
clause, termination has no clause-ending semicolon, including before another
clause or an implementation body. A bodyless declaration has one final
declaration terminator: in `machine serve() terminates?;`, the semicolon ends
`serve`, not a termination clause. Nested callable requirements follow the same
[header delimiter rule](state_contracts.md#machine-header-delimiters).

Omission publishes the termination guarantee uniformly on every declaration,
requirement, export, and foreign binding. Bare `terminates` is retired. Writing
`terminates?` opts out of the termination guarantee and permits non-termination
(both unranked cycles and calls to `terminates?` callees). Combining
`terminates?` with `terminates by` on the same machine rejects. An
implementation satisfying a terminating requirement (one without `terminates?`)
must terminate; an implementation satisfying a `terminates?` requirement may
either terminate or declare `terminates?`. A witness (`terminates by ...`)
discharges the default termination obligation on a cyclic body rather than
changing its public signature.

A checked generic that calls a static callback whose requirement declares
`terminates?` carries that binder's termination dependency under
[static binder contract dependencies](effects.md#static-binder-contract-dependencies).
If the generic itself declares `terminates?`, an application whose selected
callback terminates (omits `terminates?`) discharges the binder dependency and
receives the termination guarantee; an application with a `terminates?`
selection is admissible and remains `terminates?`. A callback requirement that
omits `terminates?` requires a terminating selection unconditionally, and a
binder premise never proves a cycle through that binder.

An acyclic checked body (private or exported) satisfies the default termination
guarantee automatically without annotation, provided every callee it invokes
satisfies termination (or any `terminates?` callee is covered by the caller's
`terminates?`). A cyclic terminating body must supply its `terminates by`
witness; inference never chooses its subjects. An unranked cyclic body must
declare `terminates?`. Unknown progress dependencies prevent satisfying the
default termination guarantee.

Published identity retains the guarantee, explicit premises including binder
premises, and terminal/failure contract. A body edit that adds or removes a
binder premise changes the published contract even when the header still
reads `terminates`. Ranking subjects, view, rank range, cyclic-component
mapping, and proof certificate remain private. Changing a valid witness revalidates the provider
and its proof cache, not caller/requirement identity or contract-driven dependent
compilation. Explicit complexity/resource promises belong to their own public
contracts, not hidden ranking data.

This privacy concerns the source interface. Published Psi retains the progress
relationships and dependencies of its termination judgments. Reuse follows
[producer trust](../terminal-psi/product.md#publication-and-separate-consumption),
without receiver search for a measure or proof. Interpreter work limits apply
independently of a guest's termination claim.

Declared measures are package-private; `public measure` rejects, and other packages
cannot name them directly. An exported machine may use its package's private
measure because callers depend on the promise, not the witness. Cross-package
operational recursion remains unsupported pending a compositional termination
interface that closes from published evidence without inspecting private measures.

## Ranking

`terminates by subject -> View` selects a well-founded ranking theory. The view
may be descending naturals, written `|nat|::Nat::Descending`, an increasing value
approaching a fixed bound, written `|nat|::Nat::IncreasingTo(limit)`, a proper
subtree, or a lexicographic product. `terminates by (cursor, limit) ->
|nat|::Nat::BoundedDistance` ranks by the unsigned distance from cursor to limit.
The distance is zero when the cursor reaches or passes the limit. Each recursive
transfer using `IncreasingTo` must preserve the value of its bound. An unbounded
increasing view is not well-founded. The view owns normalization so authors
need not synthesize subtraction to express a bounded increasing cursor.

An optional `in lower..=upper` constrains the rank produced by the view, not
storage capacity. Its lower bound establishes the floor. Short form without
`-> View` requires a carrier-declared stable canonical default, immediately
elaborated to an explicit view. A uniquely visible user measure is not a default;
adding another declaration cannot reinterpret existing code.

A computed subject uses the ordinary proof-term meaning of each operation.
At machine entry, every intermediate must be defined under the admitted
requirements. With `K = 3`, an Exact `u64` subject `K + n` fits if the entry
facts imply `n <= u64::MAX - 3`. A guard reached later in the body cannot
supply that entry fact. Wrapping and saturating operators keep their authored
meaning, including at a carrier boundary. Each recursive transfer still owes
the comparison required by the selected view.

To express mathematical arithmetic, embed the operands before the operation.
In `embed(K + n)` the addition still owes its Exact carrier bound. In
`embed(K) + embed(n)` the addition is mathematical. In either case the
resulting subject needs an admitted ranking view. Embedding alone supplies
no descending order on mathematical integers. [Total arithmetic](../proofs/contracts.md#total-arithmetic)

Terminating recursive machines use one joint ranking for the entire strongly
connected call component, whether declarations are nested or top-level and
whether an edge is an ordinary call or terminal transfer. Edges may preserve
rank only if every complete cycle contains strict descent. A DFS-selected
subset of cycles is insufficient. There is no separate source-state ranking
rule; lexical containment is not a recursion or induction boundary.

<a id="mutual-ranking-source-contract"></a>

Each member can use its ordinary `terminates by subject -> View` clause
(including the canonical short form) to map its own inputs into the joint
ranking. A named package-private measure is optional. At each internal call,
compare the caller's entry rank with the callee's rank on the actual arguments.
The checked views must give a common well-founded order. When a conversion
between rank domains is needed, ordinary checked evidence must establish that
the conversion preserves the comparisons the proof uses. A shared name or
result type alone establishes no such relationship.

For example, a header parser can rank an unread slice by length and a payload
parser can rank a cursor by its distance to the end. A checked contract or
lemma can show that the handoff preserves the number of unread bytes and that
the return consumes at least one. If a complete cycle can preserve that count
on every handoff, the proposed ranking fails.

One component cites its relation and well-foundedness evidence once, with a
comparison proof for every internal edge and a global every-cycle descent check.
Local decreases cannot prove well-foundedness. An admitted custom ranking theory
makes dependent recursive proofs admission-dependent. Calls outside the component
use ordinary contract application. [Terminal control](../terminal-psi/control_flow.md)
defines reconstruction and grouped certificates.

This certificate establishes eventual termination. It does not authorize
importing a recursive callee's contract as an induction hypothesis on a
rank-preserving edge. That import separately requires strict descent at the exact
edge under [proof citation](../proofs/contracts.md#citation-and-induction),
regardless of call syntax or runtime erasure.

Computed next subjects use ordinary decrease obligations and cited lemmas; strict
syntactic subterms are an automation tier, not the semantic limit. Rank ranges,
argumented-view bounds, subject substitutions, and all comparisons retain exact
normalized witness identity. Checked diagnostics use `terminates by`, not a
retired alternative spelling.

### Computed recursive arguments in proofs

A proof-only machine with `terminates by` is checked against the well-founded
order of its selected ranking view, including when the next argument is the
result of a call. On a strict edge from rank `a` to rank `next`, the obligation
is the view's relation applied to `(next, a)`. Instantiate it at the call with
the actual arguments and the facts valid in that branch. The joint-ranking
rules above govern edges that preserve rank and cycles through helpers.

For core's mathematical `Nat`, the canonical descending view uses strict natural
order. Core proves once that this order is well founded. With `1 <= b <= a`,
the postcondition of `sub_lt(a, b)` establishes that
`next = saturating_sub(a, b)` is strictly below `a`: in core's spelling,
`saturating_sub(Succ(next), a) = Zero`. Cite that result through ordinary
proof machinery. The same citation cannot establish descent for a call at
unchanged `a`. Report the unproved comparison at that recursive call.

Elaboration must preserve the recursive equations for all admitted inputs.
It can use the selected order's accessibility proof to recurse on smaller
arguments. If it introduces a private step counter, it must still check the
authored descent and prove that the counter suffices on every reachable call.
The equations and laws of the source machine then hold independently of which
sufficient bound was used. Exhaustion of the checker's own work budget follows
the ordinary proof-work rules.

## Calls and productive loops

Runtime recursive call cycles are tail-position only and lower to constant-stack
iteration. Ranking proves termination; tail position permits that lowering.
Ranked non-tail recursion is valid in proof/compile-time use and rejects runtime
lowering. After recursive cycles lower to backedges, the runtime call graph is
acyclic for activation-storage planning. This is context-sensitive eligibility
of one machine construct, not a separate proof language.

A lowered iteration backedge adds no activation. Lexical nesting does not
prescribe frame ownership: tail-position cycles must preserve their constant
stack bound, including explicit borrowed backing and cleanup, in the interpreter
and native realization alike. A staged implementation must reject unsupported
cases explicitly rather than accept frame-growing replacements for old loops.
A productive terminal-transfer cycle that declares `terminates?` may run
forever and owes no rank; productivity
alone proves no fairness or eventual response. When termination of an algorithm
cannot be proved, a bounded API takes explicit work and returns exhaustion as an
ordinary case. That algorithm-visible budget is distinct from
[logical-work accounting](../resources/logical_work.md) and creates no native
runtime meter.

[Provider-cycle admission](effects.md#direct-synchronous-invocation) is a
separate check under `applied-provider-cycle-selection` (settled 2026-11-12).
Source checking retains direct calls and symbolic requirement dependencies;
composition resolves provider-controlled calls with the actual exact
application/target selections. A selected provider dependency cycle rejects
even under `terminates?`. Permitted internal tail recursion is
not automatically such a cycle, and an acyclic provider graph alone establishes
no termination of an internal algorithm.

Every implementation still justifies its authored or inherited progress
guarantees for all admitted inputs/applications. Required provider-dependent
premises remain represented and discharged under the existing composition
rules; two providers cannot assume each other's conclusion to establish
termination. Selection never silently strengthens an abstract requirement or
excuses a false promise in an unselected body. Conversely, eligibility for a
slot does not create an invocation edge to that implementation.

Logical obligations still reject unless proved. An operation whose selected
semantics explicitly permits a crash must fit the enclosing crash contract;
declaring that ceiling does not make an unproved Exact operation trapping.
Recoverable errors and cooperative cancellation
remain result cases. A crash is not normal return; its frontier is an audit
lower bound, not proof that unlisted state remains usable. Termination never
names a crash cause or substitutes for the independent cleanup/control contract.

<a id="ranked-callees-on-projected-receivers"></a>
## Ranked callees on borrowed subplaces

An ordinary static call such as `Parser::scan(@mutable compiler.parser, ...)` borrows
the parser field through an explicit parameter. The same original referent is
retained through ranked backedges and return; every state edge carries the
necessary reference explicitly. The callee needs neither the enclosing
nominal type nor a second parent reference. Caller evidence establishes exact
projection, type, access, lifetime, and parent relationship; conflicting parent
access rejects while the subloan is live. Explicitly retaining both parent and
child references requires their represented loan relationship, not an exception.

Transitions carry ordinary explicit arguments. Linked traversal may carry
a changing node reference as an ordinary cursor parameter, with a remaining
length, budget, or structural measure. These choices do not introduce new
scope or lifetime syntax or imply general loop-carried-reference implementation support.

The caller/callee join independently proves argument/reference preparation,
callee ranking, return/cleanup, and composed resources. An ordinary outer call
may have a frame; iterations add no frames. A standalone ranked entry or widened
parameter count does not prove composed call support. Preserve exact projection,
callee identity, referent, and caller-visible writes through verification and
native replay.

## Opaque progress profiles

A progress profile is a named opaque semantic domain over a boundary-provider
capability, explicitly classified by its owner with `satisfies ProgressProfile`
and exact establishment routes in its access policy. Classification cannot be inferred from an
empty predicate, provider route, or terminating use. One atomic domain has at
most one such classification; downstream packages cannot append it or its routes.

Profiles are routed and predicate-free: they supply no predicates/operators,
cannot flow-narrow into existence, do not enter the ordinary proof-fact catalog,
and entail no other profile. Only the profile owner or explicit acceptance
authority may authorize admitted establishment. Imported claims are inert until
granted; packages cannot self-grant, and receipts/reporting expose the expenditure.
Profiles participate in deterministic provider/slot admission.

An ordinary `requires scheduler in WeakFair` attaches the profile to that exact
subject. There is no separate machine clause or ambient progress promise.
Premise attachment distinguishes:

| Level | Obligation |
| --- | --- |
| Public schema | A bodyless requirement/export authors its profile-qualified subjects; an exported implementation covers every body-derived dependency without rewriting that public set. |
| Checked dependency | Instantiate the exact selected operation's termination premises under its actual argument substitution. Receiving, mentioning, suspending with, or forwarding a qualified value alone adds none. |
| Coverage | Resolve each derived instance to an authored public schema, an admitted receipt for the exact local subject, or a build-bound provider premise retained in the manifest and discharged at composition. |

Static-machine binders contribute their requirement's premises or, when that
requirement declares `terminates?`, a binder premise discharged per application
from the selected callback's published termination guarantee; a later replacement
implementation's private evidence contributes nothing. Private mutual components propagate finite
sets of exact subject-qualified premises and build-bound demands. Growing
projected demands are neither generalized into universal qualification nor
discarded. Forwarding an unused recursive reference creates no dependency.

## Subject preservation

Progress evidence follows exact identity-preserving lineage, explicit contract
substitution, or checked qualification-preserving transitions. A value merely
descending from another value is insufficient. [Invocation contracts](state_contracts.md)
governs capture and invalidation; these additional constraints apply to premises:

- Owned replacement captures the source value at assignment, not later source
  contents. Disjoint writes preserve correspondence; an unchanged field name
  does not preserve the replaced value's qualification.
- Reference copies freeze bindings, not referents. Rebinding one alias leaves
  earlier copies unchanged. Unknown references and their copies remain unknown;
  later recovery cannot retroactively identify them.
- Reference leaves in records/cases require exact declared selectors and load
  evidence while the carrier's reference-binding prefix remains frozen.
  Replacing or exposing that prefix through any known alias invalidates the
  relation. Each additional reference boundary needs independent load evidence;
  an empty write frame or lifetime elision cannot supply it.
- Direct reference returns and references inside owned results retain the same
  checked source/body relationship. A nominal result type or qualification
  cannot replace the helper's binding history. The helper's writes remain an
  independent check against preserving the referent's prior qualification.
- Operand exposure is checked independently of the callee write frame. An
  unrelated unknown reference does not erase established correspondence, but
  unknown writes and exposed bindings cannot prove preservation.

Machine arrivals retain independent field origins and every finite entry-subject
alternative. A finite permutation is not ambiguity or unbounded premise growth;
repeated projection without a finite closure cannot preserve the original
qualification. Recursive arrivals use exact target formals and checked cycle
evidence, not a still-forming contract summary as proof of itself. Source
nesting neither supplies an induction hypothesis nor bypasses strict descent
when a recursive contract is cited as proof.
Reference identity may transport an existing live qualification, never establish
a missing or invalidated one.

## Composition and limits

Provider artifacts retain public profile schemas structurally: profile identity,
caller parameter subject, exact projections, and owner route set.
Routes are authorization catalogs, not membership. Composition resolves every
reachable build-bound instance to its exact selected occurrence and admitted
route receipt. A receipt may serve identical call demands but cannot rebind
subject, projection, profile, issuer, or grant invocation. Issuer and subject
may be different occurrences. [Component publication](../build/component_publication.md#installed-provider-and-progress-closure)
owns transactional installation and retained runnable custody.

Termination is not WCET. Fixed logical work additionally bounds transitive calls
under exact provider summaries; a rank range alone is insufficient. Target timing,
memory latency, suspension, deadlines, starvation freedom, general trace logic,
and entailment between currently opaque profiles require separate specified
analysis. They are not inferred guarantees of `terminates`.
