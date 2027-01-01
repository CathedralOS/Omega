# Termination, ranking, and progress

Termination guarantees that a call eventually reaches a permitted terminal
outcome under its authored requirements and pinned callee/provider progress
premises. It does not promise a specific result, fairness, wakeups, deadlines,
or absence of suspension or blocking. `ensures` states partial correctness: it
constrains any reached return edge without proving that return is reached.
[Effects](effects.md) independently governs suspension, blocking, and crashes.

Permitted terminal outcomes are normal return, a covered crash, or a call to an
operation that [cannot return normally](state_contracts.md#published-no-return)
and itself guarantees termination (omits `terminates?`), such as the canonical
[process-exit transfer](process_exit.md) or an operating-system handoff. A
termination guarantee authorizes none of those outcomes; crash contracts and
service reach/capability checks stay independent. A machine that exits on one
path and returns on another satisfies the default termination guarantee when
every admitted path makes required progress. A non-returning call closes the
caller's continuation and discharges caller progress only through independently
proved callee progress with all premises met; its operands and earlier calls
still need progress evidence, and recursive calls still obey joint-ranking and
cycle-descent rules so a machine cannot cite its own termination guarantee.
Once termination holds, normal return follows only when checked contracts
exclude crashes and external terminal transfers — never by inspecting the
member signatures of reach identities.

An exit neither establishes nor violates a normal-return `ensures` clause.
Unconditional eventual-disposition guarantees must account for terminal
outcomes explicitly; ranking alone never proves release.

## Published guarantees and private witnesses

Termination is the default everywhere: private machines, public exports, trait
requirements, generic callable requirements, proofs, automatic cleanup hooks,
and foreign/boundary bindings all guarantee termination unless they explicitly
opt out with `terminates?`.

The clause family separates the non-termination opt-out from a cyclic machine's
private ranking witness:

```omega
terminates?
terminates by remaining
terminates by remaining -> |nat|::Nat::Descending
terminates by items -> Slice::Length
terminates by index -> |nat|::Nat::IncreasingTo(limit)
```

These are header clauses, not statements. Like every machine header clause,
they take no trailing semicolon before another clause or an implementation
body. A bodyless declaration ends with a single declaration terminator: in
`machine serve() terminates?;`, the semicolon ends `serve`, not the termination
clause. Nested callable requirements follow the same
[header delimiter rule](state_contracts.md#machine-header-delimiters).

Omitting a termination clause publishes the termination guarantee on every
declaration, requirement, export, and foreign binding. Writing `terminates?`
opts out and allows unranked cycles as well as calls to `terminates?` callees.
The compiler rejects combining `terminates?` and `terminates by` on the same
machine. An implementation for a terminating requirement (one without
`terminates?`) must terminate; an implementation for a `terminates?`
requirement may either terminate or declare `terminates?`. A
`terminates by ...` witness proves the default termination guarantee on a
cyclic body without changing its public signature.

[Transparent equations](../proofs/mathematical_bindings.md#purity-and-contracts)
always require termination. They cannot opt out or delegate that guarantee.

A checked generic that calls a static callback whose requirement declares
`terminates?` carries that binder's termination dependency under
[static binder contract dependencies](effects.md#static-binder-contract-dependencies).
If the generic itself declares `terminates?`, instantiating it with a
terminating callback (one omitting `terminates?`) discharges the dependency and
yields a terminating application; instantiating it with a `terminates?`
callback is allowed and stays `terminates?`. A callback requirement omitting
`terminates?` unconditionally demands a terminating selection, and a binder
premise never proves descent around a cycle through that binder. A generic
boundary trait requirement may opt into the same rule explicitly with
`terminates? from Binder` under
[boundary static-callback delegation](effects.md#boundary-static-callback-delegation).

An acyclic checked body — private or exported — satisfies termination
automatically as long as every callee it calls terminates (or the caller
declares `terminates?` to cover `terminates?` callees). A cyclic terminating
body must write its own `terminates by` witness—except for the sealed core
synchronization primitives in `omega::core`, whose internal parked-wait and
CAS-contention retry cycles may instead establish the default termination
guarantee through
[synchronization-proved termination](concurrency.md#synchronization-proved-termination).
The compiler never infers ranking subjects for ordinary cyclic code. An
unranked cyclic body without that discharge must declare `terminates?`. Unknown
progress dependencies prevent proving termination.

Published identity keeps the guarantee, explicit premises (including binder
premises), and the terminal/failure contract. Adding or removing a binder
premise in a body changes the published contract even when the header still
publishes the default termination guarantee. Ranking subjects, views,
cyclic-component mappings and proof evidence records stay private. Editing
a valid witness revalidates the provider and its proof cache without changing
caller or requirement identity or forcing contract-driven recompilation. Public
complexity or resource promises belong in their own explicit contracts, not in
hidden ranking data.

This privacy applies to the source interface. Published Psi preserves the
progress relations and dependencies behind its termination judgments. Reuse
follows
[producer trust](../terminal-psi/product.md#publication-and-separate-consumption)
without searching for a measure or proof at the consumer. Interpreter work
limits apply independently of any guest termination claim.

Declared measures are package-private: the compiler rejects `public measure`,
and other packages cannot name them. An exported machine may use its package's
private measure because callers rely on the published guarantee, not the
witness. Cross-package operational recursion is not supported; termination
proofs cannot inspect another package's private measures.

## Ranking

`terminates by subject -> View` picks a well-founded ranking theory: descending
naturals (`|nat|::Nat::Descending`), an increasing value approaching a fixed
bound (`|nat|::Nat::IncreasingTo(limit)`), a proper subtree, or a lexicographic
product. `terminates by (cursor, limit) -> |nat|::Nat::BoundedDistance` ranks
by the unsigned distance from cursor to limit, reaching zero once the cursor
reaches or passes the limit. Every recursive call using `IncreasingTo` must
preserve its bound's value; an unbounded increasing view is not well-founded.
The view handles normalization so authors do not have to write manual
subtraction for a bounded increasing cursor.

The clause ends after the subject or its optional view and arguments.
A trailing interval on either form is invalid. The short form without
`-> View` requires a carrier-declared canonical default and elaborates
immediately to an explicit view. A uniquely visible user measure never acts as
a default, so adding another declaration cannot change existing code's meaning.

The view supplies the well-founded order. Fixed-width signed and unsigned
integer carriers are finite, so a signed rank may descend through zero.
For example, `terminates by remaining` can rank a signed countdown that
stops at `-2`. Each recursive edge still owes its comparison, and every
complete cycle must descend. A custom relation still requires independent
evidence of well-foundedness.

Use a parameter domain or `requires` for an actual restriction on callers.
To prove a private bound on a computed rank, put the guarantee on the
helper that computes it. For example, the following measure maps inputs
from 0 through 7 to ranks from 5 down to `-2`.

```omega
machine rank(value: u64) -> i8
    requires value <= 7
    ensures result >= -2i8 && result <= 5i8
    ensures (result as i64) == 5i64 - (value as i64)
{
    (5i64 - (value as i64)) as i8
}

measure Remaining::Complement(value: u64) -> i8 { rank(value) }
```

A machine using `terminates by value -> Remaining::Complement` must
establish the helper's premises from its entry facts. The helper proves
the result bounds. Those bounds stay private to the ranking proof and
do not become additional premises of the ranked machine.

Computed subjects use the ordinary proof-term meaning of each operation, and
every intermediate must be defined under the entry requirements. With `OFFSET = 3`,
an Exact `u64` subject `OFFSET + remaining` is valid only if entry facts prove
`remaining <= u64::MAX - 3`; a guard later in the body cannot supply that entry fact.
Wrapping and saturating operators keep their authored meaning, including at
carrier boundaries. Every recursive transfer still owes the comparison demanded
by its view.

An ordinary machine's `terminates by` subject may name only ordinary value
bindings in that machine's header scope—never ISA registers from an inner `asm`
block. A loop inside checked assembly instead puts `terminates by` on its cyclic
`asm machine` block, where registers are in scope and each backedge proves
descent against that block's register measure
([checked assembly](assembly.md#contracts-and-clobbers)).

To use mathematical arithmetic, embed operands before operating: `embed(OFFSET + remaining)`
still checks the Exact carrier bound on the addition, whereas
`embed(OFFSET) + embed(remaining)` performs mathematical addition. Either way, the resulting
subject needs an admitted ranking view; embedding alone does not order
mathematical integers ([total arithmetic](../proofs/contracts.md#total-arithmetic)).

Terminating recursive machines share one joint ranking across the entire
strongly connected call component, regardless of whether declarations are
nested or top-level and whether edges are ordinary calls or terminal transfers.
An edge may preserve rank only if every complete cycle includes a strict
decrease; checking a DFS-selected subset of cycles is not enough. Lexical
nesting is not a recursion or induction boundary.

<a id="mutual-ranking-source-contract"></a>

Each member maps its inputs into the joint ranking through its own
`terminates by subject -> View` clause (or canonical short form); a named
package-private measure is optional. At each internal call, the checker
compares the caller's entry rank against the callee's rank on the actual
arguments. The checked views must share a common well-founded order. When
converting between rank domains, ordinary checked evidence must prove the
conversion preserves the comparisons used in the proof; matching names or
result types prove nothing.

For example, a header parser can rank an unread slice by length while a payload
parser ranks a cursor by its distance to the end. A checked contract or lemma
can prove that the handoff preserves unread byte count and the return consumes
at least one byte. If any complete cycle can preserve that count on every step,
the checker rejects the ranking.

The component cites its relation and well-foundedness evidence once, pairs it
with a comparison proof on every internal edge, and runs a global every-cycle
descent check. Local decreases alone never prove well-foundedness. Using an
admitted custom ranking theory makes dependent recursive proofs
admission-dependent. Calls leaving the component use ordinary contract
application. [Terminal control](../terminal-psi/control_flow.md) defines
reconstruction and grouped proof evidence records.

This proof evidence proves eventual termination only. It does not allow importing
a recursive callee's contract as an induction hypothesis across a
rank-preserving edge; that separately requires strict descent on that exact
edge under [proof citation](../proofs/contracts.md#citation-and-induction),
regardless of call syntax or runtime erasure.

Computed next subjects use ordinary decrease obligations and cited lemmas;
syntactic subterms are only an automation tier, not the semantic limit.
View arguments, their fixed-bound obligations, subject substitutions and
comparisons keep exact normalized witness identity.

### Computed recursive arguments in proofs

The checker verifies a proof-only machine with `terminates by` against its
view's well-founded order, even when the next argument comes from a call. On a
strict edge from rank `current` to rank `next`, the obligation is the view's relation
on `(next, current)`, instantiated with the call's actual arguments and live branch
facts. The joint-ranking rules above govern rank-preserving edges and cycles
through helpers.

For core's mathematical `Nat`, the canonical descending view uses strict
natural order, proved well-founded once in core. Given `1 <= step <= current`, the
postcondition of `sub_lt(current, step)` proves that `next = saturating_sub(current, step)` lies
strictly below `current` — in core's spelling,
`saturating_sub(Succ(next), current) = Zero`. Cite that lemma through ordinary proof
machinery. The same citation cannot prove descent for a call at unchanged `current`;
the checker reports the unproved comparison at that recursive call.

Elaboration must preserve the recursive equations for all admitted inputs. It
can recurse on smaller arguments using the order's accessibility proof. If it
introduces a private step counter, it must still verify the authored descent
and prove the counter suffices on every reachable call so the machine's
equations hold independently of the chosen bound. Exhausting the checker's own
work budget follows ordinary proof-work rules.

## Calls and productive loops

Runtime recursive cycles must sit in tail position and lower to constant-stack
iteration. Ranking proves termination; tail position enables constant-stack
lowering. Ranked non-tail recursion is valid in proofs and compile-time
evaluation but rejected for runtime lowering. Once recursive cycles lower to
backedges, the runtime call graph is acyclic for activation-storage planning.
This is context-sensitive eligibility for one machine construct, not a separate
proof language.

A lowered iteration backedge creates no new activation. Lexical nesting does
not dictate frame ownership: tail-position cycles must keep a constant stack
bound — including explicit borrowed backing and cleanup — in both the
interpreter and native code. An implementation must explicitly reject
unsupported recursive forms rather than fall back to frame-growing code. A
productive terminal-transfer cycle marked `terminates?` may run forever without
a rank, though productivity alone proves neither fairness nor eventual response.
When an algorithm's termination cannot be proved, expose an explicit work budget
in its API and return exhaustion as a normal case; that algorithm-visible budget
is distinct from [logical-work accounting](../resources/logical_work.md) and
adds no native runtime meter.

[Provider-cycle admission](effects.md#direct-synchronous-invocation) is checked
separately. Source checking keeps direct calls and symbolic requirement
dependencies, and composition resolves provider-controlled calls using the exact
selected applications and targets. A selected provider dependency cycle rejects
even under `terminates?`. Legal internal tail recursion is not automatically a
provider cycle, and an acyclic provider graph does not prove that an internal
algorithm terminates.

Every implementation must still prove its authored or inherited progress
guarantees for all admitted inputs and applications. Provider-dependent
premises are carried and discharged under ordinary composition rules; two
providers cannot assume each other's termination. Selection never silently
strengthens an abstract requirement or excuses a false promise in an unselected
body, and mere eligibility for a slot creates no call edge.

Unproved logical obligations still reject. An operation whose semantics
explicitly permits crashing must fit the enclosing crash contract; declaring
that ceiling never turns an unproved Exact operation into a trapping one.
Recoverable errors and cooperative cancellation stay ordinary result cases. A
crash is not a normal return, and its frontier is only an audit lower bound —
not proof that unlisted state stays usable. Termination never names a crash
cause or replaces independent cleanup and control contracts.

<a id="ranked-callees-on-projected-receivers"></a>
## Ranked callees on borrowed subplaces

An ordinary static call like `Parser::scan(@mutable compiler.parser, ...)`
borrows the parser field through an explicit parameter. Ranked backedges and
returns keep that same referent, carrying the reference explicitly on every
state edge without needing the enclosing record type or a second parent
reference. Caller evidence tracks exact projection, type, access, lifetime, and
parent lineage, rejecting conflicting parent access while the subloan is live.
Keeping both parent and child references requires their represented loan
relationship, not an exception.

Transitions pass ordinary explicit arguments. A linked traversal can pass a
changing node reference as an ordinary cursor parameter alongside a remaining
length, budget, or structural measure. This adds no new scope or lifetime
syntax and does not promise general loop-carried-reference support.

The caller/callee join independently checks argument and reference preparation,
callee ranking, return and cleanup, and composed resources. An outer call may
allocate a frame; lowered iterations add none. Supporting a standalone ranked
entry or extra parameters does not prove composed-call support. Verification
and native replay must preserve exact projection, callee identity, referent,
and caller-visible writes.

## Opaque progress profiles

A progress profile is a named opaque semantic domain over a boundary-provider
capability, classified by its owner with `satisfies ProgressProfile` and exact
establishment routes in its access policy. The compiler never infers this
classification from an empty predicate, provider route, or terminating use.
Each atomic domain has at most one such classification, and downstream packages
cannot add one or extend its routes.

Profiles are routed and predicate-free: they provide no predicates or
operators, cannot arise from flow narrowing, never enter the proof-fact
catalog, and entail no other profile. Only the profile owner or explicit
acceptance authority can authorize establishment. Imported claims stay inert
until granted; packages cannot self-grant, and receipts and reports expose
their use. Profiles participate in deterministic provider and slot admission.

Write `requires scheduler in WeakFair` to attach a profile to an exact subject;
there is no separate machine clause or ambient progress promise. Scheduler
progress profiles (such as `WeakFair`, promising CPU time for runnable
activations) are distinct from synchronization acquisition progress profiles
(promising wakeup delivery plus bounded contention or fair/FIFO admission under
[synchronization-proved termination](concurrency.md#synchronization-proved-termination));
because profiles never entail one another, `WeakFair` alone does not discharge
eventual acquisition under contending lock or CAS retries. Premise attachment
has three levels:

| Level | Obligation |
| --- | --- |
| Public schema | A bodyless requirement or export declares its profile-qualified subjects; an exported implementation covers every body-derived dependency without rewriting that public set. |
| Checked dependency | Instantiate the selected operation's termination premises under its actual arguments. Receiving, naming, suspending with, or forwarding a qualified value alone adds no dependency. |
| Coverage | Resolve each derived instance to an authored public schema, an admitted receipt for that exact local subject, or a build-bound provider premise kept in the manifest and discharged at composition. |

Static-machine binders contribute their requirement's premises — or, if that
requirement declares `terminates?`, a binder premise discharged per application
from the selected callback's published termination guarantee. A replacement
implementation's private evidence contributes nothing. Private mutual
components propagate finite sets of exact subject-qualified premises and
build-bound demands; growing projected demands are neither generalized into
universal qualification nor dropped. Forwarding an unused recursive reference
adds no dependency.

## Subject preservation

Progress evidence travels only along identity-preserving lineage, explicit
contract substitution, or checked qualification-preserving transitions — mere
derivation from another value is not enough.
[Invocation contracts](state_contracts.md) govern capture and invalidation;
premises also obey these rules:

- Owned replacement captures the source value at assignment, not later writes
  to the source. Disjoint writes keep correspondence intact; matching field
  names do not preserve a replaced value's qualification.
- Reference copies freeze bindings, not referents. Rebinding one alias leaves
  earlier copies unchanged. Unknown references and their copies stay unknown
  and cannot be retroactively identified.
- Reference leaves inside records or cases need exact declared selectors and
  load evidence while the carrier's reference-binding prefix stays frozen.
  Replacing or exposing that prefix through any alias invalidates the relation.
  Each extra reference indirection needs its own load evidence; an empty write
  frame or lifetime elision cannot supply it.
- Direct reference returns and references inside owned results keep the checked
  source/body relationship. A nominal result type or qualification cannot
  replace the helper's binding history, and the helper's writes are checked
  independently against preserving the referent's prior qualification.
- Operand exposure is checked independently of the callee's write frame. An
  unrelated unknown reference does not wipe out established correspondence, but
  unknown writes and exposed bindings cannot prove preservation.

Machine arrivals track independent field origins and every finite entry-subject
alternative. A finite permutation is neither ambiguity nor unbounded premise
growth, whereas repeated projection without a finite closure cannot preserve
the original qualification. Recursive arrivals use exact target formals and
checked cycle evidence, never a still-forming contract summary as its own
proof. Lexical nesting neither grants an induction hypothesis nor skips strict
descent when citing a recursive contract. Reference identity can carry an
existing live qualification, never create a missing or invalidated one.

## Composition and limits

Provider artifacts store public profile schemas structurally: profile identity,
caller parameter subject, exact projections, and owner route set. Routes list
authorized issuers rather than proving membership. Composition resolves every
reachable build-bound instance to its exact selected occurrence and admitted
route receipt. One receipt can serve identical call demands, but cannot rebind
subject, projection, profile, issuer, or grant invocation. Issuer and subject
may be different occurrences.
[Component publication](../build/component_publication.md#installed-provider-and-progress-closure)
governs transactional installation and retained runnable custody.

Termination is not WCET. Fixed logical work additionally bounds transitive
calls under exact provider summaries. Target timing, memory latency,
suspension, deadlines, starvation freedom, general
trace logic, and entailment between opaque profiles require separate specified
analyses and are not implied by a termination guarantee.
