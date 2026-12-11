# Loops, recursion and termination lane

Staging plan (2026-11-11) for one lane of the first parallel group of
[check on the lowered form](check_on_lowered_form.md). The owner authorized
starting ahead of route one's gate, paused it on 2026-11-11, and resumed it on
2026-11-12. Slice 1 is built (`#2367`); the rest is still open.

The new checker currently rejects every program where a machine calls itself
directly or indirectly (`call recursion`). In Omega that blocks every loop,
since a loop is a machine whose transition arm calls itself. This lane adds
support for those cycles: lowering turns each call cycle into blocks with a
back edge, as the spec specifies, and the checker verifies three things there:
what holds on every loop entry, that a terminating loop decreases its rank, and
what termination guarantee a machine can publish.

No new proof method or table is needed. Loop entry conditions and rank
comparisons are ordinary value goals discharged by route one's prover through
`proof/admission`. The needed obligation kinds (`ArrivalInvariant`,
`WellFoundedness`, `RankComparison`), justification (`BlockInvariant`), and
summary term (`Termination`) already sit unused in `terminal-check-tables`.

## What the specification fixes

Quotations are verbatim.

| Rule | Sentence |
| --- | --- |
| A runtime call cycle is a loop | [termination](../../spec/language/termination.md#calls-and-productive-loops): "Runtime recursive call cycles are tail-position only and lower to constant-stack iteration." [Control flow](../../spec/terminal-psi/control_flow.md#graph-and-frontier): "Constant-stack terminal cycles may become block backedges". |
| Nesting is not a boundary | control flow: "Source nesting does not bound the component or justify any edge." termination: "one joint ranking for the entire strongly connected call component, whether declarations are nested or top-level and whether an edge is an ordinary call or terminal transfer". |
| A loop need not end | termination: "A productive terminal-transfer cycle without a termination promise may run forever and owes no rank". control flow: "A productive component may remain unranked and execute indefinitely." |
| Each arrival proves the target's `requires` | [state contracts](../../spec/language/state_contracts.md#bindings-and-arrivals): "Machine `requires` applies at every invocation, including terminal and recursive calls. Every arrival establishes the target's requirements and declared domains under actual argument substitution." |
| On the lowered form that is a block invariant | control flow: "A scalar block invariant is a semantic row identifying a machine, destination block, scalar predicate, and one obligation for every actual incoming edge." and "Every arrival proves the predicate under simultaneous destination-parameter to actual-argument substitution, before destination hypotheses become available." |
| Nothing else is known at a loop head | control flow: "At a cyclic scheduling cut, only checked invariant predicates enter as induction hypotheses; prefix facts are discarded." and "A fact from an acyclic prefix or one iteration is not a loop invariant." |
| The machine entry is not a loop head | control flow: "The machine entry cannot carry a row: invocation supplies the machine's declared preconditions rather than an explicit control-flow edge." |
| A promise needs a witness on a cycle | termination: "A cyclic terminating body must supply its witness; inference never chooses its subjects or silently publishes a guarantee. Unknown progress dependencies prevent a checked guarantee." |
| The witness is one ranking per component | control flow: "One grouped control judgment covers each reconstructed component, with a shared well-foundedness question and comparison obligations for every internal edge." and "Removing strict edges must leave an acyclic graph: every cycle encounters descent, not just the cycles selected by a traversal." |
| A rank is not a safety fact | control flow: "A decreasing rank does not grant an arithmetic safety bound." |
| A recursive contract is not its own proof | termination: "It does not authorize importing a recursive callee's contract as an induction hypothesis on a rank-preserving edge. That import separately requires strict descent at the exact edge". |

## The lowered form

A call component is a strongly connected set of machines in the call graph: one
self-calling machine, or several machines that call each other. This lane
handles components where every internal call stands in terminal position (its
result finishes the caller).

Each machine keeps its own Terminal machine, as today. For any member `entry_member`, its
CFG holds the whole component:

- **Entry.** The entry block takes `entry_member`'s formals as machine parameters and
  jumps to `entry_member`'s head block with them.
- **Head blocks.** Each member `target_member` gets one head block whose block parameters
  are `target_member`'s scalar formals. `target_member`'s body lowers once under that head, with its
  slots bound to those parameters.
- **Back edges.** A terminal call to member `target_member` evaluates its arguments
  left-to-right and jumps to `target_member`'s head—no call op and no invocation row.
- **Everything else** stays unchanged: calls outside the component stay call
  ops, and returns return from `entry_member`.

A component of `member_count` machines thus lowers `member_count` times, once per externally callable
member, with nothing shared and no identities crossing between graphs.

**`requires` at a head.** Member `target_member`'s `requires` clauses (substituting head
parameters for formals, conjoined if multiple) become that head's single
`ScalarBlockInvariant` row. Lowering creates one `ArrivalInvariant` obligation
per incoming edge: the entry jump into `entry_member`'s head and every back edge. A member
with no `requires` gets no row, but its incoming edges still get
`ArrivalInvariant` obligations with goal `Truth`. This lane never infers loop
invariants; predicates are strictly written by the author.

**What is known in a loop.** The checker adds one knowledge row per head
invariant over the head's parameters, available from head entry with
justification `Justification::BlockInvariant`. Knowledge works the same way as
elsewhere: facts name value IDs and hold wherever their point dominates. Since
each head parameter is a fresh value on every entry, nothing known about a call
argument carries over—implementing "prefix facts are discarded" directly. Facts
about values evaluated before the loop stay true inside it because those values
never change. `entry_member`'s own `requires` hold at entry over the machine parameters
and reach the head only when proved on the entry jump.

**Termination.** A member writing `terminates by subject` supplies the
component's ranking. Lowering fills `ranked_scc` with each head's rank value
and one `Strict` or `Preserving` edge row per internal jump, plus one
`WellFoundedness` obligation for the component and one `RankComparison` per
jump, whose goal is `successor_rank <
source_rank` or `<=` under edge argument substitution.
The structural check—that dropping `Strict` edges leaves an acyclic graph—needs
no proof evidence, just like initialization in the places lane.

**What a machine publishes.** `Summary::termination` is `Terminates` when the
machine has no cycle and all its callees terminate, or when it belongs to a
ranked component whose obligations all pass; otherwise it is `NoGuarantee`.
Writing `terminates` when the checker derives `NoGuarantee` is a compile error.

## Slices

Each slice lands independently and rejects later slices' features as
`Unsupported`, naming the missing feature.

| Slice | Serves | Refuses until later |
| --- | --- | --- |
| 1. Productive cycles (built, `#2367`) | Self and mutual tail recursion between scalar machines; head blocks, back edges, `requires` as head invariant, `ArrivalInvariant` on every arrival; component outcomes (normal completion, crash routes) as one fixed point | non-tail calls to a member; record formals on a cycle; termination promises on or over a cycle; authored guarded crash routes on a member; `[erased]` bindings or type-parameter values in a member |
| 2. Witness by identity | A ranking witness reaches typed trees both as text (`RankingWitness::subjects: Vec<String>`) and as typed expressions (`RankingExpressionCustody`, view as `RankingViewId`). The reader reads subjects, view args, and range only from custody and rejects any witness lacking it instead of parsing text. Missing custody is fixed upstream where it was dropped | |
| 3. Natural descent | `terminates by remaining` and `-> Nat::Descending` on a scalar formal; `ranked_scc`, `WellFoundedness`, `RankComparison`, and the every-cycle-descends check; published `Termination` and checking a promise against it | other views, rank ranges, measures, lexicographic ranks |
| 4. Guarantees across a cycle | `ensures` on members: every return in the fused graph proves the entered machine's clause, citing a member's clause only where the spec permits recursive contract citation | |
| 5. Other views | `Nat::IncreasingTo`, `Nat::BoundedDistance` (control flow: "one exact subtraction over parameters and integer constants"), `in lower..=upper`, declared `measure`s, lexicographic products | `Slice::Length` (collections lane) |
| 6. Storage across a back edge | Record formals on a cycle as structural block parameters; write log across a back edge | references on a cycle (references lane) |

A fused graph proves its entry machine's `ensures` at every normal return using
normal return obligations, and each member is also checked as its own entry.
Internal jumps add no guarantee. Citing a recursive contract as an induction
hypothesis is a separate check requiring strict descent on that exact edge.

Out of scope for this lane: non-tail recursion ("valid in proof/compile-time
use and rejects runtime lowering", owned by the proofs lane), proof-only
recursion components, progress profiles and provider premises, and
cross-package recursion (unsupported by spec).

## One route, no second carrier

AGENTS.md stop rule 6 governs every item above:

- Every loop entry uses `ArrivalInvariant`. Back edges do not get
  `CallRequirement` (there is no lowered call), and entry jumps do not get a
  special kind.
- A member's `requires` appears once, as the head's row. The checker reads
  `scalar_block_invariants` directly, never the member's contract a second time.
- Every proof goes through `prove.rs` and `verify_obligation`. If the kernel
  lacks a rule needed for a rank comparison, report it as a finding rather than
  working around it.
- Acyclic joins (`terminal-psi-to-terminal-psi`, `joins`) landed on `main` first:
  lowering emits `ArrivalInvariant` on every edge passing arguments, and the
  checker records an inferred join predicate as a `BlockInvariant` row. Slice 1
  reuses this exact path: `arrivals::admit` checks a head's declared row before
  adding its `BlockInvariant`, and `joins::arrival_goal` builds the goal for
  heads and joins alike. The only difference is weakening: a failed join
  arrival weakens its inferred predicate to `Truth`, whereas a head's declared
  predicate is never weakened and fails compilation.

## Measures and acceptance

Track per slice:

1. **Rejection diagnostics.** Every must-reject test reports the failing
   obligation at the right source construct. Failed head arrivals read as call
   requirement errors; Slice 1 reports a failure once per member whose graph
   contains the cycle.
2. **Kernel-checked evidence** per obligation kind, with its denominator.
3. **Decisions keyed on text: 0.** Slice 2 enforces this by never reading the
   witness's text subjects.
4. **Silent drops: 0.** Every edge into a head has an obligation, asserted by a
   test over the edge table.
5. **Routes per obligation kind: 1.**
6. **Lines added** (production and test) per slice.

Name must-reject programs per slice, adding at most one focused
positive/negative pair beside its test under `tests/fixtures/`.
