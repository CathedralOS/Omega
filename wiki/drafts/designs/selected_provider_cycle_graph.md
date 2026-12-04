# Cycle checking after provider selection

Ratified 2026-11-12 as `applied-provider-cycle-selection`. Check each provider's
body and contracts on its own, then check provider dependency cycles using only
the wiring actually selected by the build. Being eligible to satisfy a
requirement does not add a call edge to every candidate implementation.

The rules live in [synchronous invocation](../../spec/language/effects.md#direct-synchronous-invocation)
and [provider selection](../../spec/build/provider_selection.md#build-owned-target-selection).
This replaces the old rule that rejected cycles among providers only a
hypothetical future Build could wire together. Apply it uniformly to both
generic and nongeneric providers, not as a one-sample exception.

Remaining implementation work belongs to **ENTRY-CONTENT-ROOTS** in
[TASKS.md](../../../TASKS.md). This note records acceptance criteria and
migration work, not finished code or test runs, and changes no syntax,
fixtures, diagnostics, or ledgers.

## Independent source checking

The compiler still checks every implementation's types, ownership,
preconditions, effects, and guarantees across all valid applications — unselected
code never goes unchecked. Inside a generic body, a call to a requirement keeps
its exact static arguments and symbolic context:

```text
FirstStage<Phase>::read -> requirement Stage<2>::read
```

Source checking never fans that requirement call out to every eligible provider.
An independently checked library can keep unresolved requirements for its
consumer to bind. Direct calls to concrete machines stay concrete edges and
follow normal recursion rules regardless of Build.

## Selected composition

During composition, resolve each requirement edge to the provider selected for
that exact requirement application and target. These two configurations yield
different graphs:

```text
Stage<1> -> FirstStage<1> -> Stage<2> -> SecondStage<2> -> return
    accept: no selected provider cycle

Stage<2> -> FirstStage<2> -> Stage<2> -> ...
    reject: selected provider self-reentry
```

`Stage<1>` and `Stage<2>` are separate slots. Never erase generic arguments or
target identities into a graph keyed only by declaration name. Adding an unused
eligible provider must not change any selected call target.

The graph must include every synchronous call allowed by the contracts —
helpers, callbacks, runtime alternatives, and native envelopes. One passing run
does not prove safety. Unknown or abstract summaries keep their conservative
bounds and never default to empty. Executable composition resolves required
providers and checks `invokes` coverage, acyclicity, and all resource, stack,
authority, trust, and lifecycle rules. Swapping a provider re-runs every
affected check before accepting the new wiring.

## Termination and migration

Cycles among selected providers stay forbidden unless an explicit `terminates`
promise covers them; this decision does not relax that rule. Legal tail
recursion is not automatically a provider cycle, and an acyclic provider graph
does not by itself prove an internal loop terminates. Keep those checks
distinct under the
[termination rules](../../spec/language/termination.md#calls-and-productive-loops).

Every public or inherited promise still needs valid progress evidence. Keep any
provider-dependent premise explicit until discharged; selection cannot silently
strengthen an abstract contract or let two providers justify each other in a
circle.

The negative test `fail/termination/unselected_implementation_reentry_rejected`
mixes two issues: an unselected alternative enters a ranked `walk`, and `walk`
calls a requirement with no termination guarantee. Do not flip the whole test to
pass. Split candidate-graph construction from the missing termination guarantee
so genuinely unproved promises stay rejected, while obeying the repository's
frozen-facts and new-source limits.

## Acceptance

- `pass/capabilities/selected_applied_synchronous_chain_exit` compiles with
  `FirstStage<1>` and `SecondStage<2>` selected and returns 73 with native/Psi
  agreement on its hosted targets, with no extra termination annotation just to
  dodge a phantom candidate edge.
- Switching `Stage<2>` to `FirstStage<2>` rejects the self-reentry cycle even
  when neither side writes `terminates`. Keep tests for both cross-provider
  cycles and direct self-reentry.
- Adding an unused eligible generic or nongeneric provider adds no edges to the
  selected product. Broken bodies and false guarantees still fail to compile
  whether selected or not.
- Distinct generic applications and target selections keep distinct graph nodes;
  verify forwarding through helpers and callbacks does not collapse them onto
  the trait or machine name.
- Libraries keep symbolic requirement dependencies until Build selection;
  executable composition rejects missing, ambiguous, cyclic, cross-target, or
  unadmitted providers. Direct calls stay concrete and legal recursion keeps its
  current behavior.
- Every callback or runtime target allowed by the contract envelope enters the
  cycle check. An opaque native envelope or missing summary never defaults to
  an empty graph, and one safe run never excuses another possible path.
- Replacing a provider invalidates and rechecks the affected closure along with
  `invokes`, resource, and admission checks; an earlier acyclic wiring cannot
  certify a cyclic replacement. Source and saved-artifact builds agree on
  selected applications and call summaries.
- Split the old ranked negative test according to its contract and wiring
  intent, without weakening termination checks, relaxing ranked obligations,
  adding ambient boundary guarantees, or allowing circular proofs.

This design adds no runtime guard, provider-selection keyword, annotation, or
enumeration of hypothetical consumer builds. Ship implementation and execution
tests before claiming it done.
