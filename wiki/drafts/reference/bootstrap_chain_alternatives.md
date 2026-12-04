# Comparing shorter bootstrap chains

These reference notes cover bootstrap topology, root auditability, checker
placement, and the first Omega compiler. They propose no change and request no
implementation; delete them once concrete measurements supersede them.

The [selected chain](../../../bootstrap/README.md) remains Alpha, Beta, Gamma,
Delta, Epsilon, and Omega. Its functional Gamma evaluator is written in Beta,
and the admitted Beta compiler plus exact self-reconstruction remain part of the
root argument. Nothing here reopens rejected prototypes or alters those
decisions.

## Tradeoffs

Optimizing each rung in isolation can miss a simpler whole chain, while removing
rungs can push more compiler and proof complexity into the trusted root. Knowing
how bytes were built does not automatically make them easy to audit, and a
large opaque evaluator tape does not become cheaper to review by treating its
readable source as optional.

## Comparison axes

If a real compiler workload or proof obligation exposes a major cost, compare
the current chain (and simpler refactors of it) against only the relevant
alternative:

| Alternative | Required evidence before selection |
| --- | --- |
| Compile the first functional language instead of interpreting it | Lowering, layout, emission, and execution proofs together cost less to audit than the interpreter; faster speed alone is not enough unless the interpreter is unusable. |
| Write the first Omega compiler in an earlier functional language with no upper bridge | The full first Omega compiler plus its resource and proof costs beat the bridge language, its implementation, and both edges combined. |
| Use a state-machine style for the same compiler workload | Simpler runtime state and clearer bounds outweigh the extra control flow and recursive-data plumbing. (This does not authorize reviving the retired Delta dialect.) |
| Replace Alpha with per-platform native seeds | All native seeds plus their equivalence argument cost less to audit than Alpha plus its admitted artifacts. |

Root artifact, interpreter vs. compiler, source style, checker placement, and
upper bridge are independent axes — not a mandate to build every combination.
Terminal Psi is a product compiler boundary, not automatically a bootstrap rung;
any comparison using it must include its lowerer and authority contract.

Follow the [whole-chain comparison contract](../../../bootstrap/MINIMIZATION.md#constraints-on-comparisons).
For any serious candidate, give independent reviewers the declared audit package
and the same bounded mutation test across instruction decoding,
arithmetic/allocation bounds, control transfer, parsing, emission, and proof
admission. Record how long it takes to spot and isolate injected bugs plus any
claims that cannot be checked locally. Toy benchmarks never justify changing the
full compiler chain.

## Evidence needed for a future proposal

No alternative here has yet shown lower total audit cost. Any future proposal
must identify the concrete workload motivating it, which trusted assumptions it
removes, and whether its full resource usage is feasible. Readable checker
source alone never validates the evaluator or compiler running it.

The [owner-escalation rules](../../../bootstrap/MINIMIZATION.md#owner-escalation)
and [new-language approval boundary](../../../AGENTS.md#scope-and-escalation)
apply to experimental replacement languages as well. Running a comparison never
pre-approves new opcodes, axioms, accelerators, weaker observations, or parallel
chains. Keep rejected prototypes and measurement logs in Git history, not in
these notes.
