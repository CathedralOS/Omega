# Invariant repair facts

Repair helpers should compose through ordinary `requires` and `ensures`, and
fresh facts after a write should re-prove named predicates. This ratified
clarification and call-frame extension (2026-11-05) keeps the lender's restore
duty without losing valid facts, and adds no repair syntax or runtime op.

Normative rules: [contract-based repair](../../spec/language/dependent_values.md#contract-based-repair),
[completion contracts](../../spec/language/state_contracts.md), and
[casts on mutable views](../../spec/language/domains.md#mutable-views).
Implementation belongs to **DOMAIN-ACCESS-AUTHORITY** in
[TASKS.md](../../../TASKS.md).

## Remaining implementation and acceptance

- Re-prove predicate-only domain membership from its defining conditions after
  a write, using the shared prover and checked helper postconditions. A named
  domain and the same inline predicate must produce the same proof goal. Keep
  routed construction, access, and cleanup limits—never grant authority just
  because a predicate holds.
- Support composed repairs for unqualified owners and owners or fields declared
  `ValueType in Domain`: entry facts, weaker intermediate contracts, successor
  postconditions, and restored handback. A successor's guarantee proves
  completion, never its own entry check. Preserve substitutions, backing
  storage, loans, and value versions through the pipeline.
- Allow unrelated calls during a repair window only when access, effect, and
  outcome checks rule out reading, interfering with, exposing, or releasing the
  broken value. Reuse existing frame analysis—an empty write set alone is not
  enough. Cover argument evaluation, callbacks, capability state, suspension,
  and cancellation; unknown effects never get an exemption.
- Apply predicate-only weakening to compatible borrowed views without an extra
  explicit cast. Keep reference mode, lifetime, and lender duties intact; never
  drop policy, routed provenance, or default-domain obligations.
- Keep rejecting invalid entries for default-domain values and unfinished
  construction. Reusing postconditions for completion never allows passing a
  broken value to a callee expecting a valid one.

## Regression evidence

The exploratory `p1`/`p2` pair states the baseline test: starting from equal
bounded fields and writing `right = left + 1`, prove both a named predicate
matching `left <= right + 1 && right <= left + 1` and the same inline
arithmetic. Bound inputs so overflow does not interfere.

The `a5` family mutably borrows a qualified owner, breaks a named balance
predicate in step one, and repairs it in a terminal successor that promises
membership back. Require full acceptance and execution—one remaining error does
not prove other checks passed. The unqualified-owner twin must also promise the
invariant back, not just check one runtime result. These probe names state
regression intent, not fixture paths or fresh test runs.

Keep negative controls for missing guarantees, failed entries, wrong subjects,
stale facts, unproved cycles, conflicting loans, and invalid default domains.
Pair allowed unrelated calls with read-only observers and overlapping or
capability effects that reject. Test reference weakening on pure predicates and
retained-policy domains.

Reuse fixtures and samples across the nine value places, adding a focused
non-`facts/` pair only where needed. Verify Terminal and native execution on
hosted targets and check carried evidence. Measure checking cost on simple and
composed repairs against a fixed baseline; reuse canonical facts instead of
re-expanding whole predicates. This promises sound composition, not a speedup.
