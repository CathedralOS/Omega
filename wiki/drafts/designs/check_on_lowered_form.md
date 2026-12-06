# Check on the lowered form

Lower typed source to explicit values, places, operations, and control-flow
edges; check that form; and publish the exact checked module and evidence.
There is one source-checking verdict and no fallback checker.

This note records the architecture and repair constraints.
[Pipeline ownership](../../../omega-rust/pipeline.md) defines stage boundaries;
`LOWERED-FORM-CHECKER` in [TASKS.md](../../../TASKS.md) tracks implementation.

## Why the order matters

A checker working directly on source trees must model evaluation order, storage
versions, aliases, and control flow itself, and lowering then rebuilds the same
answers. Each syntax shape becomes another chance to drop a fact or keep it
after its premises expire.

Explicit operations and exact value and place identities give each check one
meaning regardless of how the operand was written. The IR carries the
relationship directly instead of needing a recognizer per syntax shape.

## The decision

1. **Lower first.** Lowering reads resolved, typed decisions and builds
   unsealed Terminal Psi from structure alone. It never uses checker facts to
   pick meaning or claim a proof passed.
2. **Check there.** The lowered-form checker derives all obligations from that
   module. Proof search builds kernel-checked evidence; ownership, loans, and
   structural rules run their own checks. Missing evidence or unsupported
   features fail compilation.
3. **Publish what was checked.** Publication keeps the exact admitted module,
   contracts, subjects, and evidence. Optimizations obey
   [optimization ordering](../../spec/terminal-psi/product.md#optimization-ordering);
   a prior verdict never validates a changed module automatically.

Psi 00–04 own parsing, resolution, typing, and preparation. If they pass only a
name where lowering needs a resolved declaration, fix the stage that lost it.
Never add name matching downstream, another evaluator in preparation, or a
source reader in the backend.

Sharing a crate does not change semantic ownership. Crates may share numeric
helpers and data types, but moving duplicate declaration selection or proof
checking into a shared crate does not make it right.

## The model the checker holds

| Information | Meaning |
| --- | --- |
| Values | Each evaluated value has a stable identity. Later writes never alter facts about a captured value. |
| Places | Storage and its current value are distinct. Writes update the mapping; dynamic projections retain the index captured at formation. |
| Possible targets | Possible aliases and call targets form conservative sets. Missing data means unknown, never empty. |
| Obligations | Ownership, loans, restore windows, and qualification duties bind to exact subjects with strict rules and cannot be freely copied like logical facts. |
| Calls and edges | Entry, substitution, writes, outcomes, and return handback are explicit; each contract rule keeps its meaning. |

[Fact validity](../../spec/terminal-psi/fact_validity.md),
[ownership](../../spec/terminal-psi/ownership.md),
[loans](../../spec/terminal-psi/loans.md), and
[control flow](../../spec/terminal-psi/control_flow.md) define these rules.

Facts cannot pick another operator, rename a type, or alter a specialization
key. Canonical identity and proved compatibility stay separate.

The checker uses a machine's declared parameter types, domains and written
preconditions to check its body. This includes private helpers with a single caller.
At a call, the caller proves the callee's preconditions and may rely on its
written guarantees. Calls through an abstract requirement use that requirement's
contract even when its implementation is visible. See the
[explicit call-contract rules](../../spec/language/state_contracts.md#explicit-call-contracts).

## The gate

These are ongoing correctness rules, not a pause on work or an excuse to revive
an older checker.

**Correct scope.** Check every declaration in selected validation subjects plus
their full dependency closure, including executed preparation and Build
entries. Unused declarations inside a subject must still be valid. An unused
dependency does not become a subject merely because it is bundled. Follow
[validation subjects](../../spec/build/validation_subjects.md).

**Complete obligations.** The checker never trusts a producer's list to be
complete. Independent negative tests remove an obligation, weaken its goal, or
attach it to another operation or value in the same module, and the checking
boundary must reject. Every reachable normal return owes its postconditions; an
unreachable path never excuses a reachable one.

**Generic validity.** Check each generic declaration under its full
requirements for all valid instantiations, not just current call sites.
Specialization keeps exact binder substitutions and evidence links. Reused
proofs must satisfy target obligations directly without repeating proof search.
Cross-build reuse follows
[producer admission](../../spec/terminal-psi/product.md#publication-and-separate-consumption),
not blanket replay or a prior pass flag.

**Real completion.** Every new mechanism needs an end-to-end user and a
negative test hitting the target check. Native/Psi agreement checks tested
execution, not a source-meaning bug shared by both engines. Independent
boundary checks remain separate. An isolated helper or deleted path does not
finish the original program.

### One meaning per obligation

Define each proof goal once from its operation and exact operands. Multiple
proof procedures may discharge it, each supplying checked evidence. Never
invent different rules for parameters, fields, locals, call results, joins, or
constants.

The [automatic proof floor](../../spec/proofs/contracts.md#required-automatic-discharge)
lists what every conforming checker must prove without hints. Failing inside
that floor is a checker bug, not a reason to raise a search budget. Beyond it,
distinguish refuted goals, unproved goals, and resource exhaustion.

### The library is a dependency, not a subject

Bundling does not widen scope. Consumer builds check only what their subjects
and selections demand. A library is checked in full when it is itself a
validation subject, as in release validation of bundled libraries. Reuse obeys
[compiler storage](../../spec/build/compiler_storage.md): build-local memory or
explicitly admitted published artifacts, never an implicit cross-build cache.

### Lane order

Follow [TASKS.md](../../../TASKS.md) priority. Fix the shared mechanism
blocking the assigned program, carry it through publication and execution, and
return to the original program after each checkpoint. Independent settled
mechanisms can run in parallel. Do not spread a speculative design across
implementations before one independently checked end-to-end path works.

Unsupported combinations are unfinished work. Accepting them via an unchecked
fallback, weakening rules, or copying semantics into another producer is not a
fix.

<a id="census-of-evidence"></a>

## Lessons to preserve

Keep exact selections and subjects instead of rebuilding them from text. Keep
captured-value facts separate from mutable storage. Model semantic
relationships instead of adding a case per syntax position. Every step returns
a result or an explicit refusal; absence is never acceptance. Test obligation
coverage alongside proof validity. Measure progress by delivered programs and
guarantees, not lines of code or historical agreement with a deleted checker.

[Stage trust](stage_trust.md) defines what downstream stages may rely on.
Historical censuses, retired gates, fallback designs, and migration logs stay
in Git; they are not current compiler rules.
