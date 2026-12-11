# Unified Synchronization Verifier

Omega's deadlock checker currently spans 19,480 lines across 37 files in
`source-rust/subsystems/compiler/psi/semantics/src/storage/synchronization/`.
Across 32 adversarial audit passes and 64 live deadlock test programs, almost
every escape came from the same structural problem: five overlapping heuristic
checkers each reinvent path identity, mix May-facts with Must-facts, and use
existential shortcuts on cycles. This document replaces those five checkers
with a three-layer architecture built around one canonical place algebra, one
uniform May/Must participant summary, and a small (~500-line) universal
witness-checking kernel that can be audited in `source-rust/` and proof-checked
in the Omega-written compiler (`source/subsystems/compiler/`).

This design implements the protocol-proof contract in
[concurrency.md](../../spec/language/concurrency.md#protocol-proofs) and
[interrupt_obligations.md](../../spec/build/interrupt_obligations.md) within
the zero-copy side-table pipeline described in
[compiler_pipeline_architecture.md](compiler_pipeline_architecture.md) and
[check_on_lowered_form.md](check_on_lowered_form.md).

## Why the current checker keeps leaking

### Current footprint

| Subsystem | Files | LOC | Role |
| --- | ---: | ---: | --- |
| `lock_order/` | 6 | 8,156 | Lock-order edges, protocol events, interrupt preemption, `enabled_by_handler` |
| `private_cells/` | 14 | 4,359 | Private-cell orchestration, activation stepping, wait readiness |
| `spin/` | 7 | 3,682 | Single-thread spin detection, scalar/control taint, modular orbits |
| `async_workers.rs` | 1 | 939 | `os_spawn` / `WorkerTask` reachability and wait-field matching |
| `progress/` | 3 | 716 | Wait comparison and condition extraction |
| `composition.rs` | 1 | 706 | Protocol composition and capacity interleaving |
| `component.rs`, `facts/`, `selected.rs`, `synchronization.rs` | 5 | 922 | Top-level glue and branch facts |
| **Total** | **37** | **19,480** | |

### Four recurring failure modes

1. **Seams between five separate checkers.** Bugs repeatedly hid where one
   analyzer bailed out or skipped an operation another analyzer relied on—for
   example, `private_cells` returning early before `lock_order` checked
   `os_spawn` callbacks (PR #9628), `spin/` skipping terminator invocations
   that `lock_order` followed, and `async_workers.rs` maintaining a separate
   place-origin tracker that aliased record fields on `EstablishRecord`.
2. **May-facts used to prove Must-properties.** Escapes consistently arose when
   a May summary ("this handler might write `wake_pending`", "this worker can
   reach a store", "this block might unmask interrupts") was used to discharge
   a Must requirement (PR #9472, PR #9628).
3. **Lossy abstractions and existential (`∃`) shortcuts on cycles.**
   - **Wrong wake bitmask (`R11_01b`):** A `StaticInterruptWork` handler calls
     `wake_pending.fetch_or(2, Publish)` while `claim_pending` tests
     `(prior & 1) == 1`. Collapsing `fetch_or` to "wrote a non-zero value"
     throws away the bitmask and accepts an infinite deadlock.
   - **Masked inner sub-cycle (`R11_02`):** An interrupt work loop runs
     `asm { cli }` and cycles through `wait -> choose -> masked_spin -> wait`
     without ever running `sti`, while a sibling branch `sleep` in the same SCC
     runs `asm { sti; hlt }`. Checking whether *any* node in the SCC unmasks
     misses the masked inner cycle.
   - **Multi-wait workers:** Checking `waits.iter().any(...)` instead of
     `waits.iter().all(...)` accepts a worker whose second wait is never
     discharged.
4. **Per-file equality (`==`) instead of overlap (`may_overlap`).** Whenever a
   cycle or preemption check compared `LockSubject` or `LockResource` with `==`
   instead of overlap, `locks[0]` vs `locks[lock_index]` or aliased `@Lock` references
   slipped past cycle detection (PR #9628).

## Target architecture

```mermaid
flowchart TD
    TP["Terminal Psi Module<br/>(CFG, atomics, asm, spawns, handlers)"] --> L1
    subgraph L1["Layer 1: Canonical Place & Overlap Algebra"]
        PA["PlacePath (root + projections)<br/>may_overlap(left, right) / must_equal(left, right)"]
    end
    L1 --> L2
    subgraph L2["Layer 2: Uniform CFG Dataflow Summarizer"]
        SUM["ParticipantSummary (main, worker, os_spawn, handler)<br/>• Must-writes: (PlacePath, WriteEffect)<br/>• Wait obligations: (PlacePath, ValuePredicate, MaskReq)<br/>• May-actions: LockEdge, Acquire, Write, MaskChange<br/>• Explicit Unknown / Diverges / Crashes flags"]
    end
    L2 --> L3
    subgraph L3["Layer 3: Small Universal (∀) Witness-Checking Kernel (~500 LOC)"]
        K1["1. Lock Rank & Preemption<br/>Strict partial order over may_overlap"]
        K2["2. Fixed-Point Wait Discharge<br/>MustWrite.implies(ValuePredicate)"]
        K3["3. Masked-Subgraph Acyclicity<br/>Delete Must-sti edges; require DAG"]
        K4["4. Capacity / Permit Rank<br/>Bounded resource acyclicity"]
    end
    L3 --> V["Verdict: Proved | Violated(witness) | Unproved(obligation)"]
```

### Layer 1: Canonical place and overlap algebra

Define one storage-location representation shared by every synchronization
check, grounded in Terminal Psi's storage, loan, and installed-context
identities:

```rust
enum PlaceRoot {
    Local(MachineId, LocalId),
    Formal(MachineId, ParamIndex),
    InterruptContext(TypeId),
    Static(GlobalId),
}

enum PlaceProjection {
    Field(FieldIndex),
    FixedIndex(u64),
    RuntimeIndex,
    Range(u64, u64),
    AllElements,
}

struct PlacePath {
    root: PlaceRoot,
    projections: SmallVec<[PlaceProjection; 4]>,
}
```

Two relations are defined once and tested for algebraic laws:

- **`may_overlap(left, right) -> bool`** (reflexive, symmetric): returns `true`
  whenever `left` and `right` can alias the same atomic cell at runtime (`locks[0]` and
  `locks[lock_index]` return `true`; `pair.first` and `pair.second` return `false`; two `Formal`
  parameters of the same call return `true` unless proved disjoint at the call
  site).
- **`must_equal(left, right) -> bool`** (implies `may_overlap(left, right)`): returns `true`
  only when `left` and `right` denote the exact same cell (never `true` across
  `RuntimeIndex`, `Range`, `AllElements`, or unproved aliases).

Negative checks (lock cycles, preemption, interference, invalidation) always
use `may_overlap`. Positive checks (discharging a wait or releasing a lock)
always use `must_equal`.

### Layer 2: Uniform participant summary with strict May/Must separation

Every concurrent participant—`main`, an `OwnedActivation` worker, an
`os_spawn` / `WorkerTask` callback, and a `StaticInterruptWork` handler—is
summarized into one `ParticipantSummary` by a single fail-closed CFG dataflow
pass.

#### Value predicate and write effect algebra

Wait exit conditions and atomic writes keep their exact predicate and bitmask
meaning instead of collapsing to booleans:

```rust
enum ValuePredicate {
    Eq(u64),
    Ne(u64),
    MaskEq { mask: u64, expected: u64 },   // (value & mask) == expected
    MaskNe { mask: u64, forbidden: u64 },  // (value & mask) != forbidden
    Unknown,                               // fail-closed: never discharged
}

enum WriteEffect {
    StoreConst(u64),                       // next_value = constant
    FetchOrConst(u64),                     // next_value = value | bits
    FetchAndConst(u64),                    // next_value = value & bits
    FetchAddNonZero,                       // monotonic increment when wrap is ruled out
    Unknown,                               // fail-closed: never discharges a wait
}
```

`WriteEffect::implies(&self, predicate: &ValuePredicate) -> bool` is pure and total:

- `StoreConst(constant)` implies `Eq(target)` iff `constant == target`, `Ne(target)` iff `constant != target`,
  `MaskEq { mask, expected }` iff `(constant & mask) == expected`, and
  `MaskNe { mask, forbidden }` iff `(constant & mask) != forbidden`.
- `FetchOrConst(bits)` implies `MaskEq { mask, expected }` iff
  `(bits & mask) == expected && (expected & !bits) == 0`, and implies
  `MaskNe { mask, forbidden: 0 }` iff `(bits & mask) != 0`. Under this rule,
  `fetch_or(2)` returns `false` for `(prior & 1) == 1` (`R11_01b`).
- `FetchAndConst(bits)` implies `Eq(0)` iff `bits == 0`, and implies
  `MaskEq { mask, expected: 0 }` iff `(bits & mask) == 0`.
- Anything involving `Unknown`, `CompareExchange`, or `FetchOrConst(0)` returns
  `false`.

#### Strict Must-lattice rules

- **Branch join:** `Must` sets are intersected; a `MustWrite` survives only if
  every incoming path executes it with a compatible `WriteEffect` and no
  subsequent `may_overlap` write kills it.
- **`Terminator::Crash`, divergence, or unknown calls:** clear outgoing `Must`
  facts and set `may_crash` / `may_diverge` / `has_unknown_call`.
- **No promotion:** a `May` fact never promotes into a `Must` fact (for
  example, `Rflags` writes or May `enables_interrupts` never become
  Must-unmasked).

### Layer 3: Small universal (`∀`) witness-checking kernel

Given `ParticipantSummary` records for a closed composition, one ~500-line
kernel runs four universal checks:

1. **Lock order and preemption.** Collect every `LockEdge(outer_lock -> inner_lock)` from nested
   acquires and from interrupt preemption (holding `outer_lock` while `MayUnmasked` when
   an installed handler acquires `inner_lock`). Reject if any cycle exists under
   `may_overlap` adjacency (including self-edges where `may_overlap(outer_lock, inner_lock)`), or
   if any participant holds a lock across an unknown call, return, or unrelated
   wait.
2. **Monotone fixed-point wait discharge.** Seed initial state from stores
   proved to run before all concurrent participants start. Start `unblocked`
   with participants that have zero unsatisfied waits and
   `!may_diverge && !may_crash && !has_unknown_call`. At each step, discharge a
   wait `(wait_place, exit_predicate)` only if initial state satisfies `exit_predicate` without
   conflicting interference, or an `unblocked` participant (or an installed
   handler when Check 3 passes) has a `MustWrite(write_place, effect)` with
   `must_equal(wait_place, write_place)` and `effect.implies(exit_predicate)` and no conflicting
   unprotocolled reset. A participant enters `unblocked` only when **all** of
   its waits are discharged (`∀`). Reject if any wait remains undischarged at
   fixed point.
3. **Universal masked-subgraph acyclicity.** For any `StaticInterruptWork` loop
   relying on an interrupt handler, build the intraprocedural + tail-call CFG
   with edges labeled `MustUnmask` (executes `sti` or a
   `definitely_enables_interrupts` callee without a trailing `cli`) vs.
   `StaysMasked`. Delete all `MustUnmask` edges and run $O(V + E)$ cycle
   detection on the remaining masked subgraph. Accept only if the masked
   subgraph is a DAG (modulo strictly consumed wake-claim self-edges that
   transition to the idle sleep path on the next iteration). This rejects
   `R11_02` and every nested masked sub-cycle in one check.
4. **Capacity and permit rank.** Check bounded pool permits
   (`Capacity(pool, permit_count)`) in the same acyclicity kernel so cross-pool AB-BA
   permit cycles and same-pool multi-permit exhaustion fail uniformly.

## Guarantee and explicit boundaries

Per [concurrency.md#default-admission-obligation](../../spec/language/concurrency.md#default-admission-obligation),
this architecture is **100% sound (zero internal synchronization deadlock
escapes)** for closed Omega programs under four explicit boundaries:

1. **Completeness (false positives), not false negatives.** Deadlock freedom is
   undecidable in general, so safe programs that rely on data-dependent
   invariants outside `ValuePredicate` fail closed until the library publishes
   an explicit checked protocol contract.
2. **Non-synchronization hangs.** Pure `terminates?` scalar loops with no
   synchronization waits, livelock, and OS scheduler starvation are outside
   synchronization deadlock.
3. **Admitted external and hardware premises.** Proofs rely on explicitly
   admitted external contracts (for example, that hardware delivers an armed
   interrupt after `sti`, or that a foreign provider obeys its declared
   protocol).
4. **Faithful Layer 2 extraction.** Shrinking the trusted extraction surface
   from 19,480 LOC across five analyzers to one fail-closed CFG pass (where any
   unrecognized operation emits `Unknown`) makes soundness auditable.

## Why this pays off in the Omega-written compiler

In `source-rust/`, the small kernel serves as the 1:1 differential oracle. In
`source/subsystems/compiler/03_check/`, the ~500-line kernel is small and pure
enough to carry Omega `requires` / `ensures` and `terminates` contracts on the
checker itself:

- `may_overlap` symmetry and reflexivity, and `must_equal(left, right) => may_overlap(left, right)`.
- `WriteEffect::implies` soundness against bit-vector semantics.
- Fixed-point loop termination via strictly growing `unblocked` cardinality.
- Masked-subgraph DAG check termination over a finite vertex set.

## Phased migration plan

1. **Phase 0 + Phase 1 (Foundation & live-escape closure):** Introduce
   `sync_model/` (`PlacePath`, `may_overlap`/`must_equal`, `ValuePredicate`,
   `WriteEffect::implies`, and `masked_subgraph_acyclic`) in `source-rust/` and
   wire it into `StaticInterruptWork` to close `R11_01b` and `R11_02` with
   regression tests.
2. **Phase 2 (Unified kernel adoption):** Implement the ~500-line universal
   witness-checking kernel in `sync_model/kernel.rs` and route `lock_order`,
   `async_workers`, `OwnedActivation`, and `composition` through it, eliminating
   the remaining `async_workers` reachability-vs-must and `waits.iter().any`
   gaps.
3. **Phase 3 (Legacy deletion & Omega-compiler port):** Fold `private_cells/`
   and `spin/` into the unified Layer 2 summarizer, delete the duplicated
   checkers, and mirror `sync_model/` into `source/subsystems/compiler/03_check/`.
