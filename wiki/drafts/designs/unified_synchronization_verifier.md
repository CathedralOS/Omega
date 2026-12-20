# Unified Synchronization Verifier (Linear Tokens + Token-Wait DAG)

Omega's legacy deadlock checker has grown to **28,966 lines across 65 files** in
`source-rust/subsystems/compiler/psi/semantics/src/storage/synchronization/`.
Even after introducing `sync_model/` (~2,067 LOC), the trusted computing base
remained ~29k LOC because five legacy extractors (`lock_order/`, `private_cells/`,
`spin/`, `async_workers.rs`, `progress/`) stayed live to reverse-engineer
arbitrary unannotated raw-atomic spinloops, modular orbits, and lock scopes out
of lowered IR.

This document replaces those 28,966 LOC of reverse-engineering extractors with
a **data-first linear-token architecture**:

1. **Five sealed linear primitive types in `omega::core`** (`Lock`/`Guard`,
   `Obligation`/`Await`, `ChannelSender`/`ChannelReceiver`, `Permit`, and
   `InterruptMaskGuard`), powered internally by `{omega}/system`'s existing
   typed `AtomicWaitWake` and task-spawn boundary traits.
2. **Ordinary Omega linearity + `terminates`**, which automatically enforces
   release, fulfillment, channel closure, permit return, and interrupt restore
   — and automatically rejects unranked raw-atomic spin cycles with zero
   carve-outs.
3. **One ~300–500 LOC Token-Wait DAG kernel** using `may_overlap` place
   identity, plus three local soundness checks (no `crashes?` while holding a
   token, no `terminates?` back-edge while holding a token, no escaping tokens
   or forbidden `blocks?`/`suspends?`).

This design implements the contract in
[concurrency.md](../../spec/language/concurrency.md#linear-synchronization-primitives-and-the-token-wait-dag)
and [interrupt_obligations.md](../../spec/build/interrupt_obligations.md) within
the zero-copy side-table pipeline described in
[compiler_pipeline_architecture.md](compiler_pipeline_architecture.md) and
[check_on_lowered_form.md](check_on_lowered_form.md).

## Why the legacy checker kept blowing up

### Current measured footprint (`source-rust/.../storage/synchronization/`)

| Subsystem | Files | LOC | Role | Disposition |
| --- | ---: | ---: | --- | --- |
| `lock_order/` | 9 | 10,882 | Lock-order extraction, transfer, interrupt checks | Replace with Token-Wait DAG (~300 LOC) |
| `private_cells/` | 26 | 9,327 | Symbolic execution of private atomic waits | **Delete** |
| `spin/` | 13 | 5,874 | Raw atomic spin detection, scalar taint, `orbit.rs` | **Delete** |
| `sync_model/` | 4 | 2,067 | Layer 3 kernel (mirrored in `source/`) | Shrink to `may_overlap` + Token-Wait DAG |
| `async_workers*.rs` | 2 | 1,561 | `os_spawn` / `WorkerTask` wait matching | **Delete** |
| `progress/` | 3 | 711 | Wait predicate/condition extraction | **Delete** |
| `composition.rs` | 1 | 553 | Protocol composition wrapper | Fold into Token-Wait DAG |
| Glue (`component.rs`, `selected.rs`, `facts/`, `sync_executable*.rs`, `synchronization.rs`) | 7 | 1,991 | Glue and serialization | Trim to ~300 LOC |
| **Total** | **65** | **28,966** | | **Target: ~1,000–1,500 LOC (~95% reduction)** |

**External caller surface is tiny:** Only two sites in the entire Rust compiler
call `storage::synchronization`:
- `source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/src/verdict/examination.rs` (`private_wait_failure`, `check_installed_interrupts`)
- `source-rust/subsystems/compiler/psi/execution-inputs/providers/component/component.rs` (`component_lock_order`, `component_normal_effects`, `component_spin_wait`, `private_wait_failure`)

### Root structural cause

A small 500-line kernel fed by 27,000 lines of automatic IR extractors still has
a 27,500-line TCB. Trying to auto-infer deadlock freedom for arbitrary raw
atomic retry loops (`while x.load() != 69`, `compare_exchange` against
arbitrary predicates, modular orbits) inevitably created four leak classes:
1. Seams between five overlapping analyzers.
2. May-facts accidentally discharging Must-obligations.
3. Existential (`∃`) shortcuts on cycles (`waits.any(...)`, any-node `sti`).
4. Syntactic `==` instead of `may_overlap` on indexed/aliased places.

Moving synchronization obligations onto **linear types** eliminates automatic
`MustWrite` / `spin/` / `private_cells/` inference entirely.

## Target architecture

```mermaid
flowchart TD
    CORE["omega::core Linear Primitives<br/>Guard · Obligation/Await · ChannelSender/Receiver · Permit · InterruptMaskGuard"] --> CHECK
    SYS["{omega}/system Typed Traits<br/>AtomicWaitWake · TaskRuntime spawn (Linux/Windows/macOS/Cathedral)"] --> CORE
    subgraph CHECK["Small Compiler Checker (~300–500 LOC)"]
        R1["1. Linearity + terminates (existing)<br/>Must consume token; no terminates? back-edge; no crashes?"]
        R2["2. Escape & Blocking Discipline<br/>No shared-container/FFI escape;<br/>no blocks?/suspends? under InterruptMaskGuard;<br/>external blocks? allowed under Guard"]
        R3["3. Unified Token-Wait DAG<br/>Held token X at wait on Y => edge X -> Y<br/>over may_overlap PlacePath; require DAG"]
    end
    CHECK --> V["Verdict: Proved | Violated(cycle/rule) | Unproved(alias/unknown)"]
```

### 1. Five sealed linear primitives in `omega::core`

| Primitive | Status in `source/library/core/` today | Action |
| --- | --- | --- |
| `InterruptMaskGuard` | **Exists** in `core/hardware/interrupt.omg` (linear + `Active` domain) | Reuse directly; require `@InterruptMaskGuard` for IRQ-shared `Lock` acquire |
| `Obligation<T>` / `Await<T>` | Partial: `core/concurrency/reply.omg` has linear `Publication<'slot>` + `ReplyPair` | Add general linear `Obligation<T>` / `Await<T>` (`oneshot`, `fulfill`, `wait`) over `AtomicWaitWake` |
| `Lock<T>` / `Guard<T>` | Missing (tests currently hand-roll raw `AtomicU64` guards) | Add sealed `Lock<T>` + linear `Guard<T>` (`acquire`, `release`) over `AtomicWaitWake` |
| `ChannelSender<T>` / `ChannelReceiver<T>` | Missing (`generator.omg` is cooperative/single-threaded) | Add bounded linear `ChannelSender<T>` (`send`, mandatory `close`) + `ChannelReceiver<T>` (`receive -> Item(T) \| Closed`) |
| `Permit<Pool>` | Partial: `StripPool` is linear; `WorkerPool` uses raw atomic slots | Add general linear `Permit<Pool>` (`acquire_permit`, `release_permit`) and wire `WorkerPool` |

### 2. Four compiler rules (zero new keywords, zero `build.omg` enums)

1. **No crashing while holding a token:** A scope with a live `Guard`,
   `Obligation`, `ChannelSender`, `Permit`, or `InterruptMaskGuard` must omit
   `crashes?` (unless trapping aborts the entire process/domain). No poisoned
   locks.
2. **No `terminates?` back-edge while holding a token:** Bounded
   `terminates by` recursion holding a token is legal; carrying a live token
   across a `terminates?` back-edge is rejected.
3. **No escaping tokens & blocking rules:**
   - Linear sync tokens cannot be stored into shared containers or passed across
     foreign FFI boundaries.
   - Holding `InterruptMaskGuard` bans all `blocks?` and `suspends?`.
   - Holding `Guard`, `Obligation`, `ChannelSender`, or `Permit` permits
     external `blocks?` / `suspends?` I/O (foreign calls cannot receive Omega
     sync tokens, and any Omega callback passed across FFI is checked by its
     own contract), while all internal Omega waits (`acquire`, `wait`,
     `receive`, `acquire_permit`) go straight into the Token-Wait DAG.
4. **Unified Token-Wait DAG:**
   - Keep `PlacePath` + `may_overlap` from `sync_model/`.
   - For every point where a participant holds live token `X` and waits on `Y`
     (`acquire`, `wait`, `receive`, `acquire_permit`), add edge `X -> Y`.
   - For IRQ preemption, holding `Guard(A)` without `InterruptMaskGuard` when an
     installed IRQ handler acquires `Guard(B)` adds `A -> B`.
   - Accept iff the graph is a DAG (no cycles, no self-loops). Same-array
     indexing (`locks[i]`, `locks[j]`) self-loops as `Unproved` unless ordered
     (`requires i < j` or an ordered-acquire helper).

### 3. Raw `Atomic<T>` and foreign/OS boundaries

- **Raw `Atomic<T>`:** Zero carve-outs. One-shot reads, counters, unconditional
  fresh-load CAS retries, and polling inside a `terminates?` loop holding no
  sync tokens remain valid. Unranked raw-atomic retry cycles in a `terminates`
  machine are rejected by ordinary `terminates by`—no `spin/` exemption.
- **Foreign / OS boundaries:** No `ForeignSync` enum in `build.omg`, no integer
  arg indices, no new `reaches` primitive. Ordinary non-blocking C calls need no
  annotation; blocking OS I/O calls already carry `blocks?`/`suspends?`; and the
  three OS sync operations (word wait, word wake, spawn) bind through their
  existing typed boundary traits in `{omega}/system`. Works identically on
  Linux, Windows, macOS, and Cathedral.

## Audited migration plan (6 concrete tasks)

Audit of `source-rust/application/tests/runtime/` found **117 `#[test]` cases**
across 25 files (`source/application/tests/` has 0 sync tests; `OWNER_QUESTIONS.md`
and `TASKS.md` have 0 open sync items):
- **15 tests (4 files)** — pure lock-order / guard-scope (`atomic_guard.rs`,
  `independent_guard_*.rs`, `controlled_schedule.rs`): migrate to `Lock`/`Guard`.
- **30 tests (5 files)** — worker pool / request-reply / task-generator
  (`os_threads_worker_pool.rs`, `synchronization_execution.rs`,
  `request_reply.rs`, `caller_owned_generators.rs`, `task_lifecycle_claims.rs`):
  already mostly linear; migrate `request_reply.rs` to `Obligation`/`Await`.
- **44 tests (12 files)** — raw atomic spin-wait / `private_cells` / `spin/orbit`
  (`atomic_acquisition.rs`, `inspected_synchronization.rs`, `atomics_stress.rs`
  spin subset, `independent_{atomic_store,compared_inputs,component,conditional_store,guarded_word,scalar_results,scalar_samples}.rs`,
  `deferred_readiness.rs`): either flip to expect `Unproved` / `terminates`
  rejection (for raw atomic waits) or rewrite to `Lock`/`Obligation`/`Channel`.
- **28 tests** — non-deadlock atomic width/ordering/component/clock tests: untouched.

### Ordered task sequence

1. **Task 1 — Core linear primitives (`source/library/core/concurrency/`):**
   Implement sealed `Lock<T>`/`Guard<T>`, `Obligation<T>`/`Await<T>`,
   `ChannelSender<T>`/`ChannelReceiver<T>`, and `Permit<Pool>` over
   `AtomicWaitWake` and `TaskRuntime`, reusing existing `InterruptMaskGuard`.
2. **Task 2 — Token-Wait DAG & 4-rule checker (`source-rust/.../sync_model/`):**
   Slim `sync_model/` to `PlacePath`/`may_overlap` + the ~300–500 LOC Token-Wait
   DAG and 4 local rules (no `crashes?`, no `terminates?` back-edge, no escape /
   blocking discipline, DAG check).
3. **Task 3 — Cut over the 2 Rust compiler callers:**
   Rewire `examination.rs` and `component.rs` to the new checker.
4. **Task 4 — Triage & migrate the 89 sync tests (15 + 30 + 44):**
   Migrate lock/channel/obligation tests to the 5 core linear types, add negative
   regression tests for all 4 rules (including IRQ preemption), and flip raw
   atomic spin-wait tests to expect rejection.
5. **Task 5 — Delete ~27,000 LOC of legacy analyzers:**
   Remove `private_cells/` (9,327 LOC), `spin/` (5,874 LOC), `async_workers.rs`
   (1,561 LOC), `progress/` (711 LOC), and the legacy `lock_order/` analyzer
   (~10,500 LOC).
6. **Task 6 — Mirror into `source/subsystems/compiler/03_check/`:**
   Update `source/subsystems/compiler/psi/semantics/storage/synchronization/`
   and `sync_and_borrows_verifier.omg` to match the ~400-LOC Token-Wait DAG 1:1
   and verify Rust/Omega differential parity.
