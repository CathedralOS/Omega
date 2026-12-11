# 0002: Checked process-lifetime mutable static storage

Draft proposal — not accepted syntax, architecture, or an implementation
prerequisite. Deferred for an owner discussion because the competing options
trade off capability tracking, multi-instancing, parallel testing, and
component hot-swapping.

Affected spec sections:
[constants](../spec/language/constants.md),
[concurrency](../spec/language/concurrency.md),
[entry roots](../spec/build/entry_roots.md),
[external roots](../spec/build/external_roots.md),
[component publication](../spec/build/component_publication.md), and
[provisioned storage](../spec/resources/storage.md).

## Problem

Omega forbids ambient mutable `static` storage
([constants.md](../spec/language/constants.md#materialization)): long-lived
mutable state must pass through parameters, foreign context pointers
(`plugin_data` / `user_data`), or installed entry contracts.
([PR `#7730`](https://github.com/CathedralOS/Omega/pull/7730) ratified C-ABI
shared-library exports under `foreign-shared-library-exports` while keeping
that ban.)

The open question is broader than DLLs: **should Omega support "provably safe"
process-lifetime mutable globals (like an `Arc<RwLock<State>>` singleton or checked
`static mutable`)?**

Omega already has most of the soundness pieces needed:
- Zero-valid initialization (ZII) or constant initialization prevents static
  init-order bugs.
- Mandatory lock-order, deadlock, and re-entrancy checks
  ([concurrency.md](../spec/language/concurrency.md#default-admission-obligation),
  [external_roots.md](../spec/build/external_roots.md#admission-and-removal))
  actually work *better* on one statically known lock than on heap locks.
- Adding static accesses to `reaches` keeps `reaches none` pure and preserves
  authority visibility.

The tension is architectural, not soundness: whether making process-wide
singletons easy — or hiding them behind provider plumbing — breaks
multi-instancing, parallel tests, library isolation, and hot-swapping.

## Competing designs and trade-offs

Code snippets below are illustrative candidates only, not accepted syntax.

### Candidate A: Keep mutable static globals forbidden (status quo)

Keep [constants.md](../spec/language/constants.md#materialization) unchanged:
no globally nameable mutable state, even behind atomics or locks. Entries,
allocator extents, or service instances own synchronized state (`RwLock`,
`Mutex`, `Atomic` cells) and pass it explicitly or via foreign context pointers.

- **Pros:** Guarantees multi-instancing, parallel tests, clean hot-swapping,
  and zero hidden coupling between callers.
- **Cons:** Leaves stateless C callbacks lacking a context pointer (and true
  hardware/kernel singletons) with no built-in global storage.

### Candidate B: `reaches`-gated static service provider backed by Build-allocated `.bss`

Keep `static` out of source; let `build.omg` bind compiler-sized, zeroed `.bss`
storage to a private `boundary trait` cell holding a synchronized type
(`RwLock<State>` / `Atomic<Value>`):

```text
boundary trait SynthStateCell {
    machine cell() -> @|sync|::RwLock<SynthState> reaches none crashes none;
}

// build.omg
Build::bind_static_storage::<|state|::SynthStateCell>(builder, windows_x86_64);
Build::select_provider::<|state|::PluginState, |state|::StaticPluginState>(builder, windows_x86_64);
```

- **Pros:** No new source syntax; `reaches none` stays pure; authority audits
  see `PluginState`; tests can swap in mocks via `build.omg`.
- **Cons:** Heavy ceremony that treats internal program state like a foreign
  library just to hide a singleton.

### Candidate C: Strictly checked `static mutable` in the language

Add `static` / `static mutable` syntax automating Candidate B under strict
rules:
1. Accessing the static adds it to inferred `reaches` (disallowed in
   `reaches none`).
2. Must use ZII or constant initialization.
3. Must hold either a checked synchronized type (`Atomic`/`RwLock` checked for
   lock order, deadlock, and re-entrancy) or a closed-program proof of
   single-context, non-reentrant exclusivity.

- **Pros:** Removes provider boilerplate for real singletons with full memory
  and concurrency safety.
- **Cons:**
  - **Multi-instancing & testing:** One per-process copy complicates parallel
    tests and running multiple instances of a subsystem.
  - **Hidden shared state:** Unrelated libraries importing a third library with
    a `static mutable` silently share mutable state.
  - **Hot-swappability:** Replacement must either fuse components sharing
    static state into one cohort or define a drain/migration protocol.
  - **Brittle unlocked checks:** Proving single-context exclusivity requires
    whole-program knowledge, so adding a thread or callback elsewhere can break
    a previously valid library.

## Owner review concerns (2026-12-01)

Zac and Jarod deferred Candidates B and C for a dedicated discussion, raising
four concerns:

- **Disguised singleton plumbing:** Backing a private provider with `.bss`
  (Candidate B) treats part of a program like a foreign library just to hide a
  singleton; if Omega ever supports this, explicit checked `static mutable`
  (Candidate C) is more honest.
- **Threat to hot-swappability:** Any feature that breaks hot-swapping is
  suspect — a niche edge case must not undermine a core guarantee.
- **Secret shared state:** Process-wide read/write globals reintroduce hidden
  sharing between unrelated callers — the exact reason Omega forbids mutable
  `static` today.
- **Unproven customer:** This came out of the Windows DLL workaround (`#7724`),
  and it is unclear whether any real product still needs globals once foreign
  exports work cleanly.

## Unresolved questions and what must earn inclusion

Revisit only when a real customer proves explicit state passing, entry
contracts, and foreign context pointers cannot work:

1. **Concrete customer:** Show a real case (a stateless C ABI with no context
   pointer, a kernel/interrupt subsystem, or a compiler/runtime need) that
   fails cleanly under Candidate A.
2. **Hot-swap and unload contract:** Define how live replacement and
   shared-library unload drain, keep, or migrate static state without blocking
   hot-swapping for unrelated components.
3. **Isolation and authority:** Define how authority inventories and packages
   track shared static state so dependencies cannot create covert channels
   between unrelated callers.
