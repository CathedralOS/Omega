# 0002: Checked process-lifetime mutable static storage

Status: draft proposal, not accepted syntax, architecture, or an implementation
prerequisite. Deferred for a dedicated owner sit-down because the competing
designs carry deep trade-offs across capability tracking, multi-instancing,
parallel testing, and component hot-swapping.

Affected specification owners:
[constants](../spec/language/constants.md),
[concurrency](../spec/language/concurrency.md),
[entry roots](../spec/build/entry_roots.md),
[external roots](../spec/build/external_roots.md),
[component publication](../spec/build/component_publication.md), and
[provisioned storage](../spec/resources/storage.md).

## Problem

Omega explicitly forbids ambient mutable `static` storage
([constants.md](../spec/language/constants.md#materialization)): long-lived
mutable state is passed explicitly through parameters, foreign context pointers
(`plugin_data` / `user_data`), or installed entry contracts.
([PR `#7730`](https://github.com/CathedralOS/Omega/pull/7730) ratified foreign
C-ABI shared-library exports under `foreign-shared-library-exports` while
keeping that ban intact.)

The open question filed here is broader than DLLs: **could—and should—Omega
support "provably safe" process-lifetime mutable globals (such as an
`Arc<RwLock<T>>`-like singleton or checked `static mutable`)?**

Technically, Omega already has most of the soundness machinery required:
- Zero-valid initialization (ZII) or constant initialization avoids static
  constructor ordering bugs.
- Mandatory lock-order, deadlock, and re-entrancy checking
  ([concurrency.md](../spec/language/concurrency.md#default-admission-obligation),
  [external_roots.md](../spec/build/external_roots.md#admission-and-removal))
  actually works *better* on a single known static identity than on dynamic
  heap locks.
- Tracking accesses in `reaches` keeps `reaches none` pure and preserves
  authority visibility.

The real conflict is architectural, not soundness: whether making process-wide
singletons easy—or disguising them behind provider plumbing—undermines
multi-instancing, parallel testing, library isolation, and hot-swappable
components.

## Competing designs and trade-offs

Code snippets below are illustrative candidates only, not accepted syntax.

### Candidate A: Keep mutable static globals forbidden (status quo)

Keep [constants.md](../spec/language/constants.md#materialization) as written:
no globally nameable mutable state, even when wrapped in atomics or a lock.
Shared synchronized state (`RwLock`, `Mutex`, `Atomic` cells) is owned by an
entry, allocator extent, or service instance and passed explicitly (or carried
through a foreign API's context pointer).

- **Pros:** Guarantees multi-instancing, parallel tests, clean component
  hot-swapping, and zero hidden coupling between unrelated callers.
- **Cons:** Leaves stateless C callback APIs that offer no context pointer
  (and genuine hardware/kernel singletons) without built-in global storage.

### Candidate B: `reaches`-gated static service provider backed by Build-allocated `.bss`

Keep source free of a `static` keyword, and let `build.omg` bind compiler-sized,
zero-initialized `.bss` storage to one private `boundary trait` cell wrapped in
a synchronized type (`RwLock<T>` / `Atomic<T>`):

```text
boundary trait SynthStateCell {
    machine cell() -> @|sync|::RwLock<SynthState> reaches none crashes none;
}

// build.omg
Build::bind_static_storage::<|state|::SynthStateCell>(builder, windows_x86_64);
Build::select_provider::<|state|::PluginState, |state|::StaticPluginState>(builder, windows_x86_64);
```

- **Pros:** No new source syntax; `reaches none` stays pure; authority audits
  see `PluginState`; tests can swap a mock provider in `build.omg`.
- **Cons:** Heavy ceremony that effectively treats part of your own program
  like a foreign library just to hide a singleton controller.

### Candidate C: Strictly checked `static mutable` in the language

Add a `static` / `static mutable` declaration that automates Candidate B's
plumbing while enforcing strict compiler rules:
1. Accessing the static automatically enters the machine's inferred `reaches`
   set (forbidden in `reaches none`).
2. Requires ZII or constant initialization.
3. Requires either a checked synchronized type (`Atomic`/`RwLock` verified for
   lock order, deadlock, and re-entrancy) or a closed-program proof of
   single-context, non-reentrant exclusivity.

- **Pros:** Eliminates trait/provider boilerplate for genuine singletons with
  zero loss of memory or concurrency soundness.
- **Cons:**
  - **Multi-instancing & testing:** One copy per process makes parallel tests
    and multiple live instances of a subsystem harder to support later.
  - **Secret shared state across libraries:** Two unrelated libraries importing
    a third library with a `static mutable` now share hidden mutable state.
  - **Hot-swappability:** Component replacement must either refuse to split
    components sharing static state (fusing their replacement cohort) or define
    a drain/migration protocol.
  - **Brittle unsynchronized checks:** Proving single-context exclusivity for
    unlocked `static mutable` requires whole-program knowledge, so adding a
    thread or callback elsewhere can break a previously valid library function.

## Owner review concerns (2026-12-01)

Zac and Jarod deferred both Candidates B and C for a dedicated sit-down,
flagging four core concerns:

- **Disguised singleton plumbing:** Backing a private provider with `.bss`
  (Candidate B) treats part of a program like a foreign library only to hide a
  singleton controller; if Omega ever wants that behavior, a directly checked
  `static mutable` (Candidate C) would be more honest than manual provider
  ceremony.
- **Threat to hot-swappability:** Any feature that forces components to stop
  being hot-swappable is suspect—a narrow fix for an edge case should not deny
  core compiler guarantees.
- **Secret shared state:** Allowing process-wide read/write globals
  reintroduces hidden shared state between unrelated callers and libraries that
  do not know about each other—the exact reason Omega omits mutable `static`
  today.
- **Unproven customer:** The discussion originated from the Windows DLL hack
  (`#7724`), and it is not clear whether any real compiler or product customer
  actually needs module-wide mutable globals once foreign exports are handled
  cleanly.

## Unresolved questions and what must earn inclusion

Revisit only when a concrete, non-contrived customer demonstrates a gap that
explicit state passing, installed entry contracts, or foreign context pointers
cannot serve:

1. **Concrete customer:** Identify a real product need (a stateless C ABI with
   no context pointer, a kernel/interrupt subsystem, or a compiler/runtime
   customer) that fails cleanly under Candidate A.
2. **Hot-swap and unload contract:** Specify how component replacement and
   shared-library unload drain, retain, or migrate static state without
   silently disabling hot-swapping for unrelated components.
3. **Isolation and authority:** Specify how component authority inventories
   and independent packages account for shared static state so dependencies
   cannot introduce covert channels between callers that do not know each other.
