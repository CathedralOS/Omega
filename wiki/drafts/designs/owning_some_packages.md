# Owning some packages

Ratified 2026-11-08 as documentation. A `some State` package can own its hidden
state through a fixed-layout handle, closing the "owning arbitrary erased state
is separate work" deferral in
[some packages](../../spec/language/some_packages.md#owned-state-through-uniform-carriers).
This note claims no compiler support or test results. Delete it once
`OWNING-SOME-PACKAGES` in [TASKS.md](../../../TASKS.md) lands and the spec
section covers everything.

## Context and gap

The borrowed form accepts `state: @'borrow mutable State` and operations over it. Because
a reference to a local cannot escape its helper through a package, a factory
could not return an owned opaque object: the caller had to keep the real owner
in a registry, in caller-supplied storage sized for a type it shouldn't know, in
an enum, or in a task. That blocks two common patterns: a host owning mixed
processors built by separate factories, and a job queue storing mixed jobs with
linear payloads to run or cancel later. The bounded-worker pattern in
[chapter 18](../../language_guide/chapter_18_concurrency.md) is that queue.

`Task<Output>` already works this way: it hides concrete state behind code chosen
while the type was known, tracks storage, and requires linear cleanup. An owning
`some` package gives ordinary data the same pattern without spawning a task.

## Decisions

1. Keep `some`. Do not add a new binder, keyword, or special built-in type.
2. Add one allowed field form: a by-value field whose type owns the hidden type
   through a fixed-layout handle. `@mutable Owner<State>` already works as a
   reference to a sized target.
3. Define layout uniformity inductively. The hidden type may appear only in
   ownership or proof indices or behind allowed references — never directly in
   the record's layout — and this rule covers every parameter and return type of
   every stored callable. The compiler accepts `machine() -> Owner<State>` when
   `Owner<State>` has a uniform layout, and rejects `machine() -> State`, as V1 already
   requires.
4. Implement the owning handle in library code over
   `Extent in Granted & Resident<Provider, State>`. That qualified extent owns one complete
   live `State` and returns it to its provider; an allocator wraps it with a return
   handle when needed. `allocation` gets the first owner family.
5. Packing does not allocate. It moves an existing owner into the record.
6. Stored operations take the owner by reference or by value, not `@mutable State`.
   The consumer never specializes on the hidden type.
7. Each stored operation keeps its own callable contract, checked at
   construction like any machine value. One operation's reach or suspension does
   not leak onto another just because they live in the same record.
8. Start linear-only. Any stored operation that takes the owner by value
   consumes the package. There is no universal `settle`; a package can offer
   multiple consuming operations such as `run` and `cancel`. The package stays
   `[linear]` even if one concrete hidden state is affine.
9. Inside a valid opening, an abstract type witness can build another package
   under the usual checks. It never equals another package's witness and never
   extends a contained loan.
10. Pending or failed operations return the remaining ownership as a package
    exposing only the operations still valid in that state. A half-closed reader
    returns as a pending-settlement package, not a reusable reader.
11. Automatic cleanup needs no extra language feature. Under
    [consumers and cleanup](../../spec/language/ownership.md#consumers-and-cleanup),
    the owner picks an ordinary `dropped by` machine that takes the package by
    value, unpacks it, and calls a stored consuming operation on the hidden
    owner. The compiler checks eligibility from that operation's callable
    contract. Storing a consuming operation does not grant disposal by itself,
    and the package stays `[linear]`.

Specify this before the queue, supervisor, and callback library APIs settle.
Implement it alongside or after `RESTORE-DYNAMIC-DESCRIPTOR-AND-TABLE-CUSTODY`,
never ahead of the borrowed machinery it relies on.

## Reused and new

| Reused as written | New |
| --- | --- |
| `Extent`, `Granted`, `Resident<Provider, Payload>` ownership and retirement | one allowed field form under `some` |
| machine-value callable contracts and construction checks | inductive uniformity rule |
| pending or failed outcomes keep the live input | opened witnesses used to build new packages |
| component-boundary and era rules for descriptors and layouts | |
| suspension carry rules | |

## Sketch

```omega
data Job<Provider, Output, some State> [linear] {
    state: Extent in Granted & Resident<Provider, State>;
    run: machine(state: Extent in Granted & Resident<Provider, State>) -> Output
        reaches none
        crashes none;
    cancel: machine(state: Extent in Granted & Resident<Provider, State>)
        reaches none
        crashes none;
}
```

A producer allocates the resident value, binds `run` and `cancel` to the
concrete state, and builds the record. A consumer opens the job and hands
`state` to one of those operations; that operation knows the concrete owner and
returns the storage to its provider. If an owner needs a specific provider
handle, it wraps the extent with that handle; the field stays uniform because
`State` appears only in the ownership index. Inline `state: State` remains forbidden
because no single layout fits arbitrary `State`.

## Acceptance

- Two factories return one package type holding different concrete hidden states.
- One container holds both, transferring ownership on insert and remove.
- A hidden zero-sized linear obligation still must be settled.
- Two allocations of the same payload from different pools reject the wrong
  return path.
- A captured borrow stops the package from outliving its source.
- A thread- or suspension-restricted hidden resource blocks an incompatible
  crossing.
- A failed close returns either a reusable package or a separate
  pending-settlement package.
- A live returned view blocks premature consumption.
- A descriptor returning bare unknown-layout `State` fails to compile.
- Repacking after failure cannot drop an obligation or restore an interface
  whose invariant broke.
