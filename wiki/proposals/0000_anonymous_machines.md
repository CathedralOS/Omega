# 0000: Anonymous machines and captured environments

Draft proposal — not accepted syntax or an implementation prerequisite. Named
machine values, `some` packages, and automatic callback reach propagation
already cover complex callbacks in `wiki/spec/`; this proposal records both
lightweight lambda syntax and the full anonymous-machine option without
repeating those settled rules.

Affected spec sections:
[machines](../spec/language/machines.md),
[machine values](../spec/language/machine_values.md),
[some packages](../spec/language/some_packages.md),
[generics](../spec/language/generics.md), and
[ownership](../spec/language/ownership.md).

## Problem

Named machines, ordinary data, runtime machine values, `some` packages, and
automatic callback reach propagation
([effects.md](../spec/language/effects.md#static-callback-reach-dependencies))
already express every callback pattern Omega supports. Anonymous syntax adds no
new execution model, proof power, or authority.

The only gap is ergonomics: for short call-site callbacks (predicates, mappers,
visitors, UI handlers), declaring a separate named machine and one-off capture
struct is noisy.

## Simple candidate (capture-free and explicit-capture lambdas)

The minimal form supports capture-free and explicit-capture expressions with
explicit parameter types and a plain body:

```text
// Candidate syntax only, not accepted.
let identity = (value: u32) -> u32 { value };
let above_threshold = [threshold = threshold](value: u32) -> bool {
    value > threshold
};
```

Rules shared by both candidates:
- **Explicit captures only:** Captures are comma-separated initializers
  (`[threshold = threshold]`, `[output = @mutable output]`, `[job = move job]`), never implicit free
  variables, evaluated once in written order.
- **No implicit globals or heap allocation:** Capture types determine layout,
  ownership, loans, and cleanup in ordinary local storage.
- **Capture failure and traps:** Recoverable failures clean up earlier
  captures; traps follow normal crash/abandonment rules with no hidden rollback.
- **Ordinary lowering:** Each literal lowers to a generated named machine and
  ordinary environment struct before Terminal Psi — no new portable closure IR
  or callable kind.
- **Public signatures stay named:** Anonymous environment types cannot appear
  in public signatures; use named wrappers, machine values, or `some` packages.

## Full anonymous-machine candidate (complex case)

Kept on record so the uniform "an anonymous machine is just a machine without a name"
option and its edge cases are not lost, despite heavier syntax:

```text
// Candidate syntax only, not accepted.
let show = <Value>[output = @mutable output](@mutable self, value: @Value)
where Value == u32 || Value == f32;
{
    transition {
        Value == u32 -> self.output.show_u32(value),
        Value == f32 -> self.output.show_f32(value),
    }
};
```

Extra features in the full candidate:
- **Inline generics, states, and contracts:** Optional generic parameters,
  `where` bounds, `requires`/`ensures`/ranking clauses, and nested `transition`
  states — avoiding a cliff between lambdas and named machines, at the cost of
  putting contracts inside expressions and complicating parsing and errors.
- **Receiver access and inference:** Optional `@self`, `@mutable self`, or
  owned `self` (always the capture struct, never an outer receiver). When
  omitted, the compiler infers the weakest access the body needs — shared,
  mutable, or consuming (`[job = move job]() { Worker::run(move job) }` rejects
  a second call, while never calling it still requires linear cleanup of `job`).
- **Erased proof captures:** `[buffer = @buffer, evidence [erased] = evidence]`
  carries checked proofs with no runtime field, address, or cleanup while still
  forbidding erased linear obligations or invalidating mutations.

## Alternatives and trade-offs

- **No anonymous syntax (status quo):** Zero parser or elaboration cost and
  clear callable names in diagnostics and stack traces, at the price of
  boilerplate for short predicates and adapters.
- **Simple explicit-capture lambdas only:** Covers most ergonomics without
  generic/contract lambda complexity, but hits a feature cliff once a callback
  needs `transition`, contracts, or erased captures.
- **Full anonymous machines:** No second-class lambda tier, at the cost of
  heavier expression syntax, parsing, and diagnostics.

## What must earn inclusion

Before accepting either option:
- Compare real Omega library/app callbacks (collections, UI, host adapters)
  against named machines to measure boilerplate saved, and pick explicitly
  between the simple and full scopes.
- Test capture-free calls, copied/borrowed/moved/erased captures, repeated
  reborrows, zero-call linear cleanup, second-call rejection on consuming
  captures, and trap abandonment during capture init under existing callback
  rules.
