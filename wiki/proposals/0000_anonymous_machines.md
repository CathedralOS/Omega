# 0000: Anonymous machines and captured environments

Status: draft proposal, not accepted syntax or an implementation prerequisite.
Runtime named-machine values, `some` packages, and automatic callback reach
propagation already cover complex callbacks in `wiki/spec/`; this proposal
keeps both lightweight lambda sugar and the full uniform anonymous-machine
candidate on record without duplicating those settled rules.

Affected specification owners:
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
new execution model, proof capability, or authority.

The remaining ergonomic gap is call-site callbacks (predicates, mappers,
visitors, UI handlers) where declaring a separate named machine and a one-off
capture struct feels noisy.

## Simple candidate (capture-free and explicit-capture lambdas)

The minimal surface covers capture-free and explicit-capture expressions with
explicit parameter types and a plain body:

```text
// Candidate syntax only, not accepted.
let identity = (value: u32) -> u32 { value };
let above_threshold = [threshold = threshold](value: u32) -> bool {
    value > threshold
};
```

Core rules shared by both candidates:
- **Explicit captures only:** Captures are comma-separated binding initializers
  (`[x = x]`, `[out = @mutable out]`, `[job = move job]`), never implicitly
  collected free variables. Initializers evaluate once in authored order.
- **No implicit globals or heap allocation:** Capture types determine storage
  layout, multiplicity, loans, and cleanup in ordinary local storage.
- **Capture-construction failure and traps:** Recoverable failure cleans up
  already-acquired captures; a trap follows ordinary crash/abandonment rules
  with no invented rollback.
- **Ordinary lowering:** Lower each literal to a generated named machine and
  ordinary environment struct before Terminal Psi—no new portable closure IR or
  callable kind.
- **Public interfaces stay named:** Anonymous environment types cannot appear in
  public signatures; use named wrappers, machine values, or `some` packages.

## Full anonymous-machine candidate (complex case)

Preserved so the uniform "an anonymous machine is just a machine without a name"
option and its edge cases are not lost, even though its syntax is heavier:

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

Additional mechanisms this full candidate covers:
- **Generics, states, and contracts inline:** Optional generic parameter list,
  `where` constraints, authored `requires`/`ensures`/ranking clauses, and nested
  `transition` states—avoiding a feature cliff between lambdas and named
  machines, at the cost of parser/diagnostic complexity and bringing contract
  annotations inside expressions.
- **Explicit receiver access and inference:** Optional `@self`, `@mutable self`,
  or owned `self` (denoting the captured environment, never an enclosing
  machine's receiver). When omitted, infer the least demanding access needed by
  the body: shared, mutable, or consuming (`[job = move job]() { Worker::run(move job) }`
  rejects a second call, while zero calls still require ordinary linear cleanup
  of `job`).
- **Erased proof captures:** `[buffer = @buffer, evidence [erased] = evidence]`
  carries checked proof subjects with no runtime field, address, or cleanup
  while still disallowing linear-debt erasure or invalidating mutation.

## Alternatives and trade-offs

- **No anonymous syntax (status quo):** Zero parser/elaboration complexity and
  every callable has a clear name in diagnostics and stack traces; callers pay
  boilerplate for short one-off predicates and adapters.
- **Simple explicit-capture lambdas only:** Captures most of the ergonomic value
  without C++-style generic/contract lambda complexity, but introduces a feature
  cliff the moment a callback needs `transition`, contracts, or erased captures.
- **Full anonymous machines:** Uniform with named machines (no second-class
  lambda tier), at the cost of cumbersome expression syntax and harder parsing
  and diagnostics.

## What must earn inclusion

Before accepting any anonymous syntax:
- Show real Omega library/application call sites (collections, UI, or host
  adapters) beside their named-machine baseline to measure actual boilerplate
  saved, and decide explicitly between the simple and full scopes.
- Verify capture-free calls, copied/borrowed/moved/erased captures, repeated
  reborrows, zero-call linear cleanup, second-call rejection on consuming
  captures, and capture-init trap abandonment under existing static callback
  requirements.
