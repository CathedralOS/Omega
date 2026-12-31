# Omega language guide

Omega is a systems language where the compiler proves, before the program runs,
that arithmetic fits, indexes stay in bounds, invariants hold, and code touches
only what it declares. Each chapter starts from code and links to the
[specification](../README.md) for the complete rules.

## Start here

Read chapters 1 to 4 in order—they are enough to read most Omega code.

```omega
data Counter
requires count <= limit
{
    count: u32;
    limit: u32;
}

machine bump(counter: @mutable Counter) -> bool8 {
    transition counter.count < counter.limit {
        true -> advance(counter),
        false -> false,
    }

    machine advance(counter: @mutable Counter) -> bool8
    requires counter.count < counter.limit
    {
        counter.count = counter.count + 1;
        true
    }
}
```

`Counter` carries an invariant (`count <= limit`), `bump` borrows it mutably,
and the `true` arm proves `advance`'s precondition so `count + 1` cannot
overflow—all checked at compile time.

A `transition` ends the executable part of a machine and comes before any
nested machine declarations. In `bump`, it is the only executable statement.
The declaration of `advance` follows the transition. Only the
`true` arm calls `advance`. The `false` arm returns `false` immediately.

## If you know another language

| You expect | In Omega |
| --- | --- |
| Functions and methods | `machine`; data is passed as a regular parameter. |
| `struct` and `enum` | `data` with fields, or `data` with `case`s. |
| `for` and `while` | A tail-recursive machine. |
| `if` and `match` | `transition` (final branch) and `match` (value). |
| Exceptions or `?` | Return a sum and match on it. |
| `impl Trait for Type` | Named `Name satisfies Trait<Type>`, passed explicitly. |
| Closures and trait objects | A record holding machines, with `some State` for hidden state. |
| Runtime bounds/overflow checks | Compile-time proof, or an explicit policy operator (`+!`, `+%`, `+\|`). |
| Private fields | Public fields, with a domain controlling construction and mutation. |
| `async` and `await` | `suspends?` on the machine and `suspends?` at the call. |
| Global state, ambient I/O | Boundary traits wired by the build. |

## Chapters

Core language:

- [Chapter 1: Data, values, and literals](chapter_1_data_values_literals.md)
- [Chapter 2: Ownership, borrowing, and moves](chapter_2_ownership_borrowing_moves.md)
- [Chapter 3: Machines](chapter_3_machines.md)
- [Chapter 4: Nested machines and transitions](chapter_4_nested_machines_transitions.md)
- [Chapter 5: Expressions and evaluation](chapter_5_expressions_evaluation.md)
- [Chapter 6: Pattern matching and dispatch](chapter_6_pattern_matching_dispatch.md)

Proof and semantic model:

- [Chapter 7: Contracts and flow facts](chapter_7_types_constraints_invariants.md)
- [Chapter 8: Domains](chapter_8_domains.md)
- [Chapter 9: Proof obligations](chapter_9_proof_obligations.md)
- [Chapter 10: Compile-time proofs](chapter_10_compile_time_proofs.md)
- [Chapter 11: Invariant windows](chapter_11_invariant_windows.md)
- [Chapter 12: Dependent types](chapter_12_dependent_types.md)

Language-building features:

- [Chapter 13: Generics](chapter_13_generics.md)
- [Chapter 14: Traits and runtime machine values](chapter_14_traits.md)
- [Chapter 15: Modules, imports, and visibility](chapter_15_modules_imports_visibility.md)
- [Chapter 16: Errors, traps, and failure](chapter_16_errors_traps_failure.md)
- [Chapter 17: Drops and cleanup](chapter_17_drops_and_cleanup.md)
- [Chapter 18: Concurrency](chapter_18_concurrency.md)

Boundary and low-level topics:

- [Chapter 19: Capabilities, reach, and boundaries](chapter_19_capabilities_effects_boundaries.md)
- [Chapter 20: Memory layout and ABI](chapter_20_memory_layout_abi.md)
- [Chapter 21: Reflection](chapter_21_reflection.md)
- [Chapter 22: Inline assembly](chapter_22_inline_assembly.md)

Building, testing, and embedding:

- [Chapter 23: Testing](chapter_23_testing.md)
- [Chapter 24: Embedding and scripting](chapter_24_embedding.md)
- [Using source packages](packages.md)
- [Generating code with Chi](chi.md)
