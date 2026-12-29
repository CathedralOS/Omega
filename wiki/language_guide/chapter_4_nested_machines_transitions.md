# Chapter 4: Nested machines and transitions

A machine can declare helper machines inside itself. A `transition` can
finish the current machine directly or pass control to a helper.

When you use `transition`, put it **last in the executable part of the
machine, before any nested machine declarations**. Once the declarations
begin, the enclosing machine cannot resume its executable statements.

```omega
machine countdown(remaining: u32) -> u32 {
    transition {
        _ -> step(remaining),
    }

    machine step(remaining: u32) -> u32
    terminates by remaining
    {
        transition remaining {
            0 -> done(),
            _ -> step(remaining - 1),
        }

        machine done() -> u32 {
            0
        }
    }
}
```

The same rule applies at each level. The last executable statement in
`countdown` transfers control to `step`. Inside `step`, the transition
comes before the declaration of `done`. Only the `0` arm calls `done`.

`step` calls itself until `remaining` reaches zero. In the `_` arm the compiler
knows `remaining != 0`, proving `remaining - 1` fits and decreases.

## What nesting does

Nesting only scopes a helper's name—it never captures outer runtime variables.
Put statements first and nested machines after, and pass every value a helper
needs as an explicit argument:

```omega
machine forward(value: Inventory) -> Inventory {
    transition {
        _ -> done(move value),
    }

    machine done(value: Inventory) -> Inventory {
        value
    }
}
```

Each machine has its own bindings, so `done` can reuse the name `value`. Each
nested machine is also checked against its own `requires` clause; a calling arm
proves that contract from the arguments it passes.

## A call returns; a transition arm finishes

An ordinary call returns so the caller can keep working, whereas a `transition`
arm is the machine's final step:

```omega
machine with_call() -> i32 {
    let value: i32 = base();
    value + 1

    machine base() -> i32
    ensures result == 41
    {
        41
    }
}

machine with_transition() -> i32 {
    transition {
        _ -> base(),
    }

    machine base() -> i32 { 42 }
}
```

Each arm gives a result, calls one successor, or crashes. It cannot run
statements or nest another dispatch. Compute shared inputs before the
transition. If only one path needs more work, put it in that successor:

```omega
machine encode(input: u32, enabled: bool8) -> u32 {
    transition enabled {
        false -> 0,
        true -> encode_enabled(input),
    }

    machine encode_enabled(input: u32) -> u32 {
        let size: u32 = measure(input);
        encode_sized(input, size)
    }
}
```

Writing `true -> encode_sized(input, measure(input))` would hide a call
inside the dispatch. Moving `measure` above the transition would run it
even when disabled. The successor keeps it on the enabled path.

Tail-recursive cycles use constant stack. A transition tests its arms top
to bottom and must cover every case ([Chapter 6](chapter_6_pattern_matching_dispatch.md)).

## Suspending in a transition

A transition arm's final call can suspend directly:

```omega
machine finish_read(storage: @mutable Storage) -> u32
suspends?
{
    transition {
        _ -> suspends? Storage::read(storage),
    }
}
```

`finish_read` finishes when `Storage::read` does without spawning background
work ([Chapter 18](chapter_18_concurrency.md)).

## Where next

[Chapter 5](chapter_5_expressions_evaluation.md) covers expressions. Complete
rules: [nested machines](../spec/language/machines.md#nested-machines-and-identity)
and [contracts](../spec/language/state_contracts.md).
