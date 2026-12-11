# Chapter 3: Machines

A machine is Omega's unit of code: it takes explicit inputs, does work, and
usually returns a value.

```omega
machine double(value: u32) -> u32
requires value <= 1000
ensures result == value * 2
{
    value * 2
}

let answer: u32 = double(21); // 42
```

The final expression is the return value. Callers must prove `requires`, the
body proves `ensures`, and callers then rely on `ensures` (`result` names the
return value).

## Data is always a parameter

```omega
data Player {
    health: i32;
}

machine take_damage(player: @mutable Player, amount: i32)
requires amount >= 0
requires player.health >= amount
{
    player.health = player.health - amount;
}

take_damage(@mutable player, 4);
```

Omega has no methods or implicit `self`. Pass data explicitly and group related
machines in a [file](chapter_15_modules_imports_visibility.md).

## Contracts and header clauses

Contract clauses follow the signature with no semicolons between them; the `{`
body (or a trailing `;` on a bodyless trait requirement) ends the header.

| Clause | Meaning |
| --- | --- |
| `requires` | Precondition the caller must establish. |
| `ensures` | Postcondition the caller may rely on (`old(parameter)` reads entry state of `@mutable` inputs). |
| `terminates?` / `terminates by` | Opt out of termination, or name what decreases in a recursive machine. |
| `reaches`, `crashes?`, `suspends?`, `blocks?` | Service reach and whether the machine may fail or wait ([Ch. 16](chapter_16_errors_traps_failure.md), [18](chapter_18_concurrency.md), [19](chapter_19_capabilities_effects_boundaries.md)). |

Machines are private unless marked `public`. Omission is always the safe
default: an unadorned machine terminates and never suspends, blocks, or crashes.
Add `?` (`suspends?`, `blocks?`, `crashes?`, `terminates?`) when an operation
*may* happen, or use the bare keyword (`suspends`, `blocks`, `crashes`) when it
*always* does. Checked bodies may omit `reaches` to infer it from their calls
([effects](../spec/language/effects.md)).

Private helpers may omit `requires` for simple inferred checks; once you write
`requires` (or mark a machine `public`), it must cover everything the body
needs ([Chapter 7](chapter_7_types_constraints_invariants.md),
[state contracts](../spec/language/state_contracts.md)).

```omega
public boundary trait InterruptCompletion {
    machine complete(acknowledgement: InterruptAcknowledgement)
    reaches PortIo
    requires acknowledgement in InterruptAcknowledgement::Pending;
}
```

## The program entry

There is no global mutable state: the entry creates top-level state and passes
it down. A file with `machine main` runs directly via `omega run file.omg`; a
custom `build.omg` selects the entry
([entry selection](../spec/build/command_line.md#build-first-entry-selection),
[program entries](../spec/build/entry_roots.md)).

```omega
data Application {
    total: i32;
}

machine start() {
    mutable application: Application; // zero-initialized
    run(@mutable application);
}
```

Calls that may wait are marked at the call site: `blocks? Mutex::lock(@mutable mutex)`
may block the worker thread, and `suspends? Inbox::take(@mutable inbox)` may park
the task ([Chapter 18](chapter_18_concurrency.md)).

## Loops are recursion

Omega has no loop statement. A machine repeats by calling itself as its last
action:

```omega
machine countdown(remaining: u64)
terminates by remaining
{
    transition remaining {
        0 -> {},
        _ -> countdown(remaining - 1),
    }
}
```

At run time, two rules apply:

- **Tail position only:** A recursive call must be the arm's final action so it
  compiles to a jump with constant stack.
- **Prove progress or opt out:** Termination is the default, so a recursive
  machine either names a decreasing measure with `terminates by` or opts out
  with `terminates?` (for an event loop).

Compile-time evaluation and proofs may recurse anywhere. See
[Chapter 4](chapter_4_nested_machines_transitions.md) for `transition` and
[termination](../spec/language/termination.md) for other ranking forms.

## One declaration, several uses

The same `machine` declaration works for runtime calls, compile-time evaluation,
proofs, tasks, and operators—its contract decides where it fits:

```omega
machine + add(left: Vector, right: Vector) -> Vector { ... }
```

See [operators](chapter_5_expressions_evaluation.md#operators).

## Where next

[Chapter 4](chapter_4_nested_machines_transitions.md) splits a machine into
steps. Complete rules: [machines](../spec/language/machines.md) and
[contracts](../spec/language/state_contracts.md).
