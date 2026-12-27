# Chapter 6: Pattern matching and dispatch

`match` does local work and rejoins. `transition` finishes the machine
with a result or a transfer ([Chapter 4](chapter_4_nested_machines_transitions.md)).
Both evaluate their subject once, test arms top to bottom, run only the
first matching arm, and must cover every case.

## Match and transition

```omega
let category: i32 = match code {
    2 -> 10,
    13 -> 20,
    _ -> 0,
};

transition navigation.choice {
    NavigationChoice::Quit -> finished(),
    NavigationChoice::Look -> look(),
    NavigationChoice::Invalid -> invalid_command(),
}
```

A match arm can bind locals, make calls, update storage and nest matches.
Its value goes back to the surrounding code. It cannot contain a
`transition`, and a final `match` cannot finish the machine.

In a transition, the only call is the successor itself. Bind a call's result
before testing it. Subjects, guards, results and arguments can use values
and arithmetic, but cannot contain calls, statement blocks or dispatches.

Separate arms with commas (trailing comma optional). A bare identifier in a
pattern binds a fresh local and cannot shadow an existing name—compare against
a variable with `==`, or match a qualified constant such as `|limits|::MAX`.

## Data and case patterns

Match a sum by case to bind its payload, or match a record to bind and test
fields:

```omega
data Command {
    command_id: u64;

    operation: data Operation {
        case GetUser(user_id: u64);
        case CountUsers;
    };
}

transition command.operation {
    Command::Operation::GetUser { user_id } -> lookup(user_id),
    Command::Operation::CountUsers -> count(),
}
```

```omega
transition header {
    Header { ok: 0, version } -> accept(version),
    Header { ok as _, version as _ } -> reject(),
}
```

| Pattern | Means |
| --- | --- |
| `field` | Bind the field under the same name. |
| `field as name` | Bind it under `name`. |
| `field as _` | Ignore it. |
| `field: value` | Test equality with `value`. |
| `..` | Ignore unmentioned fields. |

Patterns are one level deep: to inspect a sum inside a record, match that field
directly (`command.operation`).

## Tuples and `let` destructuring

Group multiple subjects in a tuple to test them together, or destructure an
irrefutable record directly with `let`:

```omega
let Command { command_id as _, operation as selected_operation } = command;
let (_, other_operation) = other_command; // positional form

transition (player_defeated, enemy_defeated) {
    (true, _) -> player_died(),
    (false, true) -> enemy_died(),
    (false, false) -> exchange_blows(),
}
```

## Facts, exhaustiveness, and domains

Inside an arm, the compiler knows what matched—including case constraints like
`low <= high` inside `Interval::Range`
([Chapter 1](chapter_1_data_values_literals.md#constraints-on-individual-cases)):

```omega
transition items.length == 0 {
    true -> no_items(),
    false -> inspect_first(items), // here: items.length != 0
}
```

Every reachable case must be handled unless `_` catches the rest; cases proved
impossible by constraints can be omitted. Patterns can also test a
[domain](chapter_8_domains.md) with a runtime predicate:

```omega
transition player {
    Player::Dead -> game_over(),
    _ -> continue_game(),
}
```

## Where next

[Chapter 7](chapter_7_types_constraints_invariants.md) explains how facts flow
through branches and calls. Complete rules: [patterns](../spec/language/patterns.md).
