# Chapter 24: Embedding and scripting

An application can run Omega as its scripting language by linking the Psi
interpreter. Scripts are ordinary Omega programs compiled to Psi—Omega's
portable format—with the same ownership and contract checks as native code,
reaching the host only through boundary traits.

## One interface, two sides

```omega
public boundary trait Game {
    machine set_health(player: u64, health: u32)
        reaches Game;
}

public trait ScriptCalls<Context> {
    machine reward(context: @mutable Context, player: u64)
        reaches Game;
}

data RewardScript {}

machine reward(context: @mutable RewardScript, player: u64)
    satisfies ScriptCalls<RewardScript>::reward
    reaches Game
{
    Game::set_health(player, 100);
}
```

Host and script share one interface package: the host implements `Game`, and
the script implements `ScriptCalls`. The script can call only what `Game`
exposes:

```text
script call -> typed adapter -> native host call
            <- checked result <- host result
```

## Interpreting and comparing

```sh
omega run main.omg
omega run program.psi
```

`omega run` lowers a Product to Psi (or loads a saved `.psi` artifact) and
interprets its entry with explicit host grants (for example,
`--run-directories-readonly ./documents::/input`). Live networking and program
launch require explicit grants.

To verify native execution, build with `omega build main.omg` and run the
published executable on its target host. To check native/Psi agreement across
registered tests, run `omega build --compare-tests build.omg`
([comparing native and Psi tests](../spec/build/testing.md#comparing-native-and-psi-tests)).

## Loading and calling from a host

```text
program  = load(psi_bytes, receiving_policy)
instance = runtime.instantiate(program, supplied_bindings)
call     = runtime.start(instance, selected_entry, arguments)
outcome  = call.resume(work_budget)
```

`resume` runs for a bounded work budget and reports whether the script
returned, hit its budget, waited on the host, or faulted. Nothing runs in the
background, and loading a `.psi` artifact never runs build files or grants file
access.

## Editors and hot replacement

An editor can use [reflection](chapter_21_reflection.md) to discover and invoke
a script's public operations, but cannot mutate a paused script's variables
directly because paused code may rely on proved facts about them.

A component with a declared boundary can also be swapped in a running program:

```text
compile replacement -> check -> handle state -> publish new entries -> retire old code
```

New calls enter the replacement while in-flight calls finish in the old code
([component publication](../spec/build/component_publication.md)).

## Where next

Complete rules are in [embedding](../spec/build/embedding.md).
[Using source packages](packages.md) covers builds and dependencies.
