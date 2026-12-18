# Chapter 15: Modules, imports, and visibility

A package is defined by `build.omg`. To use declarations from another file,
import that file by its path from its package root and refer to it through its
alias.

## A package

```omega
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "arithmetic_kernels" };
}
```

Executables use `BuildProduct::Application`, and workspaces use
`BuildProduct::Workspace` with their member directories. Commit `omega.lock` to
pin dependency sources and review state. See
[Using source packages](packages.md).

## Files and imports

```omega
use math/vector.omg;
use {geometry}/math/vector.omg as geometry_vector;
use {omega}/language/core/authority/process_authority.omg as process;
```

Local imports resolve from your package root; `{name}/...` imports from a
registered dependency. Without `as`, the filename is the alias (`vector`).
Hyphenated filenames need an alias (`use math/fast-vector.omg as fast;`), and
duplicate aliases in the same file are rejected.

## One spelling for each owner

Imported files are always prefixed with `|alias|::`, so they never collide with
locals, parameters, or type names—even when they share the same name:

```omega
use {geometry}/scalar/math.omg;

data Clamp = machine(value: u32, low: u32, high: u32) -> u32 reaches none;
data Policy { clamp: Clamp; }

machine agrees(math: Policy, value: u32, low: u32, high: u32) -> bool8
requires low <= high
{
    let standard: u32 = |math|::clamp(value, low, high);
    let supplied: u32 = math.clamp(value, low, high);
    standard == supplied
}
```

The same prefix works in patterns (`|conversion|::Result::Err { error }`) and
expressions (`flags | |wire|::MASK`).

## Public and private

Declarations are private unless marked `public`:

```omega
public data Player {
    health: i32;
}

public machine take_damage(player: @mutable Player, amount: i32)
requires amount >= 0
requires player.health >= amount
{
    player.health = player.health - amount;
}
```

Nested machines are visible only inside their parent. Fields, cases, and nested
`data` declarations inherit their enclosing type's visibility—there are no
private fields. To restrict who can create, read, or mutate a value, put an
access policy on a domain
([Chapter 8](chapter_8_domains.md#read-and-write-authority)).

## Types from a dependency's dependency

```omega
use {storage}/filesystem.omg;

|filesystem|::close(|filesystem|::open(path));
```

If a dependency returns a type owned by a transitive package, you can pass it
straight through or hold it in a generic `Value`. To name that type or access its
fields directly, declare the package as a direct dependency.

## Build helpers

Build scripts import local or external helpers the same way as ordinary code:
`use tables.omg;` or `use {generator}/tables.omg;`, called as
`|tables|::generate_tables(builder)`. Build helpers run on the host doing the
build with no network or credential access. A build stage can also generate a
`.omg` file into the next stage's source tree so product code can import it
normally. See [build execution](../spec/build/execution.md#generated-source-boundary)
and [checked build stages](../spec/build/scoped_execution.md#checked-build-stages).

## Where next

[Chapter 16](chapter_16_errors_traps_failure.md) covers errors and crashes.
Complete rules live in [modules](../spec/language/modules.md) and
[package boundaries](../spec/packages/boundaries.md).
