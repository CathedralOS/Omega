# Chapter 23: Testing

A test is an ordinary machine. Declare a requirement for a test group, write
machines that satisfy it, and register the group in `build.omg`.

## A group and two tests

In `arithmetic.omg`:

```omega
trait Tests {
    machine arithmetic()
        crashes? Trap;
}

machine assert(condition: bool8) crashes? Trap {
    transition condition {
        true -> {},
        false -> fail()
    }
    machine fail() crashes Trap { crash Trap; }
}

machine addition_is_correct() satisfies Tests::arithmetic {
    assert(2u32 + 3u32 == 5u32);
}

machine subtraction_is_correct() satisfies Tests::arithmetic {
    assert(5u32 - 3u32 == 2u32);
}
```

Register the group in `build.omg`:

```omega
use arithmetic.omg as suite;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "arithmetic_example" };
    _ = builder.tests.group::<|suite|::Tests::arithmetic>();
}
```

Every concrete machine that `satisfies` `Tests::arithmetic` is discovered
automatically. A test passes by returning normally and fails by crashing.

## Services and fixtures

You can select providers and isolated inputs per test group without affecting
the application or sibling groups:

```omega
let memory: TestGroup = builder.tests.group::<Tests::memory>();
memory.inputs.private_filesystem = true;
Build::select_provider::<Filesystem, PrivateFilesystem>(builder, linux_x86_64, memory);
```

`private_filesystem = true` gives each test invocation its own empty filesystem,
so parallel tests can each call `blocks? Filesystem::create_new("note.txt")`
without colliding or touching developer files
([test configuration](../spec/build/testing.md#test-runner-filesystem-slot)).

## What runs where

Tests run during the build on every engine the host supports:

| Test uses | Interpreted (Psi) | Native |
| --- | --- | --- |
| Pure computation or portable services | Runs | Runs |
| A native-only binding | Unavailable | Runs |

Disabled (`memory.disabled = true;`) or unavailable tests are reported as such
and never counted as passes.

Test code and mock providers are built separately from the product and never
shipped. A passing test checks one execution; it is not a proof.

## Where next

[Chapter 24](chapter_24_embedding.md) covers embedding. Complete rules are in
[testing](../spec/build/testing.md).
