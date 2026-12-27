# Planning native entry

[Import planning](imports.omg) checks each locator against the native target
and retains unique locators in first-use order. Plan once for the program.
[Frame binding](../allocate_bound_frame.omg) checks that the plan belongs to
its target and carries the [recipe and resources](../../../../representations/bound-framed-machine/physical-recipes/frame_and_imports.omg)
into the bound function.

Follow the kind of entry being planned to its contract and tests.

| Question | Start here |
| --- | --- |
| Can the loader supply the stack requested by the program? | [Entry dispatch](entry-dispatch/hosted_program.omg) |
| Which registers and stack locations does a hosted entry need? | [Hosted entry](hosted/hosted_entry.omg) |

Each package has its own `build.omg` test group. Run the group in the package
that owns the decision, including its refusal cases.
