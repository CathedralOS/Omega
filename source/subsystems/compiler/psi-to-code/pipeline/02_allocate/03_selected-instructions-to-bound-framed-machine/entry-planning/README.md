# Planning native entry

[Import planning](imports.omg) checks each locator against the native target
and retains unique locators in first-use order. Plan once for the program.
[Frame binding](../allocate_bound_frame.omg) checks that the plan belongs to
its target and carries the [recipe and resources](../../../../representations/bound-framed-machine/physical-recipes/frame_and_imports.omg)
into the bound function.

[Bridge values](bridges/bridge_values.omg) expands locations into word transfers
and allocates aligned homes. [Foreign call planning](bridges/native_foreign_bridge.omg)
uses these transfers and homes to build the frame and adapter operations.

Follow the kind of entry being planned to its contract and tests.

| Question | Start here |
| --- | --- |
| Can the incoming stack support the physical entry and installed interrupts? | [Physical entry](physical-entry/physical_entry_plan.omg) |
| Can the loader supply the stack requested by the program? | [Entry dispatch](entry-dispatch/hosted_program.omg) |
| Which registers and stack locations does a hosted entry need? | [Hosted entry](hosted/hosted_entry.omg) |
| How are call and return values passed across a native entry? | [Native entry bridge](native-entry-bridge/protocol.omg) and [bridge values](bridges/bridge_values.omg) |
| Which callers can suspend? | [Reverse call graph](fixed-activation/suspension.omg) |
| Where do activation records live across calls? | [Fixed and split activation](fixed-activation/fixed_activation.omg) |
| How are handler installations matched? | [Installation binding](installation-binding/installation_binding.omg) |
| Which processor state can a reachable body touch? | [Body CPU effects](body-cpu/body_cpu.omg) |

Each package has its own `build.omg` test group. Run the group in the package
that owns the decision, including its refusal cases.
