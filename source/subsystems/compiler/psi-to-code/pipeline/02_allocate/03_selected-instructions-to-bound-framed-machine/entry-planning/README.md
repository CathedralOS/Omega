# Planning native entry

For an allocated function, [frame binding](../allocate_bound_frame.omg) uses
[import recipes](activation_and_imports.omg) to select the entry resources for
the target and object format. [Bridge values](bridge_values.omg) describes
the value pieces and storage used by the activation helpers.

Follow the kind of entry being planned to its contract and tests.

| Question | Start here |
| --- | --- |
| Can the incoming stack support the physical entry and installed interrupts? | [Physical entry](physical-entry/physical_entry_plan.omg) |
| Can the loader supply the stack requested by the program? | [Entry dispatch](entry-dispatch/hosted_program.omg) |
| Which registers and stack locations does a hosted entry need? | [Hosted entry](hosted/hosted_entry.omg) |
| How are call and return values passed across a native entry? | [Native entry bridge](native-entry-bridge/protocol.omg) and [bridge values](bridges/bridge_values.omg) |
| Where do activation records live across calls? | [Fixed and split activation](fixed-activation/fixed_activation.omg) |
| How are handler installations matched? | [Installation binding](installation-binding/installation_binding.omg) |
| Which processor state can a reachable body touch? | [Body CPU effects](body-cpu/body_cpu.omg) |

Each package has its own `build.omg` test group. Run the group in the package
that owns the decision, including its refusal cases.
