# Calling conventions

The [public calling-plan contract](../../../../../../wiki/spec/build/calling_plans.md) defines source semantics. This crate defines normalized `CallPlan`, `StatePlan`, `BoundaryEntryPlan`, physical shape and placement types, built-in evaluators, and validators. See [plans.rs](src/plans/plans.rs) and the public types in [lib.rs](src/lib.rs). Callback parameter and destination identities live in [callback_materializations.rs](src/callback_materializations.rs).

## Source-policy boundary

[Stage 01 calling policy planning](../../pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/src/calling_policy_plans/calling_policy_plans.rs) builds a public signature graph, runs the source-written policy, range-checks its output, and runs the normalized validator. Graph nodes represent integers, floats, references, fixed arrays, and fixed records; opaque by-value uses resolve their representation first.

[Boundary values](src/boundary_values.rs) defines those shapes. Today the backend classifies aggregates from their ABI tag (including SysV eightbyte and AAPCS64 homogeneous-float rules) and repeats that classification when checking what a source policy returns.

The source definitions live in [system/calling/calling.omg](../../../../../../source/library/system/calling/calling.omg). `Calling<Policy>` selects the named implementation argument declared `Policy satisfies CallingPolicy`. Psi checks the implementation slot in order; the compiler closes its application and picks the exact `CallingPolicy::plan` row, calling that row's machine by symbol rather than through an attached `Data::plan` name.

The [plan decoder](../../pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/src/calling_policy_plans/build_time_decoding.rs) still requires one of six foreign ABI tags, and the [Rust planners](src/plans/call_plan_evaluation.rs) duplicate placement rules such as the 32 bytes of shadow space already declared in the [Windows x64 policy](../../../../../../source/library/system/calling/platforms/windows/x86_64/calling.omg). Under the [authorship contract](../../../../../../wiki/spec/build/calling_plans.md#authorship-and-evaluation), each foreign policy must own these choices. Remove the tag and the Rust classification and placement rules as source policies cover those signatures. The compiler still checks each value against its public shape, validates target registers, stack ranges, and entry control, and emits the plan.

Source quantities use `u64`. Decoder capacities and narrower normalized fields are internal limits checked before conversion; the graph builder defines the current capacities and nothing should duplicate them.

## Consumer obligations

[NativeParameterTelescope](src/boundary_application/native_telescope.rs) constructs the native argument list for source preparation and replay. It keeps semantic identities and shapes, inserts target-sized direct callback arguments, and enforces one contiguous native order. Direct destinations come from those rows rather than a parallel list; source layout matching stays in the source adapter.

[TerminalCallingTelescope](src/boundary_application/terminal_telescope.rs) rebuilds native callback argument and binder pairings from the reached Terminal boundary declaration. Ordinary argument shapes come from the proposed value-layout graph, whereas native-only pointer shapes, parameter identities and order, and binder contracts do not. The proposed application's telescope must match before the compiler uses its plan.

Outbound imports, syscalls, vtables, service tables, and callbacks keep their exact plans instead of re-deriving target defaults. Composite adapters keep each native subcall plan. Discarded native status or count results still participate in ABI validation and footprint accounting, with no semantic storage.

Structural parameter construction and caller setup follow [structural access](../../../../../../wiki/spec/terminal-psi/structural_access.md). Having a tagged reference shape does not mean every structural producer uses it; current native limits live in the [lowerer](../../pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/src/target_lowering/README.md).

Plan evaluation sets the allowed machine-state footprint, which the backend must respect during instruction selection and emission, including generated entry and exit code. See [machine-state realization](../../../../../../wiki/spec/build/machine_state_evidence.md).

## Cross-check against clang

[clang_crosscheck.rs](src/tests/clang_crosscheck.rs) compares where the Rust foreign ABI planners and clang place each argument and result byte across 1,440 generated C signatures on all four hosted targets. Platform ABI documents remain the source of truth. Every accepted signature must match; rejected signatures are counted separately, and any mismatch or unreadable clang output fails the test. Because it requires clang, it is ignored by default; run it manually on a LAN VM with clang:
`mbx test -p calling-conventions --lib clang_crosscheck -- --ignored --nocapture`.
