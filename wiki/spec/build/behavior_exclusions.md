# Build-level behavior exclusions

A root build can forbid specific behaviors in the exact executable it composes, even when public callable declarations permit them. Exclusions act as product-admission checks, not effect masks or assertion modes.

This feature serves two primary cases: building one library with either checking or no-op assertions, and turning logging off without editing public signatures across configurations. It adds no assertion syntax, crash cause, debug/release mode, or general provider-replacement mechanism.

## Two independent checks

Every admitted build must satisfy both checks:

1. Each implementation satisfies its authored callable or requirement contract.
2. The composed executable satisfies every exclusion the build selected.

Published crash ceilings and service summaries keep their normal meaning under [service reach and operational ceilings](../language/effects.md). Omitting a `Trap` exclusion never permits a `Trap` that an intermediate interface forbids, and a declaration that permits `Trap` never overrides a build's exclusion. Private inference, public crash coverage, direct boundary declarations, static callback dependencies, and fixed external requirements work unchanged.

The product check can prove stronger absence facts from the concrete implementations selected than their public signatures promise. Those facts apply only to this composition. They do not narrow a callable's signature, let it satisfy a stricter requirement, or expose stronger facts to callers that see only the public contract. Exclusions do not introduce crash-effect polymorphism or automatic API refinement.

## Restriction vocabulary

The root build selects finite sets of exact exclusions in three distinct categories:

| Exclusion kind | Required absence |
| --- | --- |
| Crash cause | No reachable semantic outcome with that cause (initially `Trap` or `Abort`). |
| Abstract service | No reachable boundary requirement or primitive operation names that exact service identity, including through boundary parents. |
| Physical authority class | No selected mechanism exercises that terminal authority class under the shared mechanism classification. |

An operation that explicitly reaches Console still counts as reaching Console even when its selected provider produces no output. Calling an unrelated trait named Console does not add that row. Conversely, a no-op logger that never invokes any Console-reaching operation satisfies a Console exclusion even if its public signature conservatively permits Console. Similarly, forbidding physical filesystem access does not erase a Readable service invocation. Physical exclusions reuse [service permission and terminal authority](permissions.md); they neither redefine abstract services nor add a second classification system.

Service exclusions must resolve to exact authorized declarations, never string labels. The compiler rejects unrecognized crash causes, unknown physical classes, and ambiguous identities. Custom crash categories, user-defined predicates, Boolean effect-row syntax, and policy plugins are out of scope. Wire encoding and installation-envelope support stay separate from source authoring: having a Build method available does not imply portable wire or replacement support.

### Service exclusion authoring

```omega
machine configure(builder: @mutable BuildPlan) {
    Build::exclude_service::<Console>(builder);
}
```

The `Build` namespace identifies this compiler-owned operation. Its value argument borrows the activation's original Build value, which authorized helpers may forward. Its static argument names an exact boundary trait, not a dependency or string label. A user-defined machine with the same name stays an ordinary machine. The compiler rejects missing activation arguments and receiver-style calls and never inserts an implicit builder argument.

Only executing the call adds the exclusion; an uncalled helper adds nothing. The selected product must then pass the exclusion checks below.

### Physical exclusion authoring

The compiler-owned Build prelude provides:

```omega
public machine Build::exclude_physical_authority(
    builder: @mutable BuildPlan,
    authority: PhysicalAuthorityClass
) {}
```

For example, `Build::exclude_physical_authority(builder, PhysicalAuthorityClass::ProcessOutput);` forbids process-output mechanisms. `PhysicalAuthorityClass` is a compiler-owned `[copy]` data type with payload-free cases:
`FilesystemContentRead`, `FilesystemContentWrite`, `FilesystemMetadataQuery`,
`DirectoryEnumeration`, `FilesystemNamespaceMutation`, `FilesystemMetadataMutation`,
`ProcessOutput`, `ProcessTermination`, `MachineControl`, `PortIo`,
`InterruptControl`, `InterruptEntry`, `RootMemoryAccess`, `ProcessInput`,
`HostNetworkStack`, and `OffMachineNetworkTransmit`. The [physical network rules](permissions.md#physical-network-authority) separate host loopback connections from mechanisms that transmit off-machine. Each case matches the mechanism classification used for receiver admission.

Because the second argument is an ordinary evaluated value, locals and helper parameters work like literal cases. The `builder` argument must be the activation's original Build value, and only executed calls add exclusions. Admission records the exact toolchain case identity, selecting machine, and source span before forming the canonical union; a user type with the same spelling is not equivalent.

## Selection and scope

Exclusions are evaluated product settings, not dependency requests. Authorized helpers within the root's admitted build may assemble them. Repeated selections merge by set union: duplicates have no effect, order does not matter, and later calls cannot lift earlier restrictions. Omitting an exclusion never implies an extra ban. Existing target, source, and authority rules still apply. Receiver policies apply at explicit admission rather than by default during artifact production. Checking physical exclusions reuses the mechanism classifier, not the receiver's permission grant table.

Omega has no built-in debug/release switch. An application can select a checking implementation in one configuration and a no-op implementation with a `Trap` exclusion in another. Selection uses existing static applications and providers; it does not turn ordinary functions into replaceable provider slots, nor does it grant authority or alter a requirement's meaning.

Checking covers the exact target child and the complete closure reachable from its selected executable roots or component entries—not every acquired package and not other host processes. The closure includes every admitted entry along with all reachable code, state, and selected dependencies: startup, generated adapters, argument evaluation, callbacks, timers, workers, cleanup, and retained providers. An unused implementation in source need not satisfy the product's exclusions, though it still undergoes ordinary source checking.

Consumer exclusions govern every dependency contribution across the product's closure; a dependency cannot opt out or relax the consumer's ban. Independently published components keep their own exclusions and must also meet the receiving composition's bans. Exclusions do not automatically cover resolver work, build helpers, or unrelated target children, which follow their own admission contracts. An artifact-only output of arbitrary bytes cannot claim to be a checked executable that satisfies exclusions.

## Verification and publication

The compiler checks exclusions after generated source and all relevant root and provider selections are fixed, and before admitting or publishing the executable. This check is a compiler admission step after build execution finishes, not a callback that inspects an unfinished product. It follows [staged execution](execution.md) and the [product-selection boundary](scoped_execution.md#target-inspection-and-reflection).

The checker builds a sound, conservative account of possible behavior from the selected semantic operations, closed calls, and verified realization evidence. Declarations stay the baseline for contract checking; absence proofs may use stronger facts only when independently justified for this exact composition. A direct call to an abstract boundary keeps its declared service row even if native lowering erases the call. Native instruction scanning, producer-written empty rows, and test runs never prove semantic absence.

Sound guard proofs may rule out unreachable paths under the admitted root premises. The checker does not need to decide arbitrary reachability: missing or unsupported evidence fails the exclusion check. Turning optional optimizations on or off must not change admissibility. Selection and ordinary semantic checking alone must suffice for no-op assertions; the check cannot rely on inlining or dead-code elimination. Native realization must preserve the semantic evidence and satisfy physical exclusions through accounted mechanisms.

For static calls, the checker uses the verified implementation and exact application. For dynamic or installation-bound calls, it must cover every admitted target or fall back conservatively to the fixed contract. A provider behind a mutable slot does not establish absence unless replacement is restricted to preserve the exclusion. An opaque or precompiled dependency whose contract broadly permits `Trap` or Console cannot prove absence: supply stronger checked evidence, pick another artifact, or reject. Dependencies need not expose private source for lookup, and consumers cannot strip a dependency's declared allowances.

Retained evidence binds the exclusion sets, execution scope, entry roster, source/generated and semantic subjects, selected applications and providers, target and realization identities, checker schema, and any checked or explicitly accepted assumptions. Checking validates these links. Any changed input forces a recheck; cached success or identical native bytes alone do not suffice. Assumptions stay visible under normal admission rules—a build exclusion never proves an unverified host contract true.

Diagnostics report one of three outcomes: a satisfied exclusion, a prohibited possible behavior with its call/entry/provider provenance, or inability to prove absence with the missing evidence named. Both failures block product admission, and diagnostics keep them distinct. Never label a conservatively possible path as a witnessed runtime execution, and never publish a partial product when an exclusion fails.

## Installation and replacement

Exclusions are part of product admission and, where applicable, the owner-authorized installation and replacement envelope. A receiver with stricter bans must verify them across the joined closure; a receipt from a weaker policy does not carry over. Runtime rebinding, new entries, and component replacement must preserve the exclusions through checked admission or require a new owner-authorized composition. Candidate code cannot widen its own envelope.

Crash exclusions cover only the named semantic crash causes, not hardware faults, process termination, cleanup completion, availability, confidentiality, or recovery. Excluding `Trap` does not exclude `Abort` or ProcessExit. [Component custody](component_publication.md) and external survivor obligations remain in force regardless of which exclusions a build selects.

## Assertions and optional logging

An assertion is ordinary checked code. A shared requirement for checking and no-op implementations can allow guarded `Trap` without requiring it, letting public wrappers keep the same explicit allowances across configurations. Under a `Trap` exclusion, the build rejects the checking composition and accepts the verified no-op composition without changing source declarations, while still rejecting any unrelated possible `Trap` in the closure.

Because the no-op implementation can return normally without checking, a shared checking/no-op requirement cannot promise that normal return proves the asserted condition. Validation needed for safety is required program logic, not an optional diagnostic. Arguments evaluate eagerly: selecting a no-op does not erase argument effects, crashes, divergence, borrow validity, or ownership obligations. Optimizations may remove dead computation under ordinary rules, not because a machine is named assert. Callers that want delayed evaluation can pass ordinary named machine arguments, though work outside that delayed call still runs. Exclusions carry no zero-overhead guarantee.

The compiler does not synthesize assertions from arbitrary preconditions, postconditions, or admissions. Ordinary optimization may eliminate an assertion that repeats an admitted fact; keeping checks against assumptions requires a separate design. Assertion failure adds no implicit unwind, flush, recovery, or authority. The [admission and diagnostics rules](../proofs/contracts.md#admission-and-runtime-diagnostics) stay unchanged: admissions require no runtime checks.

[Build-time tests](testing.md) use mandatory checks for their verdict, not optional checking/no-op diagnostics. A registered test requirement may permit `Trap` and its satisfiers inherit that allowance, without attributes or global switches widening contracts. Test and application roots stay separate: an application's `Trap` exclusion does not block a failing check in a separately admitted test closure, and running tests cannot weaken the application's exclusion.

## Implementation acceptance

| Case | Required result |
| --- | --- |
| Same source and public `Trap` ceilings; checking implementation selected | A `Trap`-excluding build rejects a possible failing assertion. |
| Same source and public `Trap` ceilings; no-op selected | Pass if the entire selected closure excludes `Trap`, without optional optimizations. |
| No-op selected but predicate evaluation or another helper can `Trap` | Reject; no assertion-specific omission. |
| `Trap` is not excluded by the build but violates an intermediate API | Ordinary contract checking rejects. |
| Ordinary silent logger with a broad Console allowance | Pass a Console exclusion when verified implementation evidence proves no Console invocation. |
| Silent provider selected for an actual Console boundary invocation | Reject a Console exclusion; physical silence is a different property. |
| No process-output mechanisms, but a Console invocation remains | May satisfy the physical exclusion while failing the service exclusion. |
| Unknown foreign behavior or precompiled broad allowance only | Refuse absence certification and report the evidence gap. |
| Callback, startup, cleanup, or generated entry introduces a forbidden behavior | Reject with provenance pointing to that contribution. |
| Reordered or duplicate bans; another target child added | Same canonical exclusion set and independent child outcome. |
| Optimization families enabled or disabled | Same exclusion admissibility for the same semantic selection. |
| Stale scope, provider, entry, policy, or evidence substituted | Independent consumer rejects. |
| Replacement introduces a previously excluded behavior | Reject under the existing installation envelope. |
| Only `Trap` is excluded, but another terminal cause remains | No false all-crash or recovery guarantee. |

Acceptance tests must exercise real source selection, dependency compilation, generated source, independent evidence consumption, and physical realization where needed; a hand-built empty summary does not prove the feature. API/codec details and implementation limits belong to their owning tasks. Raise any unresolved semantic or trust change in [owner questions](../../../OWNER_QUESTIONS.md) rather than deciding it silently in code.
