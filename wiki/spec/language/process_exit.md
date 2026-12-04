# Process exit

[Service reach](effects.md), [termination](termination.md), and
[ownership](ownership.md) are independent contracts. Process exit is a
non-crashing external terminal outcome, distinct from normal return and
divergence. A successful exit means the declared transfer completed — not that
the status was zero, cleanup ran, or an application protocol succeeded.

## Canonical boundary and authority

Core owns the canonical `ProcessExit` boundary trait and its exact
`ProcessExit::exit_process(return_code: i32)` requirement, defining their
declaration and semantic identity rather than process management or platform
code. Ordinary contract clauses publish its no-return and progress guarantees:

```omega
public boundary trait ProcessExit {
    machine exit_process(return_code: i32) -> Never
    reaches ProcessExit;
}
```

Returning [`Never`](data_and_literals.md#the-uninhabited-type-never) lets
wrappers publish the same guarantee under
[published no-return](state_contracts.md#published-no-return). Recognizing the
canonical requirement preserves its authority rules and terminal behavior
(abandonment, exit status, and terminal event). None of these follow from
`Never` alone, and recognition grants no authority. The requirement writes
`reaches ProcessExit` explicitly rather than inheriting it from its enclosing
boundary trait. Psi recognizes only the exact admitted canonical requirement
(including package and contract identity); matching paths, spellings, or user
declarations do not acquire this meaning.

Calling it requires authority bound to the caller's process execution domain by
the admitted entry or runtime environment. Importing core, declaring
`reaches ProcessExit`, or choosing a provider grants no authority. Embedded
components receive none by default; the host must delegate it explicitly via
ordinary capability rules.

The call ends that bound domain, including active and suspended activations,
without automatically ending child processes or other domains. A provider
cannot reinterpret it as worker exit, remote-provider exit, killing another
process, CPU halt, or reboot. Targets without a matching process abstraction do
not provide this service.

Console I/O never implies process-exit reach or authority. Any console-exit
convenience adapter must obtain valid exit authority and publish its extra
reach; console must not inherit `ProcessExit` wholesale.

## Progress and conditional calls

Given its requirements and admitted provider progress premises, the canonical
operation eventually ends the bound domain, producing no normal result or
continuation and never crashing. Abrupt exit means no implicit cleanup — not
instant completion, bounded latency, or an atomic halt of all activations.
Earlier observable events and the exact exit argument survive.

The default termination guarantee promises eventual arrival at a permitted
terminal outcome under its premises; it neither authorizes that outcome nor
promises normal return. `terminates by ...` supplies a ranking witness where
needed, while callee and provider progress remain separately required. An exit
leaf needs no further cycle decrease, though evaluating its operands and
earlier calls still needs progress evidence.

`reaches ProcessExit` is a conservative service ceiling propagated through
callees and provider contracts. It permits exit without claiming every call
exits. Callers must satisfy the ceiling, domain-bound authority, argument
requirements, and crossing obligations, without proving the whole process
resource-free.

A helper may exit on one branch and return on another. Its normal continuation,
result, and cleanup exist only when it returns, while the exit branch has no
successor. It keeps its ordinary result type; `-> Never` is for machines with
no returning path. A public reach ceiling alone cannot prove which arguments
return — that requires checked body knowledge or a supported pinned contract
refinement, never provider inference. There is no guarded reach syntax.
Termination must cover every admitted path; reachable divergence defeats an
unconditional guarantee.

Statements after a call proved never to return are accepted as unreachable with
an advisory warning; see
[statements after a call that never returns](state_contracts.md#statements-after-a-call-that-never-returns).

Normal-return `ensures` clauses stay partial-correctness contracts: exit
neither establishes nor violates them. Any unconditional release or
protocol-completion guarantee must handle terminal outcomes explicitly or rule
out abrupt exit.

## Abandonment and survivors

Process exit explicitly abandons the ending domain rather than consuming
resources normally. It may abandon live in-domain obligations — including
linear ones — without cleanup or discharge claims, issuing no release,
cancellation, consumption, or protocol-completion receipt. Resources already
transferred to surviving owners are unaffected.

Continuing and returning paths still require exact-once disposition. An exit
branch has no post-exit ownership frontier to merge into a returning branch.
Audit records may keep a statically reconstructed lower bound on the local
frontier, but must not call it the complete process-wide obligation set or
proof that unlisted state stays safe.

Exit authority cannot break guarantees relied on by surviving components.
Crossing contracts must handle domain death via isolation, retained custody,
owner-death recovery, or reset; incompatible crossings reject. Ending the
process proves neither shared-memory validity, DMA cessation, nor release of
external locks — those belong to the verified or admitted boundary, not a
compiler guarantee about every host or peer.

Deployment policy may forbid abrupt abandonment or accept lost work and
external capacity under its contracts, but cannot silently waive a safety
premise another verified component relies on. This reuses
[execution-domain recovery rules](effects.md#recovery-and-execution-domains),
adding no universal exit-safety trait or per-call whole-process resource
census.

## Graceful completion and cleanup

Graceful shutdown is ordinary checked code: stop work, settle tasks, flush or
close resources as required, then return through the
[entry bridge](../build/entry_roots.md#entry-shape-and-arrival-bridge). Entry
return alone does not prove other activations settled; the root or runtime
contract must settle or transfer their custody before physical process exit
rather than concealing abandonment.

Automatic cleanup must return normally, excluding crashes and external
completion. Its transitive contract cannot allow process exit just because exit
terminates without crashing. The compiler inserts no implicit unwind,
exit-handler registry, or caller-frame cleanup.

## Verification and implementation boundary

The exact canonical requirement owns the public terminal-event identity, not
the selected provider or a separately named effect. Checking and Terminal Psi
represent it with an explicit closed external-completion kind and a terminal
invocation with no normal result, not an ordinary Unit call. Its `Never` result
is the core type, following
[published no-return](state_contracts.md#published-no-return) rules. There is
no `completes` keyword, and `Never` is an ordinary core data type rather than a
keyword.

Conforming providers preserve the terminal outcome, exact arguments, progress,
and preceding trace; returning mocks, divergence, or abort cannot substitute.
An interpreter ends its simulated domain without killing the test runner. A
defensive trap after an unexpectedly returning native exit contains a violated
provider premise rather than adding another permitted source outcome.

[Terminal observations](../terminal-psi/observations.md#process-exit-observations)
compare the exact semantic `i32` status. A host exposing fewer status bits
never authorizes truncating that trace; physical presentation belongs to the
target contract.

Thread exit, reboot, and terminating other processes are separate contracts not
covered by `ProcessExit`, and Omega has no general completion annotations or
separately named terminal effects.
