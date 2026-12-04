# Requirement-based test groups

Tests are ordinary checked machines satisfying a registered machine requirement.
Build configuration picks test roots and their execution environment without
adding a new machine kind, trusted boundary, or special call permission. The
runner runs every enabled test across its configured target/engine plan before
reporting a build successful.

Interpreted test runs use the same [embedding lifecycle](embedding.md) as other
Psi consumers, with the group's providers and fresh guest state. Native runs
build separate test products with their own admitted resources. Test discovery
and verdicts never justify a second interpreter or looser loan and custody
rules. Fresh guest state never rolls back effects performed in a real host
provider.

## Registration and discovery

Register an exact trait machine requirement, never a trait name or method-name
convention. Ambiguous overload paths reject instead of resolving by visible
satisfiers:

```omega
let memory_tests: TestGroup = builder.tests.group::<Tests::memory>();
```

`group` is a compiler-owned operation on the `tests` facet. Its requirement
operand follows the
[non-executing product-reference rules](scoped_execution.md#selecting-product-declarations-without-executing-them),
resolving under the author's product scope to an exact declaration application;
a same-named user machine gains no product-selection privilege. Registration
runs as Build configuration in the same activation rather than adding a
dependency edge, and its product references stay inert until the final
dependency join.

Each registration creates one group for this package occurrence and target.
Configuration stays owned by that Build activation; normalized results keep
selections, never an escaping mutable handle. Duplicate registration of the same
requirement application rejects. One trait may declare several independent group
requirements with distinct contracts. There is no privileged `run`, `default`,
`Test`, or test attribute.

After checking the package's final source roster, discovery collects every
concrete, executable, package-local machine with a checked exact satisfaction
edge to the registered requirement. Multiple satisfiers are separate tests, not
ambiguous providers, and a test need not supply a whole-trait conformance.
Inherited requirements keep their declaring identity—aliases and wrapper traits
never create a second group identity.

Discovery includes checked generated satisfiers of an already registered
authored requirement, but cannot alter the admitted build or register a
requirement declared in generated source. Private tests run in their package's
test scope without becoming public or letting other tests see private items.
Dependency tests are not collected automatically; workspace members are tested
when selected as a build root, not just because they are dependencies or catalog
entries.

Discovery records exact machine, requirement, package, and target identities and
emits a deterministic roster. It never guesses generic arguments or enumerates
specializations: an open generic satisfier needs a concrete wrapper to run, and
discovery reports non-runnable candidates instead of silently dropping them. A
registered group with no tests reports zero tests—never a pass.

## Entry contracts and ordinary calls

A runnable entry returns nothing and takes only arguments established by its
installed runner contract. Parameterless tests build fixtures in ordinary local
or static storage. Parameterized roots are installed ordinary calls whose
contract supplies each argument and its custody; a mutable parameter alone asks
for no allocation. Reuse
[entry storage rules](entry_roots.md#entry-shape-and-arrival-bridge), including
initialization and WCSU. Boundary calls inside the test closure demand exact
provider slots independently of that context; missing, ambiguous, or
unauthorized supply rejects before execution, and provider selection never
creates a source routing value. Other fixture setup and helper calls are
ordinary test code.

A Build may install an adapter with
`builder.tests.group::<Checks::modify, registers_fixture>()`. The adapter takes
one static machine parameter; Build specializes it once per concrete satisfier
and checks each resulting entry against the target's arrival contract. The
adapter can initialize a local fixture, lend it to the satisfier, and inspect
it afterward. Every normal returning path through the adapter must invoke that
exact satisfier, directly or through another checked machine. Group registration
and results keep each individual satisfier's identity.

For a fixture-bearing installed requirement, the registered trait application
may name the fixture type as an ordinary trait argument (such as
`Tests<ScanFixture>::memory`), while the runner separately supplies the actual
argument and every satisfier matches that parameter. Register different concrete
applications separately—the runner neither infers a data subject, guesses
generic arguments, nor synthesizes a whole-trait map.

The runner establishes all entry preconditions; registration grants none.
Requirements keep ordinary reach, crash, suspension, blocking, termination,
ownership, and resource contracts. A group may permit `Trap`; `satisfies`
inherits that contract without bypassing intermediate contracts. Services a test
uses must fit both its requirement and actual grant, and inheritance never
widens a parent's service-free requirement.

Existing owners stay separate: Psi owns source checking and portable
representation, verification, and interpreter semantics; build/product
orchestration owns registration, discovery, provider closure, grant admission,
result aggregation, and publication; libraries own test bodies, group contracts,
and fixtures. Never move build policy into the pure evaluator or add a parallel
test compiler.

Any ordinary machine may call a test machine under normal visibility and
contract rules. A test entry is a runner root—not a bodyless `boundary machine`,
trusted assumption, or privileged function—with no test-only main, call
permission, or automatic crash allowance.

System's optional `|testing|::Test::run` is a convenience requirement
(parameterless, resultless, service-free, permitting `Trap`), not core
vocabulary, a compiler-recognized ID, or a fixed test taxonomy. Projects may
register it, custom requirements, or both. Templates may add its dependency and
registration; the compiler invents neither, and naming a requirement `default`
does not register it.

## Group configuration and authority

Groups start enabled. Both `group.disabled` and `builder.tests.disabled` default
to false so zero-initialized configuration never silently disables tests; a
group runs only when neither flag is set. Configuration may use admitted build
computation and explicit inputs without making dependencies target-dependent or
granting ambient environment access. This introduces no debug/release mode or
special CLI profile.

<a id="test-runner-filesystem-slot"></a>

The test harness uses
[ordinary provider selection](provider_selection.md#declaration-and-choice) for
the test root's boundary requirements, scoped to that group and target's test
product. When a test calls `Filesystem`, the harness picks a conforming provider
and supplies backing within its grant, checking provider contracts and delegated
resources separately. The application keeps its own provider selections.
`builder.tests.service<Group, Slot>()` is retired; matching trait names, package
names, or schemas never cause the runner to supply a filesystem.

Setting `group.inputs.private_filesystem = true` (default false) gives that
group an empty private filesystem, configured independently of provider
selection. Without an authored stdin, the Linux executor supplies an empty input
pipe, captures stdout and stderr separately, and exposes only the private
namespace to filesystem calls.

With a private filesystem, the runner starts **each test invocation** with an
empty filesystem on both native and Psi, giving fresh backing before the test
body runs. Fixtures and callees share writes within one invocation, while
parallel tests and the other engine see isolated state. The provider implements
the full selected filesystem contract over that state (including directories,
metadata, and errors). Benign private backing and captured output need no extra
approval, and groups using no filesystem need no setup. Disabled groups still
undergo source checking, get no execution grant, and report as disabled.

[Build attenuation](scoped_execution.md#inputs-and-default-filesystem) applies
across the test's provider and dependency closure. Children may forward or
narrow virtual backing; their filesystem calls hit only that delegated view.
Admission rejects any raw host provider needing an ungranted resource before
execution, and unsupported calls on a virtual view return the contract's error
instead of falling back to the host. Console, network, process, and credential
services follow the same rule.

Restricted requests from enabled test closures—including fixtures and
providers—go through
[install/update review](../packages/acceptance.md#restricted-build-acceptance)
before execution, recording package, test purpose and group, logical scope,
limits, and target/execution context. New or widened requests need matching lock
acceptance and real executor grants; no dependency lock, runtime permission,
group declaration, or system implementation supplies either. Missing analysis is
not an empty request. Disabled or unselected groups make no execution claim and
need fresh checks if enabled later.

Fresh interpreter state neither isolates arbitrary foreign code, erases live
external effects, nor rolls back a real filesystem; host-backed calls need an
admitted protocol with enforceable scope. Native execution grants no extra
authority—unsupported providers cannot escape virtual backing through native
code or ambient host APIs.

Tests with [checked assembly](../language/assembly.md#interpreted-execution) use
the same instruction semantics and explicit environment. Private model state
starts fresh per test unless an admitted shared resource contract says
otherwise, persisting across blocks and budget pauses. A model's machine-owner
authority is never host machine authority. Unknown ops or missing environment
support reject before execution—never pass as no-ops—and simulation does not
prove real hardware timing or device behavior.

## Execution plan

Target environment and execution engine are independent
([embedding](embedding.md#target-environments-and-execution-engines)). For each
enabled group and selected target, `omega build` runs every applicable,
permitted engine available on the host (including interpreted and native);
cross-compilation support alone does not mean execution availability. Build
configuration can narrow engines or require specific target/engine pairs;
omitting it keeps this default rather than disabling tests. Exact API spelling
is not a new language construct.

`omega run` checks enabled tests before entering the Product and interprets
scheduled tests in Psi. If a group requires native execution or has no runnable
Psi test for an enabled entry, the driver reports an incomplete plan and stops
before entering the Product. Run `omega build` for required native tests.

A Build can require or disable engines per target via the group handle:

```omega
let group: TestGroup = builder.tests.group::<Tests::memory>();
TestGroup::engine(group, linux_x86_64, TestEngine::Native, TestEnginePolicy::Required);
TestGroup::engine(group, linux_x86_64, TestEngine::Psi, TestEnginePolicy::Disabled);
```

Setting `TestEnginePolicy::IfAvailable` restores the default for that group,
target, and engine. A comparison requiring an explicitly disabled engine is
incomplete.

Before running tests, publish the execution plan listing every test's group,
target, engine, selected bindings, and status (scheduled, explicitly disabled,
or unavailable with reason). Missing host adapters or engines are never a pass.
An unavailable required pair marks the run incomplete and blocks build
publication; an unavailable optional pair stays visible without blocking another
engine. Every enabled test must run on at least one engine, and every scheduled
run must pass. A started run that fails or exhausts its budget can never be
reclassified as optional unavailability. Malformed bindings or missing authority
reject—availability probing must never hide admission failures.

Both engines run the same test contract, inputs, and services with fresh
instance state. Engine adapters must honor configured services and exact foreign
bindings—native execution never turns a virtual filesystem into a real one.
There is no silent fallback or weakened oracle. Report each engine's outcome
separately; deterministic observations must agree, and compilation alone never
runs a test.

### Comparing native and Psi tests

`omega build --compare-tests <root.omg>` (ratified `build-test-comparison`,
2026-11-22) compares native and Psi runs for every selected, enabled test on its
selected target. The unit of comparison is a registered test; application
entries run only when a test explicitly calls them, so a project with no
selected tests runs zero comparisons.

Run each test twice with identical arguments, stdin, initial files, and service
inputs, giving each run an independent copy of mutable fixture state so the
first cannot affect the second.

In `build.omg`, `TestGroup::stdin(group, bytes)` snapshots finite input bytes
per invocation. `TestGroup::expect(group, TestOutput::Stdout, bytes)` and the
matching `Stderr` call set independent expected byte sequences (last setting per
stream wins). An empty expectation requires zero bytes; omitting it still
compares the engines without asserting a group-wide value.

With private filesystem backing, `TestGroup::seed_file(group, path, bytes)`
copies a regular file into each run before startup, creating parent directories
under the private root using canonical relative byte names (later seeds for the
same path replace earlier bytes).

`TestGroup::observe_file(group, path)` compares both engines' final view of that
path; `TestGroup::expect_file(group, path, bytes)` also checks each run against
expected bytes; `TestGroup::expect_missing(group, path)` requires absence. The
last declaration per path wins, and empty expected bytes require a present empty
file. File expectations choose observations independently of backing and
provider selection.

The runner compares three observations per test and target:

- **Termination.** Compare normal return, exact exit status, or crash. If the
  host drops needed information (such as a truncated exit status), report the
  comparison as unavailable.
- **Standard streams.** Compare stdout to stdout and stderr to stderr, byte for
  byte, keeping both streams separate.
- **Declared outputs.** Compare every declared extra output—such as `disk.img`
  bytes, returned values, or observed fields—including file presence (a missing
  file differs from an empty file).

Report each engine against test expectations separately from comparison results.
If both exit zero with different output, report the first differing stream and
byte offset. If both agree on `99` when the test expects `42`, the runs agree
and the test fails. Agreement covers only the inputs and observations compared.

Explicit comparison requires both runs; any mismatch fails validation. If an
engine cannot run on the target or the runner cannot obtain comparable inputs or
observations, report the reason and leave validation incomplete. Building an
artifact earns no comparison credit. Build reports a passing comparison only
when every required pair agrees and every run passes its test.

## Scheduling, execution, and outcomes

An interpreted test reaching either native address-to-borrow op is refused,
including via fixtures, helpers, or providers;
[product admission](../resources/native_borrows.md) never grants interpreter
support.

The runner lifecycle is:

1. Run admitted build configuration and freeze group selections.
2. Finish source checking and discovery; build separate test roots and provider
   closures per package/target occurrence and publish the execution plan.
3. Reconstruct test-time authority requests, check lock agreement and grants,
   and verify Psi and entry provisioning.
4. Run every scheduled test/engine pair with fresh activation, context, captured
   output, and mock-provider state, settling owned resources on normal return.
5. Require all plan pass and coverage conditions before publishing the new
   successful build result set; keep diagnostics on failure (live effects have
   no rollback).

Tests execute ordinary target-semantic code, not
[hermetic semantic evaluation](../language/evaluation.md). Possible `Trap` and
service reach are legitimate test behavior, not constant evaluation. Host-only
native ops gain no Psi implementation from appearing in a test: native runs
execute when scheduled and admitted while Psi reports unavailable, with build
success governed by the execution plan.

Tests inherit sponsor work and storage limits (unset limits inherit policy,
never unlimited), and exhaustion is uncatchable. Timeouts neither prove
termination nor waive declared termination guarantees. Parallel runs must keep
per-invocation state and authority isolated, reporting results in
test/target/engine roster order rather than completion order; registration adds
no cross-test shared fixture state. Normal return passes only after required
child activations and custody settle or transfer.

| Observation | Result |
| --- | --- |
| Normal completion and settled obligations | Pass for this invocation only. |
| Contract-permitted `Trap` or `Abort` | Failed test; blocks successful build publication. |
| Process exit instead of returning to the runner | Not a pass; report terminal outcome. |
| Work/storage exhaustion during a scheduled invocation | Incomplete execution, distinct from assertion failure; no successful build. |
| Required engine unavailable, or enabled test has no runnable engine | Incomplete execution; no successful build. |
| Optional engine unavailable before execution | Report not run with reason; never count as pass. |
| Malformed contract, missing authority, or invalid evidence | Reject before affected execution. |
| Interpreter/checker invariant failure | Internal failure, never an ordinary test failure. |
| Disabled group or explicitly excluded engine | Not run; never reported as passed. |

Trap handling belongs to the runner's containment boundary, not language
unwinding or cleanup; discarding interpreter memory or assuming native traps are
recoverable cannot reclaim external resources. Continue other tests only when
the failed activation is safely contained—otherwise stop without publication.
Passing proves neither universal correctness, axioms, nor authority.

## Assertions and trusted claims

Test verdicts must use mandatory checked comparisons or validators—never an
optional diagnostic whose no-op selection passes silently. Existing
[assertion contracts](behavior_exclusions.md#assertions-and-optional-logging)
stay unchanged (eager arguments, public crash allowances, independent product
exclusions): production may exclude `Trap` while tests allow it without
rewriting callable contracts.

Tests verifying an admitted guarantee must not assume that guarantee to pass;
use the [validation boundary](../proofs/contracts.md#admission-and-runtime-diagnostics)
without the disputed assumption. Registration adds no optimization barrier or
alternate proof rules. Tests may exercise memory-safe algorithms; functional
results are a separate claim.

## Products, reuse, and native harnesses

Test roots and application roots are separate selections over checked source:
interpreted tests run Psi, while native tests lower separate runner roots into a
test binary. Test-only entries, fixtures, and providers never root the published
application Psi or native image—do not rely on dead-code elimination or post-test
stripping. If application code calls a test machine, that reachable code belongs
to the application and obeys its contracts and exclusions.

Reuse source preparation and compatible checked/lowered forms only when target,
provider closure, root-sensitive facts, and optimization premises match—equal
source bytes alone never justify reuse. Emit a native test image only for a
scheduled native run, never appended to the application image. Passing on Psi
proves nothing about native lowering, ABI, hardware, or foreign providers;
passing natively with virtual services does not validate real devices.

A custom native harness is an ordinary separately selected executable with an
ordinary entry binding calling visible test machines or helpers under usual
contracts. It does not mark its main as a test, gain private access, or collect
groups—unlike the runner's generated test product using the registered roster
and package test scope. Neither creates a special source test main. Native runs
need real containment and authority; in-process traps are not recoverable by
convention.

## Compiler tests

Rust tests on compiler code verify the repository's compiler behavior. Tests
needing an Omega program load packages from `tests/fixtures/<tier>/<group>/<name>/`:
`pass` cases must check, `fail` cases must reject with their expected diagnostic
fragment, and runnable cases (`run` tier and `*_exit` pass cases) expose an
ordinary entry whose exit status and output are checked. When a runnable case
runs both natively and on Psi, the harness compares
[the same observations](#comparing-native-and-psi-tests) against expected
results, also enabling one-off tool comparisons without registering every entry
as a test. Host native runs prove nothing about other targets, so
target-specific results require cases built for that target.

The old fixture corpus (`tests/omega`) was deleted on 2026-11-13;
`tests/README.md` explains how to inspect it in Git history.

## Implementation acceptance

Start with one small package holding two satisfiers of a registered requirement,
then vary it through a failing check, a virtual-filesystem context, and a second
group—verifying exact discovery, fresh state, distinct failure/incomplete
diagnostics, and application outputs free of test-only roots. Add negative
controls for inherited-identity aliases, unresolved generic tests, dependency
test non-discovery, private access, missing services, child attempts to widen
virtual authority, and unaccepted live-host requests. Run the no-std variant and
an ordinary native harness calling a shared test machine (helper tests alone do
not prove this pipeline). Run a pure group and a virtual-filesystem group on
both engines with separate reports and matching deterministic observations: have
two tests exclusively create the same file, write different bytes, and read back
their own values—both must pass in either order while any host file at that path
stays untouched—and repeat through a child with a delegated view. Cover a
native-only binding with optional and required Psi, explicit engine exclusion,
no runnable engine, and a native attempt to escape virtual backing. Verify both
application products exclude test-only roots and that scheduled native failures
or budget exhaustion never degrade into optional skips.
