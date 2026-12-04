# Retired spellings, migration notes, and implementation checklists

Non-normative historical and implementation-acceptance material demoted from
`wiki/spec/` so the specification describes only Omega's target rules. Active
remaining work belongs in [`TASKS.md`](../../../TASKS.md) and
[`TASKS_OPTIMIZER.md`](../../../TASKS_OPTIMIZER.md).

## Retired generic spellings (from `wiki/spec/language/generics.md`)

Write `<machine F>` plus `requires machine F(...);` as `<const F: Callback>`
using a transparent alias `Callback`. Write `<machine F>` plus
`requires machine F satisfies Trait::member;` as `<const F: Trait::member>`.
Write a bare `machine Requirement` binder as
`<const Requirement: |reflect|::CallableInfo>`. Write
`<Order satisfies Ranked<T>>` as `<const Order: Ranked<T>>` (`satisfies`
remains for declarations and binding expressions). For a logical hypothesis,
write `<Step: Alias>` in the theorem header and pass its proof at citation. See
[theorem proof parameters](../proofs/mathematical_bindings.md#logical-hypotheses-and-machine-use).

<a id="forwarded-callback-requirements"></a>

## Build migration and retirement (from `wiki/spec/build/scoped_execution.md`)

There is no legacy mode or parallel filesystem API.

Retired surface: legacy dependency names, post-registration alias mutation,
self-registration of Build libraries, rechecking a running Build after
dependency prep, BuildInputs/BuildSource/BuildOutput filesystem ops, named
per-dependency input maps (including with_dependency_inputs), and global
incoming-map agreement. Compiler-private capture, exact provider installation,
linear artifact publication, accounting, and authority checks stay intact under
the new names.

Invokers supply Build libraries, the compiler checks imports, and admitted
Builds register product libraries; generators use ordinary filesystem
capabilities and pass frozen source views to the next compile. Helper signatures
and protocol encodings must preserve that flow, updating schema and review IDs
where meaning changes—reject or migrate old records rather than reinterpreting
bytes.

Demonstrate a generator reading a template via a narrowed snapshot and
completing a required file, a multi-file helper taking a restricted product
entry reference, and a packaging build consuming prebuilt components. Measure
retained I/O state and compare added compiler mechanisms against a separate
build-tool-package design; raise any semantic or trust change in
[owner questions](../../../OWNER_QUESTIONS.md) before relying on it.

Live-host grant extension, symbolic generated-root binding, concurrent
filesystems, import-driven dependency inference, and native plugin execution are
deferred.

## Build comparison notes (from `wiki/spec/build/scoped_execution.md`)

| Existing idea | Useful lesson | Omega-specific decision |
| --- | --- | --- |
| [Cargo build dependencies](https://doc.rust-lang.org/cargo/reference/specifying-dependencies.html#build-dependencies) | Separate build and product dependency sets; build deps follow the host. | Keep the purpose split, enforced via checked contexts and admitted execution. |
| [Cargo build scripts](https://doc.rust-lang.org/cargo/reference/build-scripts.html) | Host and target configs differ; scripts generate files before product compile, with persistent `OUT_DIR` and watched paths. | Keep realization targets separate from execution profile and hidden from Build, use private staging and conservative input commitments, and never treat output folders as sandboxes. |
| [Bazel rules/actions](https://bazel.build/extending/rules) and [execution platforms](https://bazel.build/extending/platforms) | Separate tool/target configs and explicit input/output DAGs make scheduling checkable. | Use typed dependency-purpose edges and explicit output custody without adding a second rule language or arbitrary plugin graph in v1. |
| [Nix derivations](https://nix.dev/manual/nix/stable/store/derivation/) and [sandboxing](https://nix.dev/manual/nix/stable/command-ref/conf-file.html#conf-sandbox) | Explicit input closures and named outputs avoid accidental host dependencies, sensitive to sandbox settings. | Specify logical snapshot observations and fail closed when unsupported, with no sandbox fallback or fixed-output network exception. |

These comparisons note architectural inspiration, not matching security or
performance claims: Cargo's split gives no confinement, Nix store IDs give no
Omega proof, and Bazel providers are not Omega authority receipts.

Direct compiler support is justified for dependency scope, product-reference
identity, root capability issuance, observation enforcement, interrupted-build
failure, and result publication—boundaries the compiler/executor owns and no
library can enforce on itself. Surround that boundary with ordinary qualified
values, loans, checked results, and bounded storage while keeping file
transforms, graph policies, codecs, and semantic verifiers in packages. Generic
mechanisms should remove duplicated ownership rather than wrap small compiler
ops in unneeded plugin frameworks.

One Build argument with scoped ops is the baseline—two arguments alone never
enforce scope or authority separation. Separate build-tool packages remain an
alternative if context complexity grows, at the cost of extra entries and
explicit handoff. Pure byte-in/byte-out generators are a viable first step
without waiting for every virtual filesystem op. No-op I/O and relying on linker
stripping to enforce build-only access are rejected, and missing support must
never weaken this contract.

## Scoped execution implementation acceptance (from `wiki/spec/build/scoped_execution.md`)

| Case | Required result |
| --- | --- |
| A supplied helper is used on the first line of a Build | Resolve before entry and call through an ordinary import. |
| A Build imports a missing helper and would write a file before using it | Refuse before the write, even when conditional. |
| A Build conditionally registers a product library | Include it when registration runs; Build imports stay fixed. |
| A Build suspends with a live borrow | Resume the same program and storage, preserving borrow and pending obligations. |
| A Build tries to supply an import it needs to run or mutate a registered alias | Reject; callers supply Build libraries before entry. |
| Local multi-file build helper | Check in the build context with exact Build vocabulary and normal visibility. |
| Product-only entry/provider selected with no host import | Designated product operand resolves; no target code runs on host. |
| Same alias names different host and product packages | Ordinary calls hit host package; product operands hit product package, with no fallback. |
| User-defined lookalike of a product-selection op | Ordinary build resolution; no special product authority. |
| Helper queries caller-private product member or calls a description on host | Reject; delegated restricted entry references work only for their permitted binding. |
| Build queries its own generated entry or final component | Reject the phase cycle; use a staged build. |
| Product or generated source needs a build-only dependency | Reject, even if Build already loaded its source. |
| One source package used for host tools and a different product target | Shared acquisition allowed; checked contexts and outputs stay distinct. |
| Changed build-tool revision or input | Provenance and affected results change; no stale reuse. |
| Parent gives one child a read-only schema dir and registers a sibling with defaults | Only the first child reads that dir; neither can alter its grant via its plan. |
| Helper creates a memory filesystem and returns while child still needs it | Moving owned view succeeds; borrowing helper's local backing rejects. |
| Child borrows backing held through completion | Child uses view; conflicting parent access rejects during loan. |
| Generator writes `parser.omg` into selected Product view | Handwritten Product files can `use parser.omg;` using only delegated access. |
| Generator writes `parser.omg` only to scratch or outside export dir | Product import cannot resolve it. |
| Same snapshot with different host file order, mtime, uid, or checkout path | Identical logical observations; no fabricated metadata. |
| Missing input, negative lookup, or changed directory listing | Captured in input commitment; no stale watch-list reuse. |
| Reads home/consumer secrets, follows escaping link, fabricates handle | Explicit refusal before unauthorized host access. |
| Helper intentionally given wider input | May read it; no false confidentiality claim. |
| Alternative filesystem/network provider selected for build helper | Actual backing and full closure admission required; no host escape or auto-grant. |
| Two consumers prepare same package with different views | Distinct execution contexts; no grant union or inapplicable reuse. |
| Cow overlay changes inspected or exported | Preserve exact base/view and destination authority; no implicit commit. |
| Partial output, ignored error, unfinished required output | No new successful publication. |
| Failed completion followed by valid retry | Failed attempt returns custody; one valid completion succeeds. |
| Duplicate completion, reused obligation, or prior activation's receipt | Reject; equal bytes never replace activation custody. |
| One output complete and another failed, or invalid generated source | No committed successful product set. |
| Conditional branch skips registering invocation-required output | Final result rejects missing member. |
| Artifact-only build versus executable missing entry | Only explicit artifact-only builds may omit executable roots. |
| Validly published file contains forged installation claim | Verifier/installer rejects; publication is not semantic approval. |
| Sealed or completed output has surviving attempted writer | Reject mutation; receipt keeps immutable bytes. |

Run real acquisition, multi-file build execution, and generated-source checks
(not only dependency-parser tests), exercising snapshot/staging isolation and
failures on Windows and macOS—source inspection is not a host execution pass.
Test two packages sharing input/output names to catch cross-build leakage, and
test dual-purpose reuse of one package across different targets.

## Behavior exclusion implementation acceptance (from `wiki/spec/build/behavior_exclusions.md`)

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

## Testing implementation acceptance (from `wiki/spec/build/testing.md`)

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

## Numeric width-family implementation acceptance (from `wiki/spec/language/numeric_values.md`)

Both compiler implementations must preserve this contract across checked
generics, published/reloaded Psi, and native execution on hosted targets:

- One-bit signed and unsigned values exercise literal fit, extrema, overflow,
  division/remainder, and conversion boundaries with rejecting controls.
- A non-byte-width arithmetic customer uses `u13`/`i13` at runtime, including
  sign-extending shifts and modulo-13 wrapping shift counts, not just packing.
- A multiword arithmetic customer uses `u65` and `u257`/`i257` for carries,
  multiplication, division, parameters, and results without hidden allocation.
- One generic width body handles narrow and multiword widths without separate
  handwritten implementations; shorthand and indexed names share identity, and
  proved-compatible symbolic widths keep canonical keys.
- Generic nonzero domains accept signed and unsigned carriers as declared,
  including unbounded carriers; applying an unsigned-only domain to a signed
  carrier rejects as an invalid application rather than an empty domain. Fake
  classifiers never authorize integer operations, and value-predicate failures
  stay distinct.
- Layout, padding, packed projection, and mutable recast handback controls keep
  value semantics; unsupported foreign ABI or atomic operations reject
  explicitly.
- Zero or runtime widths, missing generic premises, out-of-range exact
  conversions, malformed wide artifacts, and oversized resource requests reject
  before unsafe allocation or truncation. Executable cases verify native/Psi
  agreement.

Genuine unspecified semantic questions uncovered during delivery belong in
`OWNER_QUESTIONS.md` with a concrete example and alternatives. Unfinished
support is implementation work, not permission to invent different rules.

