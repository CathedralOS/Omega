# Project Build

The package manager starts a project Build with `project_build::prepare` and passes the captured source to [the project-build crate root](project_build.rs). `project_build::interpret` resumes the authored Build when it requests a dependency or provider. Its returned stage opens the selected Product with `open_product`. [Product planning](planning/product/product.rs) passes the selected source, bindings and settings to the source and native compilers.

An ordinary [release program](../../../../wiki/spec/build/declarations.md#releases-with-independent-products) coordinates independent products.
The [child filesystem contract](../../../../wiki/spec/build/scoped_execution.md#supplying-a-filesystem-to-a-child-build) specifies how a parent supplies an owned or borrowed view. The [implementation task](../../../../TASKS.md#immediate-product-closure) tracks the handoff. [Live network grants](../../../../wiki/spec/build/scoped_execution.md#live-networking-in-a-build) follow the Build invocation. [Program launches](../../../../wiki/spec/build/program_launch.md) require separately bound executable grants.

To give a Build a live UDP sender, pass `--allow Network --network-peer 127.0.0.1:9000` to `omega build`. A Build imports `{omega}/build/network.omg` and calls `block |network|::send(bytes)`. After a successful send, `block |network|::receive_reply(@mutable bytes[..])` can receive one datagram from that peer on the same activation’s socket. It returns `Received { count }`, `Unavailable` (including timeout or no prior send), or `TooLarge`. Only a received datagram writes bytes. The caller fixes the peer and bounds datagrams with `--network-max-datagram <bytes>`. The destination view further limits a receive. A recording can implement the same `Datagram` requirement in `{omega}/language/core/sandbox/datagram.omg`. A parent passes that same grant to an individual dependency by registering it with `Networking::Inherit`. Other registrations default to offline. In the version 4 install/update workflow, package review records sending and receiving separately with their peer and byte limit before the Build runs. The resolver's `--offline` flag controls package retrieval independently.

| Directory | Responsibility |
| --- | --- |
| [inputs](inputs/README.md) | Assemble captured package and toolchain sources, resolve imports and record the bytes used. [Build declarations](inputs/declarations/README.md) describe inputs and requests. [Captured trees](inputs/trees/README.md) hold immutable inputs and staged outputs. |
| [evaluation](evaluation/README.md) | Admit and interpret the authored Build with its services. [Authority](evaluation/authority) limits filesystem access and service use. [Accounting](model/accounting/README.md) records grants and charges. |
| [settings](settings/README.md) | Decode the returned value into target settings, [optimization requests](settings/optimizations/requests.rs) and [behavior exclusions](model/behavior_exclusions.rs). |
| [providers](providers) | Record the receiver’s [acceptance](providers/acceptance.rs), the provider’s [plan](providers/plans.rs) and the [selected plans](providers/selections). |
| [planning](planning/mod.rs) | Prepare build sources, open products, review package policies (`authority_review`, `declaration_review`, `provider_review`), record observations, and plan registered tests. A selected generic boundary method called at several instances stays one plan row: [provider review](planning/package_review/provider_review/providers/preparation.rs) checks every instance and records the method once, with its declared signature. |
| [publication](publication/publication.rs) | Publish the selected product to an [owned output directory](publication/output_directory.rs) and retain the native output with its canonical Psi artifact. |

[Package review](planning/package_review/policy.rs) joins Build callable
declarations to the checked activation and Product callable declarations to the
checked Product. Alias contracts follow the declaration's source scope. The
original checked behavior supplies instruction-service reach, including effects
optimization removed, and every service-bearing instruction needs a reviewed
body.

## Optimization policy

Only the root Build selects optional rewrites. The [generated prelude](inputs/declarations/prelude/optimizations.rs) and the [rollback parser](settings/optimizations/rollback/request.rs) share one [ordered catalog](../foundation/optimization-selections/optimization_selections.rs). The empty set runs no optional passes. Mandatory lowering, legalization, allocation, proof checks and requested validators retain their usual obligations.

```omega
Optimizations::enable(@mutable builder.optimizations, Optimization::ControlFlowCleanup);
Optimizations::emit_report(@mutable builder.optimizations);
```

A project can select rules through [named profiles](../../../../wiki/spec/build/command_line.md#build-profiles) and [Build arguments](../../../../wiki/spec/build/command_line.md#build-arguments). In the [shipping profile fixture](../../../application/tests/fixtures/build/optimization/rollback/profile.omg), the default entry selects nothing. The shipping entry reads `--cleanup` from `builder.arguments` and enables `ControlFlowCleanup` when requested.

```sh
omega build --profile shipping --target linux_x86_64 build.omg -- --cleanup
omega build --profile shipping --target linux_x86_64 --disable-optimization ControlFlowCleanup build.omg -- --cleanup
```

The second command runs the same Build and subtracts the selected rule. After the separator even compiler-looking tokens belong to the project. With `omega run`, use `--build-args` for Build and `--` for the program. Profile and argument boundaries enter Build evaluation identity. Only the resulting effective rules drive optimization.

For file-based choices, include the file and every required source in an explicit `--build-input` inventory. Use `--optional-build-input` when absence has defined meaning. Snapshot bytes and presence are inputs. Neither route needs a host CPU probe or environment variable.

[Rollback](../../../../wiki/spec/build/optimizations.md#release-rollback-and-promotion) subtracts exact names. Check-only requests reject rollback. A Psi export accepts only Psi names. The existing `--no-opt` shorthand expands within the product's scope. A native build can disable both Psi and native rules. Known inactive rules produce a visible no-op receipt. An empty request produces none.

[ProductStage](planning/product/product.rs) carries the effective set to the root and to independently compiled suppliers. The source compiler receives its Psi projection. The [native proposal](../psi-to-native/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/src/published_application/published_application.rs) binds the complete effective identity and projects post-publication rules. The [Psi record](../psi/artifact/wire/encoding.md#optimization-execution) binds executed passes and semantic identities. Keep those distinctions when reusing artifacts. A rollback receipt, reporting choice or elapsed time cannot substitute for the effective identity. Fixed catalog and cost-policy code belongs to [compiler identity](../foundation/compiler-identity/build.rs). Any future variable policy affecting output must also enter the affected artifact and reuse keys before reuse is enabled.

### Effort and evidence

`--stats` or the Build report request shows the recorded Psi passes, whether the semantic identity changed and the optimization record size. A native report lists selected native rules separately. A selected rule may have zero eligible candidates. Neither an unchanged identity nor a rule count proves an optimum.

The [native driver](../psi-to-native/driver/request.rs) supplies fixed per-pass ceilings. [Work accounting](../psi-to-native/representations/optimization-records/src/budget.rs) scales them deterministically by input extent. Selected lowering and pre-allocation budget errors report exceeded axes, demand and limits. These are separate from the [production extraction limits](../psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/src/aegraph/noltis/README.md#production-extraction). The extractor limits extra minimization to 128 classes, 1,024 tiles, 4,096 conditional rows and 65,536 work units. The existing legal alternatives remain available. The audit switch only observes decisions.

[PR #14779](https://github.com/CathedralOS/Omega/pull/14779) reports 46,080,576 independently enumerated assignments at `45d2c7bbff64`. Production reached the additive byte minimum on the generated cases without fallback. This result covers the measured catalog and cost model before copies and placement. It says nothing about optimal final image size or the cost of changing those limits. The [earlier 32-pair timing run](../psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/src/aegraph/noltis/README.md#historical-opt-in-qualification-on-windows-x86-64) measured an opt-in candidate. Neither experiment justifies exposing a project budget.

### Proposed selector handoff

Keep the existing phase projection as the request. Its complete effective identity and the compiler's fixed policy identify the requested effort. The selector can add one observation to its own execution evidence per attempted region.

| Observation | Meaning |
| --- | --- |
| Usage | Logical demand on each measured axis, independent of host speed and available memory. |
| Outcome | No choice, certified minimum for the named cost model and scope, validated fallback with reason, or refusal. |
| Exhaustion | When known, the exhausted axis, its limit and the first demand that exceeded it. Preserve this even if an authorized fallback succeeds. |

Keep placement and validation receipts separate. Refuse when required realization or validation cannot complete. Zac and Jarod would need to authorize any new Build fields or fallback semantics after measurement. No public budget or automatic promotion follows from these experiments.
