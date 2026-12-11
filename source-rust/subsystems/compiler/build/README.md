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
