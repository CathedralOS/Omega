# Build entry

[Project preparation](../project_build.omg) asks
[build_entry.omg](build_entry.omg) to record free root declarations.
That decides whether the file supplies a Build. Follow the part of the
invocation you are investigating.

| Question | Start here | Next decision |
| --- | --- | --- |
| Which Build profile runs? | [Initial selection](../inputs/profiles.omg) and [listing](../../commands/compile/profiles.omg) read the same [free declarations](profiles.omg). | The selected name span identifies the typed machine. [Stage evidence](host/bundled/bundled_entry.omg) checks its name, path and file digest. Successors and dependencies choose their own default. |
| Which requirement did a native binding name? | [Returned native bindings](activation/returned_native.omg) | [Native imports](product/native/native_imports.omg) identify the local file from the Build that ran. [Native declarations](product/native/native_declarations.omg) check the unique boundary requirement against the selected Product page. |
| What ran? | [Start an activation](../planning/activation.omg) | [Prepare the receiver](activation/receiver_inputs.omg), then read the [returned Product](activation/returned_product.omg) and [test settings](activation/returned_tests.omg). |
| Which optimizations did the Build select? | [Read the returned slots](activation/returned_optimizations.omg) before the interpreter reuses the receiver. | [Commit the manifest](activation/returned_plan.omg) for validation. The planner applies the root Build's selections to the catalog defaults. A report request leaves the selection unchanged. |
| What did the Build request? | [Dependency requests](host/dependencies/dependency_requests.omg), [provider requests](host/bindings/provider_requests.omg) or [service descriptions](host/bindings/service_requests.omg) | For a bundled dependency, follow the [captured input](../queries/bundled_input.omg) to [acquisition](host/bundled/bundled_requests.omg). Check [child registrations](host/dependencies/staged_children.omg) before using a completed name. |
| Does a registration use the original tests facet? | [Test group requests](host/bindings/group_requests.omg) | Merge the [published group sites](host/bindings/group_sites.omg) into the selected entry, then check the shared tests facet and mutable settings result. [Returned groups](activation/returned_groups.omg) keep only executed selections and settings after the compiler reuses the publication. [Group imports](product/group_imports.omg) select the requirement and fixture from the issuing Build page. [Group declarations](product/declarations/group_declarations.omg) check each selection against the Product file and its typed machine. [Registration admission](../test_groups/admission/admission.omg) checks the returned set in execution order against the Build and Product entries. [Direct test entries](../test_groups/planning/entries.omg) publish a checked satisfier of the admitted requirement. |
| Which local entry does the Product name? | [Select the imported file](product/product_imports.omg) | [Match the member and slot](product/declarations/imported_member.omg) in the Product's own symbol table. |

[build.omg](build.omg) registers the tests for this package. Each test sits
beside the code it exercises. The [Rust implementation](../../../../source-rust/subsystems/compiler/build/evaluation/README.md)
splits execution between activation and host calls in the compiler.
The hosted CLI keeps its adapters here in the application.

## Run focused tests

To check [registered package closure](host/dependencies/package_closure.omg) and
[dependency reach](product/dependency_reach.omg) together, run this from the repository root.

```sh
omega run --tests --group RegisteredPackageTests::run --group DependencyReachTests::run source/application/project_build/entry/build.omg
```

Use the exact requirement name printed in the test plan for `--group`.

| Owner | Group |
| --- | --- |
| [Entry](build_entry_test.omg) | `BuildEntryTests::run` |
| [activation](activation) | `activation::ReceiverInputTests::run`, `activation::ReturnedProductTests::run` |
| [host](host) | `host/bindings/`: `BindingRequestTests::run`, `GroupRequestTests::run`, `InstalledRequestTests::run`, `ProviderRequestTests::run`, `ServiceRequestTests::run`; `host/bundled/`: `BundledEntryTests::run`, `BundledConsumptionTests::run`, `BundledLeafTests::run`; `host/dependencies/`: `DependencyRequestTests::run`, `PathRequestTests::run`, `StagedChildrenTests::run`, `ChildCommitmentTests::run`; `host/native/`: `NativeRequestTests::run`, `NativeImportTests::run`, `NativeFunctionFieldTests::run`; `host/queries/`: `QueryRequestTests::run`, `LocalQueryPageTests::run`, `QueryResultTests::run`; `host/successor/`: `SuccessorPlanTests::run` |
| [product](product) | `product::ImportedMemberTests::run`, `product::NativeImportSelectionTests::run`, `product::ProductImportTests::run` |
