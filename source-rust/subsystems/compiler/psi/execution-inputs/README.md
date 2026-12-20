# Inputs to Psi execution

Both interpreter runs and native compilations can start from the same published Psi program. Before either uses an external value, it must bind that value to the declarations it serves. Build evaluation runs the same checks when interpreting a published program.

| Input | Check |
| --- | --- |
| Target and layouts | [Bind the target](target-layouts/target_layouts.rs) and check its chosen layouts against the program. |
| Providers | [Check provider selections](providers/providers.rs) against one callable catalog and its required bindings, including calls made only by reachable native callbacks. |
| Borrowed entry memory | [Check entry memory](entry-memory/entry_memory.rs) against the selected row and its accepted target layout. |
| Scalar applications | [Check scalar observations](scalar-applications/scalar_applications.rs), prerequisites, and entry or ABI scope against the same provider and layout selections. |

A separately compiled provider can retry on an atomic cell owned by its caller. [Component admission](providers/component/component.rs) matches the field declarations across both artifacts, and the native build or interpreter checks the wait against the caller's actual storage and entry contract. It reports a permanent deadlock when every retry must block, or requires a progress proof when the initial value can block. When a provider waits for a request and writes a reply, the checker checks the request before applying the write, allowing the caller to rely on the reply after return. A separately published provider may also leave progress on an incoming borrow to its caller.

The [Build scalar evaluator](../../build/build-time/scalars/scalars.rs) runs requested scalar calculations and records their results; the scalar checks above bind each result to its application.

The host passes these inputs when requesting [native code or an interpreter runtime](../../compiler.rs). Their portable declarations live in the [Psi program](../psi.rs).
