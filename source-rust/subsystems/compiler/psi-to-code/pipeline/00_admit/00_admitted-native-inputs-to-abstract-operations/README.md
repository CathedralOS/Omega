# Stage 01: Admitted Native Inputs to Target-Bound Program

Stage 02 seals checked call bindings, reference-slot writes, borrow roots and observation snapshots together in [the verified input](../../../representations/abstract-operations/verified-optimization-input/src/reference_slots.rs). It authenticates interrupt callbacks and installer declarations, checks scoped boundary coverage and records the selected entry contract before lowering.

Stage 01 resolves target provider selections, binds accepted programs and separately compiled supplier exports to target calling contracts, and computes the reachable target code before native lowering.

The [host import manifest](../../../representations/admitted-native-inputs/host-providers/src/capabilities.rs) binds normalized target locators to physical authority classes and handle effects. An unknown locator supplies no capability.

## Single Production Entry

All production callers enter through [`bind`](src/bind_target_program.rs) with one of five sealed [`BindingRequest`](src/bind_target_program.rs) variants:

- `PublishedProviderSelection`: selects target providers and review inventory for an accepted program or package demand.
- `PublishedApplicationBinding`: resolves an accepted program's entry, permissions, and provider plans into a retained native proposal.
- `ComponentExportBinding`: binds one separately compiled supplier export to its publication and crossing ABI.
- `ProgramExecutionPreparation`: produces target-selected execution reach (`target_bound_program::PreparedNativeExecution`) for a retained proposal.
- `CallableExecutionPreparation`: binds one reachable native callable against a prepared program execution.

External types (such as `target_bound_program::PreparedNativeExecution`, `native_intrinsics`, and `host_provider_inputs`) are imported from their owning crates instead of re-exported here. Internal planning and entry-selection helpers stay private in production and are exposed only under `test_support` for integration tests.

After provider admission, abstract lowering seals checked boundary implementations and structural call backing with the abstract unit. Descriptor analysis uses the same checked call conversion as target lowering.
For stack targets, admission seals host interface roles, parameter order and return conventions in the stack ABI. Fixed activations and installed calls travel with the same program.
