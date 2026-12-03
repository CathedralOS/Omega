# Stage 01: Admitted Native Inputs to Target-Bound Program

Stage 01 settles target provider selections, binds admitted programs and
separately compiled supplier exports to their target calling contracts, and
issues target-selected execution reach before native lowering.

## Single Production Entry

All production callers enter through [`bind`](src/bind_target_program.rs) with one of five
sealed [`BindingRequest`](src/bind_target_program.rs) types:

- `PublishedProviderSelection`: select target providers and review inventory for
  an admitted program or package demand.
- `PublishedApplicationBinding`: settle an admitted program's entry, permissions
  and provider plans into a retained native proposal.
- `ComponentExportBinding`: bind one separately compiled supplier export to its
  publication and crossing ABI.
- `ProgramExecutionPreparation`: issue target-selected execution reach
  (`target_bound_program::PreparedNativeExecution`) for a retained proposal.
- `CallableExecutionPreparation`: bind one reachable native callable against a
  prepared program execution.

Foreign representations (such as `target_bound_program::PreparedNativeExecution`,
`native_intrinsics`, and `host_provider_inputs`) are imported from their owning
crates rather than re-exported here. Internal planning and entry-selection
helpers stay private in production and are exposed only under `test_support` for
integration tests.
