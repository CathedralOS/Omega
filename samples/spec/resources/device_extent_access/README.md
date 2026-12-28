# device_extent_access

Checked local `DeviceLoanProvider` contract over provider-issued opaque data
(`DeviceLoan`, `DeviceOrderingEvent`) and primitive core memory
(`|backing|::AcquiredRegion<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, DmaTicket>`
from `{omega}/language/core/memory/{region,backing}.omg`), with concrete
`OpaqueRepresentation` bindings selected in `build.omg`. The bound entry is
inert (`Expected exit: 0`); the two DMA drivers are checked but unreachable.

## Frontier

- Native build and run of the inert entry are green on macos_arm64. The
  product retains a checked boundary plan for every `DeviceLoanProvider`
  requirement, including the requirements that lend a linear opaque
  (`publish`, `maintain_cache` take `@DeviceLoan`), the requirements that
  transfer linear `AcquiredRegion` custody (`reserve`, `release`,
  `lend_for_read`, `lend_for_write`, `acquire`), and the leaves whose
  parameters carry a domain qualification (`notify`, `acquire`).
- Making a driver reachable from `Main::main` needs native realization of the
  ten crossings. Omega's compiler-intrinsic inventory
  (`omega-rust/omega/compilation/realization/provider-admission/src/terminal_authority_policy/inventory.rs`)
  closes over hosted exit/write/read byte, builtin functions, float binary
  operations, integer comparisons and numeric conversions; it has no
  device-loan mechanism, so a reachable `reserve` call has no native boundary
  realization to admit. That is the next edge, not a checker gap.
