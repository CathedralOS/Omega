# Atomic parameters and qualified residents

The positive program borrows an atomic field as `@Atomic<u32 in AtMost<100>>`. Swap returns the initial 10 and installs 42. A matching compare-exchange installs 73. A second exchange still expects 42, so its mismatch carries the qualified 73 and leaves that value in the cell.

A Boolean cell admits only `false`, including its initial zero value. The positive program stores and loads `false`. The invalid program passes a bare Boolean to a helper that writes through a shared reference. The store requires a value in `FalseOnly`. [Atomic operations](../../../../wiki/spec/language/concurrency.md#atomic-operations)
