# Atomic parameters and qualified residents

The positive program borrows an atomic field as `@Atomic<u32 in AtMost<100>>`. Swap returns the initial 10 and installs 42. A matching compare-exchange installs 73. A second exchange still expects 42, so its mismatch carries the qualified 73 and leaves that value in the cell.

A Boolean cell admits only `false`, including its initial zero value. The positive program stores and loads `false`. The invalid program tries to establish the same domain for `true` before storing it. [Atomic operations](../../../../wiki/spec/language/concurrency.md#atomic-operations)
