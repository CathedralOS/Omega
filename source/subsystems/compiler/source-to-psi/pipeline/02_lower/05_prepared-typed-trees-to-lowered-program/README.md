# Projected writes

The source driver prepares a write footprint when a call forwards one whole mutable record parameter. [Projected writes](projected_writes.omg) classifies lowered operations. A direct scalar store covers its carrier bytes. An indexed store covers all possible elements in the lowered projection.

Forwarding preserves byte offsets. The union of writes in every reachable body is the root's write footprint even when calls form cycles. Publish only after covering the entire reachable graph. An unsupported write, an unclassified argument or an exhausted worklist leaves the projection opaque.

The projection covers flat, non-overlapping records up to 64 bytes and 16 slots. Each scalar slot uses its resolved offset and width. Array slots and unsupported layouts cannot retain facts through this mechanism. A worklist can hold 32 reachable declarations. Calls with a previously closed projection intersect their retained masks.

The [checker](../../03_check/06_lowered-program-to-checked-program/README.md) still checks each body separately.
