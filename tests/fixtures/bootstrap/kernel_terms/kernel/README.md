# Math kernel input for the bootstrap compiler

These ten Omega files are the programs exercised by the kernel drivers
in [pass](../pass) and the smaller compiler cases. The source bytes come
from `source/subsystems/compiler/math-kernel` at
`0a68719dfc5a349739c3e8ac75c391e318ba9965`, immediately before the
production modules were retired. They are test inputs only.

Each case's `packages.json` selects its files and fixes the unit order.
Keep source bytes and paths stable so packet digests and diagnostic
coordinates remain comparable across compiler builds.
