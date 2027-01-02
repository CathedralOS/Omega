# Page run pool

The compiler and interpreter share this package. It lives in the compiler
source tree so the bundled compiler can resolve it offline. Applications can
use the same code independently of the compiler.

Add a path dependency on this directory and grant it `OsPageMemory`. Import
`{page_run_pool}/page_run_pool.omg` in product files. See the [compiler
Build](../../subsystems/compiler/chi-to-psi/pipeline/01_check/01_lowered-program-to-checked-program/control_flow/joins/build.omg)
and [pool tests](page_run_pool_test.omg).

Each owner chooses a maximum number of retained bytes with `create`.
`create_default` retains up to 8 MiB. A zero budget disables caching.
The pool reuses page runs across element types and returns oversized or
excess runs to the OS. Call `release` when the owner is finished.

Run the registered checks with `omega build --tests source/foundation/page-run-pool/build.omg`.
