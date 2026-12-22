# Psi artifact codec

The [artifact codec](codec.rs) seals a [Psi program](../../../../../../wiki/spec/terminal-psi/product.md) and packages its sections for another stage or host to reopen. It re-exports [terminal-wire](../wire/README.md), which validates and encodes the program per the [canonical encoding specification](../wire/encoding.md). The [receiving host](../authorization/authorization.rs) decides whether to trust the producer.

Native code encodes structural domains, access plans and quotient declarations through [declaration encoding](../declaration-encoding/src/lib.rs). Other native consumers use wire codecs for their records. `./target/release/xtask check-boundary` keeps representations after stage 02 independent of the artifact codec.

- [closed_module.rs](closed_module.rs) seals a module, storing the
  module, its closed type catalog, canonical bytes and identity together, and
  binding proof records to that exact identity. Decoded modules are marked
  received; the interpreter runs them only after
  [authorization](../authorization/authorization.rs) records host trust
  in a separate executable copy.
- [codec.rs](codec.rs) packs semantic,
  optimization and optional debug bytes into the envelope passed between
  stages. A producer hands over its module; an external artifact is decoded
  once and kept. Views borrow that storage without re-decoding or caching.
  The manifest is rebuilt from the sections.
- [synchronization.rs](synchronization.rs) walks the complete module for
  publication and installed dispatch. A test image can lack a default
  entry. Its publication reports that missing obligation. The receiving
  host can supply an independently authorized cohort root to the visitor.
  The visitor checks the root exists and still emits all other global and
  body obligations. A direct call marked `suspends?` can stay on the
  caller when the closed module contains only local operations and
  non-waiting atomics, with matching sites and plans for every crossing.
  Mandatory suspension and blocking remain separate obligations.
  [Direct transfers](synchronization/transfers.rs) also check a local
  Build's dependency waits. The source compiler identifies each
  `prepare_dependency` request by machine, operation and boundary.
  Each suspension needs its own matching site and plan. Only the reviewed
  entry with its installed [Build request adapter](../../../build/evaluation/host/requests/requests.rs)
  can wait for the coordinator. This review stays with the local invocation
  and is never serialized.
  A checked in-memory machine can execute a fence when its declaration
  and operational envelope agree. Serial dispatch compares the exact
  ordering and position of every fence against the requested module.
  A numeric tag alone cannot authorize a fence. Saved Psi output,
  package review and Build waits still refuse it.
  Psi execution uses `first_unreviewed_row`. Native lowering uses
  `first_unreviewed_publication_row` so checked hardware assembly
  (`141`, `142`), checked asynchronous native callback registrations
  (`152`), and [static interrupt scopes](synchronization/interrupts.rs)
  (`152`, `153`) reach native Stage 01 target and provider checking.
  In-memory preparation (`admit_psi_preparation`) admits checked local
  fences and checked asynchronous native callbacks. Registered test
  cohorts (`admit_psi_cohort`) retain reviewed callback registrations
  until a test selects an entry. Serial execution must prove every
  registrar unreachable from that entry. The check includes provider
  alternatives, descriptor targets and cleanup invocations. Portable
  publication (`admit_psi_publication`) and Build waits still refuse
  tag `152` outside static interrupt scopes.
  Before installation, `admit_psi_publication` also permits a provider
  choice with local candidates for the declared synchronous services.
  An uninstalled program may retain an open provider requirement only with
  a checked, non-suspending, nonblocking callable and an exact envelope for
  every declared synchronous entry. Installation still has to resolve those
  calls before execution.
  A direct call graph can retain an open suspending provider requirement
  in portable Psi when every crossing matches its recomputed live values,
  loan backing and site commitment. This publication check grants no
  interpreter, Build wait or native execution permission.
  Native lowering requires one checked selection across targets for the
  caller and each synchronous leaf. A selected registrar may delegate to
  the exact installation in its own body when both declare the same
  synchronous entries. Provider and target admission still run separately.
  Missing declarations and unsupported operations still refuse the image.
- [entry_receipt.rs](entry_receipt/entry_receipt.rs) binds an exact source declaration
  to one canonical artifact.

Sealing confirms valid encoding and structure, not that a checker accepted the
program or that the producer is trustworthy.

## Package review and calling policies

The package manager reviews the complete entryless declaration inventory,
including declaration-only packages with no concrete machines (while still
refusing global obligations, empty-block machines, and executable admission).
It pairs each asynchronous callback binder with one application at the
same registrar machine, operation and static machine ordinal. The inbound
requirement, owner, published contract, local body and provider candidate
must agree. Missing, extra, synchronous or ambiguous registrations fail
review. A registrar still contributes tag 152 if its application list
is removed.

A package may describe raw borrows and pending synchronous provider
requirements. No policy can execute them. Review closes the set of
declared policy roots under direct calls and checks every block of
each body in that set. A policy cannot enter a callback, a registrar
or a body with a blocking or suspension declaration. The instruction
list excludes indirect calls, boundary calls, assembly, cleanup calls
and suspension crossings. Only the original in-memory module retains
the checked policy roots. The compile-time interpreter checks the
selected entry against those roots. A policy cannot use the serial entry
check to bypass its own review. Reachable registrars and invalid
registrations still produce tag 152.

When an executable program still has local provider choices, the compiler
may need a calling policy to plan the installation itself. The complete
program must pass publication review. The compile-time evaluator checks
the selected, declared policy and its direct callees under the same
restrictions as package review. This grants no choice of provider and
does not admit the program for execution.

For a saved launch with an approved host package lock, `omega run --keep`
writes `psi.receiver`. Its first 66 bytes repeat `psi.identity`, followed
by the 32-byte BLAKE3 digest checked when the host opened the lock.
The offline reviewer supplies its own approved digest and lock bytes.
The compiler never reads this record to grant permission.
