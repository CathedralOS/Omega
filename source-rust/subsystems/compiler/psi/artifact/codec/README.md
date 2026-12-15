# Psi artifact codec

The [artifact codec](codec.rs) seals a [Psi program](../../../../../../wiki/spec/terminal-psi/product.md) and packages its sections for another stage or host to reopen. It re-exports [terminal-wire](../wire/README.md), which validates and encodes the program per the [canonical encoding specification](../wire/encoding.md). The [receiving host](../authorization/authorization.rs) decides whether to trust the producer.

Native code encodes structural domains, access plans and quotient declarations through [declaration encoding](../declaration-encoding/src/lib.rs). Other native consumers use wire codecs for their records. `mbx xtask check-boundary` keeps representations after stage 02 independent of the artifact codec.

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
  Psi execution uses `first_unreviewed_row`. Native lowering uses
  `first_unreviewed_publication_row` so checked hardware assembly
  (`141`, `142`) reaches native Stage 01 target checking.
  Before installation, `admit_psi_publication` also permits a provider
  choice with local candidates for the declared synchronous services.
  Neither execution gate accepts that choice as proof of installation.
  Missing declarations and unsupported operations still refuse the image.
- [entry_receipt.rs](entry_receipt/entry_receipt.rs) binds an exact source declaration
  to one canonical artifact.

Sealing confirms valid encoding and structure, not that a checker accepted the
program or that the producer is trustworthy.
