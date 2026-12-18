// We construct, seal, verify, and atomically publish immutable source snapshots
// under capability-rooted directory handles.
//
// Both Git materialization (`git`) and local-source snapshotting (`local`)
// share this custody machinery so every published snapshot tree is built with
// no-follow handles, sealed read-only (`0555` directories and `0444`/`0555`
// files on Unix; read-only attribute on Windows), and verified against its
// metadata record.
//
// Writing source files directly into a shared cache without staging and sealing
// would expose concurrent readers to half-written trees or in-place mutation.
// Staging every snapshot in a process-unique directory
// (`PendingMaterializedSnapshot`), sealing permissions before publication, and
// deleting unpublished stages on drop guarantees that published snapshot
// directories are complete and immutable.
//
// Submodules:
// - `construction`: capability-relative directory, file, and symlink writes.
// - `metadata`: `snapshot.identity` encoding, parsing, and tree verification.
// - `permissions`: canonical read-only sealing and drop cleanup helpers.
// - `publication`: process-unique staging and atomic directory publication.

pub(crate) mod construction;
pub(crate) mod metadata;
pub(crate) mod permissions;
pub(crate) mod publication;
