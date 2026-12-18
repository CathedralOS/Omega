// We expose the caller-facing custody records produced at the end of Git
// source acquisition: resolved source identities, operation-local reuse pins,
// and post-helper retained-cache measurements.
//
// Submodules:
// - `resolved`: `ResolvedGitSource`, `GitAcquisitionPin`, and internal pending records.
// - `storage`: `GitRetainedStorageCustody` measurements and limit validation.

pub(crate) mod resolved;
pub(crate) mod storage;
