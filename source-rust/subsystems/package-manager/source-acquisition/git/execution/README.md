# Omega Resolver Execution

This module prepares the Git commands used during package-source resolution:
the executable, execution phases, and working roots. Command construction,
resource limits, bounded output capture, and process cleanup live in
`bounded-process`. Callers open a backend with a fixed absolute Git path before
reading any package input, then choose a compiler-defined phase.

## Start here

[execution.rs](execution.rs) defines the fixed executable, closed phase list,
root checks, command preparation, and resource limits.
`prepare(phase, working_root)` requires a working root for every phase.

The [path checks](path_custody.rs) require absolute, lexically canonical,
bounded paths and reject any executable inside package-controlled roots or their
canonical targets. Tests exercise these checks through the backend, and callers
use the shared `bounded-process` types directly.

Dependencies flow one way: building a request returns an opaque prepared
command, and spawning consumes it. Package declarations never enter this module.
Prepared commands and completions are ordinary control-flow values, not
canonical records or source identity.

## Phase authority

`RepositoryInitialization` and `RepositoryInspection` are local-only phases:
their compiler-chosen arguments request no network transport, and only
initialization modifies the repository. Neither applies Seatbelt or Landlock
executable or filesystem rules.

`TransportDiscovery` and `Fetch` use the host environment. System Git and its
helper processes use the user's normal Git/SSH config, credentials, proxies,
executable lookup, network, and writable state. Omega does not choose transport
helpers, override proxies or SSH commands, claim the real network route, or
count transferred bytes; those are host inputs, not package permissions or
identity.

Acquisition resolves the primary Git path before reading package input and
passes that absolute path here. This module never searches for a bare command
name inside a package or repository directory, though that fixed path does not
vouch for helper programs started by host Git config.

Package input therefore cannot pick the Git executable, and Omega does not claim
to isolate or reproduce the host's transport setup.

## Enforced boundary

`ResolverExecutionBackend::open` accepts one exact absolute executable path and
rejects it if it sits under any supplied package-controlled root. Later calls
reuse that stored path without looking up or replacing it. Preparing a phase
sets the working directory to its checked root. Commands carry only
compiler-chosen arguments, environment changes, and null or piped standard
streams; inherited streams are refused, and spawning consumes the prepared
command.

Completion returns only after the primary process is reaped and
`bounded-process` has terminated or verified the exit of its process container.
Callers inspect completions only for control flow and diagnostics; they are
never hashed or encoded canonically.

Process lifecycle and capture live in `foundation/bounded-process`; this module
supplies the resolver's limits and allowed working roots. Windows uses a
kill-on-close Job Object with process, memory, and CPU limits. Unix sets
resource limits, starts a new process group, and kills that group on cleanup,
without claiming to control a child that explicitly leaves the group. Seatbelt,
Landlock, executable or write allowlists, native-guarantee tables, and canonical
command or completion logs do not exist; stronger host or CI isolation belongs
to the operator, not package records.

The [resolver security contract](../../../../../../wiki/spec/packages/resolver_security.md)
specifies the source-resolution rules this module enforces.
