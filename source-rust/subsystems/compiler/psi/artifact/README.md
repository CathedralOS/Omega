# Psi artifacts

A producer publishes one portable program. A consumer reopens the saved `.psi` file, verifies its byte identity and decides whether to trust the producer. [Psi](../psi.rs) defines the program structure.

| Responsibility | Owner |
| --- | --- |
| Encode structural domains, access plans and quotient declarations for the artifact and native program identities | [Declaration encoding](declaration-encoding/src/lib.rs) |
| Encode callable signatures, machine contracts and proof records for native identities and saved programs | [Callable encoding](callable-encoding/src/lib.rs) |
| Encode and decode the semantic program and its named sections, including the optional debug map | [Canonical wire format](wire/README.md) |
| Seal the exact program and build or reopen its artifact envelope and manifest | [Artifact codec](codec/README.md) |
| Keep source declaration ownership, machine origin and a checked entry receipt for source-issued programs | [Publication records](publication/publication.rs) |
| Record the requested optimizations stored in the artifact | [Optimization selections](optimization-selections/) |
| Apply the receiving host's producer trust decision to the exact immutable artifact | [Authorization](authorization/authorization.rs) |
