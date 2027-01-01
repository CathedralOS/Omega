# Build datagrams

The [host bindings](../../../../../../application/project_build/entry/host/bindings/datagrams/datagrams.omg) install reviewed operations into a fresh channel for each activation.
`install` merges send and receive permissions and checks that all receive
sites agree on one result layout. `dispatch` consumes the channel and returns
its successor. Close the final channel on every activation exit. A failed
send to a different peer leaves the previous connected socket in place.
Receive borrows a separate scratch window with one extra byte and writes
the guest view only for a complete reply.

## Wave 5 after W4-C8

The current source companion publishes `InheritNetwork` for delegation only.
It cannot identify datagram calls. Keep unsupported sites refused. Wire these
six files under `source/subsystems/compiler/` together before enabling guest
UDP calls through the application.

- `source-to-chi/representations/symbol-resolved-trees/symbol-table/resolved_syntax_side_table.omg` interns the two sandbox traits, their members, and the reply type.
- `source-to-chi/pipeline/02_extract/05_prepared-typed-trees-to-chi/lower/freeze_types.omg` freezes their verified identities.
- `chi-to-psi/representations/lowered-program/lowered_types.omg` carries both request roles.
- `chi-to-psi/representations/lowered-program/publication_facts.omg` carries the owning protocols and result identity.
- `chi-to-psi/pipeline/02_publish/02_checked-program-to-psi/production/build_requests.omg` checks the owners, shared or mutable views and exact result types before publishing sites.
- `chi-to-psi/pipeline/02_publish/02_checked-program-to-psi/checked_program_to_psi_test.omg` pairs valid sites with impostor protocols and malformed signatures.

In the application host bindings, authenticate the published site and
activation before calling `install` and `dispatch`. Resolve the three reply
case IDs and the sole unsigned 64-bit count field from the checked sum.
Map `Effect` into the waiting interpreter's scalar or aggregate result.
Never infer a UDP grant from the presence of a delegation option.

## Checks

Run `omega run --tests build.omg` in this package for peer parsing,
installation, policy and receive-window tests. The socket provider needs
native Linux imports unavailable in Psi. From the host bindings directory, build
`tests/fixtures/loopback/build.omg` and run the published `udp_loopback`
with a 12-second timeout. It uses an ephemeral IPv4 loopback port.
