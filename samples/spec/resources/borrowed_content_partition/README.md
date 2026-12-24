# Owned content returned through a brief borrow

Parent: bump allocator canary. A brief exclusive borrow returns detached owned
content and restores its source. The caller allocates 16 and 8 counted units from
48, keeps both results alive, and observes the residual 24. No runtime guard
supplies the next allocation's static capacity premise.

Run `./target/release/xtask sample-gate --filter samples/cli/facts/borrowed_content_partition`.
The oracle is exit 0 from both engines. This is numeric custody, not physical
backing, resident placement, or a complete allocator.

The initial root isolates the checked-body custody and aggregate-store gap.
Its baseline refused owned return solely because the strategy parameter was
borrowed; after that repair the aggregate field replacement failed to lower.
The coupled strategy invariant `remaining == tail.length` is restored from
the two completed stores, including the partition call's returned-value facts.
All nine transport places are executable: `local`, `field`, `parameter`,
`call_result`, `match_join`, `const_name`, `other_state`, `other_machine`, and `target_body`.
Each uses the shared [borrowed-partition test package](../../../support/fact_dependencies/borrowed_partition_support/main.omg),
keeps both detached owners alive, and calls `finish` using the proved lengths
16 and 8 and remaining capacity 24. Named constants provide request sizes, not
a shared linear owner. Each `invalid` sibling changes
only the first request from 16 to 17; the unchanged consuming obligation rejects.

The `match_join` place
selects `carve(@mutable strategy, 48, 16)` in both arms, then calls
`carve(@mutable strategy, 32, 8)`. Each call restores the exact place with a
different authentic returned claim. Checking retains those alternatives and
lowering specializes the ordinary continuation's claim namespace without
relocating the storage or manufacturing common lineage. Separate fixtures
exercise a surviving sibling loan and its stable address, scalar results,
nested matches, borrowed ingress, returned owners and a nested-machine backedge.
Cathedral's retained physical backing and monotonic retirement/reset remain
parent acceptance, not claims established by this program.

The nested-field/reversed-store fixture exercises the same operation without
depending on field placement or store order.

Run each positive with `./target/release/xtask sample-gate --filter samples/cli/facts/borrowed_content_partition/<place>`; both engines must
exit 0. Every positive binds all four hosted targets. Execution on this host
establishes macOS arm64 behavior, not other-host execution.

The requirement coverage is:

- Establishment: `issue` supplies the only 48-unit root and checked partition
  conservation supplies the detached and residual owners.
- Identity and lifetime: a brief exclusive loan restores the exact strategy;
  both detached results remain owned until `finish` consumes them.
- Composition: fields, parameters, nested call results, matches, constants, nested machines,
  forwarding machines and target bodies retain the same size obligations.
- Soundness boundaries: the 17-unit twins fail at unchanged call contracts;
  the original custody, restoration and conservation controls remain relevant.
- Psi 06–08: ordinary checked ownership and borrow restoration lower to Terminal
  execution, including detached results and explicit consumption.
- Omega 00–02: package imports, entry bindings, structural layout and calling
  plans must preserve the same values through each exercised route.
- Omega 03–06: native calls, live allocations, field stores and selected
  restoration exercise register and activation storage realization.
- Omega 07–09 and emission: actual native image execution must agree with
  Terminal execution and the authored exit oracle.

The nested-call repair applies each completed operation's own write frame, not
its operands' writes a second time.

## Build-owned target-body migration

Build-owned target selection replaces this existing target-prefixed family
with ordinary named implementations and explicit target-keyed Build provider
rows. The original operation, inputs, contracts and exit oracle are retained,
including any different invalid body in an unselected implementation. The
other eight transport places retain their authored source and Build rows.
A separate provider check distinguishes X86 tag 17 from ARM tag 29; entry
wrappers and provider bodies both check it, exposing a wrong provider row.

This migration requires the existing nine positive places and their specific
reject twins to pass. It adds five-profile installations of the same Terminal
artifact and actual macOS ARM/X86 native execution for the migrated target body.
It does not establish a new numeric-width, argument-count or ownership mechanism,
renew unrelated historical row claims, or close the target/native migration
parent tasks. Windows/Linux native execution and native trap controls remain
unverified here; wrong-selection controls execute in Terminal Psi.

## Where the root comes from

Every content-bearing domain is authority, so no cast can introduce its content ([external roots and issuance](../../../../../wiki/spec/resources/authority.md#external-roots-and-issuance)). Each program therefore takes its root from `RegionRoots::grant`, a boundary requirement the domain names as its only issuer, and its Build accepts and selects the provider `TestRegionRoots` on every bound target. A cast that tries to form the root directly is refused with "fresh content needs an authorized introduction".
