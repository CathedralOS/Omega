# Publishing checked programs

[Canonical publication](publish_canonical_psiart.omg) maps the admitted lowered program and its [verdict](../../../representations/checked-program/checked_program_verdict.omg) to Psi machine bodies and proof evidence.
[Entry selection](publish_canonical_psiart.omg) resolves the requested entry once against the frozen names. Build operations, installed records and fields use declaration roles assigned during lowering. The publisher borrows one active instruction range and its [verdict rows](../../../representations/checked-program/checked_program_verdict.omg) at a time. Provider spelling, method signatures, origins and storage contracts come from the same immutable program.

The [publication integration tests](../../../../../../../tests/compiler/publication/build.omg) construct source fixtures and run the Stage 05 handoff before exercising checked publication. Run them with `omega run --tests tests/compiler/publication/build.omg`.


## Publication path

Start at [the public entry points and workspace](publish_canonical_psiart.omg). The publisher checks [custody and boundary discharge](production/publication/structure/publication_checks.omg) and collects [native bindings](production/publication/values/native_bindings.omg) in boundary order. It seals the completed input and verifies the closed module.

The [native binding collector](production/publication/values/native_bindings.omg) records each concrete boundary signature alongside the published name bytes. Library, symbol and version offsets address the used prefix of that publication. The native driver receives no source symbols or typed parameter tables.

Follow [machine numbering and signatures](production/publication/structure/machines.omg) into [block translation](production/publication/structure/blocks.omg) and [instruction dispatch](production/publication/structure/instructions.omg). Each block threads [operation and value IDs](production/publication/structure/block_state.omg) through the emitters. [Value bindings](production/publication/values/value_bindings.omg) reset the remap tables and resolve operands. [Crash routes](production/publication/structure/crash_routes.omg) determine which exits a machine can publish.

- [Scalar operations](production/publication/values/scalar_operations.omg) attach checked arithmetic and conversion evidence.
- [Place translation](production/publication/places/places.omg) uses [storage uses](production/publication/places/place_uses.omg), [scalar homes](production/publication/values/scalar_homes.omg) and [replacements](production/publication/places/place_updates.omg) to preserve storage identity.
- [Array construction](production/publication/values/arrays.omg), [indexed access](production/publication/places/indexed_access.omg), [view reads](production/publication/places/view_reads.omg) and [view writes](production/publication/places/view_writes.omg) carry bounds and descriptor evidence.

## Program size

[Publication](publish_canonical_psiart.omg) declares callable identities, parameters, crash routes, and scalar requirements before translating the first body. Forward calls bind against these signatures. Each wave carries the original machine IDs while its instruction and value IDs start over. [Translation](production/publication/translation_arenas.omg) reuses one wave's values and one machine's local bindings. Cleanup visits only that machine's own formal parameters.

The [Format 332 writer](../../../../psi/artifact/codec/publication/sections/tables/semantic_sections.omg) compresses each wave's block and operation columns before its body tables can be reused. It keeps open pages across wave boundaries. The [reference origin graph](../../../../psi/artifact/codec/publication/machines/encoding/machine_signatures.omg) keeps only returned parameter identities and forwarding edges, so a later callee can supply its actual return alternatives. The full verdict must admit the program before the publisher can seal the bytes. The [two-wave regression](checked_program_to_psi_test.omg) calls a later machine, retires both waves and checks the sealed bytes against a single submission.

An installed Product keeps the [unsealed columns and live declaration ranges](../../../../psi/artifact/codec/publication/retained_product.omg) in memory. Each entry selection takes its own copy of those ranges, binds the root service reach and target providers, and can append an installed policy before sealing. The original columns stay available for the next target. [Test adapter admission](test_invocation.omg) follows the block successors and direct specialization edges captured during lowering, even after the caller's instruction slots have been reused.

The [installed policy driver](../../../driver/source_batch/entry/installed_publication.omg) extends the open columns with the policy declarations. It offsets each policy wave by the application's machine count. The application regains permission to seal only after the policy's complete verdict succeeds. A refusal discards the partial append.

A program with no machines returns `CANONICAL_PUB_EMPTY`. A valid program that outgrows a table returns `CANONICAL_PUB_CAPACITY`. An emitter that finds its table full sets `exhausted` on the input, so the final status does not blame the operand it could not store. `CANONICAL_PUB_INVALID_OPERAND` means the operand itself was refused.

[Scalar inspection](../../../../psi/artifact/codec/inspection/scalar_inspection.omg) reads the program back. It finds recursive calls with [one pass over the call graph](../../../../psi/artifact/codec/inspection/call_components.omg). The [program size tests](../../../../../../../tests/compiler/program_size/build.omg) publish and read back programs up to the machine limit.

## Layout queries

Stage 07 publishes a size or alignment as an integer constant only when the
[checked range](../06_lowered-program-to-checked-program/README.md#layout-queries)
is a singleton equal to the type pool's answer for that operation. A type
handle names the queried type and never becomes a runtime operand.

## Recursive calls

[Stage 06](../06_lowered-program-to-checked-program/README.md#recursive-calls) identifies the proved recursive sites. Publication checks the caller and the emitted callee, then rebases both machine IDs and the component when appending a retained program. The [proof scope](../../../../psi/artifact/codec/publication/machines/graph/recursive_calls.omg) records the direct-call ordinal until the summary writer assigns the wire ordinal. Each call to a declared boundary consumes a summary row, as does every direct call outside the component. Undeclared external calls have no summary row.

## Index bounds

[Stage 06](../06_lowered-program-to-checked-program/README.md#index-bounds) records `index_minimum_length` at the zero-based slot of each proved index instruction. The selector's range belongs to its own definition. A zero minimum supplies no evidence for an index.

A suffix may start exactly at the source length. [Window publication](production/publication/places/view_reads.omg) uses the checked non-strict bounds only when the collection, start and exclusive end match the verdict at this instruction. A strict index guard belongs to an element read.

Fixed arrays have a declared extent. For a view the minimum supplies a premise about the live length. A runtime proof must still compare the selector with the value measured from the same view in the published block. A lower bound cannot replace that value in the goal.

A borrowed array element can feed several operations. [Index evidence](production/values/index_evidence.omg) retains the checked selector, its carrier, the array extent and the facts established for that value. Saving a borrow emits no access. Each operation that uses its path receives a distinct obligation and seal. The publisher numbers these sites after scalar operations and before call requirements.

For a shared list of byte views, the publisher emits `ElementViewLength` immediately before `StructuralLeafCopy`. The copy selects a descriptor with the checked index. Its runtime path and [proof](../../../../psi/artifact/codec/measured_index_evidence.omg) share an obligation ID. A later byte length uses the copied descriptor, even if another argument has since replaced the original field.

Reading a byte from that descriptor adds a fresh `ByteSequenceLength` and a `ByteSequenceRead` with the same structural argument. The read consumes the measured length and owns a second proof for its byte index. The single-byte rule yields `u8`. Wider reads require an end bound that includes the width.

For a shared byte prefix `@items[0..count]`, the publisher keeps the checked endpoint as its length. A read uses the unchanged index into the original backing. It requires the checked relationship to the prefix at the exact read and measures the backing length for the wire obligation. This representation cannot escape through an argument or a return. Nonzero starts need an explicit offset and a separate bounds proof.

## Branches and storage

A mutable integer borrowed in either arm needs a single home before the branch. [Structural joins](production/values/structural_joins.omg) carry the selected place and path into a mutable block parameter. Passing an indexed element keeps its selector. A whole record store through a reference keeps the destination binding and replaces the referent. A variant field store uses the active constructor's case and the field ordinal within that case.

[Cleanup](cleanup.omg) keeps intact affine locals live through a terminal arm that still borrows them. On return it settles arm-local results first, then inherited locals, then parameters. Incoming paths must agree on the ordered roots and consumed parameters.

The publisher appends structural arguments and operations across the machines in a wave. Cleanup indexes only the newly appended rows. Each place records its two latest owned argument positions, the latest consuming array operation, and the latest dispatched move. Positions are one-based so zero means unseen. A result home consults the entire prefix. A parameter or inherited root compares the position with the block's starting offset. A jump can exclude its final argument without hiding an earlier transfer of the same place.

A wave resets the transfer cursors and place uses. Machine entry resets block state and the inherited-root arena. Join edges link to their destination in reverse publication order, and the destination block marks the places consumed on its incoming edges. [Cleanup tests](cleanup_test.omg) check action order, edge spans and the argument and operation cursors across 128 machines. Run `omega run --tests --group CleanupTests::run source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/build.omg`.

## Exact shifts

Exact addition, subtraction and multiplication use the same machine-local obligation sequence as indexing and shifts. Stage 07 checks the instruction slot and attaches a seal derived from the operand definitions. Literal definitions support equality transport. For computed values the proof uses checked operand bounds and the direct integer affine rule. Only an explicit wrapping policy produces a wrapping arithmetic leaf.

Stage 07 checks the shift instruction's proof bit and publishes its machine-local obligation with the original count type. The [integer evidence writer](production/values/integer_evidence.omg) uses the ranges of the corresponding operand definitions. Both directions require a count within the shifted value's width. Left shift also requires the mathematical result to fit the result type. If the proof cannot be encoded, publication fails. Only an explicit wrapping shift can use a wrapping scalar leaf.

## Registered test groups

[Group bindings](production/group_bindings.omg) pair the emitted registration with the exact preparation that produced its activation. Each row keeps both call sites and the authored Product operands under the Build publication fingerprint. The host uses the zero-based row index and checks the artifact layout independently.

An ignored settings reference has an immediate release. Publication leaves no usable place for a later settings operation.

## Required publication inputs

A lowered atomic call supplies a receiver and argument values. The typed field declaration currently collapses an atomic cell to its ordinary integer carrier. [AtomicAccess](../../../../../../../source-rust/subsystems/compiler/psi/artifact/wire/encoding.md) needs the actual atomic field, its owning place and path, ordering and event. A read-modify-write returns the prior resident. Inferring an atomic declaration from a use would also admit an ordinary field. Publication refuses this input until the declaration retains that distinction.

An authored assembly instruction names a graph and supplies register inputs. The graph is absent from the checked publication inputs. Stage 07 cannot reconstruct its instructions from the register values.

## Returned loans and invalid controls

The application gate and canonical publication both use the checked verdict. A direct gate refusal alone does not protect consumers of the canonical artifact.

* In `crashes_abort_runtime_callable/invalid`, the selected machine can abort. Its closed callback type omits that route. The caller's own Abort permission cannot expand the callback's contract. [Callback binding](production/machines/callbacks.omg) checks both the stored binding and the formal before erasing the private call.
* The `invalid_local` cases under `may_write_choice`, `may_write_named_state` and `may_write_nested_helper` select the second of two mutable arguments. A write of 9 through the result invalidates the old index 1 into a four-element array. The verdict's range does not identify the post-write storage version. [Returned borrow handling](production/values/returned_borrow.omg) tracks possible homes through parameter forwarding and literal branches. [Integer evidence](production/values/integer_evidence.omg) withholds stale bounds on a fresh read. When the selector is unknown, every mutable argument remains a possible source.
* In `data_where_standing/write_only/controls`, `forbidden_read` reads through write-only access and `recast_owner_violation` changes the owning type of a mutable projection. Both are negative controls even though neither path contains `invalid`.

A returned mutable scalar loan can pass through consecutive bindings and reloads before a single non-crashing consumer. Each reload consumes its binding. The call releases the carrier, and the possible source homes still lose their old bounds.

For a returned write-only scalar destination, publication retains the returned place through the binding and the store, then releases that reference before reading the original cell. A read, another destination or an intervening call cannot stand in for the consuming store.

## Integer policy publication

Scalar storage uses the same validated carrier as lowering. Call publication checks the declared argument against the SSA type before checking the wire lane. Malformed policy types have no publishable scalar.
