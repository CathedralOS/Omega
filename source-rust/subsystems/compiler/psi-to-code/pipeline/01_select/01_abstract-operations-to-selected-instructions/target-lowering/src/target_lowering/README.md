# Abstract operations to target operations

This stage lowers abstract operations to target operations, places call values, and publishes the execution plan that instruction selection reads. Start at [lower_abstract_body.rs](../lower_abstract_body.rs). The target representation holds control flow, values, storage, calls, and boundary data without assigning registers or frame offsets.

Stage 04 applies the reference-slot summaries and interrupt helper decisions in the admitted lowering facts. It checks the newly legalized entry ABI against the settled receiver before releasing the execution plan.

For a primitive store, the selected storage path keeps every reference crossing: writing through a reference field uses that field's address and leaves the container's claims intact.

[Call lowering](control_flow/calls/calls.rs) records how each structural argument reaches its ABI placement. The source identifies the entry parameter, block parameter, or local producer. The derivation distinguishes whole borrows and inline projections from loans through pointers. For a slice inside a record, the pointer slot gives the field offset and the final offset is relative to the loaded data pointer. Each runtime selector retains its stride and proof identity.

Selected cleanups take their subject by value. Each cleanup call carries every claim the source checker assigned to that subject along with its argument index and field path, preserved on the call keyed by edge and action ordinal.

## The stage's output is one execution plan

`lower_abstract_body` accepts Stage 02's verified abstract program. The worker pool computes callable reach and emission facts while it lowers functions and captures publication data. After all calls have read the ABI tables, each function takes ownership of its calling contract.

[`prepare_function_rosters`](../preparation/legalization/legalization.rs) can project the lowered rows while callable reach finishes. It checks boundary origins and interrupt installations and closes scalar types against the accepted module. Callable errors still take precedence over roster errors. `seal_execution_plan` combines the rosters with the checked execution roots and publishes one [`PreparedExecutionPlan`](../lower_abstract_body.rs).

| The plan carries | Where |
| --- | --- |
| Concrete scalar types, with sign and width | Value definitions, parameters, block parameters, and typed operations |
| Calling plans and argument/result placements | Function and call records |
| Identity of each accepted proof | The operation, edge, or terminator it permits |
| Ownership active-set facts | Each function |
| Surviving interrupt installations | Plan-level list |
| Each function's target calling contract (scalar, mixed, or parameter ABI) | Machine-sorted table `function_abis`, published with the object by image emission |
| Performer of each hosted byte write (provider or built-in) | `HostedWriteByteI32` instruction |
| Native layout of borrowed boundary inputs | Plan-level list `borrowed_storage_layouts`, read by the host bridge |

Instruction selection reads closed scalar types directly from values, parameters, or operations, comparing structural declaration leaves against closed or fixed types without querying which integer types exist.

If preparation cannot resolve a required fact, type, or installation, it returns `LoweringError::Preparation`. Instruction selection consumes the prepared plan, bound installations, and register environment. When a validator requests original target operations, lowering seals them alongside emitted facts; otherwise it drops the working program here. The native driver attaches that optional archive to the object, readable only by correspondence checks and tests.

[`verify_execution_plan`](../preparation/legalization/legalization.rs) validates the plan's seal, header, callable facts, source publication, closed types, ABIs, surviving installations, boundary origins, and target-to-source correspondence, then re-derives every legalized function from target operations and verifies equality. It runs only on `omega --validator TargetOperationCorrespondence` and in tests, never in normal builds.

[Stage 02](../../../../../00_admit/00_admitted-native-inputs-to-abstract-operations/src/abstract_lowering/admit_providers.rs) handles provider, callback, and permission checks. This stage only checks its lowering of those resolved bindings without selecting providers or granting execution permissions.

## Functions have one route

Every function goes through [control-flow lowering](control_flow/control_flow.rs), which requires explicit source blocks and puts definitions, calls, branches, and returns in `TargetFunction.graph`. Unit, scalar, and aggregate returns are graph terminators, not separate function kinds. Missing block structure fails; there is no flat-input adapter, expression-tree planner, special-form fallback, or test-only shortcut.

Each computed scalar gets one result home referenced by uses instead of duplicating producers or repeating calls. Constants and operation-local expressions keep their source IDs and arithmetic proof checks rather than forming a second function representation. Block parameters belong to their target block, and edges carry complete ordered transfers.

[Function contracts](function_contract.rs) store semantic structural parameters, place declarations, entry claims, service ceiling, and result beside each function's target ABI. Preparation reads this contract without opening earlier bodies, while the validator checks it against source.

Ordinary target instructions record their input operation, scalar definition, work charge, effect order, and ownership events once per finalized block after arrival inference so revisiting a block never duplicates them. Compiler-inserted cleanup calls record their cleanup owner instead, with no input operation.

Control exits keep work, effect, and ownership records, and each successor keeps its edge charge and bound structural selector operands from before edge transfers and cleanup commit, so instruction selection never reopens earlier bodies.

Signature setup, dominance, operation lowering, terminators, and edge bindings each have dedicated logic in the common graph. Unsupported operations, qualification transfers, cleanups, or ABI shapes fail at their owning check; supporting them means extending the common contract rather than restoring a whole-body recognizer. Native scalar kernels may support fewer operations than target operations.

Deleted whole-function-family tests are not a compatibility contract. Rebuild needed arithmetic, cleanup, crash, and reference tests on the common graph instead of reviving retired forms.

## Independent checking

Lowering validates inputs as it runs: [coordination](coordination/coordination.rs) checks resolved bindings, installation joins, the selected call index, and function ABIs during construction, rejecting raw fused-multiply-add plans. Ordinary builds do not re-check the output they just built—contract bugs here are caught by focused tests and explicit validator runs.

The [validator](../preparation/legalization/legalization.rs) checks target-to-source function, block, metadata, terminator, and constant correspondence, boundary and interrupt links, and plan re-derivation. Direct-native tests run it on saved artifacts outside graph building; default builds skip it.

Natural-ranked and unranked cycles share this graph and native path, each keeping its own proof rules. Legacy unsigned-countdown handling is rejected at admission and never dropped or converted into ordinary proof; no countdown target or machine-code form remains. This is an implementation limit, not a change to termination or resource semantics.

## References, calls, and storage

Every ordinary direct call uses one `TargetUnitOperation::Call` record regardless of result kind (Unit, scalar, structural) or argument mix. Its `TargetCallResult` names the scalar home or structural result, declaration, storage, and returned ownership: a bare reference keeps its referent with no synthetic home, an aggregate keeps its exact storage, and Unit has no result. Independent audit rebuilds the result from pre-call ownership while lowering keeps resulting origins for later storage joins. One [direct-call lowerer](control_flow/calls/calls.rs) builds every row—resolving callee contract and operand storage, committing moves, and publishing the result—without letting result kind dictate argument passing. Pure-scalar and structural calls share one ordinary call contract (binding any published `ScalarFunctionAbi` when present), and audits replay all rows through one `direct_call` path with a per-result-kind tail. Runtime selectors keep their scalar source, stride, fixed extent, and proof key through layout and argument setup so instruction selection looks keys up in the accepted proof catalog instead of reopening earlier bodies. Established views can feed both ordinary and foreign calls, carrying their descriptor producer and backing access while foreign calls place descriptors per calling policy.

Operation dispatch performs no up-front whole-operation borrow check. Direct calls select descriptor metadata under each owned operand's path prefix, keep it while lowering addresses, and commit relocation without rebuilding leaf lists or rechecking pairwise aliasing and suspension—keeping case namespaces separate without fabricating metadata for inactive payloads, since Psi enforces source legality. On entry, `Case`/`Field` guards mark possible descriptor slots; construction fills only the chosen payload's descriptors, and cleanup drops only present metadata. Guards survive joins and mark conditional storage rather than simultaneous access. Moving a descriptor requires only its referent ID, whereas projecting through it requires declarations and concrete layout. At joins, descriptor metadata follows the container's SSA storage definition: branch-local observations need not be recreated on other arms, but surviving containers must agree on ownership across taken edges. Local ownership limits still apply to formation, release, edges, and returns; lifting them requires updating the storage model, not bypassing audits.

[Structural signatures](function_signature/function_signature.rs) derive placement from declarations and referent layout: borrowed access always uses `BorrowedReference`, while only owned values get shape-based placement, ensuring pointers never pass referent copies (see [reference contract](../../../../../../../../../../wiki/spec/terminal-psi/structural_access.md)). Call arguments are checked against source place, path, and access; callee access and type; rebuilt shape; callee plan row placement; and (for field-only paths from caller parameters) root type and projected byte offset. An embedded call plan proves nothing alone—it must match the plan derived from the callee's signature, and each scalar argument must bind its source value, ordinal, and verified placement. Structural arguments must name their referent's caller-side home (incoming parameter, non-entry block parameter, or establishing operation), never a staged destination, sibling home, or copied referent. Standalone entry points (graph scalar parameter rows and published `scalar_abi`/`mixed_structural_scalar_abi` for external callers) are checked against the same signature: every row must bind its declared value, type, and placement, and each published ABI is accepted only for its matching family (invalid or duplicate ABI forms are rejected as substituted entry points).

For mutable fixed-byte-array views, projected storage is the array and the callee gets a view descriptor. Validation rebuilds byte element type, array extent, and unit stride from the original root and offset rather than trusting matching descriptor types or producer-supplied lengths.

Graph operations preserve original places, projections, and widths. Byte views retain backing pointer, length, checked slice derivation, and bounds checks; mutable stores write the original referent; calls keep callee, ordered arguments, result home, ABI, and contract. Parallel transfers handle duplicate sources and cycles before overwriting destinations, while register allocation owns snapshots and frame slots.

Shared byte-view arguments can borrow bounded-owner storage without inheriting its capacity or predicates. [Byte arguments](control_flow/calls/byte_arguments.rs) resolve exact entry, arrival, or operation homes while preserving backing identity. Both whole owners and inline owner fields store live length followed by bytes, so call descriptors always hold backing address and live length—never capacity. The verified source call remains responsible for qualifications: unqualified read-only views neither strip owner qualifications nor copy predicates to parameters, and later stages rebuild layout, identity, dominance, and call placement independently without needing concatenation.

Case observations locate their root via live storage inventory and entry or block declarations, allowing descriptors carried into a state to be observed while rejecting unavailable declarations. Tag layout and runtime selectors stay separate so observing a case through a slice never confuses descriptor and element.

Shared view fields store a two-word descriptor (backing pointer, extent) in their record. `StructuralByteViewFieldStore` overwrites it with an established literal's pointer and length. Because literals live in immutable image storage—loaded via `ImageAddress` (`adrp`/`add` on AArch64, `lea [rip]` on x86-64) pointing into the read-only byte-literal pool—only the two-word descriptor sits in the frame, so the stored view outlives every root and lowering accepts the store in any activation and across `Referent` crossings wherever Terminal Psi does. Reading a stored view field loads its extent from the second word; passing it to a shared view parameter lends its own root-addressed descriptor; a zero-filled field is empty.

Plain record construction uses the aggregate result home, matching each field to its declaration and evaluated scalar or owned child. Target and legalized checks rebuild field lists, scalar types, child types, range checks, shapes, and offsets. Selection fills all storage before exposing its address, copying nested children at exact widths and using captured ABI storage for incoming owned values. Calls borrowing local records keep their original home, direct and hidden-pointer aggregate results share calling-plan rules, and record block arrivals (including nested ones) use existing aggregate edge transport rather than a separate graph.

Case construction uses `EstablishCase` with the same scalar or structural operands as records, checking the chosen case's field list and reusing record source and affine-consumption checks while recursive sum layout governs storage. Descriptor relocation prefixes payload fields with the chosen case and leaves common fields unprefixed without copying referents. Static projection computes pointer-slot layout (including case-qualified paths) so calls need no separate path grammar.

Shared calls can borrow a constructed record's home—including call-returned or join-selected records—keeping block home and declaration-derived offset and passing an address rather than copied fields. An affine owner remains affine while its shared loan is unrestricted, keeping cleanup and transfer rules on the owner. Integer and Boolean field reads use the common graph's field-read operation, deriving offset and scalar type from declarations and reusing the primitive load kernel and replay across locals and owned block arrivals without relabeling sources as parameters. Availability and field ID are checked apart from layout, and each load defines a fresh scalar. Bounded integer fields use the same load with their signed/unsigned type while retaining range checks and declarations so matching layout never erases bounds or permits unproved stores; four-target tests verify bounded types against wrong paths, fields, types, homes, and offsets.

Value-passed entry records keep their owned-value ABI: if a field read or borrowed call needs an address, selection gathers entry register fragments into one activation home used by later returns and nested copies so entry registers never overwrite mutations from finished mutable borrows, while inline stack inputs reuse incoming storage. Indirectly passed owned records keep the pointer to their ABI copy without borrowing the caller's record, sharing that backing across reads, nested construction, calls, and returns (which pick result placement independently, including hidden result storage). Whole owned record and primitive-array arguments share [owned argument lowering](control_flow/calls/owned_arguments.rs), keeping source storage, callee placement, and distinct pointer-slot vs. payload-copy offsets. Source-produced integer getters work for direct/call locals, tail completion, and nested scalar arguments; mutable local receiver storage remains separate work, while shared record-field receiver projections keep original pointers and typed paths.

Integer XOR is a standard scalar operation with legalized operands and selected bitwise instructions; x86-64 and AArch64 checks verify opcode, registers, and flags so AND can never substitute for XOR.

This stage does not lower dynamic dispatch. The legacy named-implementation selector is being replaced by machine values and `some` packages on [TASKS.md](../../../../../../../../../../TASKS.md); selection never substitutes a direct call or invents an implementation.

## Acceptance

Rust unit tests cover [placed container geometry](structural_layout/structural_layout.rs). The old `tests/omega/{pass,fail,run}` corpus was deleted on 2026-11-13; test programs now live under `tests/fixtures/`. Cross-emission does not prove host execution.

Tests for borrowed storage, descriptors, boundaries, and cleanup must verify caller-visible results and include invalid origin and ownership cases—target-only fixtures do not prove native execution. Remaining native operation and replay work is tracked on [TASKS_OPTIMIZER.md](../../../../../../../../../../TASKS_OPTIMIZER.md).

Structural calls receive their admitted descriptor origins when their results land. Callable analysis takes checked implementations from the same admitted input. Both facts are established during abstract lowering.
Stack targets enter through the stack body plan. It resolves admitted run builtins with the same semantic contracts used by register lowering. Register body plans carry the ordered callable descriptor table for indirect selection.
