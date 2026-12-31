# Instruction selection

This stage chooses target machine instructions for Stage 04's execution plan. Stage 04 decides what must execute (concrete types, placements, proof IDs, ownership facts); this stage decides which target instructions and registers implement it.

[`select_instructions`](../select_instructions.rs) takes a prepared target body, its accepted entry, and stack requirements, binds surviving installations to the body, selects instructions under the target register environment, and hands stage 06 the selected program and receipt.

[Argument validation](selection/call_abi/borrowed_argument.rs) checks the declared derivation against the retained source, access, producer order, geometry, and call plan. A mismatch rejects the call. [Address emission](selection/scalar_graph/calls/call_arguments.rs) uses the recorded pointer slots in order and applies the remaining selectors to the final backing. For example, a slice at offset 8 with 96-byte elements yields a load from the record at offset 8 followed by an addition of 96 times the index.

When multiple cleanups run on one edge, each call records the claims transferred by its own argument and the return records its own ownership events. Object verification compares transferred claims against the source cleanup at the same edge and action ordinal.

The [scalar selector](selection/scalar_graph/control_flow/operation_control.rs) keeps earlier instructions addressable by ID until it has emitted the last block. Closing a block records its body range. At publication, the worker checks that the ranges are disjoint, moves each body out of the staging buffer and restores block ID order. Terminators and edge work own the rows between body ranges.

## Counted elementwise maps on AArch64

With `AutoVectorize` enabled, the [loop matcher](../../../../../../representations/selected-instructions/analyses/src/auto_vectorize.rs)
first proves the input and output ranges disjoint and checks the loop body.
For an independent byte, halfword or word map with a shared byte counter, the
[loop selector](../../../../../../representations/selected-instructions/analyses/src/auto_vectorize/unroll.rs)
compares one, two and four vectors per iteration. Pair forms require both
target rows. The cost model counts two transfers per pair and charges for
live registers above the target budget. Repeated smaller groups compete
with each wider group over the same amount of work.

Byte loops already count in bytes. They use `end - 15` as the first
invalid vector start and pass the counter directly to scalar cleanup.
Halfword loops use `(end - 7) * 2` and recover the element index on exit.
The [M4 measurements](../../../../../../../../../../wiki/benchmarks/simd_narrow_integer_m4.md)
show the selected groups and the build options for recursive array loops,
including `InvariantBlockParameterElimination` to keep the bases in registers.

An `f32` map keeps each nearest-even add, subtract and multiply in order.
Each lane of `a[index] * scale + b[index]` rounds twice, once at `fmul.4s`
and once at `fadd.4s`. Keeping the original left and right operands also
preserves the scalar choice of NaN payload on the same target. The size
of a group changes how many independent lanes execute together. An
invariant scalar contributes its raw low 32 bits to one `dup.4s`.
If the value lives in an FP register, `fmov` first copies those bits to
a general-purpose register. Both the grouped body and indexed cleanup
reuse the same vector. See the [M4 measurements](../../../../../../../../../../wiki/benchmarks/simd_f32_m4.md).

For four-lane words, the first invalid one-vector start is
`(end - 3) * 4` bytes. A four-vector group needs another 48 bytes.
The entry guard checks the remaining distance before using a reduced
runtime cutoff on the backedge. After the last group the original indexed
loop consumes complete vectors, then restores the element index for the
scalar loop. For instance, starting at 3 and ending at 30 consumes one
group, two vectors and three scalars. The original scalar path also
handles bounds that cannot safely scale to bytes.

## Guarded bitwise operations

Selection checks the range at the use before demanding either operand of
OR or XOR. On the edge where an unsigned `word < 256`, `word & 256` is
zero, so `(word & 256) ^ salt` needs only `salt`. Other uses can still
require the masked value. At a join the combined range must justify the
simplification again.

For a nonzero constant mask, the interval must stay in one block whose size
is the value of the mask's lowest set bit. All selected bits are constant
within that block. For example, `[512, 767]` clears bit eight throughout.
The endpoints of `[0, 512]` also clear it, but 256 lies inside that interval.

## Installations

This stage binds the interrupt and callback groups that survived target lowering. [Installation binding](../input.rs) validates program, target, and entry before selection runs, and each selected body retains the installations and private references used to build it.

## Target register environment

The target supplies the register model, instruction constraints, and reservations.
[Scalar selection](selection/scalar_graph/scalar_graph.rs) computes demand once
per function and binds live inputs to views in the validated target environment.
Ordinary parameters use their declared placements. The x86-64 syscall entry
binds the saved return address and flags to RCX and R11.
[Wide integer entry](selection/scalar_graph/wide_integer/abi.rs) uses the same
views for indirect pointers and register chunks. For internal calls that may
suspend, selection passes the execution owner in a private callee-saved
register distinct from source arguments and indirect-callee registers.
Foreign calls use their declared ABI.

## Ordinary selected control flow

The prepared plan and [selection](selection/selection.rs) represent ordered instructions, block parameters, jumps, branches, returns, virtual registers, fixed ABI constraints, and machine effects; list order is not control-flow order. Arithmetic and calls share one graph, with physical registers, liveness, frames, and emission handled later.

Plan place declarations map each runtime place to its producing parameter, result, or local, combining primitive locals, byte literals, and aggregate results without a whole-function storage classifier. Declaration ordinals count declarations, not instruction indices. Function entry captures the incoming ABI, and call/storage instructions reuse the addresses, homes, and placements from stage 04 without rebuilding reference ownership. Stage 04 owns the independent source/target audit via [`verify_execution_plan`](../../../target-lowering/src/preparation/legalization/legalization.rs), which re-derives the plan and compares it with the published one. Focused tests and `omega --validator TargetOperationCorrespondence` (or `--every-validator`) run it; ordinary compiles skip it, and `check-boundary` forbids calling it elsewhere.

Direct, normalized foreign, and no-normal-return call arguments use retained selector rows with bounds and accepted proof IDs already resolved by preparation, so selection does no catalog lookup. Stage 04's audit still re-derives geometry and scalar sources and rejects altered bounds, proof keys, strides, or correspondences. Recovery encoding stores these fields with the argument, and direct calls build solely from their plan row without reading earlier bodies.

For native adapter calls, the result area carries the returned type's layout; selection validates sum tags and payload fields along with call size and alignment.

Function headers likewise build from the retained target storage contract, scalar ABI parameters, and entry block, ordering scalar definitions by parameter ordinal while audits check the full structural contract, claims, and service ceilings against source. Normal instruction building reads only plan rows, never earlier functions or units.

Stage 04's [control-exit builder](../../../target-lowering/src/preparation/legalization/control.rs) reads only target terminators, storage declarations, and accepted proof facts for returns, branches, sum dispatch, crashes, and no-normal exits; only audits consult earlier terminators as a reference for full exits, work, ownership, cleanup, and successor bindings.

Common instruction annotations, block parameter definitions, operation kinds, scalar operands, and structural selectors all come from target rows rather than optimization nodes, failing if an annotation is missing even when the old node exists. Audits reconstruct them from earlier bodies and report any difference in result definition, logical work, effect order, or ownership events.

Every target function carries its `TargetControlGraph` directly—there are no flat bodies or whole-function expression trees. Unit, scalar, and aggregate results share construction and replay with no separate list for projected structural returns. Natural-ranked loops keep their proof checks on the same path, while legacy unsigned-countdown handling is rejected outright.

Each instruction keeps its operation, proof check, value, definition, and work origin. Successor bindings keep semantic IDs and register transfers with exact edges, polarities, targets, and taken-edge work. Fixed views are constraints rather than assigned registers; ISA flags and program counters (RFLAGS/RIP, NZCV/PC) never become fake source values; compiler-inserted tests, copies, and address math add no Psi operations or work charges. Returns keep their Unit/scalar/aggregate role, result constraints, and edge work.

Unsigned 64-bit saturation keeps its arithmetic policy here. Exact division and remainder handle fixed 8/16/32/64-bit signed and unsigned integers with full definedness checks (nonzero divisor and representable quotient, rejecting signed `MIN % -1`). Normalized operands use Exact signed division except full-width unsigned operands, which use unsigned division. On x86-64, preparing zero or sign high halves uses explicit scratch constraints with no extra source operation or work charge.

Integer arithmetic copies each fixed source `Use` into an instruction-local value per its target constraint row, letting reused sources stay flexible across later calls and allowing equal operands to occupy distinct required registers without special cases. Copies keep source identity and definition ownership; the arithmetic instruction keeps its operation, definedness checks, and work. Scratch values (including unsigned division's zero high half), early clobbers, and register checks stay explicit constraints. Early-clobber outputs require distinct physical inputs, so repeated operands get separate copies even without fixed registers.

Fresh sum values use activation-local storage initialized completely (including padding and inactive payload bytes) before writing the tag and exact-width scalar fields or copying owned structural children via record field transport. Case/field IDs, recursive layout, range checks, and child sources survive legalization and replay; only the address instruction charges source work. Calls capture direct result fragments (1–2 registers) into the caller's result slot, returns load them under the same ABI plan, and result definitions are excluded from unknown call clobbers. Indirect results use the hidden pointer (RCX/RDI on x86-64, X8 on AArch64), captured at entry, allocated by callers before calls, published afterward, and returned in RAX on x86-64; replay checks the hidden pointer, shifted parameters, storage, writes, and return convention.

Plain record construction uses the same aggregate homes, matching initializers to declared fields, recursive layout, scalars or owned children, and range checks. Selection initializes padding and copies nested children at exact widths before publishing the address; child storage must come from an operation result or captured owned entry parameter, never a borrow. Record block arrivals reuse aggregate edge transport with recursive layout, and shared projected calls borrow that block's destination home rather than an incoming producer or byte-view descriptor. Replay checks field layout, child sources, stores, and the single work charge.

Scalar field reads preserve parameter, nominal field, result type, and source operation, defining an SSA scalar before later calls or stores. Replay rebuilds the offset and exact-width load from declarations so same-typed fields or later reloads cannot substitute.

Register-passed owned records that are mutated, lent to calls, or accessed through non-fragment paths share one `StructuralParameter` local slot keyed by incoming place. Entry stores all captured register fragments before authored operations so reads, borrowed calls, returns, and nested copies see live bytes rather than stale entry registers. Borrowed inputs always keep their original reference and are never copied into this slot; immutable register inputs, small (`<= 16` byte) immutable scalar records, and direct-register call results whose uses are all direct scalar reads, fragment copies, owned calls, or direct returns stay fragment-only without allocating stack homes. Shared calls on constructed or returned sums likewise borrow their original operation-result home rather than lending a payload copy.

Inline stack inputs already own activation-lifetime storage, so entry keeps their incoming frame address for reads, calls, nested copies, and returns without eagerly loading fragments or adding copies (the storage is already the ABI's copy).

Indirect owned record inputs keep the pointer to their ABI-prepared copy (captured from register or stack at entry) without extra copies or borrowed access, keeping payload-copy and incoming pointer-slot offsets separate. Reads, nested constructors, whole returns (using the function's own result ABI, including hidden storage), and forwarded calls all share this backing. Outgoing indirect arguments copy payloads into `ValueCopy` slots and pass addresses in retained registers or `Argument` stack slots, distinguishing payload from pointer without extra ordinals. Microsoft x64 payload copies stay 16-byte aligned; odd tails use exact-width loads and stores, all verified by replay.

Record arrays share recursive size, alignment, and aggregate homes, honoring padded strides and field offsets across calls and returns without needing primitive leaves or implying element construction.

Primitive arrays share this aggregate path without a sum tag. [Array input](selection/inputs/mod.rs) rebuilds dimensions and leaf type so constructors write row-major leaves at exact widths, and [aggregate results](selection/inputs/mod.rs) bind array and sum homes to calling plans, all checked by replay.

- Owned arguments load homes or copy captured fragments, and returning an incoming array keeps its parameter identity. Arguments match producer, place, type, and ABI (including mixed borrows). Inline stack arguments use one contiguous outgoing slot per call and ordinal; entry keeps the incoming copy's address while frame encoding adds frame and return-address offsets. Register operands cover only register-held fragments, input location never changes result ABI checks, and inline values use full graph replay rather than pointer-only legacy records.
- Unit and scalar-result calls share the full structural argument list, mapping declaration ordinals to absolute ABI ordinals after scalar parameters. Matching counts alone proves nothing; replay checks the callee's full plan, types, access, producers, and placements, treating mixed owned and borrowed arguments normally.
- Direct fragments span 1–8 bytes in up to two registers (one register on Microsoft x64). Odd widths use `LoadPacked`/`StorePacked` with an explicit instruction-local scratch register, touching each meaningful byte once without rounding up to a machine word. Early-write constraints and interference keep inputs, outputs, and scratch distinct without borrowing hidden fixed registers.
- Empty arrays keep their type and `Some(empty)` ABI placement with no slot, address, register, or memory access. Constructor provenance and work attach to the next instruction in the block (even a terminator), empty calls/returns reuse physical Unit instructions without altering structural contracts, and indirect empty entry arguments keep their incoming copy pointer. Zero size never erases the array type, and accepting inline stack values does not guarantee allocation handles every graph.
- Array results use Omega's integer-fragment aggregate ABI rather than C homogeneous-float aggregates. Scalar floats move via float registers before bit-preserving storage, and array-returning calls reuse mixed-bank argument constraints with integer result definitions appended and checked separately. Narrow scalar call results normalize signed/unsigned 8/16/32-bit types before full-register uses (raw array fragments do not), and Boolean comparisons produce canonical 0/1 values while staying distinct from same-shaped integers.

Multi-case dispatch uses ordinary comparisons and marked `CaseDispatch` continuation blocks: failed checks take no semantic edge and charge nothing, while taken edges transport case payloads, destinations, and one-time work via standard edge bridges. Constructors, calls, and returns rely on declaration IDs rather than names, sharing allocation, framing, encoding, publication, and replay.

Unit graphs transport `u8`, `u32`, `u64`, and `i64` block arguments—and Unit/scalar graphs transport materialized Booleans—with the same mechanism. Blocks, values, and types remain valid only within their defining block and dominated successors; each edge keeps its own bindings even when both branch arms share a target, and transferred integers never inherit byte-length facts. Selection expands edge bindings into marked implementation blocks that snapshot all arguments before writing destination transfer registers so parallel swaps never clobber unread values. Replay folds the expansion back into the source graph, charging authored edge work once while final jumps record origin without adding a second semantic transition.

Owned block arrivals follow standard storage, ABI, and cleanup rules even when unread: each successor declaration owns a home and chooses transport from layout and source location rather than an allowlist. Zero-byte bindings use `SelectedStructuralTransport::Unused`, nonzero values use whole-value transport, and optional optimizers may remove unused physical work only on this general path. Inline values stay in ABI fragments until addressed, indirect inputs keep pointer-location records through publication, bounded integer fields preserve layout and range declarations without granting write permission, and cleanup lists preserve both hooks and code-free discards.

Read plain-owned scalar sums use `SelectedStructuralTransport::WholeValue` (source pointer, destination slot, byte size, alignment), with edge bridges snapshotting scalars, borrowed descriptors, and whole values before overwriting destinations using standard loads/stores including narrow tails. Replay checks every snapshot, address, store, and memory record, charging work and ownership transitions once on the semantic edge.

Input matching verifies `StructuralCase` terminators in `TargetControlGraph` against the abstract graph (dominating home, case order/tag, field offset, destination block/value/type, edge cleanup). Hosted byte results and scalar sums lower to frame-address, tag-load, compare, and branch instructions: used integer payloads load only in the chosen edge's implementation block before destination binding, while unused payloads emit no load or bridge. Structural reads never invent source values; semantic edges hold code-free affine cleanup and work while implementation continuations hold payload lineage and register copies. Returning blocks keep code-free discards of affine byte-read results, and ownership replay rebuilds per-branch live sets rather than using a function-wide list. Non-scalar case layouts and executable/residual return cleanup remain unsupported with no new ISA opcodes.

Comparisons set flags and immediately materialize a Boolean value when needed, verified by replay with one work charge. Branch folding requires that no other instruction or successor argument uses the predicate suffix; shared predicates keep their register definition. Boolean equality uses normalized registers and rejects Boolean ordering.

Natural-ranked Unit writers, integer-result loops (including loop-carried descriptors, hosted byte output, scalar calls, and returns), and unranked loops all share this graph. Legalization borrows the verified artifact from abstract lowering and replays its components; the optimizer validates whole looping functions against verified source without producing countdown proof evidence records or fixed-work bounds, and raw looping units cannot replace that ownership. Reverse postorder handles cyclic block layout without granting termination proof.

Physical scalar register demand starts at retained instruction operands, branch conditions, and returns, then propagates backward through incoming edge bindings via one worklist (replayed forward to readers). Unused binding cycles need no registers or copies while keeping all instructions, calls, bindings, and work charges.

Unqualified, unrestricted shared or mutable byte views share these edge bridges. Each block parameter owns a 16-byte activation slot addressed on block entry without reading uninitialized bytes, so descriptor addresses need not live across calls. Chosen edges snapshot both descriptor words and scalar arguments before writing destinations, preserving swaps and aliases without copying backing bytes. Replay checks source place, destination block/place, offsets, edge, and memory metadata; source availability (not address-register dominance) proves initialization, and length/bounds facts attach to the newly bound destination view.

Indexed mutable-view writes load the backing pointer, compute the checked byte address with `ByteViewAddress`, and emit a 1-byte `Store` carrying destination, index, byte, length, proof check, and accepted fact. Replay verifies the whole sequence with work charged only on the store, leaving descriptor words and other bytes untouched. Mutable subslices remain separate work.

Bounded inline byte fields reuse that 1-byte store by adding their static payload offset to the runtime index on the writable record pointer—no descriptor, length update, or read of old bytes is needed. Validation requires a fresh same-field live-length read across arrivals and backedges (capacity alone never justifies an index), while whole-field replacement copies live bytes before updating length via `CopyBytes`.

Ordinary Unit calls can pass an initialized fixed-u8 array as a mutable byte view (whole or field-only path), with checks rebuilding extent and offset from declarations (scalar-result calls remain excluded). Selection fills a 2-word local descriptor holding the backing pointer and static length without copying backing bytes or charging work, preserving the root pointer across repeated calls; image and installation replay rejoin path, array metadata, and frame layout rather than trusting descriptor shape alone.

Structural snapshots, loads, stores, frame addresses, and calls use ordinary virtual instructions with explicit slot, access, and call metadata. Copying an owned value to an ABI temporary stays distinct from forwarding a borrowed pointer, claim completion records evidence at instruction positions without inventing work, and frameless functions never gain storage merely for having structural parameters—actual outgoing and saved storage must replay against the final frame.

Straight-line Unit field stores through mutable or write-only parameters keep the incoming pointer, carrying destination declaration, path, scalar field, and typed SSA source for IEEE binary32/64, Boolean, and 8/16/32/64-bit integers. Layout replay rebuilds offset and width, and selection emits one exact-width pointer store with write footprint and source work charge without loading the destination.

Whole primitive stores reuse that exact-width store with `WriteOnlyPrimitiveStore` origin for unrestricted, unqualified, claim-free mutable or write-only parameters matching the SSA source's primitive type (Boolean, 8/16/32/64-bit integers, IEEE binary32/64), adding no synthetic record, readable borrow, or float/int conversion.

Projected primitive stores also target established owned aggregate homes, keeping the producing operation and structural result rather than fabricating an ABI parameter; Linear and qualified homes stay excluded.

Scalar field stores and whole/projected primitive stores can also target non-entry block arrival parameters—using the block's published `StructuralBlockParameter` slot for owned structural block parameters and the arrival pointer for mutable or write-only borrowed block parameters—while rejecting lender homes, other blocks' arrivals, address joins, and shared declarations.

Primitive locals use activation slots keyed by operation and place. Each establishment forms the frame address and runs one exact-width initializing store (re-run on loop re-entry, never hoisted to function entry); later stores and borrowed Unit/scalar calls share that pointer.

- Fresh primitive reads emit exact-width pointer loads (`Load8`, `Load16`, `Load32`, `Load64`) into new SSA definitions for Booleans, 8/16/32/64-bit integers, and IEEE binary32/64. Narrow loads zero-extend into GPRs, and signed narrow reads normalize sign before use without widening memory accesses, changing types, or charging extra work; IEEE loads preserve raw bits.
- Materialized Boolean reads keep their scalar home across stores, calls, and branches, and branches test the fresh read against zero rather than the initializer or an earlier read, checked independently from predicate-suffix rules.
- Construction and replay retain AddressLocal, WritePlace, and ReadPlace records, scalar demand, work, and parameter lists without adding ABI parameters or synthetic aggregates.

The control graph also combines Boolean and fixed-integer writes with Boolean and 8/16/32/64-bit integer returns via the existing mixed ABI, pointer store, and result constraint, verified through publication without Unit wrappers or legacy store-byte records.

Runtime IEEE Unit arguments use target floating registers or exact-width stack slots, moving raw bits between float ABI views and GPRs while preserving IEEE types and mixed-bank constraints (including Microsoft x64 positional gaps). Scalar stack loads/stores use private ABI addresses rather than synthetic places, and preservation spills keep IEEE types with integer-typed slot addresses instead of GPR spill ops.

Register-returned aggregates combine with mixed input registers by reusing Unit-call inputs, appending integer result definitions, and removing those result registers from unknown clobbers. Physical operands list GPR inputs, IEEE inputs, then result fragments while preserving authored argument order and ABI positions (Omega's integer-fragment ABI, not C HFA).

Integer and Boolean stack arguments load and store exact 1/2/4/8-byte widths regardless of stack-slot stride. Signed narrow stack loads sign-extend after loading, while unsigned/Boolean loads zero-extend; register parameters and scalar call results likewise normalize full GPRs via [`selection/call_abi/call_abi.rs`](selection/call_abi/call_abi.rs) to clear unspecified ABI bits without changing type, value, or work charges. Exact casts normalize destination types without changing conversion proofs, and replay rejects wrong widths, offsets, homes, or sources (including when a borrowed pointer follows stack scalars).

Wrapping addition on 8/16/32/64-bit signed/unsigned integers uses `WrappingAddI64`, reusing target add encoding and constraints while keeping its wrapping identity (never inventing no-overflow proof for Exact add). Sub-64-bit sums normalize privately before exposing the SSA result, charging work once on the add; replay rejects recomputing earlier expressions. Borrowed record parameters keep their pointer ABI in scalar-returning functions, with read/write access checked at each operation.

IEEE literals in field stores and Unit calls keep defining operation, SSA value, format, and raw bits; replay exposes the value only after matching the constant operation, then reuses raw-bit materialization and float ABI transfers without numeric conversion.

Literal and subslice descriptors live in activation slots separate from ABI argument-copy slots. Literal slots hold only a 16-byte descriptor pointing via `ImageAddress` to the read-only literal pool so copied literal descriptors outlive the activation. Subslices keep original backing, offset, and length, gaining an addressable 16-byte descriptor when passed to calls or blocks and forwarding the descriptor on repeated calls without copying bytes, while checking producer/result identity, bounds, availability, and lifetime across guarded blocks.

Collection building separates container address from backing: empty paths select the container, collection layout loads the backing pointer once for borrows, and child projections start in element storage so view projections never double-load pointers or treat payload bytes as addresses.

On 64-bit targets, `ByteViewAddress` computes private descriptor addresses without claiming exact source arithmetic. Valid root bounds `B + R <= Bound` and view bounds `O + L <= R` guarantee `B + O <= Bound`, with equality forcing an empty view—so a one-past-the-end address at `2^64` becomes a zero pointer with zero length, granting neither overflow proof nor address-zero reads and adding no Psi operation or work charge (see [backing endpoints](../../../../../../../../../../wiki/spec/resources/memory.md#conservation-and-loans)).

Admitted Linux `write_byte(i32)` stays in this graph with one local scratch byte named by the boundary operation. Emitted code stores the low byte, invokes stdout write, and traps on non-positive results with explicit registers, flags, memory, and external effect without moving SP behind frame allocation's back. Decoding verifies the full syscall and slot; object evidence distinguishes it from immediate materialization, and it grants no macOS/Windows support or writer control flow.

Hosted `exit_process(i32)` uses the ordinary Unit scalar graph, turning its final boundary node into a process-exit terminator on Linux x86-64/AArch64 and macOS AArch64. The trailing source Unit return remains an uncharged formality with no native epilogue or return emitted; the terminator reads the runtime i32 directly with no scratch and traps if the kernel returns, all replayed through publication.

Ordered Unit scalar definitions match source operations before entering the legalized SSA graph. Total widening across 8/16/32/64-bit integers reuses sign- or zero-extension instructions chosen by source width and signedness (signed-to-unsigned is not total and excluded). Proof-bearing exact casts keep their accepted proof in ordinary graphs and normalize narrow results; fixed 8/16/32/64-bit types are supported, while sub-64-bit signed-to-signed casts and widening from 16-bit sources remain rejected by conversion rules (ABI normalization alone never admits new conversions), and sign-changing casts keep nonnegativity proofs.

[Construction](selection/selection.rs) and independent validation compute separate projections; replay verifies the whole selected program against semantic/optimized input, target plan, and register catalog—including instruction order, ABI copies, call slots, memory accesses, and zero-instruction bindings—never trusting producer success alone.

New features must enter this common graph with full ABI, memory, ownership, proof, and frame replay. Unsupported shapes fail at their owning stage with no fallback to pre-assigned programs. [Allocation](../../../../../02_allocate/03_selected-instructions-to-bound-framed-machine/src/allocation/README.md) handles register homes and recovery, and [machine emission](README.md) handles the remaining physical stages.

### Structural vector parameters

[Vector SSA](selection/structural/vector_ssa.rs) assigns each promoted chunk a selected value ID and a `TransportParameter` site. The block and position keep the same edge, liveness and allocation checks as a scalar block parameter. The ID belongs to native selection. Only a register with a Psi definition can identify a scalar home in the emitted witness.
