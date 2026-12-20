# Alpha bootstrap ISA

Build a standalone program with the Rust compiler and run the resulting raw
tape in the [reference machine](../../../../../../tests/bootstrap/interpreted/alpha/reference/build.omg).

```sh
omega build --target alpha_bootstrap --build-dir /tmp/alpha-out example.omg
omega build --build-dir /tmp/alpha-ref tests/bootstrap/interpreted/alpha/reference/build.omg
/tmp/alpha-ref/omega-program /tmp/alpha-out/omega-program.tape
```

The tape starts at byte zero and contains absolute byte offsets. It has no
executable header or seed. The [machine specification](../../../../../../bootstrap/alpha/SEMANTICS.md)
defines the bytecode and the seed loader's size limit.

## Follow a function

Start in the [Alpha driver](../../driver/register/alpha.rs). It asks the
[program planner](../../driver/image/plan_callables.rs) for legalized target
operations. The [register pipeline](../../driver/register/compile_body.rs)
then runs the same stage sequence as x86-64 and AArch64.

1. [Selection](selection.rs) reads the checked argument placements, selects
   Alpha instructions and stages parallel copies. Selected optimization follows
   trivial jump chains before [operand analysis](selection/operands.rs).
2. [Register allocation](../../pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/src/allocation/scalar.rs)
   uses the [Alpha register model](../register-environment/src/alpha.rs).
   Values live across calls need a preserved register or a spill slot.
   Nonoverlapping values can reuse a slot.
3. [Frame planning](../../pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/src/frame_planning/frame_layout/scalar.rs)
   places saved registers, locals and spills in one aligned frame.
   [Binding](binding.rs) expands loads, stores and frame entry and exit.
4. [Encoding](encoding.rs) elides redundant moves and patches absolute
   addresses after all functions are placed.

## Calling convention

The [Alpha calling convention](../calling-conventions/src/lib.rs) assigns the
first eight scalar, borrowed-reference, or owned structural arguments to R16
through R23, and passes additional arguments in 8-byte stack slots immediately
below the callee's entry frame pointer (`R1_entry - 8 - offset`, with the caller
advancing `R1` by the 16-byte-aligned outgoing area across `CALL`). Owned
structural values up to 8 bytes pass directly in one register or stack slot;
larger owned structural values pass indirectly via a pointer to a caller-staged
copy slot. R16 through R23 are volatile. The callee saves and restores any
registers it uses in R24 through R31. R0 carries scalar and direct (up to
8-byte) structural results, and carries the caller-supplied sret pointer for
indirect (greater than 8-byte) structural results. R1 points just past the
frame and R2 holds the word stride. The frame grows up from the seed's initial
stack pointer while return addresses grow down. Locals and spills use dense
word ranges. Binding computes the addressed slot's displacement from R1 in
64 bits. A single frame must fit between the stack origin and the 64 GiB
heap boundary, including alignment and saved registers. Parallel copies use temporary
registers starting at R128.

## Current coverage

The entry takes no arguments and returns unit. Functions support Booleans,
fixed-width integers up to 64 bits (including unsigned 64-bit division and
remainder, saturating add/sub/mul/div/rem, trapping integer arithmetic,
shifts and conversions, bitwise AND/OR/XOR/NOT, scalar bit operations
CLZ/CTZ/BSWAP, wrapping/exact shifts, and Boolean/byte representation views),
IEEE 754 `f32`/`f64` scalar carriers (constants, locals, fields, views,
references, `IeeeFloatCompare`, `IeeeFloatClassify`, `FloatResultPolicy`
`Trapping`/`Saturating`, and complete `NearestIeeeFloatArithmetic` (`Add`,
`Subtract`, `Multiply`, `Divide`, `SquareRoot`, `MultiplyThenAdd`,
`FusedMultiplyAdd`, `DirectedBinary`, `DirectedSquareRoot`,
`DirectedFusedMultiplyAdd`,
predicates `IsNan`/`IsInfinite`/`IsFinite`/`IsNormal`/`IsSubnormal`, `Negate`,
`Minimum`, `Maximum`, `Compare`, scalar `Classify`, `ConvertFormat`
`f32 <-> f64`, `FromInteger`, and `TruncateToInteger`
`Exact`/`Saturating`/`Trapping` across all 8/16/32/64-bit signed and unsigned
integer carriers)),
primitive locals, local scalar arrays (1/2/4/8-byte little-endian `LOADB`,
`STOREB`, `LOAD`, and `STORE` with fixed and runtime indexing), local
structural arrays (`EstablishStructuralArray`), local and borrowed scalar and
structural element views (`ElementViewFixedArray`, `EstablishElementView`,
`ElementViewSubslice`, `ElementViewLength`, `ElementViewRead`,
`ElementViewWrite`), local references (`EstablishReference` including
byte-window and same-width scalar storage views, `EstablishAccessReference` for
ordinary-RAM and resident access views, `ReleaseReference`, and `Referent`
dereferencing), projected paths
(`Field`, `Case`, `FixedIndex`, `RuntimeIndex`, and `Referent` across scalar
reads/stores, field reads/stores, leaf copies, structural stores, and call
arguments), borrowed structural function parameters (`@T`, `@mutable T`, `@[T]`,
`@mutable [T]`, `@[u8]`, `@mutable [u8]`, including fixed-array view descriptor
staging and caller-frame preservation),
borrowed scalar references (`@T` and `@mutable T` over primitive locals, record
fields, and array elements, including runtime `ScalarStorageCodec` reads/writes,
conditional joins, and returned scalar references), owned structural function
parameters (zero-sized, direct up to 8 bytes, and indirect caller-copy above 8
bytes) and structural function results (zero-sized, direct in `R0` up to 8
bytes, and indirect `R0` sret above 8 bytes, including records, sums,
references, and borrowed view descriptors), owned and borrowed structural block
parameters and edge/case `structural_bindings` (with cycle-safe parallel
staging), local and borrowed records (establish, read, and store across
packed/authored 1/2/4/8-byte scalar fields and nested structural fields), local
and borrowed sums/cases (`Tagged` and `ZeroSentinel` `EstablishCase`,
`StructuralCaseMembership`, case-qualified field reads and stores (including
separate field IDs after a terminal `Case`), and
`Terminator::StructuralCase` dispatch with payload and structural-binding
delivery), zeroed local structural storage, local structural leaf copies and
field stores, local byte sequence literals (stored with canonical 16-byte
`(ptr, len)` descriptors so leaf copies and structural field stores preserve
views), bounded owned byte buffers, byte subslices, and structural byte-sequence
and element-view fields inside records/arrays (`length`, `read`, `write`, `store`,
`view-store`, `subslice`, `concat`, `equal`, and
`NonEmpty`/`NoNul`/`AsciiOnly`/`ValidUtf8` predicates), built-in hosted byte
output via Alpha `WRITE` (`0x12`), control flow, direct calls, first-class
machine callables (`SelectMachine`, `MachineAddress`, `Callable` scalar values
in locals/fields/arrays/parameters, and indirect calls via closed-world
binary-search dispatch), storage location queries (`ObserveStorageLocation`
`Address` and `Alignment`), byte runs (`InitializeByteRun`, `SplitRun`,
`MergeRun`, `EstablishRunSlice`), native raw borrows (`BorrowAt` and
`UpgradeMutability` over scalar references, structural references, element
views, and byte views), activation-storage claims (`EstablishActivationClaim`,
`SplitActivationClaim`, `MergeActivationClaim`, `ReleaseActivationClaim`),
single-threaded atomic cells (`AtomicAccess`
`Load`/`Store`/`Swap`/`ReadModifyWrite`/`CompareExchange`/`CompareExchangeOnce`
over 1/2/4/8-byte integers and Booleans, plus `AtomicFence`), edge and return
cleanup calls, no-normal calls, empty-type elimination, returns and traps.
Foreign calls and runtime services remain unsupported. A full compiler build
requires more than this subset.

The [execution tests](../../../../../application/tests/commands/checks/alpha_execution.rs)
run the same programs through Psi, the native host, the reference machine and
the stamped seed on supported hosts.
